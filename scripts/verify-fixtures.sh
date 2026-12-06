#!/usr/bin/env bash
set -euo pipefail

root="$(cd "$(dirname "${BASH_SOURCE[0]}")/.." && pwd)"
readonly root
readonly fixtures="$root/fixtures"
readonly expected_scenarios=15
readonly expected_models=9
readonly expected_mutants=78

fail() {
	printf 'FAIL %s\n' "$*" >&2
	exit 1
}

pass() {
	printf 'PASS %s\n' "$*"
}

command -v python3 >/dev/null 2>&1 || fail "python3 is required"

osty="${OSTY_BIN:-$(command -v osty || true)}"
[ -n "$osty" ] && [ -x "$osty" ] || fail "osty not found; install it or set OSTY_BIN"

"$osty" version
"$osty" policy validate "$fixtures/policy.yaml" >/dev/null || fail "osty policy validate rejected fixtures/policy.yaml"
pass "fixtures/policy.yaml passes osty policy validate"

report="$(mktemp "${TMPDIR:-/tmp}/osty-fixture-verify-XXXXXX")"
trap 'rm -f "$report"' EXIT
set +e
"$osty" verify --lockfile "$fixtures/package-lock.json" --policy "$fixtures/policy.yaml" --json >"$report" 2>/dev/null
code=$?
set -e
[ "$code" -eq 1 ] || fail "osty verify with no signed verdicts exited $code, expected 1 (fail closed)"
python3 - "$report" <<'PY' || fail "osty verify did not quarantine both fixture packages with an empty cache"
import json
import sys

report = json.load(open(sys.argv[1], encoding="utf-8"))
names = sorted(finding["name"] for finding in report["findings"] if finding["decision"] == "PULL_DECISION_QUARANTINE_HOLD")
sys.exit(0 if report["total"] == 2 and report["quarantined"] == 2 and report["blocked"] == 0 and names == ["benign-fixture", "evil-postinstall-fixture"] else 1)
PY
pass "osty verify fails closed on fixtures/package-lock.json with no signed verdicts (exit 1, quarantined=2)"

python3 - "$root" "$expected_scenarios" "$expected_models" "$expected_mutants" <<'PY' || fail "dataset.json does not match the formal/tla tree or the published counts"
import json
import pathlib
import sys

root = pathlib.Path(sys.argv[1])
dataset = json.loads((root / "dataset.json").read_text(encoding="utf-8"))
scenarios = dataset["scenarios"]
ids = [scenario["id"] for scenario in scenarios]
problems = []
expected = {"scenarios": int(sys.argv[2]), "formalModels": int(sys.argv[3]), "mutants": int(sys.argv[4])}
if ids != [f"a{number:02d}" for number in range(1, expected["scenarios"] + 1)]:
    problems.append(f"scenario ids are {ids}, expected a01 to a{expected['scenarios']:02d}")
for scenario in scenarios:
    for key in ("title", "attackClass", "pillar", "component", "invariant", "attack", "sourceFile", "command"):
        if not isinstance(scenario.get(key), str) or not scenario[key]:
            problems.append(f"{scenario.get('id')}: {key} is missing")
    if not scenario.get("proof") or not scenario.get("tests"):
        problems.append(f"{scenario.get('id')}: proof or tests are empty")
models = dataset["formalModels"]
mutants = [(model["module"], prop["name"], mutant["name"]) for model in models for prop in model["properties"] for mutant in prop["mutants"]]
totals = dataset["totals"]
actual = {"scenarios": len(scenarios), "formalModels": len(models), "mutants": len(mutants)}
if actual != expected:
    problems.append(f"counted {actual}, expected {expected}")
if {key: totals[key] for key in expected} != expected:
    problems.append(f"totals block is {totals}, expected {expected}")
if totals["tests"] != sum(len(scenario["tests"]) for scenario in scenarios):
    problems.append("totals.tests does not match the scenario tests")
if totals["formalProperties"] != sum(len(model["properties"]) for model in models):
    problems.append("totals.formalProperties does not match the models")
for model in models:
    for key in ("file", "config"):
        if not (root / model[key]).is_file():
            problems.append(f"{model[key]} is missing")
patches = sorted(path.name for path in (root / "formal" / "tla" / "mutants").glob("*.patch"))
named = sorted(f"{module}.{prop}.{name}.patch" for module, prop, name in mutants)
if patches != named:
    problems.append(f"mutant patches {patches} do not match dataset mutants {named}")
if dataset["license"] != "CC-BY-4.0":
    problems.append(f"dataset license is {dataset['license']}, expected CC-BY-4.0")
for problem in problems:
    print(f"  {problem}", file=sys.stderr)
sys.exit(1 if problems else 0)
PY
pass "dataset.json has $expected_scenarios adversarial scenarios, $expected_models TLA+ models and $expected_mutants mutants that match formal/tla"

python3 - "$fixtures/trivy-debian-backport.json" <<'PY' || fail "trivy-debian-backport.json is not the expected Debian backport sample"
import json
import sys

report = json.load(open(sys.argv[1], encoding="utf-8"))
findings = [vuln for result in report["Results"] for vuln in result.get("Vulnerabilities", [])]
backported = [vuln for vuln in findings if vuln["VulnerabilityID"] == "CVE-2024-5535" and vuln["InstalledVersion"].endswith("~deb12u2") and vuln["FixedVersion"] == "3.0.12"]
ok = report["SchemaVersion"] == 2 and report["Metadata"]["OS"]["Family"] == "debian" and {vuln["PkgName"] for vuln in backported} == {"openssl", "libssl3"}
sys.exit(0 if ok else 1)
PY
pass "trivy-debian-backport.json flags CVE-2024-5535 on openssl 3.0.11-1~deb12u2, the backport a07 proves fixed"

if [ -n "${TLA_TOOLS_JAR:-}" ] && [ -f "$TLA_TOOLS_JAR" ]; then
	"$root/formal/tla/verify.sh"
	pass "TLC checked every model and killed every mutant"
else
	printf 'SKIP formal/tla/verify.sh: set TLA_TOOLS_JAR to tla2tools.jar 2026.12.06.053005 to model-check the specs\n'
fi
