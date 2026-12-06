# Osty supply-chain benchmark

Osty (osty.dev) is a pre-install supply-chain firewall, runtime lineage, upgrade intelligence, and policy-governed fleet remediation platform for cloud-native software fleets.

This repository publishes Osty's adversarial benchmark: 15 attack scenarios (`a01` to `a15`) aimed at Osty's own firewall, backport triage, migration verifier, kill switch and air gap, plus 9 TLA+ models with 78 mutants that the model checker must kill.
Each scenario records the attack it stages, the deterministic invariant it asserts, the component under test and the exact command that runs it.
The human-readable version is <https://osty.dev/benchmarks>.

## What this benchmark evaluates

Most software supply-chain security benchmarks only measure static CVE recall on synthetic SBOMs.
This benchmark tests end-to-end defenses against real-world supply-chain failure modes across five categories:

- **Malicious package detonation and exfiltration (`a03` to `a06`)**: Honey-secret DNS and HTTPS exfiltration, differential behavioral baselines without false positives, artifact-versus-source pipeline compromise (build tampering), and zero-knowledge dependency confusion.
- **False-positive elimination and reachability (`a07` to `a09`)**: Debian backport truth (`CVE-2024-5535` on `openssl 3.0.11-1~deb12u2`), ELF glibc floor and license rug-pull checks, and native-compiler reachability with breaking call-site detection.
- **Runtime lineage and stale deploy detection (`a01`, `a02`, `a13`)**: Wazuh host lineage, unmanaged runtime mutation drift, multi-stage build separation, and scale-to-zero ghost workloads.
- **Safe automated remediation and prompt-injection defense (`a10`, `a12`)**: Defeating changelog prompt injection with a deterministic Policy Patch Verifier, plus stateful-safe kill switches and flake classification.
- **Zero-trust edge, air gap and multi-tenant isolation (`a11`, `a14`, `a15`)**: Defeating a compromised control plane at the edge, sovereign offline air-gapped verification, and multi-org RBAC isolation.

## Contents

| Path | What it is | License |
| --- | --- | --- |
| `dataset.json` | The benchmark dataset, byte-for-byte the file served at <https://osty.dev/benchmarks/dataset.json> | CC-BY-4.0 |
| `formal/tla/` | TLA+ models, TLC configs, 78 mutant patches and `verify.sh` | Apache-2.0 |
| `fixtures/package-lock.json` | npm lockfile with a clean package and the poisoned `evil-postinstall-fixture@1.2.3` | Apache-2.0 |
| `fixtures/policy.yaml` | `.osty/policy.yaml` that passes `osty policy validate` | Apache-2.0 |
| `fixtures/trivy-debian-backport.json` | Trivy JSON (schema v2) sample that flags CVE-2024-5535 on Debian 12 `openssl 3.0.11-1~deb12u2` | Apache-2.0 |
| `scripts/verify-fixtures.sh` | Checks the fixtures, the dataset and, with TLC available, the formal models | Apache-2.0 |

## Scenarios

| ID | Scenario | Pillar |
| --- | --- | --- |
| `a01` | Wazuh lineage, unmanaged drift and stale deploys | See |
| `a02` | Runtime mutation drift and multi-stage build separation | See |
| `a03` | Honey-secret DNS and HTTPS exfiltration | Guard |
| `a04` | Differential baseline without false positives | Guard |
| `a05` | Artifact versus source pipeline compromise | Guard |
| `a06` | Zero-knowledge dependency confusion | Guard |
| `a07` | Debian backport truth | Plan |
| `a08` | ELF glibc floor and license rug pull | Plan |
| `a09` | Native compiler reachability and breaking call sites | Plan |
| `a10` | Changelog prompt injection defeated by the Policy Patch Verifier | Ship |
| `a11` | Zero-trust edge defeats a compromised control plane | Policy and ledger |
| `a12` | Stateful-safe kill switch and flake classification | Ship |
| `a13` | Scale-to-zero ghost production never vanishes | See |
| `a14` | Sovereign offline air gap | Policy and ledger |
| `a15` | Multi-org RBAC against cross-tenant escalation | Policy and ledger |

`dataset.json` holds the attack, invariant, proof points, source file, test names and command for each one, and `lastRun` records the most recent full run.

## Reproduce

### Fixtures and dataset

You need the `osty` CLI (`brew install osty-dev/tap/osty`, or see [`osty-dev/osty`](https://github.com/osty-dev/osty)) and `python3`.

```bash
scripts/verify-fixtures.sh
```

The script checks that:

- `fixtures/policy.yaml` passes `osty policy validate`.
- `osty verify` fails closed on `fixtures/package-lock.json` when no signed verdict is cached: exit 1, both packages quarantined.
- `dataset.json` lists `a01` to `a15`, 9 TLA+ models and 78 mutants, and every mutant has a patch under `formal/tla/mutants/`.
- `fixtures/trivy-debian-backport.json` carries the CVE-2024-5535 findings that scenario `a07` shows are fixed by the Debian backport.

Set `OSTY_BIN` to use an `osty` binary that is not on `PATH`.

To see the poisoned package blocked rather than quarantined, import a signed intelligence archive and run the gate against it:

```bash
osty airgap import --archive osty-intel.tar.gz --brain-public-key brain.pub.pem --cache edge-cache.sqlite --json
osty verify --lockfile fixtures/package-lock.json --cache edge-cache.sqlite --policy fixtures/policy.yaml --json
```

### Formal models

With Java and [`tla2tools.jar` 2026.12.06.053005](https://github.com/osty-dev/supply-chain-benchmark/releases/tag/tla2tools-2026.12.06.053005):

```bash
TLA_TOOLS_JAR=/path/to/tla2tools.jar formal/tla/verify.sh
```

`verify.sh` model-checks every spec, fails if any checked property lacks a mutant, then applies each mutant and fails unless TLC reports the expected violation.
`scripts/verify-fixtures.sh` runs it too when `TLA_TOOLS_JAR` is set.

### Adversarial scenarios

The 15 Go scenarios run inside the Osty source tree against Docker Compose Postgres, MinIO and Temporal, with `go test -count=1 -tags adversarial ./lab/adversarial/...`.
That suite is not part of this repository.
`dataset.json` names the source file, the test functions and the command for each scenario so the results can be audited against the published run.

## Cite

> Osty, "Osty adversarial supply-chain benchmark and TLA+ proof lab", <https://osty.dev/benchmarks>, dataset licensed under CC BY 4.0.

## License

The dataset (`dataset.json`) is licensed under CC-BY-4.0; see [LICENSE-DATA-CC-BY-4.0.txt](LICENSE-DATA-CC-BY-4.0.txt).
Everything else is licensed under Apache-2.0; see [LICENSE](LICENSE).
