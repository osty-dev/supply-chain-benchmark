#!/usr/bin/env bash
set -euo pipefail

root="$(cd "$(dirname "${BASH_SOURCE[0]}")" && pwd)"
jar="${TLA_TOOLS_JAR:?TLA_TOOLS_JAR must point at the pinned tla2tools.jar}"
java_bin="${JAVA:-/usr/bin/java}"
work="$(mktemp -d)"
trap 'rm -rf "$work"' EXIT

run_tlc() {
	local dir="$1" spec="$2" log="$3"
	(cd "$dir" && "$java_bin" -XX:+UseParallelGC -cp "$jar" tlc2.TLC -workers auto -cleanup -config "$spec.cfg" "$spec.tla") >"$log" 2>&1
}

cfg_section() {
	awk -v section="$2" '$1 == section { inside = 1; next } /^[A-Z]+/ { inside = 0 } inside && NF { print $1 }' "$1"
}

drop_cfg_section() {
	awk -v section="$2" '$1 == section { inside = 1; next } /^[A-Z]+/ { inside = 0 } !inside { print }' "$1" >"$1.next"
	mv "$1.next" "$1"
}

stage() {
	local source="$1" dir="$2"
	mkdir -p "$dir"
	cp "$root/$source.tla" "$root/$source.cfg" "$dir/"
}

fail() {
	cat "$2" >&2
	echo "FAIL $1" >&2
	exit 1
}

for spec_path in "$root"/*.tla; do
	spec="$(basename "$spec_path" .tla)"
	dir="$work/models/$spec"
	log="$work/$spec.log"
	stage "$spec" "$dir"
	run_tlc "$dir" "$spec" "$log" || fail "$spec: TLC exited non-zero on the real model" "$log"
	grep -q "Model checking completed. No error has been found." "$log" || fail "$spec: TLC did not complete cleanly" "$log"
	echo "PASS $spec: $(grep -E '^[0-9]+ states generated' "$log" | tail -1); $(grep -E 'depth of the complete state graph' "$log" | tail -1)"
	for property in $(cfg_section "$root/$spec.cfg" INVARIANTS) $(cfg_section "$root/$spec.cfg" PROPERTIES); do
		if [ "$property" = "TypeOK" ]; then
			continue
		fi
		if ! compgen -G "$root/mutants/$spec.$property.*.patch" >/dev/null; then
			echo "FAIL $spec: property $property has no mutant under formal/tla/mutants" >&2
			exit 1
		fi
	done
done

killed=0
for patch_path in "$root"/mutants/*.patch; do
	name="$(basename "$patch_path" .patch)"
	spec="${name%%.*}"
	rest="${name#*.}"
	property="${rest%%.*}"
	dir="$work/mutants/$name"
	log="$work/$name.log"
	stage "$spec" "$dir"
	patch -s -p1 -d "$dir" <"$patch_path"
	if cfg_section "$dir/$spec.cfg" PROPERTIES | grep -qx "$property"; then
		expected="Temporal properties were violated"
	else
		expected="Invariant $property is violated"
		drop_cfg_section "$dir/$spec.cfg" PROPERTIES
	fi
	if run_tlc "$dir" "$spec" "$log"; then
		fail "mutant $name survived: TLC found no counterexample" "$log"
	fi
	grep -q "$expected" "$log" || fail "mutant $name: expected \"$expected\"" "$log"
	echo "KILLED $name: $expected ($(grep -cE '^State [0-9]+:' "$log") states in the counterexample)"
	killed=$((killed + 1))
done

models="$(find "$root" -maxdepth 1 -name '*.tla' | wc -l | tr -d ' ')"
echo "formal verification passed: $models models checked, $killed mutants killed"
