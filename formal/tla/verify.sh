#!/usr/bin/env bash
set -euo pipefail

root="$(cd "$(dirname "${BASH_SOURCE[0]}")" && pwd)"
jar="${TLA_TOOLS_JAR:?TLA_TOOLS_JAR must point at the pinned tla2tools.jar}"
java_bin="${JAVA:-/usr/bin/java}"
only_specs="${VERIFY_FORMAL_SPEC:-}"
fast="${VERIFY_FORMAL_FAST:-0}"
jobs="${VERIFY_FORMAL_JOBS:-$(getconf _NPROCESSORS_ONLN 2>/dev/null || echo 1)}"
tlc_workers="${VERIFY_FORMAL_TLC_WORKERS:-auto}"
case "$jobs" in '' | *[!0-9]* | 0) echo "FAIL VERIFY_FORMAL_JOBS must be a positive integer, got \"$jobs\"" >&2 && exit 1 ;; esac
case "$tlc_workers" in auto) ;; '' | *[!0-9]* | 0) echo "FAIL VERIFY_FORMAL_TLC_WORKERS must be auto or a positive integer, got \"$tlc_workers\"" >&2 && exit 1 ;; esac
work="$(mktemp -d)"
trap 'rm -rf "$work"' EXIT
mkdir -p "$work/verdicts"
export root jar java_bin fast tlc_workers work

run_tlc() {
	local dir="$1" spec="$2" log="$3"
	shift 3
	local java_tmp="$dir.java-tmp"
	rm -rf "$java_tmp"
	mkdir -p "$java_tmp"
	(cd "$dir" && "$java_bin" -XX:+UseParallelGC "-Djava.io.tmpdir=$java_tmp" -cp "$jar" tlc2.TLC -workers "$tlc_workers" -cleanup "$@" -config "$spec.cfg" "$spec.tla") >"$log" 2>&1
}

cfg_section() {
	awk -v section="$2" '$1 == section { inside = 1; next } /^[A-Z]+/ { inside = 0 } inside && NF { print $1 }' "$1"
}

drop_cfg_section() {
	awk -v section="$2" '$1 == section { inside = 1; next } /^[A-Z]+/ { inside = 0 } !inside { print }' "$1" >"$1.next"
	mv "$1.next" "$1"
}

keep_only_cfg_invariant() {
	awk -v keep="$2" '$1 == "INVARIANTS" { inside = 1; print; next } /^[A-Z]+/ { inside = 0 } inside && NF && $1 != "TypeOK" && $1 != keep { next } { print }' "$1" >"$1.next"
	mv "$1.next" "$1"
}

stage() {
	local source="$1" dir="$2"
	mkdir -p "$dir"
	cp "$root/$source.tla" "$root/$source.cfg" "$dir/"
}

dead_actions() {
	sed -nE 's/^<([A-Za-z0-9_]+) line .*>: [0-9]+:0$/\1/p' "$1" | sort -u
}

edge_tables() {
	sed -nE 's/^([A-Za-z0-9_]+)Edges == .*/\1/p' "$1"
}

edge_literals() {
	awk -v table="$2Edges" '$1 == table && $2 == "==" { inside = 1 } inside { print } inside && /}/ { exit }' "$1" | grep -oE '<<"[^"]*", *"[^"]*">>'
}

edge_companion() {
	local dir="$1" spec="$2" source="$1/$2.tla" module="$2EdgeCoverage" table edge index=0 witnesses="" assumptions="" literals tables
	tables="$(edge_tables "$source")"
	[ -n "$tables" ] || return 0
	: >"$dir.edges"
	for table in $tables; do
		grep -qE "^${table}EdgeTaken\([a-z]+\) ==" "$source" || { echo "edge table ${table}Edges declares no ${table}EdgeTaken(e) witness" && return 1; }
		literals=""
		while IFS= read -r edge; do
			index=$((index + 1))
			printf '%s\t%s %s\n' "$index" "${table}Edges" "$edge" >>"$dir.edges"
			witnesses="$witnesses    /\\ VerifyEdgeWitness($index, ${table}EdgeTaken($edge))"$'\n'
			literals="${literals:+$literals, }$edge"
		done < <(edge_literals "$source" "$table")
		[ -n "$literals" ] || { echo "edge table ${table}Edges lists no <<\"from\", \"to\">> literals" && return 1; }
		assumptions="${assumptions}ASSUME ${table}Edges = {$literals}"$'\n'
	done
	{
		printf -- '---- MODULE %s ----\nEXTENDS %s, TLC\n' "$module" "$spec"
		printf 'VerifyEdgeWitness(i, taken) == taken => (TLCGet(i) = TRUE \\/ (PrintT(<<"EDGE_TAKEN", i>>) /\\ TLCSet(i, TRUE)))\n'
		printf 'VerifyEdgeCoverage ==\n%s' "$witnesses"
		printf '%sASSUME \\A i \\in 1..%s : TLCSet(i, FALSE)\n====\n' "$assumptions" "$index"
	} >"$dir/$module.tla"
	{
		cat "$dir/$spec.cfg"
		printf '\nACTION_CONSTRAINT\n    VerifyEdgeCoverage\n'
	} >"$dir/$module.cfg"
	echo "$module"
}

dead_edges() {
	local edges="$1" log="$2" index edge
	[ -e "$edges" ] || return 0
	while IFS=$'\t' read -r index edge; do
		grep -qxF "<<\"EDGE_TAKEN\", $index>>" "$log" || echo "$edge"
	done <"$edges"
}

is_temporal() {
	cfg_section "$root/$1.cfg" PROPERTIES | grep -qx "$2"
}

reject() {
	printf '%s\n' "$2" >"$work/verdicts/$1.fail"
}

accept() {
	printf '%s\n' "$2" >"$work/verdicts/$1.ok"
}

check_model() {
	local spec="$1" id="model.$1"
	local dir="$work/models/$spec" log="$work/$id.log" vacuity dead module
	stage "$spec" "$dir"
	if [ "$fast" = "1" ]; then
		drop_cfg_section "$dir/$spec.cfg" PROPERTIES
	fi
	module="$(edge_companion "$dir" "$spec")" || { reject "$id" "$spec: $module" && return; }
	module="${module:-$spec}"
	if [ "$fast" = "1" ]; then
		run_tlc "$dir" "$module" "$log" || { reject "$id" "$spec: TLC exited non-zero on the real model" && return; }
		vacuity="vacuity not checked in fast mode"
	else
		run_tlc "$dir" "$module" "$log" -coverage 1 || { reject "$id" "$spec: TLC exited non-zero on the real model" && return; }
		grep -q "^End of statistics." "$log" || { reject "$id" "$spec: TLC printed no action coverage" && return; }
		dead="$(dead_actions "$log")"
		if [ -n "$dead" ]; then
			reject "$id" "$spec: vacuous model, these actions never fire: $(echo "$dead" | tr '\n' ' ')"
			return
		fi
		vacuity="every action fired"
	fi
	grep -q "Model checking completed. No error has been found." "$log" || { reject "$id" "$spec: TLC did not complete cleanly" && return; }
	dead="$(dead_edges "$dir.edges" "$log")"
	if [ -n "$dead" ]; then
		reject "$id" "$spec: dead transition table entries, no behaviour takes: $(echo "$dead" | tr '\n' ';' | sed 's/;$//; s/;/; /g')"
		return
	fi
	[ ! -e "$dir.edges" ] || vacuity="$vacuity, every edge taken"
	accept "$id" "PASS $spec: $(grep -E '^[0-9]+ states generated' "$log" | tail -1); $(grep -E 'depth of the complete state graph' "$log" | tail -1); $vacuity"
}

check_mutant() {
	local name="$1" id="mutant.$1"
	local spec="${name%%.*}" rest="${name#*.}"
	local property="${rest%%.*}" dir="$work/mutants/$name" log="$work/$id.log" expected verdict
	stage "$spec" "$dir"
	patch -s -p1 -d "$dir" <"$root/mutants/$name.patch" >"$log" 2>&1 || { reject "$id" "mutant $name: patch does not apply" && return; }
	keep_only_cfg_invariant "$dir/$spec.cfg" "$property"
	if is_temporal "$spec" "$property"; then
		expected="Temporal properties were violated|Action property $property is violated"
	else
		expected="Invariant $property is violated"
		drop_cfg_section "$dir/$spec.cfg" PROPERTIES
	fi
	if run_tlc "$dir" "$spec" "$log"; then
		reject "$id" "mutant $name survived: TLC found no counterexample"
		return
	fi
	verdict="$(grep -m1 -oE "$expected" "$log")" || { reject "$id" "mutant $name: expected \"$expected\"" && return; }
	accept "$id" "KILLED $name: $verdict ($(grep -cE '^State [0-9]+:' "$log") states in the counterexample)"
}

run_job() {
	case "$1" in
	model) check_model "$2" ;;
	mutant) check_mutant "$2" ;;
	*) return 1 ;;
	esac
}

export -f run_tlc cfg_section drop_cfg_section keep_only_cfg_invariant stage dead_actions edge_tables edge_literals edge_companion dead_edges is_temporal reject accept check_model check_mutant run_job

report() {
	local id="$1"
	if [ -e "$work/verdicts/$id.fail" ]; then
		cat "$work/$id.log" >&2 2>/dev/null || true
		echo "FAIL $(cat "$work/verdicts/$id.fail")" >&2
		exit 1
	fi
	if [ ! -e "$work/verdicts/$id.ok" ]; then
		cat "$work/$id.log" >&2 2>/dev/null || true
		echo "FAIL $id: the model checker job produced no verdict" >&2
		exit 1
	fi
	cat "$work/verdicts/$id.ok"
}

selected_specs() {
	local spec_path spec wanted
	for wanted in ${only_specs//,/ }; do
		[ -e "$root/$wanted.tla" ] || { echo "FAIL no model named \"$wanted\" under formal/tla" >&2 && return 1; }
	done
	for spec_path in "$root"/*.tla; do
		spec="$(basename "$spec_path" .tla)"
		if [ -z "$only_specs" ] || [[ " ${only_specs//,/ } " == *" $spec "* ]]; then
			echo "$spec"
		fi
	done
}

specs="$(selected_specs)"
if [ -z "$specs" ]; then
	echo "FAIL no model named \"$only_specs\" under formal/tla" >&2
	exit 1
fi

for spec in $specs; do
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

mutants=()
skipped=0
for spec in $specs; do
	for patch_path in "$root"/mutants/"$spec".*.patch; do
		[ -e "$patch_path" ] || continue
		name="$(basename "$patch_path" .patch)"
		rest="${name#*.}"
		if [ "$fast" = "1" ] && is_temporal "$spec" "${rest%%.*}"; then
			skipped=$((skipped + 1))
			continue
		fi
		mutants+=("$name")
	done
done

{
	for spec in $specs; do
		printf 'model %s\n' "$spec"
	done
	for name in ${mutants[@]+"${mutants[@]}"}; do
		printf 'mutant %s\n' "$name"
	done
} | xargs -P "$jobs" -n 2 bash -euo pipefail -c "run_job \"\$1\" \"\$2\"" run_job || true

for spec in $specs; do
	report "model.$spec"
done
killed=0
for name in ${mutants[@]+"${mutants[@]}"}; do
	report "mutant.$name"
	killed=$((killed + 1))
done

models="$(echo "$specs" | wc -l | tr -d ' ')"
mode="full"
if [ "$fast" = "1" ]; then
	mode="fast, invariants only, $skipped temporal mutants skipped"
fi
echo "formal verification passed ($mode): $models models checked, $killed mutants killed"
