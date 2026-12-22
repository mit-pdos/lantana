#!/usr/bin/env bash
# Copyright (c) The Lantana-Lean Contributors
# Released under Apache 2.0 license as described in the file LICENSE.
#
# Check the layering of the library and of its tests. The layers are, in order,
#   NoStepIndex < Init < Prelude < Temporal < Algebra < Upstream < IProp < Lib < Model
#   < ProgramLogic < ProofMode < Extensions < Budget.Core
# and above them the two languages, HeapLang and ToyMach. A module of a layer imports only
# modules of its own layer or of earlier ones. A language imports every layer and its own
# modules, never the other language; a language may have no module. The layer of
# Lantana.L.… and of the aggregator Lantana.L is L; the root module Lantana imports everything
# and is not checked. Under Lantana.Budget, the modules of Lantana.Budget.Core form the layer
# Budget.Core, which no language may enter, and those of Lantana.Budget.HeapLang and
# Lantana.Budget.ToyMach belong to their language. Above both languages sit the trees in `tops`,
# which no module but Lantana imports and which do not import each other: the entry
# Lantana.Budget of the budget tree, which spans the two languages and imports only modules of
# its tree, Lantana.Budget.…; and the examples Lantana.Examples.…, which import the layers, the
# languages and their own tree (the entry Lantana.Examples only its tree). The layer NoStepIndex
# is the library NoStepIndex (no-step-index/, modules NoStepIndex and NoStepIndex.…), which
# imports nothing from Lantana.
#
# Two more rules bind Lantana to the package. No module of Lantana imports the parts of the
# package that Lantana states itself at its own universes (`restated`: its `IProp`, ghost
# libraries, program logic, HeapLang and examples): the same names and notations would be
# declared twice. And the critical path, the layers up to `ProgramLogic`, imports of the package
# only its `Prelude/` and `Model/`, and the one module in `critical_extra`.
#
# The tests, LantanaTest and LantanaTest.…, sit above every layer: a test imports any module of
# Lantana and of the tests and, of the package, what a module above the critical path imports
# (the first rule binds it, the second does not). No module of Lantana imports a test. Every
# import of a module of Lantana, LantanaTest or NoStepIndex names a file of the repository.
#
# The root modules list every file. LantanaTest.lean, which the build does not compile (the
# globs of the test library are LantanaTest.+), imports every file of LantanaTest/. Lantana.lean
# reaches every file of Lantana/ through imports, and so does every module D.lean of Lantana/ for
# the files under the directory D/ beside it (Lantana/X.lean for the layer X).
# Usage: scripts/check-imports.sh [dir]   (default: the package root)
set -euo pipefail
root=${1:-$(dirname "$0")/..}
layers=(NoStepIndex Init Prelude Temporal Algebra Upstream IProp Lib Model ProgramLogic ProofMode
  Extensions Budget.Core)
# The last layer of the critical path.
critical_last=ProgramLogic
# The modules of the package outside its Prelude/ and Model/ that the critical path may import:
# the closure of a namespace as a set of names.
critical_extra=(NoStepIndex.ProofMode.Namespaces)
# The parts of the package that Lantana states itself (module name prefixes).
restated=(NoStepIndex.IProp NoStepIndex.Lib NoStepIndex.ProgramLogic NoStepIndex.HeapLang
  NoStepIndex.Examples)
languages=(HeapLang ToyMach)
# Above the languages: the trees Lantana.T.… whose entry Lantana.T imports only its tree.
tops=(Budget Examples)
# Allowed exceptions, as "Importer Imported" pairs (module names); none at present.
allowed=()

# The module of a file: its path from the root (from no-step-index/ for the package), with dots.
module_of() {
  local m=${1#"$root"/}
  m=${m#no-step-index/}
  m=${m%.lean}
  echo "${m//\//.}"
}

# The file of a module of Lantana, LantanaTest or NoStepIndex, from the root.
file_of() {
  case "$1" in
    NoStepIndex|NoStepIndex.*) echo "no-step-index/${1//.//}.lean" ;;
    *) echo "${1//.//}.lean" ;;
  esac
}

# The layer or language L of a module name Lantana.L or Lantana.L.…; under Lantana.Budget, the
# layer Budget.Core or the language of the module; NoStepIndex for NoStepIndex and NoStepIndex.….
comp_of() {
  case "$1" in
    NoStepIndex|NoStepIndex.*) echo NoStepIndex; return ;;
  esac
  local comp=${1#Lantana.}
  case "$comp" in
    Budget.Core|Budget.Core.*) echo Budget.Core; return ;;
    Budget.*) comp=${comp#Budget.} ;;
  esac
  echo "${comp%%.*}"
}

# The layer index of a module name Lantana.L or Lantana.L.…: the languages share the index after
# the last layer's, and the entries in `tops` the one after theirs. Empty if the module is in no
# layer.
layer_of() {
  local comp
  comp=$(comp_of "$1")
  local i
  for i in "${!layers[@]}"; do
    if [ "${layers[$i]}" = "$comp" ]; then
      echo "$i"
      return
    fi
  done
  for i in "${languages[@]}"; do
    if [ "$i" = "$comp" ]; then
      echo "${#layers[@]}"
      return
    fi
  done
  for i in "${tops[@]}"; do
    if [ "$i" = "$comp" ]; then
      echo "$((${#layers[@]} + 1))"
      return
    fi
  done
}

critical=
for i in "${!layers[@]}"; do
  [ "${layers[$i]}" = "$critical_last" ] && critical=$i
done
# The index of the tests, above the languages and the trees in `tops`.
tests=$((${#layers[@]} + 2))

# Whether a module of Lantana may import the module $2 of the package from the layer index $1;
# prints the reason if it may not.
package_rule() {
  local pre
  for pre in "${restated[@]}"; do
    if [ "$2" = "$pre" ] || [[ "$2" == "$pre".* ]]; then
      echo "a part of the package that Lantana states itself"; return
    fi
  done
  if [ "$1" -le "$critical" ]; then
    case "$2" in
      NoStepIndex.Prelude.*|NoStepIndex.Model.*) return ;;
    esac
    for pre in "${critical_extra[@]}"; do
      [ "$2" = "$pre" ] && return
    done
    echo "outside the package's Prelude/ and Model/, from the critical path"
  fi
}

# Why the module $1, of the layer index $2 (the tests: `tests`), may not import the module $3;
# nothing if it may.
import_rule() {
  local mod=$1 own=$2 imp=$3 dep why
  if [[ "$mod" != NoStepIndex* ]] && [[ "$imp" == NoStepIndex* ]]; then
    why=$(package_rule "$own" "$imp")
    if [ -n "$why" ]; then echo "$why"; return; fi
  fi
  [ "$own" = "$tests" ] && return
  case "$imp" in
    LantanaTest|LantanaTest.*) echo "a module of the tests"; return ;;
  esac
  dep=$(layer_of "$imp")
  if [ -z "$dep" ]; then
    echo "which is in no layer"
  elif [ "$dep" -gt "$own" ]; then
    echo "from a later layer"
  elif [ "$own" -gt "${#layers[@]}" ]; then
    if [ "$dep" = "$own" ] || [ "$mod" = "Lantana.$(comp_of "$mod")" ]; then
      [[ "$imp" == "Lantana.$(comp_of "$mod")."* ]] || echo "from outside its tree"
    fi
  elif [ "$dep" = "${#layers[@]}" ] && [ "$(comp_of "$imp")" != "$(comp_of "$mod")" ]; then
    echo "from another language"
  fi
}

status=0
count=0
# The modules, and the imports of each of the modules of Lantana, LantanaTest and NoStepIndex.
mods=()
declare -A deps
while IFS= read -r file; do
  rel=${file#"$root"/}
  mod=$(module_of "$file")
  mods+=("$mod")
  deps[$mod]=
  case "$mod" in
    Lantana) own= ;;
    LantanaTest|LantanaTest.*) own=$tests ;;
    *)
      own=$(layer_of "$mod")
      if [ -z "$own" ]; then
        echo "check-imports: $rel: module $mod is in no layer"; status=1; continue
      fi
      ;;
  esac
  # the imports of Lantana, LantanaTest and NoStepIndex modules (`public`/`private`, `meta`,
  # `all` modifiers allowed)
  while IFS= read -r imp; do
    count=$((count + 1))
    deps[$mod]+=" $imp"
    if [ ! -f "$root/$(file_of "$imp")" ]; then
      echo "check-imports: $rel: imports $imp, which is no file of the repository"; status=1
      continue
    fi
    # the root module imports everything
    [ -z "$own" ] && continue
    why=$(import_rule "$mod" "$own" "$imp")
    if [ -n "$why" ]; then
      ok=0
      for pair in ${allowed[@]+"${allowed[@]}"}; do
        [ "$pair" = "$mod $imp" ] && ok=1
      done
      if [ $ok = 0 ]; then
        echo "check-imports: $rel: $mod imports $imp, $why"; status=1
      fi
    fi
  done < <(sed -nE 's/^[[:space:]]*((public|private)[[:space:]]+)?(meta[[:space:]]+)?import[[:space:]]+(all[[:space:]]+)?((Lantana|LantanaTest|NoStepIndex)(\.[A-Za-z0-9_]+)*)[[:space:]]*$/\5/p' "$file")
done < <(find "$root/Lantana" "$root/Lantana.lean" "$root/LantanaTest" "$root/LantanaTest.lean" \
  "$root/no-step-index/NoStepIndex" "$root/no-step-index/NoStepIndex.lean" -name '*.lean' | sort)

# The modules that the module $1 reaches through imports, itself included, one per line.
reach() {
  local -A seen=()
  local todo=("$1") m d
  while [ ${#todo[@]} -gt 0 ]; do
    m=${todo[-1]}
    unset 'todo[-1]'
    [ -n "${seen[$m]+x}" ] && continue
    seen[$m]=1
    for d in ${deps[$m]-}; do todo+=("$d"); done
  done
  printf '%s\n' "${!seen[@]}"
}

listed=" ${deps[LantanaTest]-} "
nroots=0
for m in "${mods[@]}"; do
  if [[ "$m" == LantanaTest.* ]] && [[ "$listed" != *" $m "* ]]; then
    echo "check-imports: LantanaTest.lean does not import $m"; status=1
  fi
  if [[ "$m" == Lantana || "$m" == Lantana.* ]] && [ -d "$root/${m//.//}" ]; then
    nroots=$((nroots + 1))
    reached=" $(reach "$m" | tr '\n' ' ') "
    for f in "${mods[@]}"; do
      if [[ "$f" == "$m".* ]] && [[ "$reached" != *" $f "* ]]; then
        echo "check-imports: $(file_of "$m") does not reach $f"; status=1
      fi
    done
  fi
done

if [ $status = 0 ]; then
  echo "check-imports: ok ($count imports of Lantana, LantanaTest and NoStepIndex modules" \
    "checked; LantanaTest.lean imports every test, $nroots root modules of Lantana reach their" \
    "files)"
fi
exit $status
