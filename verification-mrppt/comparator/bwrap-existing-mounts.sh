#!/usr/bin/env bash
set -euo pipefail

# This Cloud image omits /run/user. A read-only root cannot create its mount
# point. Retain every namespace operation and every mount at an existing path.
args=()
while (($#)); do
  if [[ "$1" == "--tmpfs" && "${2:-}" == "/run/user" && ! -e /run/user && ! -L /run/user ]]; then
    shift 2
  elif [[ "$1" == "--" ]]; then
    args+=("$@")
    break
  else
    args+=("$1")
    shift
  fi
done
exec /usr/bin/bwrap "${args[@]}"
