#!/bin/sh
set -eu
exec "$(dirname "$0")/rebuild.sh" checker --isla-preserve checker_initial --isla-preserve checker_step
