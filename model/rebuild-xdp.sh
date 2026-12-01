#!/bin/sh
set -eu
exec "$(dirname "$0")/rebuild.sh" xdp --isla-preserve xdp_step
