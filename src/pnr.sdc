# SPDX-License-Identifier: Apache-2.0
# Add margin during placement and routing. Reserve fanout for the
# antenna diodes that may be connected after the last design repair.
source $::env(FALLBACK_SDC)
set_max_fanout 6 [current_design]
