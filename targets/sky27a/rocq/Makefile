# SPDX-License-Identifier: Apache-2.0
.DEFAULT_GOAL := verify
.PHONY: verify test replay

verify:
	cd ../../.. && python3 targets/sky27a/rocq/evidence.py

test:
	$(MAKE) -C ../../.. release-evidence

replay:
	$(MAKE) -C ../../.. rocq-wafer
