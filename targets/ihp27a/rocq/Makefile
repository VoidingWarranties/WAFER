# SPDX-License-Identifier: Apache-2.0
JOBS ?= 4
.DEFAULT_GOAL := verify
.PHONY: verify replay stage test

verify:
	python3 evidence.py

test: verify
	python3 -m unittest -v test_evidence

stage:
	python3 replay.py --stage-only

replay:
	python3 replay.py -j $(JOBS)
