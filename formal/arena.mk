# SPDX-License-Identifier: Apache-2.0
# Finite evaluator run certificates and guest observations.
$(V)/ArenaWord.vo: $(V)/TreeHeap.vo
$(V)/ArenaHeap.vo: $(V)/ArenaWord.vo
$(V)/ArenaMark.vo: $(V)/ArenaHeap.vo
$(V)/ArenaCopy.vo: $(V)/ArenaMark.vo
$(V)/ArenaCode.vo: $(V)/ArenaCopy.vo
$(V)/ArenaInput.vo: $(V)/ArenaCode.vo
$(V)/ArenaSeed.vo: $(V)/ArenaInput.vo $(V)/TreeInit.vo
$(V)/ArenaFlow.vo: $(V)/ArenaCode.vo $(V)/TreeProfile.vo
$(V)/ArenaLink.vo: $(V)/ArenaFlow.vo
$(V)/ArenaFetch.vo: $(V)/ArenaLink.vo
$(V)/ArenaAlloc.vo: $(V)/ArenaLink.vo
$(V)/ArenaReturn.vo: $(V)/ArenaFetch.vo $(V)/ArenaAlloc.vo
$(V)/ArenaProof.vo: $(V)/ArenaReturn.vo $(V)/ArenaSeed.vo
$(V)/ArenaStamp.vo: $(V)/ArenaInput.vo
$(V)/ArenaStamp.vo: $(PLUG)/sable_data.cmxs boot/prepare.rom
$(V)/ArenaTrial.vo: $(V)/ArenaProof.vo $(V)/ArenaStamp.vo $(V)/PanelExamples.vo
$(V)/ArenaGuest.vo: $(V)/ArenaTrial.vo
$(V)/ArenaPanel.vo: $(V)/ArenaGuest.vo

.PHONY: arena-audit tree-attest tree-proposal tree-candidate
arena-audit: $(V)/ArenaPanel.vo
	test -d "$(CORE)"
	cmp "$(PNL)" $(EQ)/input.pnl.v
	cmp "$(GDS)" $(GEO)/chip.gds
	PYTHONPATH=tools:test python3 formal/corpus/arena.py "$(CORE)" --stage all

ATTEST := build/tree-certificate
tree-proposal: $(B)/sable-run
	PYTHONPATH=tools:test python3 formal/corpus/tree_attest.py
tree-candidate: $(V)/ArenaPanel.vo tree-proposal
	cmp "$(PNL)" $(EQ)/input.pnl.v
	cmp "$(GDS)" $(GEO)/chip.gds
	ulimit -s 262144 && coqc -noglob $(FLAGS) $(LOAD) -Q $(ATTEST) Attest $(ATTEST)/Candidate.v >$(ATTEST)/assumptions.log
	python3 formal/scripts/assumptions.py formal/corpus/assumptions.txt $(ATTEST)/assumptions.log 6
tree-attest: tree-candidate
	ulimit -s 262144 && coqchk -bytecode-compiler yes $(LOAD) -Q $(ATTEST) Attest Attest.Candidate >$(ATTEST)/replay.log 2>&1 || { tail -20 $(ATTEST)/replay.log; exit 1; }
	for t in routed session profile turns decision budget; do \
	  grep -Fx "  checking cst:Attest.Candidate.$$t" $(ATTEST)/replay.log || exit 1; done
	tail -1 $(ATTEST)/replay.log
