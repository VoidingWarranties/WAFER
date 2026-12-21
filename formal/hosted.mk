# SPDX-License-Identifier: Apache-2.0
# Native and directly imported entry points for a nonempty external store.
$(V)/HostedEntry.vo: $(V)/Session.vo
$(V)/HostedState.vo: $(V)/HostedEntry.vo
$(V)/HostedGuard.vo: $(V)/HostedState.vo $(V)/GuestImage.vo
$(V)/HostedClock.vo: $(V)/HostedState.vo $(V)/Burst.vo
$(V)/HostedReturn.vo: $(V)/HostedGuard.vo $(V)/HostedClock.vo
$(V)/HostedExecute.vo: $(V)/HostedReturn.vo
$(V)/HostedTrace.vo: $(V)/HostedExecute.vo $(V)/TreeBenchCalls.vo
$(V)/HostedCalls.vo: $(V)/HostedTrace.vo $(V)/TreeClientCalls.vo
$(V)/HostedPanel.vo: $(V)/HostedCalls.vo $(V)/PanelClient.vo
$(V)/HostedProgress.vo: $(V)/HostedExecute.vo $(V)/GuestProgress.vo
$(V)/HostedOpen.vo: $(V)/HostedTrace.vo $(V)/HostedProgress.vo
$(V)/HostedPast.vo: $(V)/HostedOpen.vo $(V)/HostedPanel.vo
$(V)/HostedScope.vo: $(V)/HostedPast.vo
$(V)/HostedSystem.vo: $(V)/HostedScope.vo $(V)/ReleaseProof.vo
$(V)/HostedDemo.vo: $(V)/HostedSystem.vo $(V)/TreeExamples.vo
$(V)/HostedRefusal.vo: $(V)/HostedDemo.vo

.PHONY: hosted-report hosted-replay hosted-audit
hosted-report: $(V)/HostedRefusal.vo $(V)/HostedAudit.v
	coqc $(FLAGS) $(LOAD) $(V)/HostedAudit.v >$(B)/hosted-assumptions.log
	python3 formal/scripts/assumptions.py formal/corpus/assumptions.txt $(B)/hosted-assumptions.log 67
hosted-replay: $(V)/HostedRefusal.vo
	ulimit -s 262144 && coqchk -bytecode-compiler yes $(LOAD) WAFER.HostedRefusal >$(B)/hosted-replay.log 2>&1 || { tail -20 $(B)/hosted-replay.log; exit 1; }
	for t in HostedDemo.callbacks HostedRefusal.trapping_start HostedScope.any HostedProgress.extends HostedSystem.wafer HostedSystem.correct HostedPanel.correct HostedCalls.physical \
	  HostedTrace.finish HostedExecute.checked HostedReturn.success HostedReturn.refusal HostedClock.success \
	  HostedGuard.discipline HostedState.dispatch HostedEntry.installed ReleaseProof.wafer; do \
	  grep -Fx "  checking cst:WAFER.$${t%.*}.$$t" $(B)/hosted-replay.log || exit 1; done
	tail -1 $(B)/hosted-replay.log
hosted-audit: hosted-report hosted-replay
