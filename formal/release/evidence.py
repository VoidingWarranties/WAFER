# SPDX-License-Identifier: Apache-2.0
"""Required release declarations shared by the SKY130 and IHP proof records."""

WAFER = """WAFERRelease.wafer WAFERRelease.complete WAFERRelease.denied
HostedSystem.wafer HostedRefusal.trapping_start HostedDemo.callbacks HostedPanel.correct HostedScope.any
HostedProgress.extends HostedExecute.checked HostedGuard.discipline HostedCalls.physical
ReleaseProof.wafer PanelExamples.transactions PanelStartup.precise PanelSystem.complete
PanelSystem.partial PanelSystem.sound PanelEnvironment.correct PanelClient.correct
MetalProof.routed MacroRun.join RouteScene.extracted ClockPhases.sample
LayoutInstance.hierarchical_lvs Routed.powered_macro WAFERProof.wafer
TreeEnvironment.correct TreeExamples.addition TreeExamples.callbacks TreeRunner.sealed
BoardScope.release BoardImage.routed BoardImage.observed BoardScope.classified
Faults.mapping Faults.gate_input Faults.output_enable Faults.polarity DeviceFaults.wrong_well
LayoutFaults.without_via LayoutFaults.added_bridge
ArenaProof.bounded ArenaPanel.route""".split()


def name_of(t):
    return "WAFER." + t.split(".")[0] + "." + t
