module
public meta import Q9Decoder
public import EFL13.M33Three.QuadNineLeanCoreX31Data
@[expose] public section
namespace EFL13M33Three.FiveRup.Tape.C31
set_option maxHeartbeats 4800000
set_option maxRecDepth 16384
q9batch 18833 19791 "XOWBelUWAelTXSXJW3W4elRYjW0EIemaXk3i6m30ef6uXUXIelWW7elUelVWCelYXSXPWAW8W05EefMB3Xmeee2xuXMW9WBXUXRWCelVelYWDW5XTWAXNelWelQXVW3elTelRW8XKW15b5W5E4/W03g3keemEZEh34eYHeeyeinXmefJBt49CS4x7refcuW2W05fuW0Emv02Eyv02WF36uW0WIXruW0eg0uW0XYv1dv1FXTWAW4elWeemuW05Ev02W0WDWLXZelQelWWGW5ehnu"
theorem clean18833 : block db 65 19791 batch18833 = true := FastTape.sound pick_eq (fun _ => rfl) (by decide +kernel)
theorem part6 {v : Model} (h18833 : valid v db 19791) : valid v db 19803 := by
  have h18845 : valid v db 19803 := extend _ _ clean18833 h18833
  exact h18845
end EFL13M33Three.FiveRup.Tape.C31
