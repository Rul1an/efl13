module
public import EFL13.M33Three.GeomFiveQuad
@[expose] public section
namespace EFL13M33Three.TwoAnchors
open EFL13Geometry EFL13M33Stars
def twoAway : Family := {four,quadAway}
def twoTouch : Family := {four,quadTouch}
theorem twoAway_decode : decoded [15,480] = twoAway := by decide +kernel
theorem twoTouch_decode : decoded [15,449] = twoTouch := by decide +kernel
def fiveWithoutTwoAway := six.erase twoAway
theorem fiveWithoutTwoAway_count :
    fiveWithoutTwoAway.length = 5 ∧ fiveWithoutTwoAway.Nodup := by decide +kernel
theorem restore_twoAway (c : CoreSol (decoded [15,480]))
    (s : ∀ t ∈ fiveWithoutTwoAway, CoreSol t) : ∀ t ∈ six, CoreSol t := by
  intro t ht
  by_cases eq : t = twoAway
  · rw [eq,← twoAway_decode]
    exact c
  · exact s _ ((List.mem_erase_of_ne eq).2 ht)
def fourWithoutBothAwayTouch := fiveWithoutTwoAway.erase touchCore
theorem fourWithoutBothAwayTouch_count :
    fourWithoutBothAwayTouch.length = 4 ∧ fourWithoutBothAwayTouch.Nodup := by decide +kernel
theorem restore_both (disjoint : CoreSol (decoded [15,480]))
    (touch : CoreSol (decoded [31,449]))
    (s : ∀ t ∈ fourWithoutBothAwayTouch, CoreSol t) : ∀ t ∈ six, CoreSol t := by
  apply restore_twoAway disjoint
  intro t ht
  by_cases eq : t = touchCore
  · rw [eq,← touch_decode]
    exact touch
  · exact s _ ((List.mem_erase_of_ne eq).2 ht)
end EFL13M33Three.TwoAnchors
