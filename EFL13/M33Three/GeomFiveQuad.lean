module
public import EFL13.M33Three.FiveQuadRows
public import EFL13.M33Three.PairDerivationSound
@[expose] public section

namespace EFL13M33Three.TwoAnchors
open EFL13Geometry EFL13M33Stars
def awayCore : Family := {five,quadAway}
def touchCore : Family := {five,quadTouch}
theorem away_decode : decoded [31,480] = awayCore := by decide +kernel
theorem touch_decode : decoded [31,449] = touchCore := by decide +kernel
def six := bases.erase awayCore
def remainingFive := six.erase touchCore
theorem six_count : six.length = 6 ∧ six.Nodup := by decide +kernel
theorem five_count : remainingFive.length = 5 ∧ remainingFive.Nodup := by decide +kernel
theorem restore_away (c : CoreSol (decoded [31,480])) (s : ∀ t ∈ six, CoreSol t) :
    ∀ t ∈ bases, CoreSol t := by
  intro t ht
  by_cases eq : t = awayCore
  · rw [eq,← away_decode]
    exact c
  · exact s _ ((List.mem_erase_of_ne eq).2 ht)
theorem restore_touch (c : CoreSol (decoded [31,449])) (s : ∀ t ∈ remainingFive, CoreSol t) :
    ∀ t ∈ six, CoreSol t := by
  intro t ht
  by_cases eq : t = touchCore
  · rw [eq,← touch_decode]
    exact c
  · exact s _ ((List.mem_erase_of_ne eq).2 ht)
end EFL13M33Three.TwoAnchors
