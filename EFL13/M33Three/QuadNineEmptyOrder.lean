module
public import EFL13.M33Three.QuadNineEmptySelect
@[expose] public section
namespace EFL13M33Three.QuadNine
open Finset LL EFL13Completion
open EFL13M33Three.Vacancy (outer deg)
open EFL13Geometry (Family count)
set_option maxHeartbeats 4200000
variable {F : Family} {L : Line}

namespace Empty

theorem ranked (T : Order4 F L) (S : Quad F L)
    (many : 12 ≤ (Anc F L).card) (few : (saturated F L).card ≤ 2) :
    1 ≤ r F L (T.anchor 3).val ∧ 2 ≤ r F L (T.anchor 2).val ∧
    3 ≤ r F L (T.anchor 1).val ∧
    (r F L (T.anchor 2).val = 2 → r F L (T.anchor 3).val = 2) := by
  obtain ⟨a,ma,b,mb,ne,ha,hb⟩ := S.nonfullPair few
  have cap : r F L (T.anchor 2).val ≤ 3 := by
    have step (x : Point) (mx : x ∈ L) (le : r F L x ≤ 3) (lt : T.index x ≤ 2) :
        r F L (T.anchor 2).val ≤ 3 := by
      apply le_trans (T.sorted lt)
      change r F L (T.anchor (T.index x)).val ≤ 3
      rwa [T.back _ mx]
    by_cases h : T.index a ≤ 2
    · exact step a ma ha h
    have nd : T.index a ≠ T.index b := fun e => ne (T.unique ma mb e)
    exact step b mb hb (by omega)
  have hi := (S.row _ (T.anchor 0).property).1
  have dec (i j : Fin 4) (ij : i ≤ j) :
      r F L (T.anchor j).val ≤ r F L (T.anchor i).val := T.sorted ij
  have d1 := dec 0 1 (by decide)
  have d2 := dec 1 2 (by decide)
  have d3 := dec 2 3 (by decide)
  rw [T.mass S] at many
  simp only [T.size S] at many
  omega

theorem ordered (T : Order4 F L) (S : Quad F L) {z : Point}
    (hz : z ∈ hidden F L) (two : deg (outer F L) z = 2)
    (many : 12 ≤ (Anc F L).card) (few : (saturated F L).card ≤ 2)
    {p : Lab} {u : Shade} (h : Good (outside L) p u T.R) (H : Line → Fin 4) :
    Ready L (r F L) (avail F L p u H z) (diag F L p u) z := by
  let a := (T.anchor 3).val
  let b := (T.anchor 2).val
  have ma : a ∈ L := (T.anchor 3).property
  have mb : b ∈ L := (T.anchor 2).property
  have ne : a ≠ b := fun e => (show (3 : Fin 4) ≠ 2 by decide) (T.anchor.injective (Subtype.ext e))
  have back (t : Point) (ht : t ∈ L) (j : Fin 4) (le : T.index t ≤ j) (len : 3 ≤ r F L (T.anchor j).val) :
      3 ≤ r F L t := by
    have v : 3 ≤ r F L (T.anchor (T.index t)).val := len.trans (T.sorted le)
    rwa [T.back _ ht] at v
  have notA (t) (ht : t ∈ L) (na : t ≠ a) : T.index t ≠ 3 := by
    intro e
    exact na ((T.back t ht).symm.trans (congrArg (fun i => (T.anchor i).val) e))
  obtain ⟨ka,kb,kc,rel⟩ := ranked T S many few
  change 1 ≤ r F L a at ka
  change 2 ≤ r F L b at kb
  by_cases large : 3 ≤ r F L a
  · exact chooseLarge S hz two few h.lab (fun t ht => back t ht 3 (by omega) large)
  by_cases med : 3 ≤ r F L b
  · apply chooseOne S hz two few h.lab ma (by omega)
    intro t ht na
    exact back t ht 2 (by have := notA t ht na;omega) med
  have rb : r F L b = 2 := by omega
  have ra : r F L a = 2 := rel rb
  have nb : (T.R 2).card = 2 := (T.size S _).trans rb
  have na : (T.R 3).card = 2 := (T.size S _).trans ra
  obtain ⟨cb,ca,_⟩ := h.extra.doubles nb na
  apply chooseBoth S hz two h.lab ma mb ne ra rb
  · intro t ht nat nbt
    have x := notA t ht nat
    have y : T.index t ≠ 2 :=
      fun e => nbt ((T.back t ht).symm.trans (congrArg (fun i => (T.anchor i).val) e))
    exact back t ht 1 (by omega) kc
  · rw [diag,cells_card];exact ca
  · rw [diag,cells_card];exact cb

end Empty
end EFL13M33Three.QuadNine
