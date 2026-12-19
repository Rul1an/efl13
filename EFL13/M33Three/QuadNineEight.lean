module
public import EFL13.M33Three.QuadNineRoom
public import EFL13.M33Three.QuadNineAllowance
public import EFL13.M33Three.QuadNineOrder
@[expose] public section
namespace EFL13M33Three.QuadNine
open Finset LL EFL13Completion
open EFL13M33Three.Vacancy (outer deg)
set_option maxHeartbeats 3200000
variable {F : Finset Line} {L : Line} {p : Lab} {u : Shade}

variable {c : Line → Shade}

theorem Order4.allocate8 (T : Order4 F L) (S : Quad F L)
    (vac : Vacant (outside L) (outer F L) c p u) :
    Nonempty (Allowance F L (baseInk L c u)) := by
  let size (i : Fin 4) : Fin 5 := ⟨(T.R i).card, by
    rw [T.size S]
    exact Nat.lt_succ_of_le (S.row _ (T.anchor i).property).1⟩
  have ord : Antitone size := by
    intro i j ij
    change (T.R j).card ≤ (T.R i).card
    rw [T.size S,T.size S]
    exact T.sorted ij

  let pts (i : Fin 4) := room8 (outside L) c p u (T.R i)
  have cap (i : Fin 4) : lo (T.R i).card ≤ (pts i).card :=
    Row.roomBound c (T.edge S i) S.nine vac.1 u
  refine ⟨⟨T.index,T.unique,size,?_,ord (by decide),ord (by decide),ord (by decide),
    fun i => cells p (pts i),?_,fun i => cells_points p (pts i),?_,?_,?_,?_,?_⟩⟩
  · intro a ha
    change (T.R (T.index a)).card = _
    rw [T.size S,T.back a ha]
  · intro a ha z m
    unfold pts Order4.R at m
    rw [T.back a ha] at m
    exact S.slotCell vac ha m
  · intro i
    apply cells_shades vac.1
    exact fun _ m => (mem_sdiff.mp (mem_filter.mp m).1).1
  · rw [cells_card];exact cap 0
  · rw [cells_card];exact cap 1

  · rw [cells_card];exact cap 2
  · rw [cells_card];exact cap 3

theorem Quad.withEight (S : Quad F L) (many : 11 ≤ (Anc F L).card)
    (works : Works (outside L) (outer F L) c)
    (fits : ∀ a ∈ L, Fits c u (pairsAt F L a))
    (vac : Vacant (outside L) (outer F L) c p u) : Colorable F := by
  obtain ⟨T⟩ := S.order
  obtain ⟨s⟩ := T.allocate8 S vac
  have rows : (∑ x ∈ L, r F L x) = (Anc F L).card := by
    simpa only [one_mul,deg,r] using Vacancy.doubleCount (Anc F L) L 1
      (fun _ hm => (S.anc hm).2.1)
  have total := s.sum4 S.four (fun n => n)
  rw [← rows,total] at many
  obtain ⟨_,patch⟩ := s.patch many
  exact patch.complete S.g S.hl S.four (S.shelfPaint c u works fits)
end EFL13M33Three.QuadNine
