module
public import EFL13.M33Three.QuadNineBank
@[expose] public section
namespace EFL13M33Three.QuadNine
open Finset LL EFL13Completion
open EFL13M33Three.Vacancy (outer)
set_option maxHeartbeats 3200000
variable {F : Finset Line} {L : Line} {p : Lab} {u : Shade}

theorem Order4.make (T : Order4 F L) (S : Quad F L) (zero : (outer F L).card = 0)
    (h : Good (outside L) p u T.R) :
    Paint F L (cyclic L p u) ∧ Nonempty (Supply F L (cyclic L p u)) := by
  constructor
  · apply S.painted zero h.lab
    intro a ha
    have rb := h.rain (T.index a)
    unfold Order4.R at rb
    rw [T.back a ha] at rb
    exact rb
  let size (i : Fin 4) : Fin 5 := ⟨(T.R i).card, by
    rw [T.size S]
    exact Nat.lt_succ_of_le (S.row _ (T.anchor i).property).1⟩
  have ord : Antitone size := by
    intro i j ij
    change (T.R j).card ≤ (T.R i).card
    rw [T.size S,T.size S]
    exact T.sorted ij
  let pts (i : Fin 4) := free (outside L) p u (T.R i)
  have cap (i : Fin 4) : lo (T.R i).card ≤ (pts i).card :=
    (T.edge S i).capacity S.nine h.lab u
  obtain ⟨c,d,t⟩ := h.extra.bounds (cap 2) (cap 3)
  refine ⟨⟨T.index,T.unique,size,?_,ord (by decide),ord (by decide),ord (by decide),
    fun i => cells p (pts i),?_,fun i => cells_points p (pts i),?_,?_,?_,?_,?_,?_⟩⟩
  · intro a ha
    change (T.R (T.index a)).card = _
    rw [T.size S,T.back a ha]
  · intro a ha z m
    unfold pts Order4.R at m
    rw [T.back a ha] at m
    exact S.validCell zero h.lab ha m
  · intro i
    apply cells_shades h.lab
    exact fun _ m => (mem_sdiff.mp (mem_filter.mp m).1).1
  · rw [cells_card];exact cap 0
  · rw [cells_card];exact cap 1
  · rw [cells_card];exact c
  · rw [cells_card];exact d
  · rw [cells_both];exact t

theorem Quad.viaBank (S : Quad F L) (zero : (outer F L).card = 0)
    (bank : Bank (outside L)) : Colorable F := by
  apply S.noOutside zero
  intro _
  obtain ⟨T⟩ := S.order
  obtain ⟨p,u,h⟩ := bank.reduce S.nine T.R (T.edge S)
    (T.apart S (by decide)) (T.apart S (by decide))
  exact ⟨_,T.make S zero h⟩
end EFL13M33Three.QuadNine
