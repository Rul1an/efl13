module
public import EFL13.M33Three.LeafPentMate
@[expose] public section
namespace EFL13M33Three.Outside.Regular.Leaf
open EFL13Geometry EFL13Completion EFLFan Finset Walk
variable {Q H R : Family} {L A : Line} {c : Line → C} {i : C}
namespace Pent
open EFLF3 EFL13M33Three.Outside.ShortPure Sharp DoubleStar
namespace Round
variable {a b : P → P} {O : Line} {t i j : ℕ} {u : ℕ → P}
variable {x y p q z : P} {U V : Line} {d : P → ℕ} {M N : Finset ℕ}

theorem Star.count (lin : Linear Q) (h : Star Q x (field x y) a) (e : Free Q x y)
    (ne : x ≠ y) (pos : 0 < degree Q x) :
    (still (field x y) a).card = 11 - 2*degree Q x := by
  have xs : x ∈ support Q x := by
    obtain ⟨T,m⟩ := card_pos.mp (show 0 < (atPt (tri Q) x).card from pos)
    exact mem_biUnion.mpr ⟨T,m,(mem_filter.mp m).2⟩
  have sub : (support Q x).erase x ⊆ field x y := by
    intro p m
    obtain ⟨n,k⟩ := mem_erase.mp m
    obtain ⟨T,t,v⟩ := mem_biUnion.mp k
    exact inField.mpr ⟨n,fun r => e _ (mem_filter.mp t).1 (mem_filter.mp t).2 (r ▸ v)⟩
  have eq : still (field x y) a = field x y \ (support Q x).erase x := by
    ext p
    rw [memStill,mem_sdiff,mem_erase]
    exact and_congr_right (fun m => by simp [(inField.mp m).1,h.fixed p m])
  rw [eq,card_sdiff_of_subset sub,fieldSize ne,card_erase_of_mem xs,support_size lin x pos]
  omega

theorem Star.actual (lin : Linear Q) (h : Star Q x (field x y) a) (m : p ∈ field x y)
    (r : U ∈ Q) (lo : 2 ≤ U.card) (hi : U.card ≤ 3) (xp : x ∈ U) (pp : p ∈ U) :
    U = {x,p,a p} := by
  have ne := (inField.mp m).1
  by_cases fix : a p = p
  · have eq : U.card = 2 := by
      by_contra v
      exact (h.fixed _ m).mp fix (mem_biUnion.mpr ⟨U,mem_filter.mpr
        ⟨mem_filter.mpr ⟨r,by omega⟩,xp⟩,pp⟩)
    rw [fix,insert_eq_of_mem (mem_singleton_self p)]
    exact (eq_of_subset_of_card_le (show ({x,p} : Line) ⊆ U from insert_subset xp (singleton_subset_iff.mpr pp))
      (by rw [eq,card_pair ne.symm])).symm
  exact Five.same lin r (mem_filter.mp (h.arm p m fix)).1 ne pp xp (by simp) (by simp)

theorem projected (lin : Linear Q) (ne : x ≠ y) (e : Free Q x y)
    (dx : degree Q x = 5) (dy : degree Q y = 4 ∨ degree Q y = 5) :
    ∃ a b d M N, Star Q x (field x y) a ∧ Star Q y (field x y) b ∧
      (still (field x y) a).card = 1 ∧ (still (field x y) b).card = 11 - 2 * degree Q y ∧
      Numbered (field x y) a b d M N := by
  obtain ⟨a,ga⟩ := star lin e
  obtain ⟨b,gb⟩ := star lin e.flip
  have ca := Star.count lin ga e ne (by omega)
  have cb := Star.count lin gb e.flip ne.symm (by omega)
  rw [flipField y x] at gb cb
  have board : Board (field x y) a b := by
    refine ⟨ga.inv,gb.inv,ga.closed,gb.closed,?_⟩
    intro p m eq
    by_contra diff
    have ax := ga.arm _ m diff
    have by' := gb.arm _ m (fun r => diff (eq.trans r))
    have same := Five.same lin (mem_filter.mp ax).1 (mem_filter.mp by').1 diff
      (by simp) (by simp) (by simp [eq]) (by simp)
    exact e _ ax (by simp) (by rw [same]; simp)
  obtain ⟨d,M,N,h⟩ := board.number (fieldSize ne) (by omega) (by omega)
  exact ⟨a,b,d,M,N,ga,gb,by omega,cb,h⟩

def extra (Q : Family) (x y : P) := remStar Q x \ atPt (tri Q) y

theorem memExtra : U ∈ extra Q x y ↔ U ∈ tri Q ∧ x ∉ U ∧ y ∉ U := by
  simp only [extra,remStar,atPt,mem_sdiff,mem_filter]; tauto

theorem extraSize (t : count Q 3 = 11) (e : Free Q x y) (dx : degree Q x = 5)
    :
    (extra Q x y).card = 6 - degree Q y := by
  have sub : atPt (tri Q) y ⊆ remStar Q x := by
    intro T m
    obtain ⟨u,v⟩ := mem_filter.mp m
    exact mem_sdiff.mpr ⟨u,fun j => e _ u (mem_filter.mp j).2 v⟩
  unfold extra
  rw [card_sdiff_of_subset sub,remStar,card_sdiff_of_subset (show atPt (tri Q) x ⊆ tri Q from filter_subset _ _)]
  change count Q 3 - degree Q x - degree Q y = _
  rw [t,dx]

end Round
end Pent
end EFL13M33Three.Outside.Regular.Leaf
