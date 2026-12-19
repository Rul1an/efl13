module
public import EFL13.M33Three.LeafSharpPlate
@[expose] public section
namespace EFL13M33Three.Outside.Regular.Leaf
open EFL13Geometry EFL13Completion EFLFan Finset Walk
variable {Q H R : Family} {L A : Line} {c : Line → C} {i : C}
namespace Sharp
open EFLF3 EFL13M33Three.Outside.ShortPure
variable {S : Family} {p q : P} {U : Line}

def group (Q : Family) (M : Line) (k : ℕ) := M.filter fun x => degree Q x = k

structure Supply (Q : Family) (M : Line) : Prop where
  size : M.card = 10
  range : ∀ x ∈ M, 2 ≤ degree Q x ∧ degree Q x ≤ 4
  small : 2 ≤ (group Q M 2).card
  medium : 2 ≤ (group Q M 3).card
  big : (group Q M 4).Nonempty ∨ 6 ≤ (high Q).card

theorem twoSlots (size : 2 ≤ L.card) (a : P) (y : P) :
    ∃ b ∈ L, a ≠ b ∧ (y ∈ L → y = a ∨ y = b) := by
  by_cases useY : y ∈ L ∧ y ≠ a
  · exact ⟨y,useY.1,Ne.symm useY.2,by simp⟩
  obtain ⟨b,hb,out⟩ := exists_mem_notMem_of_card_lt_card
    (show ({a} : Line).card < L.card by rw [card_singleton]; omega)
  exact ⟨b,hb,fun h => out (mem_singleton.mpr h.symm),fun hy =>
    .inl (by_contra fun ne => useY ⟨hy,ne⟩)⟩

theorem takeSlot (non : L.Nonempty) (y : P) :
    ∃ u ∈ L, y ∈ L → y = u := by
  by_cases h : y ∈ L
  · exact ⟨y,h,by simp⟩
  obtain ⟨u,hu⟩ := non
  exact ⟨u,hu,fun m => (h m).elim⟩

theorem Supply.upper (s : Supply Q L) (y : P) :
    ∃ u ∈ L, ∃ v ∈ L, u ≠ v ∧ degree Q u = 3 ∧
      (degree Q v = 3 ∧ 6 ≤ (high Q).card ∨ degree Q v = 4) ∧
      (y ∈ L → 3 ≤ degree Q y → y = u ∨ y = v) := by
  have two := s.medium
  obtain ⟨u,hu,sel⟩ := takeSlot (card_pos.mp (by omega : 0 < (group Q L 3).card)) y
  obtain ⟨ul,du⟩ := mem_filter.mp hu
  by_cases more : (group Q L 4).Nonempty
  · obtain ⟨v,hv,sel'⟩ := takeSlot more y
    obtain ⟨vl,dv⟩ := mem_filter.mp hv
    refine ⟨u,ul,v,vl,by grind,du,.inr dv,?_⟩
    intro hy dy
    have := (s.range y hy).2
    rcases (by omega : degree Q y = 3 ∨ degree Q y = 4) with e|e
    · exact .inl (sel (mem_filter.mpr ⟨hy,e⟩))
    exact .inr (sel' (mem_filter.mpr ⟨hy,e⟩))
  obtain ⟨v,hv,uv,hit⟩ := twoSlots two u y
  obtain ⟨vl,dv⟩ := mem_filter.mp hv
  refine ⟨u,ul,v,vl,uv,du,.inl ⟨dv,s.big.resolve_left more⟩,?_⟩
  intro hy dy
  have := (s.range y hy).2
  have ne : degree Q y ≠ 4 := fun e => more ⟨y,mem_filter.mpr ⟨hy,e⟩⟩
  exact hit (mem_filter.mpr ⟨hy,by omega⟩)

end Sharp
end EFL13M33Three.Outside.Regular.Leaf
