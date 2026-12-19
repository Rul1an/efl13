module
public import EFL13.M33Three.LeafSharpSelect
@[expose] public section
namespace EFL13M33Three.Outside.Regular.Leaf
open EFL13Geometry EFL13Completion EFLFan Finset Walk
variable {Q H R : Family} {L A : Line} {c : Line → C} {i : C}
namespace Sharp
open EFLF3 EFL13M33Three.Outside.ShortPure
variable {S : Family} {p q : P} {U : Line}

theorem Supply.includeTwo (s : Supply Q L) {a y : P}
    (ha : a ∈ group Q L 2) (hy : y ∈ L) :
    ∃ B ⊆ L, Plate Q B ∧ a ∈ B ∧ y ∈ B := by
  obtain ⟨b,hb,ab,hit⟩ := twoSlots s.small a y
  obtain ⟨u,ul,v,vl,uv,du,dv,sel⟩ := s.upper y
  obtain ⟨al,da⟩ := mem_filter.mp ha
  obtain ⟨bl,db⟩ := mem_filter.mp hb
  have av : a ≠ v := by grind
  have bv : b ≠ v := by grind
  have au : a ≠ u := by grind
  have bu : b ≠ u := by grind
  refine ⟨{a,b,u,v},by intro x hx; simp only [mem_insert,mem_singleton] at hx; grind,⟨?_,⟨a,b,u,v,rfl,da,db,du,dv⟩⟩,by simp,?_⟩
  · simp [ab,au,av,bu,bv,uv]
  simp only [mem_insert,mem_singleton]
  by_cases dy : degree Q y = 2
  · exact (hit (mem_filter.mpr ⟨hy,dy⟩)).imp_right Or.inl
  have := (s.range y hy).1
  exact Or.inr (Or.inr (sel hy (by omega)))

theorem Supply.pick (s : Supply Q L) (one : degree Q p = 1)
    (bound : ∀ i, (zoneOf Q c i).card ≤ 9) :
    ∃ B ⊆ L, Plate Q B ∧ 4 ≤ (B.biUnion (options Q c p)).card := by
  have := s.small
  obtain ⟨a,ha⟩ := card_pos.mp (by omega : 0 < (group Q L 2).card)
  have da := (mem_filter.mp ha).2
  let A := options Q c p a
  have sub (B : Line) (m : a ∈ B) : A ⊆ B.biUnion (options Q c p) :=
    fun _ h => mem_biUnion.mpr ⟨a,m,h⟩
  by_cases done : 4 ≤ A.card
  · obtain ⟨B,hB,g,m,_⟩ := s.includeTwo ha (mem_filter.mp ha).1
    exact ⟨B,hB,g,done.trans (card_le_card (sub _ m))⟩
  have one' : (used (tri Q) c p).card ≤ 1 := card_image_le.trans one.le
  obtain ⟨j,hj,out⟩ := exists_mem_notMem_of_card_lt_card
    (show A.card < (used (tri Q) c p)ᶜ.card by rw [card_compl,Fintype.card_fin]; omega)
  obtain ⟨y,hy,miss⟩ := exists_mem_notMem_of_card_lt_card
    (show (zoneOf Q c j).card < L.card by rw [s.size]; exact Nat.lt_succ_of_le (bound j))
  obtain ⟨B,hB,g,m,n⟩ := s.includeTwo ha hy
  have free : j ∉ used (tri Q) c y := by
    intro usedJ
    obtain ⟨T,ht,t⟩ := mem_image.mp usedJ
    obtain ⟨u,v⟩ := mem_filter.mp ht
    exact miss (mem_biUnion.mpr ⟨T,mem_filter.mpr ⟨u,t⟩,v⟩)
  have ext : j ∈ options Q c p y :=
    mem_compl.mpr (fun k => (mem_union.mp k).elim (mem_compl.mp hj) free)
  have le := card_le_card (insert_subset (mem_biUnion.mpr ⟨y,n,ext⟩) (sub B m))
  rw [card_insert_of_notMem out] at le
  have lower : 5 ≤ A.card + degree Q a := quota one c a
  exact ⟨B,hB,g,by omega⟩

end Sharp
end EFL13M33Three.Outside.Regular.Leaf
