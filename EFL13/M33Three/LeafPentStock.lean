module
public import EFL13.M33Three.LeafPentRelay
@[expose] public section
namespace EFL13M33Three.Outside.Regular.Leaf
open EFL13Geometry EFL13Completion EFLFan Finset Walk
variable {Q H R : Family} {L A : Line} {c : Line → C} {i : C}
namespace Sharp
open EFLF3 EFL13M33Three.Outside.ShortPure
variable {S : Family} {p q : P} {U : Line}

structure Store (Q : Family) (M : Line) : Prop where
  size : 7 ≤ M.card
  range : ∀ x ∈ M, 2 ≤ degree Q x ∧ degree Q x ≤ 3
  small : 2 ≤ (group Q M 2).card
  medium : 2 ≤ (group Q M 3).card
  many : 5 ≤ (high Q).card

theorem Store.upper (s : Store Q L) (y : P) :
    ∃ u ∈ L, ∃ v ∈ L, u ≠ v ∧ degree Q u = 3 ∧
      (degree Q v = 3 ∧ 5 ≤ (high Q).card ∨ degree Q v = 4) ∧
      (y ∈ L → 3 ≤ degree Q y → y = u ∨ y = v) := by
  obtain ⟨u,hu⟩ := card_pos.mp (by have := s.medium; omega : 0 < (group Q L 3).card)
  obtain ⟨v,hv,ne,sel⟩ := twoSlots s.medium u y
  obtain ⟨a,b⟩ := mem_filter.mp hu
  obtain ⟨d,e⟩ := mem_filter.mp hv
  exact ⟨u,a,v,d,ne,b,.inl ⟨e,s.many⟩,fun m j => sel (mem_filter.mpr ⟨m,le_antisymm (s.range y m).2 j⟩)⟩

theorem Store.includeTwo (s : Store Q L) {a y : P}
    (ha : a ∈ group Q L 2) (hy : y ∈ L) :
    ∃ B ⊆ L, Tray Q B ∧ a ∈ B ∧ y ∈ B := by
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

theorem Store.pick (s : Store Q L) (one : degree Q p = 1)
    (bound : ∀ i, (zoneOf Q c i).card ≤ 6) :
    ∃ B ⊆ L, Tray Q B ∧ 4 ≤ (B.biUnion (options Q c p)).card := by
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
    (show (zoneOf Q c j).card < L.card by have := s.size; have := bound j; omega)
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

theorem stockSeven (one : degree Q p = 1) (w : 4 ≤ (weak Q).card) (h : 5 ≤ (high Q).card)
    (u : U ∈ tri Q) (pu : p ∈ U) : Store Q ((weak Q ∪ high Q) \ U) := by
  have two : (U.erase p).card = 2 := by rw [card_erase_of_mem pu,(mem_filter.mp u).2]
  let M := (weak Q ∪ high Q) \ U
  have eq (k : ℕ) (small : 2 ≤ k) (big : k ≤ 3) :
      (univ.filter (fun x => degree Q x = k)) \ U.erase p ⊆ group Q M k := by
    intro x m
    obtain ⟨a,b⟩ := mem_sdiff.mp m
    have d := (mem_filter.mp a).2
    have ne : x ≠ p := by grind
    refine mem_filter.mpr ⟨mem_sdiff.mpr ⟨?_,fun v => b (mem_erase.mpr ⟨ne,v⟩)⟩,d⟩
    rcases (show k = 2 ∨ k = 3 by omega) with rfl|rfl
    · exact mem_union_left _ a
    exact mem_union_right _ a
  have a : 2 ≤ (group Q M 2).card := (show 2 ≤ (weak Q).card - (U.erase p).card by omega).trans
    ((le_card_sdiff _ _).trans (card_le_card (eq 2 le_rfl (by decide))))
  have b : 3 ≤ (group Q M 3).card := (show 3 ≤ (high Q).card - (U.erase p).card by omega).trans
    ((le_card_sdiff _ _).trans (card_le_card (eq 3 (by decide) le_rfl)))
  refine ⟨?_,?_,a,(show 2 ≤ 3 by decide).trans b,h⟩
  · have dis : Disjoint (weak Q) (high Q) := disjoint_left.mpr fun _ m n => by
      have := (mem_filter.mp m).2
      have := (mem_filter.mp n).2
      omega
    have sub : (weak Q ∪ high Q) \ U.erase p ⊆ M := by
      intro x m
      obtain ⟨l,r⟩ := mem_sdiff.mp m
      have ne : x ≠ p := by
        rintro rfl
        rcases mem_union.mp l with v|v <;> have := (mem_filter.mp v).2 <;> omega
      exact mem_sdiff.mpr ⟨l,fun v => r (mem_erase.mpr ⟨ne,v⟩)⟩
    have n := (le_card_sdiff _ _).trans (card_le_card sub)
    rw [card_union_of_disjoint dis,two] at n
    exact (show 7 ≤ (weak Q).card + (high Q).card - 2 by omega).trans n
  intro x m
  rcases mem_union.mp (mem_sdiff.mp m).1 with v|v <;> have := (mem_filter.mp v).2 <;> omega

end Sharp
end EFL13M33Three.Outside.Regular.Leaf
