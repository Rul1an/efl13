module
public import EFL13.M33Three.ShortReserveEnd
@[expose] public section
namespace EFL13M33Three.Outside.Regular.Walk
open EFL13Geometry EFL13Completion EFLFan Finset
variable {Q : Family} {c : Line → C} {x y : P}

theorem sparePair (ok : Paint (tri Q) c) (hi : count Q 3 ≤ 11) (dy : degree Q y = 1) :
    ∃ i j z : C, i ≠ j ∧ i ≠ z ∧ j ≠ z ∧ i ∉ used (tri Q) c y ∧
      j ∉ used (tri Q) c y ∧ z ∉ used (tri Q) c y ∧
      (zoneOf Q c i).card ≤ 6 ∧ (zoneOf Q c j).card ≤ 6 := by
  let G := univ.filter (fun i : C => 3 ≤ (groupOf Q c i).card)
  have mass : (∑ i ∈ G, (groupOf Q c i).card) ≤ (tri Q).card := by
    have eq : (∑ i ∈ G, (groupOf Q c i).card) = ((tri Q).filter fun T => c T ∈ G).card :=
      sum_card_fiberwise_eq_card_filter _ _ _
    rw [eq]
    exact card_filter_le _ _
  have low := sum_le_sum (s:=G)
    (fun i h => (show 3 ≤ (groupOf Q c i).card from (mem_filter.mp h).2))
  rw [sum_const,smul_eq_mul] at low
  change (tri Q).card ≤ 11 at hi
  let U := used (tri Q) c y
  have n : U.card ≤ degree Q y := card_image_le
  have big : 1 < (G ∪ U)ᶜ.card := by
    rw [card_compl,Fintype.card_fin]
    have := card_union_le G U
    omega
  obtain ⟨i,hi',j,hj,ij⟩ := one_lt_card.mp big
  have little (v) (h : v ∈ (G ∪ U)ᶜ) : v ∉ U ∧ (zoneOf Q c v).card ≤ 6 := by
    have m := not_or.mp (fun a => mem_compl.mp h (mem_union.mpr a))
    have no : ¬ 3 ≤ (groupOf Q c v).card := fun a => m.1 (mem_filter.mpr ⟨mem_univ _,a⟩)
    have := (population ok v).1
    exact ⟨m.2,by omega⟩
  obtain ⟨z,_,hz⟩ := exists_mem_notMem_of_card_lt_card
    (show (insert i (insert j U)).card < (univ : Finset C).card by
      rw [card_univ,Fintype.card_fin]
      have := card_insert_le j U
      have := card_insert_le i (insert j U)
      omega)
  simp only [mem_insert,not_or] at hz
  exact ⟨i,j,z,ij,Ne.symm hz.1,Ne.symm hz.2.1,(little _ hi').1,
    (little _ hj).1,hz.2.2,(little _ hi').2,(little _ hj).2⟩

theorem spareStar (top : ∀ p, degree Q p ≤ 3) (lo : 11 ≤ count Q 3)
    (dx : degree Q x = 0) (dy : degree Q y = 1)
    (small : ∀ i, (zoneOf Q c i).card ≤ 9) {z : C} (zy : z ∉ used (tri Q) c y) :
    ∃ f : C → P, Function.Injective f ∧ weak Q ⊆ univ.image f ∧
      f z = y ∧ ∀ i, f i ∈ avail Q c x i := by
  have many (p) (hp : p ∈ weak Q) :
      (weak Q).card ≤ (univ.filter fun i => p ∈ places Q c y z i).card := by
    have dp := (mem_filter.mp hp).2
    have py : p ≠ y := by rintro rfl; omega
    have sub : (insert z (used (tri Q) c p))ᶜ ⊆ univ.filter fun i => p ∈ places Q c y z i := by
      intro i hi
      have m := not_or.mp (fun h => mem_compl.mp hi (mem_insert.mpr h))
      refine mem_filter.mpr ⟨mem_univ _,?_⟩
      rw [places,ite_eq_right m.1]
      refine mem_erase.mpr ⟨py,mem_compl.mpr ?_⟩
      intro h
      obtain ⟨T,ht,pt⟩ := mem_biUnion.mp h
      exact m.2 (mem_image.mpr ⟨T,mem_filter.mpr ⟨(mem_filter.mp ht).1,pt⟩,(mem_filter.mp ht).2⟩)
    have le := card_le_card sub
    rw [card_compl,Fintype.card_fin] at le
    have usedle : (used (tri Q) c p).card ≤ degree Q p := card_image_le
    have := card_insert_le z (used (tri Q) c p)
    have := deficit top lo dx
    omega
  obtain ⟨f,inj,hf,all⟩ := prioritize _ _ many (reserveHall top small y z)
  have held : f z = y := by simpa [places] using hf z
  refine ⟨f,inj,all,held,fun i => ?_⟩
  refine mem_insert.mpr (.inr (mem_filter.mpr ⟨mem_univ _,?_,?_⟩))
  · intro m
    have le : (used (tri Q) c x).card ≤ degree Q x := card_image_le
    have := card_pos.mpr (show (used (tri Q) c x).Nonempty from ⟨i,m⟩)
    omega
  by_cases iz : i = z
  · rw [iz,held]; exact zy
  have m := hf i
  rw [places,ite_eq_right iz] at m
  intro t
  obtain ⟨T,ht,e⟩ := mem_image.mp t
  exact mem_compl.mp (mem_erase.mp m).2
    (mem_biUnion.mpr ⟨T,mem_filter.mpr ⟨(mem_filter.mp ht).1,e⟩,(mem_filter.mp ht).2⟩)
end EFL13M33Three.Outside.Regular.Walk
