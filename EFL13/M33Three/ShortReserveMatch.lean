module
public import EFL13.M33Three.ShortTwinEnd
@[expose] public section
namespace EFL13M33Three.Outside.Regular.Walk
open EFL13Geometry EFL13Completion EFLFan Finset
variable {Q : Family} {c : Line → C} {x y : P}

/-- A full matching can also hit a specified small set on the right. -/
theorem prioritize (A : C → Line) (B : Line)
    (many : ∀ p ∈ B, B.card ≤ (univ.filter fun i => p ∈ A i).card)
    (start : ∃ f : C → P, Function.Injective f ∧ ∀ i, f i ∈ A i) :
    ∃ f : C → P, Function.Injective f ∧ (∀ i, f i ∈ A i) ∧ B ⊆ univ.image f := by
  let G := univ.filter fun f : C → P => Function.Injective f ∧ ∀ i, f i ∈ A i
  obtain ⟨g,ig,hg⟩ := start
  have gm : g ∈ G := mem_filter.mpr ⟨mem_univ _,ig,hg⟩
  obtain ⟨f,hf,best⟩ := exists_max_image G (fun f => (B ∩ univ.image f).card) ⟨g,gm⟩
  obtain ⟨inj,good⟩ := (mem_filter.mp hf).2
  refine ⟨f,inj,good,?_⟩
  intro p hp
  by_contra miss
  let I := univ.filter fun i => p ∈ A i
  have few : (B ∩ univ.image f).card < I.card := by
    refine lt_of_lt_of_le (card_lt_card ⟨inter_subset_left,?_⟩) (many p hp)
    exact fun sub => miss (mem_inter.mp (sub hp)).2
  obtain ⟨v,hv,out⟩ := exists_mem_notMem_of_card_lt_card
    (show (B ∩ univ.image f).card < (I.image f).card by rw [card_image_of_injective _ inj]; exact few)
  obtain ⟨i,hi,rfl⟩ := mem_image.mp hv
  have n (j) : p ≠ f j := fun e => miss (mem_image.mpr ⟨j,mem_univ _,e.symm⟩)
  let u := fun j => if j = i then p else f j
  have iU : Function.Injective u := by
    intro j k
    unfold u
    split_ifs with a b b
    · exact fun _ => a.trans b.symm
    · exact fun h => (n _ h).elim
    · exact fun h => (n _ h.symm).elim
    exact fun h => inj h
  have hU : u ∈ G := by
    refine mem_filter.mpr ⟨mem_univ _,iU,fun j => ?_⟩
    unfold u
    split
    · subst j; exact (mem_filter.mp hi).2
    exact good _
  apply (not_lt_of_ge (best _ hU))
  apply card_lt_card
  constructor
  · intro q hq
    obtain ⟨qb,m⟩ := mem_inter.mp hq
    obtain ⟨j,hj,rfl⟩ := mem_image.mp m
    have ne : j ≠ i := fun e => out (e ▸ hq)
    exact mem_inter.mpr ⟨qb,mem_image.mpr ⟨j,hj,ite_eq_right ne⟩⟩
  intro sub
  exact miss (mem_inter.mp (sub (mem_inter.mpr ⟨hp,mem_image.mpr ⟨i,mem_univ _,ite_eq_left rfl⟩⟩))).2

def places (Q : Family) (c : Line → C) (x : P) (z i : C) : Line :=
  if i = z then {x} else (zoneOf Q c i)ᶜ.erase x

theorem reserveHall (top : ∀ p, degree Q p ≤ 3) (small : ∀ i, (zoneOf Q c i).card ≤ 9)
    (x : P) (z : C) :
    ∃ f : C → P, Function.Injective f ∧ ∀ i, f i ∈ places Q c x z i := by
  apply (all_card_le_biUnion_card_iff_existsInjective' (places Q c x z)).mp
  intro I
  let J := I.erase z
  let W := J.biUnion (places Q c x z)
  have nx : x ∉ W := by
    intro h
    obtain ⟨i,hi,m⟩ := mem_biUnion.mp h
    rw [places,ite_eq_right (mem_erase.mp hi).1] at m
    exact notMem_erase _ _ m
  have bound : J.card ≤ W.card := by
    by_cases big : 4 ≤ J.card
    · have sub : univ.erase x ⊆ W := by
        intro p hp
        have le : (used (tri Q) c p).card ≤ degree Q p := card_image_le
        obtain ⟨i,hi,miss⟩ := exists_mem_notMem_of_card_lt_card
          (show (used (tri Q) c p).card < J.card by have := top p; omega)
        refine mem_biUnion.mpr ⟨i,hi,?_⟩
        rw [places,ite_eq_right (mem_erase.mp hi).1]
        refine mem_erase.mpr ⟨(mem_erase.mp hp).1,mem_compl.mpr ?_⟩
        intro m
        obtain ⟨T,hT,pT⟩ := mem_biUnion.mp m
        exact miss (mem_image.mpr ⟨T,mem_filter.mpr ⟨(mem_filter.mp hT).1,pT⟩,(mem_filter.mp hT).2⟩)
      have := card_le_card sub
      rw [card_erase_of_mem (mem_univ x),card_univ,Fintype.card_fin] at this
      have n : J.card ≤ 6 := card_le_univ _
      omega
    by_cases zero : J.card = 0
    · omega
    obtain ⟨i,hi⟩ := card_pos.mp (by omega : 0 < J.card)
    have h := card_le_card (show places Q c x z i ⊆ W from fun _ m => mem_biUnion.mpr ⟨i,hi,m⟩)
    rw [places,ite_eq_right (mem_erase.mp hi).1,card_erase_eq_ite,card_compl,Fintype.card_fin] at h
    have := small i
    split at h <;> omega
  have sub : W ⊆ I.biUnion (places Q c x z) := by
    intro p hp
    obtain ⟨i,hi,m⟩ := mem_biUnion.mp hp
    exact mem_biUnion.mpr ⟨i,(mem_erase.mp hi).2,m⟩
  by_cases hz : z ∈ I
  · have m : x ∈ I.biUnion (places Q c x z) := mem_biUnion.mpr ⟨z,hz,by simp [places]⟩
    have le := card_le_card (insert_subset m sub)
    rw [card_insert_of_notMem nx] at le
    unfold J at bound
    rw [card_erase_of_mem hz] at bound
    omega
  exact (show I.card ≤ W.card from (erase_eq_of_notMem hz : J = I) ▸ bound).trans (card_le_card sub)
end EFL13M33Three.Outside.Regular.Walk
