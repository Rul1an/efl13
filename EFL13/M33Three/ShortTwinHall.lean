module
public import EFL13.M33Three.ShortWalkTwelve
@[expose] public section
namespace EFL13M33Three.Outside.Regular.Walk
open EFL13Geometry EFL13Completion EFLFan Finset
variable {Q : Family} {c : Line → C} {x y : P}

def slots (Q : Family) (c : Line → C) (y : P) (f : C → P) (i : C) : Line :=
  ((zoneOf Q c i)ᶜ.erase y).erase (f i)

theorem noHole (ok : Paint (tri Q) c) (hi : count Q 3 ≤ 11)
    (I : Finset C) (three : I.card = 3)
    (full : ∀ i ∈ I, 9 ≤ (zoneOf Q c i).card) (p : P) (dp : 3 ≤ degree Q p)
    (hole : ∀ i ∈ I, p ∉ zoneOf Q c i) : False := by
  let A := (tri Q).filter fun T => c T ∈ I
  have bound := sum_le_sum (s:=I)
    (fun i hi => (show 3 ≤ (groupOf Q c i).card by
      have := full i hi
      have := (population ok i).1
      omega))
  have parts : (∑ i ∈ I, (groupOf Q c i).card) = A.card :=
    sum_card_fiberwise_eq_card_filter _ _ _
  rw [parts,sum_const,smul_eq_mul,three] at bound
  have sub : (tri Q).filter (p ∈ ·) ⊆ tri Q \ A := by
    intro T ht
    obtain ⟨t,pt⟩ := mem_filter.mp ht
    refine mem_sdiff.mpr ⟨t,fun m => ?_⟩
    exact hole _ (mem_filter.mp m).2
      (mem_biUnion.mpr ⟨T,mem_filter.mpr ⟨t,rfl⟩,pt⟩)
  have le := card_le_card sub
  rw [card_sdiff_of_subset (show A ⊆ tri Q from filter_subset _ _)] at le
  change degree Q p ≤ _ at le
  change (tri Q).card ≤ 11 at hi
  omega

theorem twinHall (ok : Paint (tri Q) c) (hi : count Q 3 ≤ 11)
    (top : ∀ p, degree Q p ≤ 3) (rest : ∀ p, p ≠ x → p ≠ y → 3 ≤ degree Q p)
    (small : ∀ i, (zoneOf Q c i).card ≤ 9) (f : C → P) :
    ∃ g : C → P, Function.Injective g ∧ ∀ i, g i ∈ slots Q c y f i := by
  apply (all_card_le_biUnion_card_iff_existsInjective' (slots Q c y f)).mp
  intro I
  let W := I.biUnion (slots Q c y f)
  change I.card ≤ W.card
  by_contra! fail
  have ub : I.card ≤ 6 := card_le_univ _
  by_cases big : 4 ≤ I.card
  · have sub : (insert y (I.image f))ᶜ ⊆ W := by
      intro p hp
      have np := mem_compl.mp hp
      have le : (used (tri Q) c p).card ≤ degree Q p := card_image_le
      obtain ⟨i,hi,miss⟩ := exists_mem_notMem_of_card_lt_card
        (show (used (tri Q) c p).card < I.card by have := top p; omega)
      refine mem_biUnion.mpr ⟨i,hi,mem_erase.mpr ⟨fun e =>
        np (mem_insert.mpr (.inr (mem_image.mpr ⟨i,hi,e.symm⟩))),mem_erase.mpr
        ⟨fun e => np (mem_insert.mpr (.inl e)),mem_compl.mpr ?_⟩⟩⟩
      intro m
      obtain ⟨T,hT,pT⟩ := mem_biUnion.mp m
      exact miss (mem_image.mpr ⟨T,mem_filter.mpr ⟨(mem_filter.mp hT).1,pT⟩,(mem_filter.mp hT).2⟩)
    have le := card_le_card sub
    rw [card_compl,Fintype.card_fin] at le
    have := card_insert_le y (I.image f)
    have := card_image_le (s:=I) (f:=f)
    omega
  have many (i) : 13 ≤ (zoneOf Q c i).card + (slots Q c y f i).card + 2 := by
    unfold slots
    rw [card_erase_eq_ite,card_erase_eq_ite,card_compl,Fintype.card_fin]
    split_ifs <;> omega
  have sub (i) (hi : i ∈ I) : slots Q c y f i ⊆ W := fun _ h => mem_biUnion.mpr ⟨i,hi,h⟩
  obtain ⟨i,hi'⟩ := card_pos.mp (show 0 < I.card by omega)
  have lower := many i
  have le := card_le_card (sub i hi')
  have := small i
  obtain ⟨p,hp,px⟩ : ∃ p ∈ W, p ≠ x := by
    by_contra! no
    have h := card_le_card (show W ⊆ {x} from fun q m => mem_singleton.mpr (no q m))
    rw [card_singleton] at h
    omega
  have all (j) (hj : j ∈ I) : 9 ≤ (zoneOf Q c j).card ∧ p ∈ slots Q c y f j := by
    have := many j
    have := small j
    have le' := card_le_card (sub j hj)
    exact ⟨by omega,(eq_of_subset_of_card_le (sub j hj) (by omega)).symm ▸ hp⟩
  exact noHole ok hi I (by omega) (fun j hj => (all j hj).1) p
    (rest p px (mem_erase.mp (mem_erase.mp (all i hi').2).2).1)
    (fun j hj => mem_compl.mp (mem_erase.mp (mem_erase.mp (all j hj).2).2).2)
end EFL13M33Three.Outside.Regular.Walk
