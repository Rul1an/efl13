module
public import EFL13.M33Three.FiveVacancyPool
public import EFL13.M33Three.FiveVacancyGrid

@[expose] public section
namespace EFL13M33Three.Vacancy
open Finset
variable {I J : Type} [Fintype I] [Fintype J]
variable {U : Finset Point} {G : Board} {s : ℕ} {M : J → Finset Point} {c : J → Shade}

def Plan (I : Type) [Fintype I] (G : Board) (U : Finset Point)
    (M : J → Finset Point) (c : J → Shade) : Prop :=
  ∃ (f : I → ↥U → Shade) (h : J → Cell),
    (∀ i x, (x.val, f i x) ∈ G) ∧ (∀ i, Function.Injective (f i)) ∧
    (∀ x, Function.Injective (fun i => f i x)) ∧ Function.Injective h ∧
    ∀ j, h j ∈ allowed (G \ taken f) (M j) (c j)

theorem Pool.once (P : Pool G U s M c) (one : Fintype.card I = 1)
    (uniq : Fintype.card J ≤ 1) (j : J) : Plan I G U M c := by
  classical
  have big := P.basic j
  obtain ⟨⟨x,b⟩,hm⟩ := card_pos.mp (lt_of_lt_of_le (by decide : 0 < 2) big)
  obtain ⟨good,hx⟩ := mem_filter.mp hm
  let y : ↥U := ⟨x,hx⟩
  let A (z : ↥U) := if z = y then (fibre G z.val).erase b else fibre G z.val
  have sub (z) : A z ⊆ fibre G z.val := by
    unfold A
    split
    · exact erase_subset _ _
    · exact subset_rfl
  have pos : 1 ≤ (A y).card := by
    simp only [A,ite_true]
    have h := P.wide y.val y.property
    apply le_trans _ pred_card_le_card_erase
    omega
  have wide (z) (ne : z ≠ y) : 2 ≤ (A z).card := by
    simpa [A,ne] using P.wide z.val z.property
  have absent (d) : ∃ z, d ∉ A z := by
    obtain ⟨a,ha,off⟩ := P.thin d
    exact ⟨⟨a,ha⟩,fun hd => off (mem_filter.mp (sub _ hd)).2⟩
  obtain ⟨f,inj,hf⟩ := emptyHall A (by simpa using P.three) y pos wide absent
  let t (_ : I) := f
  refine ⟨t,fun _ => (x,b),fun _ z => (mem_filter.mp (sub z (hf z))).2,
    fun _ => inj,fun _ _ _ _ => Fintype.card_le_one_iff.mp one.le _ _,
    fun _ _ _ => Fintype.card_le_one_iff.mp uniq _ _,?_⟩
  intro k
  rw [Fintype.card_le_one_iff.mp uniq k j]
  obtain ⟨inG,eligible⟩ := mem_filter.mp good
  refine mem_filter.mpr ⟨mem_sdiff.mpr ⟨inG,?_⟩,eligible⟩
  intro bad
  obtain ⟨⟨i,z⟩,_,eq⟩ := mem_image.mp bad
  have e : z = y := Subtype.ext (Prod.mk.inj eq).1
  have h : f z = b := (Prod.mk.inj eq).2
  subst z
  have no := hf y
  simp [A,h] at no

theorem Pool.choose (P : Pool G U s M c) (two : 2 ≤ s)
    (cap : 4*Fintype.card I+3*Fintype.card J ≤ 6+s) (few : Fintype.card I ≤ 2) :
    Plan I G U M c := by
  classical
  let A (z : ↥U) := fibre G z.val
  have absent (d) : ∃ z, d ∉ A z := by
    obtain ⟨a,ha,off⟩ := P.thin d
    exact ⟨⟨a,ha⟩,fun hd => off (mem_filter.mp hd).2⟩
  obtain ⟨f,hf,row,col⟩ := twoRows A (by simpa using P.three)
    (fun z => P.wide _ z.property) absent few
  have valid (i) (z : ↥U) : (z.val,f i z) ∈ G := (mem_filter.mp (hf i z)).2
  by_cases has : Nonempty J
  · obtain ⟨j⟩ := has
    by_cases se : Fintype.card I = 1 → 4 ≤ s
    · have direct (zero : Fintype.card I = 0) (_ : s = 2) (k : J) :
          2 ≤ (allowed (G \ taken f) (M k) (c k)).card := by
        have empty : taken f = ∅ := by
          apply eq_empty_iff_forall_notMem.mpr
          intro z hz
          obtain ⟨⟨i,_⟩,_,_⟩ := mem_image.mp hz
          have := Fintype.card_pos_iff.mpr (show Nonempty I from ⟨i⟩)
          omega
        rw [empty,sdiff_empty]
        exact (P.basic k).trans (card_le_card (filter_subset _ _))
      obtain ⟨h,hi,ok⟩ := singletonHall s _ two cap few
        (fun k => allowed (G \ taken f) (M k) (c k))
        (fun k => (missed G (c k)).card) P.shade (P.room f) direct se P.privateBound
      exact ⟨f,h,valid,row,col,hi,ok⟩
    push Not at se
    exact P.once se.1 (by omega) j
  · exact ⟨f,fun j => (has ⟨j⟩).elim,valid,row,col,
      fun i => (has ⟨i⟩).elim,fun j => (has ⟨j⟩).elim⟩

end EFL13M33Three.Vacancy
