module
public import EFL13.M33Three.ReciprocalSixSplit
public import EFL13.M33Three.ReciprocalSmallBook
public import Mathlib.Data.Fintype.EquivFin
@[expose] public section
namespace EFL13M33Three.Outside.SmallBook.Six
open EFL13Geometry EFL13Completion EFLMask Finset
variable {Q : Family}
set_option maxHeartbeats 6400000

structure Special (Q : Family) where
  h : Fin 3 → Fin 13
  e : Fin 3 → Line
  high : ∀ i, h i ∈ upper18 Q
  low : ∀ i, e i ⊆ (upper18 Q)ᶜ
  two : ∀ i, (e i).card = 2
  injH : Function.Injective h
  injE : Function.Injective e
  member : ∀ i, insert (h i) (e i) ∈ single Q
  covers : ∀ T ∈ single Q, ∃ i, T = insert (h i) (e i)

theorem specials (lin : EFL13Geometry.Linear Q) (size : (upper18 Q).card = 6)
    (n : (double Q).card = 15) (three : (single Q).card = 3) : Nonempty (Special Q) := by
  let f := (Finset.equivFinOfCardEq three).symm
  have info (i) := mem_filter.mp (f i).property
  have pick (i) : ∃ h, upper18 Q ∩ (f i).val = {h} := card_eq_one.mp (info i).2
  choose h eq using pick
  let e (i) := (f i).val \ upper18 Q
  have hit (i) : h i ∈ upper18 Q ∧ h i ∈ (f i).val :=
    mem_inter.mp (by rw [eq];simp)
  have low (i) : e i ⊆ (upper18 Q)ᶜ := fun _ m => mem_compl.mpr (mem_sdiff.mp m).2
  have two (i) : (e i).card = 2 := by
    have d := card_sdiff_add_card_inter (f i).val (upper18 Q)
    rw [inter_comm,eq,card_singleton,(mem_filter.mp (info i).1).2] at d
    unfold e
    omega
  have line (i) : (f i).val = insert (h i) (e i) := by
    have ne : h i ∉ e i := fun m => (mem_sdiff.mp m).2 (hit i).1
    apply Eq.symm
    apply eq_of_subset_of_card_le (insert_subset (hit i).2 sdiff_subset)
    rw [card_insert_of_notMem ne,two,(mem_filter.mp (info i).1).2]
  refine ⟨⟨h,e,fun i => (hit i).1,low,two,?_,?_,?_,?_⟩⟩
  · intro i j same
    have a : (f i).val ∈ (single Q).filter (h i ∈ ·) := mem_filter.mpr ⟨(f i).property,(hit i).2⟩
    have b : (f j).val ∈ (single Q).filter (h i ∈ ·) :=
      mem_filter.mpr ⟨(f j).property,same.symm ▸ (hit j).2⟩
    exact f.injective (Subtype.ext (card_le_one.mp (oneSpecial lin size n _ (hit i).1) _ a _ b))
  · intro i j same
    by_contra ne
    have s : e i ⊆ (f i).val ∩ (f j).val :=
      subset_inter sdiff_subset (by rw [same];exact sdiff_subset)
    have cap := (card_le_card s).trans (lin _ (mem_filter.mp (info i).1).1 _
      (mem_filter.mp (info j).1).1 (fun t => ne (f.injective (Subtype.ext t))))
    rw [two] at cap
    omega
  · intro i
    rw [← line]
    exact (f i).property
  · intro T m
    obtain ⟨i,u⟩ := f.surjective ⟨T,m⟩
    exact ⟨i,(congrArg Subtype.val u).symm.trans (line i)⟩
end EFL13M33Three.Outside.SmallBook.Six
