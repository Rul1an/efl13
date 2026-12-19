module
public import EFL13.M33Three.ReciprocalLow
public import EFL13.M33Three.ReciprocalSmallBook
public import Mathlib.Data.Fintype.EquivFin
@[expose] public section
namespace EFL13M33Three.Outside.SmallBook.Seven
open EFL13Geometry EFL13Completion EFLMask Finset
variable {Q : Family}
set_option maxHeartbeats 6400000

structure Arms (Q : Family) where
  p : Fin 13
  h : Fin 6 → Fin 13
  l : Fin 6 → Fin 13
  high : p ∈ upper18 Q
  upper : ∀ i, h i ∈ upper18 Q
  lower : ∀ i, l i ∉ upper18 Q
  hp : ∀ i, h i ≠ p
  injH : Function.Injective h
  injL : Function.Injective l
  arm : ∀ i, ({p,h i,l i} : Line) ∈ tri Q

theorem makeArms (lin : EFL13Geometry.Linear Q) (p : Fin 13) (dp : degree Q p = 6)
    (shape : ∀ T ∈ tri Q, (upper18 Q ∩ T).card = 2) :
    Nonempty (Arms Q) := by
  let D := (tri Q).filter (p ∈ ·)
  have size : D.card = 6 := dp
  let f := (Finset.equivFinOfCardEq size).symm
  have high : p ∈ upper18 Q := upper18_iff.mpr (by omega)
  have info (i : Fin 6) : (f i).val ∈ tri Q ∧ p ∈ (f i).val :=
    mem_filter.mp (f i).property
  have one (i : Fin 6) : ∃ h l, h ∈ upper18 Q ∧ l ∉ upper18 Q ∧ h ≠ p ∧
      (f i).val = ({p,h,l} : Line) := by
    let T := (f i).val
    have two := shape T (info i).1
    have pt : p ∈ upper18 Q ∩ T := mem_inter.mpr ⟨high,(info i).2⟩
    have three : T.card = 3 := (mem_filter.mp (info i).1).2
    obtain ⟨h,hh⟩ := card_eq_one.mp
      (show ((upper18 Q ∩ T).erase p).card = 1 by rw [card_erase_of_mem pt,two])
    obtain ⟨l,hl⟩ := card_eq_one.mp (show (T \ upper18 Q).card = 1 by
      have := card_sdiff_add_card_inter T (upper18 Q)
      rw [inter_comm] at this
      omega)
    have mh := mem_erase.mp (show h ∈ (upper18 Q ∩ T).erase p by rw [hh];simp)
    have ml := mem_sdiff.mp (show l ∈ T \ upper18 Q by rw [hl];simp)
    refine ⟨h,l,(mem_inter.mp mh.2).1,ml.2,mh.1,?_⟩
    have ne : h ≠ l := fun e => ml.2 (e ▸ (mem_inter.mp mh.2).1)
    have pl : p ≠ l := fun e => ml.2 (e ▸ high)
    apply Eq.symm
    apply eq_of_subset_of_card_le (insert_subset (info i).2 (insert_subset (mem_inter.mp mh.2).2
      (singleton_subset_iff.mpr ml.1)))
    change T.card ≤ _
    simp [three,mh.1.symm,pl,ne]
  choose h l good using one
  have inj (v : Fin 6 → Fin 13) (hit : ∀ i, v i ∈ (f i).val.erase p) :
      Function.Injective v := by
    intro i j e
    by_contra ne
    have dis := EFL13M33Three.punctured_disjoint lin p (mem_filter.mp (info i).1).1
      (mem_filter.mp (info j).1).1 (info i).2 (info j).2
      (fun he => ne (f.injective (Subtype.ext he)))
    exact disjoint_left.mp dis (hit i) (e.symm ▸ hit j)
  refine ⟨p,h,l,high,fun i => (good i).1,fun i => (good i).2.1,fun i => (good i).2.2.1,
    inj h ?_,inj l ?_,?_⟩
  · intro i
    exact mem_erase.mpr ⟨(good i).2.2.1,by rw [(good i).2.2.2];simp⟩
  · intro i
    exact mem_erase.mpr ⟨fun e => (good i).2.1 (e.symm ▸ high),by rw [(good i).2.2.2];simp⟩
  intro i
  rw [← (good i).2.2.2]
  exact (info i).1

theorem Arms.hitsH (r : Arms Q) (size : (upper18 Q).card = 7)
    {x} (u : x ∈ upper18 Q) (ne : x ≠ r.p) : ∃ i, r.h i = x := by
  have sub : univ.image r.h ⊆ (upper18 Q).erase r.p :=
    image_subset_iff.mpr (fun i _ => mem_erase.mpr ⟨r.hp i,r.upper i⟩)
  have e := eq_of_subset_of_card_le sub (by
    rw [card_erase_of_mem r.high,size,card_image_of_injective _ r.injH,card_univ,Fintype.card_fin])
  simpa [← e] using (show x ∈ (upper18 Q).erase r.p from mem_erase.mpr ⟨ne,u⟩)

theorem Arms.hitsL (r : Arms Q) (size : (upper18 Q).card = 7)
    {x} (u : x ∉ upper18 Q) : ∃ i, r.l i = x := by
  have sub : univ.image r.l ⊆ (upper18 Q)ᶜ :=
    image_subset_iff.mpr (fun i _ => mem_compl.mpr (r.lower i))
  have e := eq_of_subset_of_card_le sub (by
    rw [card_compl,size,Fintype.card_fin,card_image_of_injective _ r.injL,card_univ,Fintype.card_fin])
  have m := mem_compl.mpr u
  rw [← e] at m
  simpa using m
end EFL13M33Three.Outside.SmallBook.Seven
