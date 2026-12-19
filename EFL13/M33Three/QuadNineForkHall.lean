module
public import EFL13.M33Three.QuadNineForkOne
public import Mathlib.Combinatorics.Hall.Finite
@[expose] public section
namespace EFL13M33Three.QuadNine.Fork
open Finset
set_option maxHeartbeats 3200000
set_option maxRecDepth 8192

variable {X : Type} [Fintype X]

omit [Fintype X] in
theorem many (bad : X → Finset (Fin 4))
    (lin : ∀ x y, x ≠ y → (bad x ∩ bad y).card ≤ 1) (T : Finset X)
    (large : 1 < T.card) :
    3 ≤ (T.biUnion (fun x => univ \ bad x)).card := by
  classical
  obtain ⟨x,m,y,n,ne⟩ := one_lt_card.mp large
  let V := bad x ∩ bad y
  have sub : univ \ V ⊆ T.biUnion (fun i => univ \ bad i) := by
    intro b hb
    obtain ⟨u,h⟩ := mem_sdiff.mp hb
    by_cases q : b ∈ bad x
    · exact mem_biUnion.mpr ⟨y,n,mem_sdiff.mpr ⟨u,fun hy => h (mem_inter.mpr ⟨q,hy⟩)⟩⟩
    exact mem_biUnion.mpr ⟨x,m,mem_sdiff.mpr ⟨u,q⟩⟩
  apply le_trans _ (card_le_card sub)
  rw [card_sdiff_of_subset (subset_univ V)]
  have l : V.card ≤ 1 := lin x y ne
  have four : (univ : Finset (Fin 4)).card = 4 := by decide
  omega

theorem fourHigh (bad : X → Finset (Fin 4)) (size : Fintype.card X = 4)
    (small : ∀ x, (bad x).card ≤ 3) (lin : ∀ x y, x ≠ y → (bad x ∩ bad y).card ≤ 1)
    (all : ∀ i, ∃ x, i ∉ bad x) :
    ∃ f : X → Fin 4, Function.Injective f ∧ ∀ x, f x ∉ bad x := by
  classical
  let avail := fun x => univ \ bad x
  suffices ∀ T : Finset X, T.card ≤ (T.biUnion avail).card by
    obtain ⟨f,g,h⟩ := (all_card_le_biUnion_card_iff_existsInjective' avail).mp this
    exact ⟨f,g,fun x => (mem_sdiff.mp (h x)).2⟩
  intro T
  have four : (univ : Finset (Fin 4)).card = 4 := by decide
  by_cases full : T = univ
  · subst T
    have eq : univ.biUnion avail = univ := by
      apply eq_univ_of_forall
      intro i
      obtain ⟨x,hx⟩ := all i
      exact mem_biUnion.mpr ⟨x,mem_univ _,mem_sdiff.mpr ⟨mem_univ _,hx⟩⟩
    rw [eq,four,card_univ,size]
  have lt : T.card < 4 := by
    have d := card_lt_card (show T ⊂ univ from ⟨subset_univ T, fun sub => full (Subset.antisymm (subset_univ T) sub)⟩)
    rwa [card_univ,size] at d
  by_cases large : 1 < T.card
  · exact le_trans (by omega) (many bad lin T large)
  rcases T.eq_empty_or_nonempty with rfl|⟨x,m⟩
  · simp
  have bd := card_le_card (show univ \ bad x ⊆ T.biUnion avail from
    fun _ h => mem_biUnion.mpr ⟨x,m,h⟩)
  rw [card_sdiff_of_subset (subset_univ _)] at bd
  have := small x
  omega

theorem twoHigh (bad : X → Finset (Fin 4)) (size : Fintype.card X = 2)
    (small : ∀ x, (bad x).card ≤ 2) (lin : ∀ x y, x ≠ y → (bad x ∩ bad y).card ≤ 1)
    (cut : Fin 4) :
    ∃ f : X → Fin 4, Function.Injective f ∧ ∀ x, f x ∉ bad x ∧ f x ≠ cut := by
  classical
  let avail := fun x => (univ \ bad x).erase cut
  suffices ∀ T : Finset X, T.card ≤ (T.biUnion avail).card by
    obtain ⟨f,g,h⟩ := (all_card_le_biUnion_card_iff_existsInjective' avail).mp this
    exact ⟨f,g,fun x => ⟨(mem_sdiff.mp (mem_erase.mp (h x)).2).2,(mem_erase.mp (h x)).1⟩⟩
  intro T
  have incl : (T.biUnion (fun x => univ \ bad x)).erase cut ⊆ T.biUnion avail := by
    intro i h
    obtain ⟨ne,m⟩ := mem_erase.mp h
    obtain ⟨x,hx,j⟩ := mem_biUnion.mp m
    exact mem_biUnion.mpr ⟨x,hx,mem_erase.mpr ⟨ne,j⟩⟩
  apply le_trans _ (card_le_card incl)
  have sub := card_le_univ T
  have shrink := pred_card_le_card_erase (s := T.biUnion (fun x => univ \ bad x)) (a := cut)
  by_cases large : 1 < T.card
  · have := many bad lin T large
    omega
  rcases T.eq_empty_or_nonempty with rfl|⟨x,m⟩
  · simp
  have b := card_le_card (show univ \ bad x ⊆ T.biUnion (fun i => univ \ bad i) from
    fun _ h => mem_biUnion.mpr ⟨x,m,h⟩)
  rw [card_sdiff_of_subset (subset_univ _)] at b
  have four : (univ : Finset (Fin 4)).card = 4 := by decide
  have := small x
  omega
end EFL13M33Three.QuadNine.Fork
