module
public import EFL13.M33Three.QuadNineDuoLeaf
@[expose] public section
namespace EFL13M33Three.QuadNine.Duo
open Finset LL EFL13Completion
open EFL13M33Three.Vacancy (outer deg)
set_option maxHeartbeats 4200000
set_option maxRecDepth 8192

namespace Lists
variable (B : Lists)
def rem (z : Point) := univ.biUnion (fun i => ((B.G i).erase z).image (fun x => (i,x)))
theorem inRem {i x z} : (i,x) ∈ B.rem z ↔ x ≠ z ∧ x ∈ B.G i := by
  simp [rem]
theorem short {i x z} (gu : z ∈ B.G 0) (gv : z ∈ B.G 1)
    (m : (i,x) ∈ B.rem z) : 2 ≤ i := by
  obtain ⟨ne,h⟩ := B.inRem.mp m
  by_contra! a
  rcases (show i = 0 ∨ i = 1 by omega) with rfl|rfl
  · exact ne (B.single (by decide) h gu)
  exact ne (B.single (by decide) h gv)
theorem remLeft (i : Fin 4) (z : Point) :
    BKW.degL (B.rem z) i ≤ ((B.G i).erase z).card := by
  apply card_le_card_of_injOn Prod.snd
  · rintro ⟨j,x⟩ h
    obtain ⟨v,e⟩ := mem_filter.mp h
    change j = i at e
    subst j
    exact mem_erase.mpr (B.inRem.mp v)
  intro e m f n g
  exact Prod.ext ((mem_filter.mp m).2.trans (mem_filter.mp n).2.symm) g
theorem remRight {z} (gu : z ∈ B.G 0) (gv : z ∈ B.G 1) (x) :
    BKW.degR (B.rem z) x ≤ 2 := by
  have cap : BKW.degR (B.rem z) x ≤ ({2,3} : Finset (Fin 4)).card := by
    apply card_le_card_of_injOn Prod.fst
    · rintro ⟨i,y⟩ h
      have m := B.short gu gv (mem_filter.mp h).1
      change i ∈ ({2,3} : Finset (Fin 4))
      simp only [mem_insert,mem_singleton]; omega
    intro e m f n g
    exact Prod.ext g ((mem_filter.mp m).2.trans (mem_filter.mp n).2.symm)
  exact cap.trans (by decide)

theorem together {z} (gu : z ∈ B.G 0) (gv : z ∈ B.G 1)
    (c : Fin 4 → Fin 13) (v : ∀ i, z ∈ B.G i → c i ∈ B.C i z)
    (inj : ∀ i j, z ∈ B.G i → z ∈ B.G j → c i = c j → i = j) : B.solved := by
  let D := fun e : Fin 4 × Point => if z ∈ B.G e.1 then (B.C e.1 e.2).erase (c e.1) else B.C e.1 e.2
  have cap (e) (m : e ∈ B.rem z) :
      max (BKW.degL (B.rem z) e.1) (BKW.degR (B.rem z) e.2) ≤ (D e).card := by
    obtain ⟨i,x⟩ := e
    have s := B.short gu gv m
    have r := B.remRight gu gv x
    have l := B.remLeft i z
    have g := B.sizes i
    have k := B.room i x (B.inRem.mp m).2
    rw [budget,ite_eq_right (not_lt.mpr s)] at k
    rw [ite_eq_right (not_lt.mpr s)] at g
    dsimp only [D]
    split
    next t =>
      rw [card_erase_of_mem t,g] at l
      have := pred_card_le_card_erase (s := B.C i x) (a := c i)
      omega
    next t =>
      rw [erase_eq_of_notMem t,g] at l
      omega
  obtain ⟨f,ok,diff⟩ := BKW.list_edge_colouring (B.rem z) D cap
  let g (i) (x : Point) := if x = z then c i else f (i,x)
  have miss (i x) (m : x ∈ B.G i) (ne : x ≠ z) (on : z ∈ B.G i) :
      g i x ≠ c i := by
    have a := ok (i,x) (B.inRem.mpr ⟨ne,m⟩)
    simp only [D,ite_eq_left on] at a
    simpa only [g,ite_eq_right ne] using (mem_erase.mp a).1
  refine ⟨g,?_,?_,?_⟩
  · intro i x h
    by_cases q : x = z
    · subst x
      simpa only [g,↓reduceIte] using v i h
    have a := ok (i,x) (B.inRem.mpr ⟨q,h⟩)
    simp only [g,ite_eq_right q]
    dsimp only [D] at a
    split at a
    · exact (mem_erase.mp a).2
    exact a
  · intro i x m y n eq
    by_cases a : x = z
    · subst x
      by_contra ne
      exact miss i y n (Ne.symm ne) m (eq.symm.trans (by simp [g]))
    by_cases b : y = z
    · subst y
      exact (miss i x m a n (eq.trans (by simp [g]))).elim
    by_contra ne
    simp only [g,ite_eq_right a,ite_eq_right b] at eq
    exact diff (i,x) (B.inRem.mpr ⟨a,m⟩) (i,y) (B.inRem.mpr ⟨b,n⟩)
      (fun e => ne (congrArg Prod.snd e)) (.inl rfl) eq
  intro x i j m n eq
  by_cases a : x = z
  · subst x
    exact inj i j m n (by simpa [g] using eq)
  simp only [g,ite_eq_right a] at eq
  by_contra ne
  exact diff (i,x) (B.inRem.mpr ⟨a,m⟩) (j,x) (B.inRem.mpr ⟨a,n⟩)
    (fun e => ne (congrArg Prod.fst e)) (.inr rfl) eq
end Lists
end EFL13M33Three.QuadNine.Duo
