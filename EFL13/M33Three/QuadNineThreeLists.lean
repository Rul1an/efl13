module
public import EFL13.M33Three.QuadNineLeafEdge
public import EFL13.M33Three.QuadNineDuoFive
@[expose] public section
namespace EFL13M33Three.QuadNine.ThreeShort
open Finset LL EFL13Completion
open EFL13M33Three.Vacancy (outer deg)
set_option maxHeartbeats 4200000
set_option maxRecDepth 8192
def budget (i : Fin 4) : ℕ := if i < 1 then 2 else 3
structure Lists where
  G : Fin 4 → Line
  C : Fin 4 → Point → Finset (Fin 13)
  sizes : ∀ i, (G i).card = if i < 1 then 1 else 3
  room : ∀ i, ∀ x ∈ G i, budget i ≤ (C i x).card

namespace Lists
variable (B : Lists)
def solved : Prop := ∃ f : Fin 4 → Point → Fin 13,
  (∀ i, ∀ x ∈ B.G i, f i x ∈ B.C i x) ∧
  (∀ i, Set.InjOn (f i) (↑(B.G i) : Set Point)) ∧
  ∀ x i j, x ∈ B.G i → x ∈ B.G j → f i x = f j x → i = j

theorem single {i : Fin 4} (h : i < 1) {x y : Point} (m : x ∈ B.G i) (n : y ∈ B.G i) :
    x = y := card_le_one.mp (show (B.G i).card ≤ 1 by rw [B.sizes,ite_eq_left h]) x m y n


def edges := univ.biUnion (fun i => (B.G i).image (fun x => (i,x)))
theorem onEdge {i x} : (i,x) ∈ B.edges ↔ x ∈ B.G i := by simp [edges]
theorem leftBd (i) : BKW.degL B.edges i ≤ 3 := by
  have b : BKW.degL B.edges i ≤ (B.G i).card := by
    apply card_le_card_of_injOn Prod.snd
    · rintro ⟨j,x⟩ h
      obtain ⟨v,e⟩ := mem_filter.mp h
      change j = i at e
      subst j
      exact B.onEdge.mp v
    intro e m f n g
    exact Prod.ext ((mem_filter.mp m).2.trans (mem_filter.mp n).2.symm) g
  rw [B.sizes] at b
  split at b <;> omega
def idx (x : Point) := univ.filter (fun i => x ∈ B.G i)
theorem rightBd (x) : BKW.degR B.edges x ≤ (B.idx x).card := by
  apply card_le_card_of_injOn Prod.fst
  · rintro ⟨i,y⟩ h
    obtain ⟨m,e⟩ := mem_filter.mp h
    change y = x at e
    subst y
    exact mem_filter.mpr ⟨mem_univ _,B.onEdge.mp m⟩
  intro e m f n g
  exact Prod.ext g ((mem_filter.mp m).2.trans (mem_filter.mp n).2.symm)

theorem separate (no : ¬∃ x, ∀ i, x ∈ B.G i) : B.solved := by
  have small (x) : (B.idx x).card ≤ 3 := by
    by_contra! h
    have eq := eq_of_subset_of_card_le (subset_univ (B.idx x))
      (show (univ : Finset (Fin 4)).card ≤ _ by rw [card_univ,Fintype.card_fin]; omega)
    exact no ⟨x,fun i => (mem_filter.mp (show i ∈ B.idx x from by rw [eq]; exact mem_univ i)).2⟩
  obtain ⟨x,m⟩ := card_pos.mp (show 0 < (B.G 0).card by rw [B.sizes];decide)
  have leaf (b) (h : b ∈ B.edges) (z : (0 : Fin 4) = b.1) : (0,x) = b := by
    obtain ⟨i,y⟩ := b
    change (0 : Fin 4) = i at z
    subst i
    exact Prod.ext rfl (B.single (by decide) m (B.onEdge.mp h))
  have one : 0 < (B.C 0 x).card := lt_of_lt_of_le (by decide : 0 < budget 0) (B.room 0 x m)
  have big (e) (n : e ∈ B.edges) (ne : e ≠ (0,x)) : 3 ≤ (B.C e.1 e.2).card := by
    have u : ¬e.1 < 1 := fun l => ne (leaf e n (by omega)).symm
    simpa only [budget,ite_eq_right u] using B.room e.1 e.2 (B.onEdge.mp n)
  obtain ⟨f,ok,diff⟩ := LeafEdge.prescribe B.edges (fun e => B.C e.1 e.2)
    (0,x) leaf (by decide : 0 < 3)
    (fun e _ => max_le (B.leftBd e.1) ((B.rightBd e.2).trans (small e.2))) one big
  refine ⟨fun i y => f (i,y),fun _ _ h => ok _ (B.onEdge.mpr h),?_,?_⟩
  · intro i y h z k eq
    by_contra ne
    exact diff _ (B.onEdge.mpr h) _ (B.onEdge.mpr k)
      (fun e => ne (congrArg Prod.snd e)) (.inl rfl) eq
  intro y i j h k eq
  by_contra ne
  exact diff _ (B.onEdge.mpr h) _ (B.onEdge.mpr k)
    (fun e => ne (congrArg Prod.fst e)) (.inr rfl) eq

def rem (z : Point) := univ.biUnion (fun i => ((B.G i).erase z).image (fun x => (i,x)))
theorem inRem {i x z} : (i,x) ∈ B.rem z ↔ x ≠ z ∧ x ∈ B.G i := by
  simp [rem]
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

theorem together {z} (all : ∀ i, z ∈ B.G i)
    (few : ∀ x, x ≠ z → (B.idx x).card ≤ 2)
    (c : Fin 4 → Fin 13) (v : ∀ i, z ∈ B.G i → c i ∈ B.C i z)
    (inj : ∀ i j, z ∈ B.G i → z ∈ B.G j → c i = c j → i = j) : B.solved := by
  let D := fun e : Fin 4 × Point => if z ∈ B.G e.1 then (B.C e.1 e.2).erase (c e.1) else B.C e.1 e.2
  have cap (e) (m : e ∈ B.rem z) :
      max (BKW.degL (B.rem z) e.1) (BKW.degR (B.rem z) e.2) ≤ (D e).card := by
    obtain ⟨i,x⟩ := e
    obtain ⟨ne,h⟩ := B.inRem.mp m
    have r : BKW.degR (B.rem z) x ≤ 2 := by
      apply le_trans _ (few x ne)
      apply card_le_card_of_injOn Prod.fst
      · rintro ⟨j,y⟩ g
        obtain ⟨p,e⟩ := mem_filter.mp g
        change y = x at e
        subst y
        exact mem_filter.mpr ⟨mem_univ _,(B.inRem.mp p).2⟩
      intro e m f n g
      exact Prod.ext g ((mem_filter.mp m).2.trans (mem_filter.mp n).2.symm)
    have s : ¬i < 1 := fun lt => ne (B.single lt h (all i))
    have l := B.remLeft i z
    rw [card_erase_of_mem (all i),B.sizes,ite_eq_right s] at l
    have k := B.room i x h
    rw [budget,ite_eq_right s] at k
    dsimp only [D]
    rw [ite_eq_left (all i)]
    have := pred_card_le_card_erase (s := B.C i x) (a := c i)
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
end EFL13M33Three.QuadNine.ThreeShort
