module
public import EFL13.M33Three.ReciprocalTwoBatchSevenShapes
public import EFL13.M33Three.ReciprocalTwoBatchOddThreeCells
public import EFL13.M33Three.ReciprocalTwoBatchOddGap
public import Mathlib.Combinatorics.Hall.Finite
@[expose] public section

namespace EFL13M33Three.QuadNine.OddFour
open Finset LL Mono39 Walk8
open OddThree (options)
open EFL13Geometry (Family)
set_option maxHeartbeats 2600000

abbrev Layout := Fin 4 → Board

def Takes (g : Line → Shade) (A : Family) (W : Board) : Prop :=
  5 ≤ 2 * A.card + (options W g A).card

def Short (T : Family) (g : Line → Shade) (u : Shade) (A : Family) : Prop :=
  Row firstNine A ∧ A ⊆ net firstNine T ∧ Fits g u A ∧ A.Nonempty ∧ A.card ≤ 2

/-- Only subsets of trays containing a full tray need a bound here. -/
structure Sound (T : Family) (g : Line → Shade) (u : Shade) (V : Layout) : Prop where
  free : ∀ j, ∀ z ∈ V j, z.1 ∈ firstNine ∧ z.2 ≠ u ∧
    ∀ e ∈ net firstNine T, z.1 ∈ e → g e ≠ z.2
  points : ∀ j, Set.InjOn Prod.fst (↑(V j) : Set Cell)
  shades : ∀ j, Set.InjOn Prod.snd (↑(V j) : Set Cell)
  separate : ∀ i j, ∀ z ∈ V i, z ∈ V j → i = j
  full : ∀ j, j ≠ 3 → 5 ≤ (V j).card
  bound : ∀ J : Finset (Fin 4), (∃ j ∈ J, 5 ≤ (V j).card) →
    ∃ B : Finset Family, B.card + J.card ≤ 4 ∧
      ∀ A, Short T g u A → (∀ j ∈ J, ¬ Takes g A (V j)) → A ∈ B

/-- If all final trays are short, their common set of misses must have mass at most 3. -/
def ready : Extra7 := fun T g u =>
  ∃ vs : List Layout, vs ≠ [] ∧ (∀ V ∈ vs, Sound T g u V) ∧
    ∃ B : Finset Family, (∑ A ∈ B, A.card) ≤ 3 ∧ ∀ A, Short T g u A →
      (∀ V ∈ vs, (V 3).card < 5 ∧ ¬ Takes g A (V 3)) → A ∈ B

variable {T : Family} {R : Rows4} {g : Line → Shade} {u : Shade}

private theorem uniqueRows (v : ValidRows T R) {I : Finset (Fin 4)}
    (used : ∀ i ∈ I, (R i).Nonempty) : Set.InjOn R (↑I : Set (Fin 4)) := by
  intro i hi j _ eq
  obtain ⟨e,he⟩ := used i hi
  by_contra ne
  exact disjoint_left.mp (v.apart i j ne) he (eq ▸ he)

private theorem small {A : Family} {W : Board} (fail : ¬ Takes g A W) : A.card ≤ 2 := by
  unfold Takes at fail
  omega

private theorem nonempty {A : Family} {W : Board}
    (big : 5 ≤ W.card) (fail : ¬ Takes g A W) : A.Nonempty := by
  by_contra hn
  have empty : A = ∅ := not_nonempty_iff_eq_empty.mp hn
  apply fail
  simpa [Takes,options,empty,support] using big

/-- A common set of misses of mass below 4 cannot contain all nonempty actual rows. -/
private theorem escape (v : ValidRows T R) (lo : 4 ≤ mass R) (B : Finset Family)
    (bound : (∑ A ∈ B, A.card) ≤ 3) : ∃ i, (R i).Nonempty ∧ R i ∉ B := by
  by_contra no
  let I : Finset (Fin 4) := univ.filter (fun i => (R i).Nonempty)
  have used : ∀ i ∈ I, (R i).Nonempty := fun _ hi => (mem_filter.mp hi).2
  have sub : I.image R ⊆ B := by
    intro A m
    obtain ⟨i,hi,rfl⟩ := mem_image.mp m
    by_contra h
    exact no ⟨i,used i hi,h⟩
  have eq : mass R = ∑ A ∈ I.image R, A.card := by
    rw [sum_image (uniqueRows v used)]
    unfold mass
    symm
    apply sum_subset (subset_univ I)
    intro i hi hn
    have e : R i = ∅ := not_nonempty_iff_eq_empty.mp
      (fun h => hn (mem_filter.mpr ⟨hi,h⟩))
    simp [e]
  have le := sum_le_sum_of_subset_of_nonneg sub (f := fun A => A.card)
    (fun _ _ _ => Nat.zero_le _)
  omega

/-- Pick one layout in which the fourth tray is full or usable. -/
private theorem selectLayout (v : ValidRows T R) (lo : 4 ≤ mass R)
    (fit : ∀ i, Fits g u (R i)) (h : ready T g u) :
    ∃ V, Sound T g u V ∧ (5 ≤ (V 3).card ∨ ∃ i, Takes g (R i) (V 3)) := by
  obtain ⟨vs,ne,ok,B,bound,miss⟩ := h
  obtain ⟨i,used,out⟩ := escape v lo B bound
  by_contra no
  have allFail : ∀ V ∈ vs, (V 3).card < 5 ∧ ¬ Takes g (R i) (V 3) := by
    intro V hv
    exact ⟨lt_of_not_ge (fun big => no ⟨V,ok V hv,Or.inl big⟩),
      fun yes => no ⟨V,ok V hv,Or.inr ⟨i,yes⟩⟩⟩
  have present : ∃ V, V ∈ vs := by
    cases vs with
    | nil => exact False.elim (ne rfl)
    | cons V _ => exact ⟨V,by simp⟩
  obtain ⟨V,hV⟩ := present
  exact out (miss _ ⟨v.rows i,v.sub i,fit i,used,small (allFail V hV).2⟩ allFail)

theorem assign (v : ValidRows T R) (lo : 4 ≤ mass R)
    (fit : ∀ i, Fits g u (R i)) (h : ready T g u) :
    ∃ V, Sound T g u V ∧ ∃ f : Fin 4 → Fin 4,
      Function.Injective f ∧ ∀ i, Takes g (R i) (V (f i)) := by
  classical
  obtain ⟨V,ok,last⟩ := selectLayout v lo fit h
  let opts : Fin 4 → Finset (Fin 4) := fun i =>
    univ.filter (fun j => Takes g (R i) (V j))
  have hall : ∀ I : Finset (Fin 4), I.card ≤ (I.biUnion opts).card := by
    intro I
    by_contra fail
    let J := (I.biUnion opts)ᶜ
    have total : J.card + (I.biUnion opts).card = 4 := by
      simpa only [Fintype.card_fin] using card_compl_add_card (I.biUnion opts)
    have cap : I.card ≤ 4 := by
      simpa only [card_univ,Fintype.card_fin] using card_le_card (subset_univ I)
    have miss : ∀ i ∈ I, ∀ j ∈ J, ¬ Takes g (R i) (V j) := by
      intro i hi j hj hit
      exact mem_compl.mp hj (mem_biUnion.mpr ⟨i,hi,mem_filter.mpr ⟨mem_univ _,hit⟩⟩)
    by_cases has : ∃ j ∈ J, 5 ≤ (V j).card
    · obtain ⟨B,limit,closed⟩ := ok.bound J has
      obtain ⟨j,hj,big⟩ := has
      have used : ∀ i ∈ I, (R i).Nonempty :=
        fun i hi => nonempty big (miss i hi j hj)
      have sub : I.image R ⊆ B := by
        intro A ha
        obtain ⟨i,hi,rfl⟩ := mem_image.mp ha
        exact closed _ ⟨v.rows i,v.sub i,fit i,used i hi,small (miss i hi j hj)⟩ (miss i hi)
      have count := card_le_card sub
      rw [card_image_of_injOn (uniqueRows v used)] at count
      omega
    have sub : J ⊆ {3} := by
      intro j hj
      apply mem_singleton.mpr
      exact Classical.byContradiction (fun ne => has ⟨j,hj,ok.full j ne⟩)
    have one : J.card ≤ 1 := by simpa only [card_singleton] using card_le_card sub
    have three : (3 : Fin 4) ∈ J := by
      obtain ⟨j,hj⟩ := card_pos.mp (show 0 < J.card by omega)
      exact (mem_singleton.mp (sub hj) : j = 3) ▸ hj
    have entire : I = univ := eq_of_subset_of_card_le (subset_univ I) (by
      rw [card_univ,Fintype.card_fin]
      omega)
    rcases last with full|⟨i,hit⟩
    · exact has ⟨3,three,full⟩
    exact miss i (by rw [entire]; exact mem_univ _) 3 three hit
  obtain ⟨f,inj,hit⟩ := (all_card_le_biUnion_card_iff_existsInjective' opts).mp hall
  exact ⟨V,ok,f,inj,fun i => (mem_filter.mp (hit i)).2⟩

theorem plan (v : ValidRows T R) (lo : 4 ≤ mass R) (w : Works firstNine T g)
    (h : ready T g u) (fit : ∀ i, Fits g u (R i)) :
    Nonempty (OddTwo.Plan firstNine T R) := by
  obtain ⟨V,ok,f,inj,hit⟩ := assign v lo fit h
  let W := fun i => options (V (f i)) g (R i)
  have sub : ∀ i, W i ⊆ V (f i) := fun _ => filter_subset _ _
  refine ⟨⟨g,u,W,w,fit,?_,?_,?_,?_,hit⟩⟩
  · intro i z hz
    obtain ⟨mem,away,fresh⟩ := mem_filter.mp (show z ∈ options (V (f i)) g (R i) from hz)
    obtain ⟨pt,res,off⟩ := ok.free (f i) z mem
    exact ⟨pt,res,away,fun e he eq => fresh (mem_image.mpr ⟨e,he,eq⟩),off⟩
  · intro i x hx y hy eq
    exact ok.points _ (sub i hx) (sub i hy) eq
  · intro i x hx y hy eq
    exact ok.shades _ (sub i hx) (sub i hy) eq
  · intro i j z hi hj
    exact inj (ok.separate _ _ z (sub i hi) (sub j hj))

theorem supply : Supply7 lev4 ready 4 := by
  intro _ _ T _ _ R v lo _ g u w h fit
  exact plan v lo w h fit

theorem lowFour (pal : SevenPalette lev4 ready) {t : ℕ} (lo : 8 ≤ t) (hi : t ≤ 11) :
    DirectBank (t-4) lev4 := directFour pal supply (by omega) (by omega)

theorem atFour (pal : SevenPalette lev4 ready) {t : ℕ} (lo : 8 ≤ t) (hi : t ≤ 11) :
    AtCross t 4 := by
  intro F L S total n _
  exact S.viaDirect total n (stage4 S) (lowFour pal lo hi)

end EFL13M33Three.QuadNine.OddFour
