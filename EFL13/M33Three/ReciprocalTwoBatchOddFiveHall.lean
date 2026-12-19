module
public import EFL13.M33Three.ReciprocalTwoBatchOddFourHall
public import EFL13.M33Three.ReciprocalTwoBatchFiveSeven
@[expose] public section

namespace EFL13M33Three.QuadNine.OddFive
open Finset LL Mono39 Walk8 OddFour
open OddThree (options)
open EFL13Geometry (Family)
open EFLOuter (mask mask_injective)
set_option maxHeartbeats 2600000

variable {T : Family} {R : Rows4} {g : Line → Shade} {u : Shade}

def readyFull : Extra7 := fun T g u =>
  ∃ V : Layout, Sound T g u V ∧ 5 ≤ (V 3).card

private theorem uniqueRows (v : ValidRows T R) {I : Finset (Fin 4)}
    (used : ∀ i ∈ I, (R i).Nonempty) : Set.InjOn R (↑I : Set (Fin 4)) := by
  intro i hi j _ eq
  obtain ⟨e, he⟩ := used i hi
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
  simpa [Takes, options, empty, support] using big

theorem assignFromLayout (v : ValidRows T R) (fit : ∀ i, Fits g u (R i))
    {V : Layout} (ok : Sound T g u V) (last : 5 ≤ (V 3).card ∨ ∃ i, Takes g (R i) (V 3)) :
    ∃ f : Fin 4 → Fin 4, Function.Injective f ∧ ∀ i, Takes g (R i) (V (f i)) := by
  classical
  let opts : Fin 4 → Finset (Fin 4) := fun i =>
    univ.filter (fun j => Takes g (R i) (V j))
  have hall : ∀ I : Finset (Fin 4), I.card ≤ (I.biUnion opts).card := by
    intro I
    by_contra fail
    let J := (I.biUnion opts)ᶜ
    have total : J.card + (I.biUnion opts).card = 4 := by
      simpa only [Fintype.card_fin] using card_compl_add_card (I.biUnion opts)
    have cap : I.card ≤ 4 := by
      simpa only [card_univ, Fintype.card_fin] using card_le_card (subset_univ I)
    have miss : ∀ i ∈ I, ∀ j ∈ J, ¬ Takes g (R i) (V j) := by
      intro i hi j hj hit
      exact mem_compl.mp hj (mem_biUnion.mpr ⟨i, hi, mem_filter.mpr ⟨mem_univ _, hit⟩⟩)
    by_cases has : ∃ j ∈ J, 5 ≤ (V j).card
    · obtain ⟨B, limit, closed⟩ := ok.bound J has
      obtain ⟨j, hj, big⟩ := has
      have used : ∀ i ∈ I, (R i).Nonempty :=
        fun i hi => nonempty big (miss i hi j hj)
      have sub : I.image R ⊆ B := by
        intro A ha
        obtain ⟨i, hi, rfl⟩ := mem_image.mp ha
        exact closed _ ⟨v.rows i, v.sub i, fit i, used i hi, small (miss i hi j hj)⟩ (miss i hi)
      have count := card_le_card sub
      rw [card_image_of_injOn (uniqueRows v used)] at count
      omega
    have sub : J ⊆ {3} := by
      intro j hj
      apply mem_singleton.mpr
      exact Classical.byContradiction (fun ne => has ⟨j, hj, ok.full j ne⟩)
    have one : J.card ≤ 1 := by simpa only [card_singleton] using card_le_card sub
    have three : (3 : Fin 4) ∈ J := by
      obtain ⟨j, hj⟩ := card_pos.mp (show 0 < J.card by omega)
      exact (mem_singleton.mp (sub hj) : j = 3) ▸ hj
    have entire : I = univ := eq_of_subset_of_card_le (subset_univ I) (by
      rw [card_univ, Fintype.card_fin]
      omega)
    rcases last with full | ⟨i, hit⟩
    · exact has ⟨3, three, full⟩
    exact miss i (by rw [entire]; exact mem_univ _) 3 three hit
  obtain ⟨f, inj, hit⟩ := (all_card_le_biUnion_card_iff_existsInjective' opts).mp hall
  exact ⟨f, inj, fun i => (mem_filter.mp (hit i)).2⟩

theorem planFull (v : ValidRows T R) (w : Works firstNine T g)
    (h : readyFull T g u) (fit : ∀ i, Fits g u (R i)) :
    Nonempty (OddTwo.Plan firstNine T R) := by
  obtain ⟨V, ok, full3⟩ := h
  obtain ⟨f, inj, hit⟩ := assignFromLayout v fit ok (Or.inl full3)
  let W := fun i => options (V (f i)) g (R i)
  have sub : ∀ i, W i ⊆ V (f i) := fun _ => filter_subset _ _
  refine ⟨⟨g, u, W, w, fit, ?_, ?_, ?_, ?_, hit⟩⟩
  · intro i z hz
    obtain ⟨mem, away, fresh⟩ := mem_filter.mp (show z ∈ options (V (f i)) g (R i) from hz)
    obtain ⟨pt, res, off⟩ := ok.free (f i) z mem
    exact ⟨pt, res, away, fun e he eq => fresh (mem_image.mpr ⟨e, he, eq⟩), off⟩
  · intro i x hx y hy eq
    exact ok.points _ (sub i hx) (sub i hy) eq
  · intro i x hx y hy eq
    exact ok.shades _ (sub i hx) (sub i hy) eq
  · intro i j z hi hj
    exact inj (ok.separate _ _ z (sub i hi) (sub j hj))

theorem supplyFull (low : ℕ) : Supply7 lev5 readyFull low := by
  intro _ _ T _ _ R v _ _ g u w h fit
  exact planFull v w h fit

theorem atFiveFull (pal : SevenPalette lev5 readyFull) {t : ℕ} (a : 8 ≤ t) (b : t ≤ 12) :
    AtCross t 5 := atFiveSeven pal (supplyFull 3) a b

end EFL13M33Three.QuadNine.OddFive
