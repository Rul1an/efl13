module
public import EFL13.M33Three.QuadNineSixMassReady
public import EFL13.M33Three.QuadNineShortBack
@[expose] public section

namespace EFL13M33Three.QuadNine
open Finset LL EFL13Completion Walk8 Fork7
open EFL13M33Three.Vacancy (outer deg)
open EFL13Geometry (Family count)
set_option maxHeartbeats 4200000

theorem Fits.restrictRows {A B : Family} {c : Line → Shade} {u : Shade}
    (h : Fits c u B) (sub : A ⊆ B) : Fits c u A :=
  ⟨h.1.mono (show (↑A : Set Line) ⊆ ↑B from sub), fun e he => h.2 e (sub he)⟩

theorem ShortReady.restrictRows {A B : Family} {c : Line → Shade} {W : Fin 4 → Board}
    (h : ShortReady c W B) (sub : A ⊆ B) : ShortReady c W A :=
  ⟨fun M m N n ne i => h.1 M (sub m) N (sub n) ne i, fun e he => h.2 e (sub he)⟩

namespace Mono39
abbrev Rows4 := Fin 4 → Family
def mass (R : Rows4) : ℕ := ∑ i, (R i).card

structure ValidRows (T : Family) (R : Rows4) : Prop where
  rows : ∀ i, Row firstNine (R i)
  sub : ∀ i, R i ⊆ net firstNine T
  apart : ∀ i j, i ≠ j → Disjoint (R i) (R j)

/-- Each unused pair meets every row, so no row can be augmented. -/
def MaximalRows (T : Family) (R : Rows4) : Prop :=
  ∀ e ∈ net firstNine T, e ⊆ firstNine → e.card = 2 →
    (∀ i, e ∉ R i) → ∀ i, ∃ d ∈ R i, ¬Disjoint e d

/-- Only the row conditions depend on R. The net remains unchanged. -/
def Ink (T : Family) (R : Rows4) : Prop :=
  ∃ c : Line → Shade, Works firstNine T c ∧ (∀ i, Fits c 8 (R i)) ∧
    ((∃ p : Lab, Vacant firstNine T c p 8) ∨
      ∃ W : Fin 4 → Board, Flex firstNine T c W ∧ ∀ i, ShortReady c W (R i))

variable {T : Family} {R U : Rows4}

theorem Ink.restrictRows (h : Ink T U) (sub : ∀ i, R i ⊆ U i) : Ink T R := by
  obtain ⟨c,w,k,left|⟨W,v,rdy⟩⟩ := h
  · exact ⟨c,w,fun i => (k i).restrictRows (sub i), Or.inl left⟩
  exact ⟨c,w,fun i => (k i).restrictRows (sub i),
    Or.inr ⟨W,v,fun i => (rdy i).restrictRows (sub i)⟩⟩

theorem extendOrMaximal (h : ValidRows T R) :
    (∃ U : Rows4, ValidRows T U ∧ (∀ i, R i ⊆ U i) ∧ mass U = mass R + 1) ∨
      MaximalRows T R := by
  by_cases blocked : MaximalRows T R
  · exact Or.inr blocked
  left
  unfold MaximalRows at blocked
  push Not at blocked
  obtain ⟨e,he,inside,two,unused,a,fresh⟩ := blocked
  let V := insert e (R a)
  have row : Row firstNine V := by
    refine ⟨?_,?_,?_⟩
    · intro d hd
      rcases mem_insert.mp hd with rfl|m
      · exact inside
      exact (h.rows a).inside _ m
    · intro d hd
      rcases mem_insert.mp hd with rfl|m
      · exact two
      exact (h.rows a).size _ m
    intro d hd g hg ne
    rcases mem_insert.mp hd with rfl|m <;> rcases mem_insert.mp hg with rfl|n
    · exact (ne rfl).elim
    · exact fresh _ n
    · exact (fresh _ m).symm
    exact (h.rows a).apart _ m _ n ne
  have dis (i) (ne : a ≠ i) : Disjoint V (R i) := by
    apply disjoint_left.mpr
    intro d hd m
    rcases mem_insert.mp hd with rfl|n
    · exact unused i m
    exact disjoint_left.mp (h.apart _ _ ne) n m
  let V' : Rows4 := fun i => if i = a then V else R i
  refine ⟨V',⟨?_,?_,?_⟩,?_,?_⟩
  · intro i
    dsimp [V']
    split
    · exact row
    exact h.rows i
  · intro i
    dsimp [V']
    split
    · exact insert_subset he (h.sub a)
    exact h.sub i
  · intro i j ij
    by_cases ia : i = a
    · subst i
      simpa only [V',ite_eq_left rfl,ite_eq_right (Ne.symm ij)] using dis j ij
    by_cases ja : j = a
    · subst j
      simpa only [V',ite_eq_right ia,ite_eq_left rfl] using (dis i (Ne.symm ia)).symm
    simpa only [V',ite_eq_right ia,ite_eq_right ja] using h.apart i j ij
  · intro i
    by_cases e' : i = a
    · subst i
      exact (show R a ⊆ V' a by simpa only [V',ite_eq_left rfl] using subset_insert e (R a))
    simp [V',e']
  have inc (i) : (V' i).card = (R i).card + if i = a then 1 else 0 := by
    by_cases eq : i = a
    · subst i
      simp [V',V,unused a]
    simp [V',eq]
  simp only [mass,inc,sum_add_distrib]
  simp

theorem inkOfTwelve {t : Rep} (g : t ∈ lev6) (ls : Stripe3.Listed T t)
    (h : ValidRows T R) (n : mass R = 12) : Ink T R := by
  let size (i : Fin 4) := OrderDual.toDual (R i).card
  let π := Tuple.sort size
  let W : Rows4 := fun i => R (π i)
  have ord : Antitone (fun i => (W i).card) := fun _ _ ij => Tuple.monotone_sort size ij
  have total : (∑ i, (W i).card) = 12 := (Equiv.sum_comp π (fun i => (R i).card)).trans n
  simp only [Fin.sum_univ_succ, Fin.sum_univ_zero, add_zero, ← Nat.add_assoc] at total
  change (W 0).card + (W 1).card + (W 2).card + (W 3).card = 12 at total
  have bd (i) : (W i).card ≤ 4 := by
    have row : Row firstNine (W i) := h.rows _
    have sub : support (W i) ⊆ firstNine := by
      intro x m
      obtain ⟨e,me,hx⟩ := mem_biUnion.mp m
      exact row.inside e me hx
    have := card_le_card sub
    rw [row.card,firstNine,card_map,card_univ,Fintype.card_fin] at this
    omega
  obtain ⟨c,p,w,k,v⟩ := sixMassReady t g _ ls W (fun i => h.rows (π i))
    (fun i => h.sub (π i)) (fun i j ne => h.apart _ _ (π.injective.ne ne)) bd ord (by omega)
  refine ⟨c,w,?_,Or.inl ⟨p,v⟩⟩
  intro i
  simpa only [W,Equiv.apply_symm_apply] using k (π.symm i)

/-- The only remaining obligation at 39 lines and six exterior triples. -/
def MaximalEleven : Prop :=
  ∀ t ∈ lev6, ∀ T, Stripe3.Listed T t → (∀ M ∈ T, M.card = 3) →
  ∀ R : Rows4, ValidRows T R → Antitone (fun i => (R i).card) →
    mass R = 11 → MaximalRows T R → Ink T R

theorem inkOfEleven (rest : MaximalEleven) {t : Rep} (g : t ∈ lev6)
    (ls : Stripe3.Listed T t) (tr : ∀ M ∈ T, M.card = 3) (h : ValidRows T R)
    (ord : Antitone (fun i => (R i).card)) (n : mass R = 11) : Ink T R := by
  rcases extendOrMaximal h with ⟨U,hu,sub,m⟩|blocked
  · exact (inkOfTwelve g ls hu (by omega)).restrictRows sub
  exact rest t g _ ls tr R h ord n blocked
end Mono39

open Mono39
theorem Quad.sixAtSeventeenViaMaximal {F : Family} {L : Line}
    (S : Quad F L) (total : count F 3 = 17) (n : (outer F L).card = 6)
    (rest : Mono39.MaximalEleven) : Colorable F := by
  obtain ⟨t,g,σ,y,lab⟩ := stage6 S _ (Subset.rfl : outer F L ⊆ outer F L) n
  have ls : Stripe3.Listed (send σ (outer F L)) t := by
    simpa only [Stripe3.Listed,reprOf,send,image_image,Function.comp_def] using lab
  obtain ⟨P⟩ := S.order
  let R (i : Fin 4) := send σ (P.R i)
  have rows (i : Fin 4) : Row firstNine (R i) := y ▸ (P.edge S i).sendTo σ
  have sub (i : Fin 4) : R i ⊆ net firstNine (send σ (outer F L)) := by
    intro e h
    obtain ⟨M,m,rfl⟩ := mem_image.mp h
    rw [← y]
    exact inNet_send σ (S.onRows P i m)
  have dis (i j : Fin 4) (ne : i ≠ j) := send_apart σ (P.apart S ne)
  have size (i : Fin 4) : (R i).card = r F L (P.anchor i).val := by
    unfold R
    rw [send_size,P.size S]
  have ord : Antitone (fun i => (R i).card) := by
    intro i j ij
    simp only [size]
    exact P.sorted ij
  have anc : (Anc F L).card = 11 := by have := S.tally; omega
  have cnt : mass R = 11 := by
    have eq : (∑ i, (R i).card) = ∑ x ∈ L, r F L x := by
      refine sum_bij (fun i _ => (P.anchor i).val) (fun i _ => (P.anchor i).property)
        (fun i _ j _ e => P.anchor.injective (Subtype.ext e)) ?_ (fun i _ => size i)
      exact fun x hx => ⟨P.index x,mem_univ _,P.back x hx⟩
    have tally : (∑ x ∈ L, r F L x) = (Anc F L).card := by
      simpa only [one_mul,deg,r] using Vacancy.doubleCount (Anc F L) L 1
        (fun _ hm => (S.anc hm).2.1)
    exact eq.trans (tally.trans anc)
  have tr : ∀ M ∈ send σ (outer F L), M.card = 3 := by
    intro M m
    obtain ⟨N,h,rfl⟩ := mem_image.mp m
    rw [card_map]
    exact (mem_filter.mp h).2
  obtain ⟨c,w,k,v⟩ := inkOfEleven rest g ls tr ⟨rows,sub,dis⟩ ord cnt
  have fits : ∀ a ∈ L, Fits (fun e => c (e.map σ)) 8 (pairsAt F L a) := by
    intro a ha
    have f := pullFits (k (P.index a))
    simpa only [R,Order4.R,P.back a ha] using f
  rw [← y] at w v
  rcases v with ⟨p,vac⟩|⟨W,flex,rdy⟩
  · exact S.withEight anc.ge (pullWorks w) fits (pullVacant vac)
  obtain ⟨V,vac,back⟩ := pullShort flex
  refine S.withShort (pullWorks w) fits vac ?_
  intro a ha
  have f := back (P.R (P.index a)) (rdy (P.index a))
  simpa only [Order4.R,P.back a ha] using f

end EFL13M33Three.QuadNine
