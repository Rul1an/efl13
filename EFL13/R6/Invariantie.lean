module
public import EFL13.R6.R20Enum
@[expose] public section

/-!
# Hernummeringsinvariantie van de censusgrootheden

Claude Opus 5.5, 6 december 2026. Privé. Alleen eigen bestanden; `claude-r6-c6c7-brug` wordt
alleen geïmporteerd.

Voor een puntpermutatie σ en `σF := permFamily σ F`, `σL := L.map σ`:

* `hp_iff`, `out_iff`, `anc_iff`: de lijnsoorten bewegen mee;
* `o_perm`, `r_perm`, `kap_perm`, `covered_perm`, `need_perm`, `demand_perm`;
* `K_perm`: K blijft gelijk; `copyPts_perm`: de kopiepunten bewegen mee (`copy_card`);
* `C7at_perm`, `C6at_perm`: de censusvoorwaarden c7 en c6 zijn invariant;
* `r20c7_orig`: c7 ∩ ruimte 20 met de censusvoorwaarde rechtstreeks op de oorspronkelijke F.
-/

namespace EFL13R6Inv
open Finset LL EFL13R6Brug

/-- Censusvoorwaarde c7 (`cat[7]`) voor een willekeurige lijn L. -/
def C7at (F : Finset Line) (L : Line) : Prop :=
  3 ≤ EFL13C9Census.K F L ∧ 2 ≤ (EFL13C9Census.copyPts F L).card ∧ 37 ≤ F.card ∧ F.card ≤ 54

/-- Censusvoorwaarde c6 (`cat[6]`) voor een willekeurige lijn L. -/
def C6at (F : Finset Line) (L : Line) : Prop :=
  3 ≤ EFL13C9Census.K F L ∧ (∃ x, EFL13C9Census.copyPts F L = {x} ∧ o F L x = 5) ∧
    37 ≤ F.card ∧ F.card ≤ 54

section Perm
variable (σ : Equiv.Perm (Fin 13))

def pmap (N : Line) : Line := N.map σ.toEmbedding

theorem pmap_inj : Function.Injective (pmap σ) := fun _ _ h => map_injective _ h

theorem mem_pmap {N : Line} {x : P} : σ x ∈ pmap σ N ↔ x ∈ N := by
  simp [pmap]

theorem pmap_sdiff (N M : Line) : pmap σ N \ pmap σ M = pmap σ (N \ M) := by
  simp [pmap, map_sdiff]

theorem pmap_card (N : Line) : (pmap σ N).card = N.card := card_map _

theorem pmap_disj (N M : Line) : Disjoint (pmap σ N) (pmap σ M) ↔ Disjoint N M :=
  disjoint_map _

variable (F : Finset Line) (L : Line)

theorem permFamily_eq : EFL13RankSixCatalogue.permFamily σ F = F.image (pmap σ) := rfl

theorem mem_perm {N : Line} : pmap σ N ∈ EFL13RankSixCatalogue.permFamily σ F ↔ N ∈ F := by
  rw [permFamily_eq]
  constructor
  · intro h
    obtain ⟨M, hM, e⟩ := mem_image.1 h
    rwa [← pmap_inj σ e]
  · intro h; exact mem_image.2 ⟨N, h, rfl⟩

theorem perm_cases {N' : Line} (h : N' ∈ EFL13RankSixCatalogue.permFamily σ F) :
    ∃ N ∈ F, N' = pmap σ N := by
  obtain ⟨N, hN, rfl⟩ := mem_image.1 h
  exact ⟨N, hN, rfl⟩

theorem card_perm : (EFL13RankSixCatalogue.permFamily σ F).card = F.card := by
  rw [permFamily_eq, card_image_of_injective _ (pmap_inj σ)]

theorem hp_iff {N : Line} :
    pmap σ N ∈ Hp (EFL13RankSixCatalogue.permFamily σ F) (pmap σ L) ↔ N ∈ Hp F L := by
  simp only [Hp, mem_filter, mem_perm, pmap_sdiff, pmap_card, (pmap_inj σ).eq_iff]

theorem out_iff {N : Line} :
    pmap σ N ∈ Out (EFL13RankSixCatalogue.permFamily σ F) (pmap σ L) ↔ N ∈ Out F L := by
  simp only [Out, mem_filter, mem_perm, pmap_disj]

theorem anc_iff {N : Line} :
    pmap σ N ∈ Anc (EFL13RankSixCatalogue.permFamily σ F) (pmap σ L) ↔ N ∈ Anc F L := by
  simp only [Anc, mem_filter, mem_perm, pmap_sdiff, pmap_card, pmap_disj, (pmap_inj σ).ne_iff]

/-- Een deelfamilie die meebeweegt, heeft door σ p evenveel lijnen als door p. -/
theorem card_thru (S' S : Finset Line) (hsub : ∀ N' ∈ S', ∃ N, N' = pmap σ N)
    (hiff : ∀ N, pmap σ N ∈ S' ↔ N ∈ S) (p : P) :
    (thru S' (σ p)).card = (thru S p).card := by
  have e : thru S' (σ p) = (thru S p).image (pmap σ) := by
    ext N'
    simp only [mem_thru, mem_image]
    constructor
    · rintro ⟨hN', hp⟩
      obtain ⟨N, rfl⟩ := hsub N' hN'
      exact ⟨N, ⟨(hiff N).1 hN', (mem_pmap σ).1 hp⟩, rfl⟩
    · rintro ⟨N, ⟨hN, hp⟩, rfl⟩
      exact ⟨(hiff N).2 hN, (mem_pmap σ).2 hp⟩
  rw [e, card_image_of_injective _ (pmap_inj σ)]

theorem sub_perm (S' : Finset Line) (h : S' ⊆ EFL13RankSixCatalogue.permFamily σ F) :
    ∀ N' ∈ S', ∃ N, N' = pmap σ N := by
  intro N' hN'
  obtain ⟨N, -, e⟩ := perm_cases σ F (h hN')
  exact ⟨N, e⟩

theorem o_perm (x : P) :
    o (EFL13RankSixCatalogue.permFamily σ F) (pmap σ L) (σ x) = o F L x :=
  card_thru σ _ _ (sub_perm σ F _ (filter_subset _ _)) (fun _ => out_iff σ F L) x

theorem r_perm (a : P) :
    r (EFL13RankSixCatalogue.permFamily σ F) (pmap σ L) (σ a) = r F L a :=
  card_thru σ _ _ (sub_perm σ F _ (filter_subset _ _)) (fun _ => anc_iff σ F L) a

theorem kap_perm (x : P) :
    EFL13C9Census.kap (EFL13RankSixCatalogue.permFamily σ F) (pmap σ L) (σ x) =
      EFL13C9Census.kap F L x := by
  unfold EFL13C9Census.kap
  have e : (Hp (EFL13RankSixCatalogue.permFamily σ F) (pmap σ L)).filter
      (fun N => N ≠ pmap σ L ∧ σ x ∈ N ∧
        ¬ (N ∈ Out (EFL13RankSixCatalogue.permFamily σ F) (pmap σ L) ∧ N.card = 2)) =
      ((Hp F L).filter (fun N => N ≠ L ∧ x ∈ N ∧ ¬ (N ∈ Out F L ∧ N.card = 2))).image
        (pmap σ) := by
    ext N'
    simp only [mem_filter, mem_image]
    constructor
    · rintro ⟨hN', hne, hx, hno⟩
      obtain ⟨N, -, rfl⟩ := perm_cases σ F (mem_filter.1 hN').1
      refine ⟨N, ⟨(hp_iff σ F L).1 hN', fun e => hne (by rw [e]), (mem_pmap σ).1 hx, ?_⟩, rfl⟩
      rwa [out_iff, pmap_card] at hno
    · rintro ⟨N, ⟨hN, hne, hx, hno⟩, rfl⟩
      refine ⟨(hp_iff σ F L).2 hN, fun e => hne (pmap_inj σ e), (mem_pmap σ).2 hx, ?_⟩
      rwa [out_iff, pmap_card]
  rw [e, card_image_of_injective _ (pmap_inj σ)]

theorem covered_perm (a x : P) :
    EFL13C9Census.covered (EFL13RankSixCatalogue.permFamily σ F) (pmap σ L) (σ a) (σ x) ↔
      EFL13C9Census.covered F L a x := by
  unfold EFL13C9Census.covered
  constructor
  · rintro ⟨N', hN', ha, hx⟩
    obtain ⟨N, -, rfl⟩ := perm_cases σ F (mem_filter.1 hN').1
    exact ⟨N, (anc_iff σ F L).1 hN', (mem_pmap σ).1 ha, (mem_pmap σ).1 hx⟩
  · rintro ⟨N, hN, ha, hx⟩
    exact ⟨pmap σ N, (anc_iff σ F L).2 hN, (mem_pmap σ).2 ha, (mem_pmap σ).2 hx⟩

theorem need_perm (a x : P) :
    EFL13C9Census.need (EFL13RankSixCatalogue.permFamily σ F) (pmap σ L) (σ a) (σ x) =
      EFL13C9Census.need F L a x := by
  unfold EFL13C9Census.need
  rw [r_perm, o_perm]

theorem demand_perm (a x : P) :
    (σ a, σ x) ∈ EFL13C9Census.demand (EFL13RankSixCatalogue.permFamily σ F) (pmap σ L) ↔
      (a, x) ∈ EFL13C9Census.demand F L := by
  unfold EFL13C9Census.demand
  simp only [mem_filter, mem_product, mem_sdiff, mem_univ, true_and, mem_pmap, r_perm,
    covered_perm]

/-- De vraagparen bewegen mee onder σ × σ. -/
theorem demand_map :
    EFL13C9Census.demand (EFL13RankSixCatalogue.permFamily σ F) (pmap σ L) =
      (EFL13C9Census.demand F L).map (Equiv.prodCongr σ σ).toEmbedding := by
  ext e
  rw [mem_map_equiv]
  have h := demand_perm σ F L (σ.symm e.1) (σ.symm e.2)
  simp only [Equiv.apply_symm_apply] at h
  rw [show e = (e.1, e.2) from rfl, h]
  rfl

theorem K_perm :
    EFL13C9Census.K (EFL13RankSixCatalogue.permFamily σ F) (pmap σ L) =
      EFL13C9Census.K F L := by
  unfold EFL13C9Census.K
  rw [demand_map, sum_map]
  apply sum_congr rfl
  intro e _
  simp only [Equiv.coe_toEmbedding, Equiv.prodCongr_apply, Prod.map]
  rw [need_perm]

theorem copyPts_perm :
    EFL13C9Census.copyPts (EFL13RankSixCatalogue.permFamily σ F) (pmap σ L) =
      (EFL13C9Census.copyPts F L).map σ.toEmbedding := by
  ext x'
  rw [mem_map_equiv]
  obtain ⟨x, rfl⟩ : ∃ x, x' = σ x := ⟨σ.symm x', by simp⟩
  rw [Equiv.symm_apply_apply]
  unfold EFL13C9Census.copyPts
  simp only [mem_filter, mem_sdiff, mem_univ, true_and, mem_pmap]
  constructor
  · rintro ⟨hx, a', ha', hd, hn⟩
    obtain ⟨a, rfl⟩ : ∃ a, a' = σ a := ⟨σ.symm a', by simp⟩
    rw [mem_pmap] at ha'
    rw [demand_perm] at hd
    rw [need_perm] at hn
    exact ⟨hx, a, ha', hd, hn⟩
  · rintro ⟨hx, a, ha, hd, hn⟩
    refine ⟨hx, σ a, (mem_pmap σ).2 ha, (demand_perm σ F L a x).2 hd, ?_⟩
    rw [need_perm]; exact hn

theorem copy_card :
    (EFL13C9Census.copyPts (EFL13RankSixCatalogue.permFamily σ F) (pmap σ L)).card =
      (EFL13C9Census.copyPts F L).card := by
  rw [copyPts_perm, card_map]

theorem C7at_perm : C7at (EFL13RankSixCatalogue.permFamily σ F) (pmap σ L) ↔ C7at F L := by
  unfold C7at
  rw [K_perm, copy_card, card_perm]

theorem C6at_perm : C6at (EFL13RankSixCatalogue.permFamily σ F) (pmap σ L) ↔ C6at F L := by
  unfold C6at
  rw [K_perm, card_perm, copyPts_perm]
  constructor
  · rintro ⟨hK, ⟨x', hx', ho⟩, h1, h2⟩
    obtain ⟨x, rfl⟩ : ∃ x, x' = σ x := ⟨σ.symm x', by simp⟩
    refine ⟨hK, ⟨x, ?_, by rwa [o_perm] at ho⟩, h1, h2⟩
    have := congrArg (fun s => s.map σ.symm.toEmbedding) hx'
    simpa [map_map] using this
  · rintro ⟨hK, ⟨x, hx, ho⟩, h1, h2⟩
    exact ⟨hK, ⟨σ x, by rw [hx]; simp, by rw [o_perm]; exact ho⟩, h1, h2⟩

end Perm

/-! ## c7 ∩ ruimte 20 met de censusvoorwaarde op de oorspronkelijke ruimte -/

theorem C7_of_orig {F : Finset Line} {L : Line} (σ : Equiv.Perm (Fin 13))
    (hσ : L.map σ.toEmbedding = Lfix) (hc : C7at F L) :
    C7 (EFL13RankSixCatalogue.permFamily σ F) := by
  have := (C7at_perm σ F L).2 hc
  unfold C7at at this
  unfold pmap at this
  rw [hσ] at this
  exact this

/-- **c7 ∩ ruimte 20, voorwaarde op F zelf.** De hernummering σ dient alleen nog om de
buitenruimte als ruimte 20 te herkennen. -/
theorem r20c7_orig {F : Finset Line} {L : Line} (g : Space F) (hL : L ∈ F) (hc : C7at F L)
    (σ : Equiv.Perm (Fin 13)) (hσ : L.map σ.toEmbedding = Lfix)
    (hout : OuterIs (EFL13RankSixCatalogue.permFamily σ F) S20) :
    ∃ d ∈ reps20, ∃ τ : Equiv.Perm (Fin 13),
      F = EFL13RankSixCatalogue.permFamily τ (fam d) ∧ EFL13Completion.Colorable F :=
  r20c7_closed g hL σ hσ hout (C7_of_orig σ hσ hc)


end EFL13R6Inv
