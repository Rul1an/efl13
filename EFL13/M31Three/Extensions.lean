module
public import EFL13.M31Three.Census
public import EFL13.M31Three.Case2829Result
public import EFL13.M31Three.Case15585Result
@[expose] public section
namespace EFLM31Three
open Finset EFL13Geometry EFLThreeFivesM25 EFL13M32Pairs EFLM31One EFLRestColours EFLM36Star
  EFLMixedHall EFL13RankSixCatalogue EFLM34Overlap EFLM29Three.Move EFLMask
open EFLMixedPairs (bulk oddSites)

def Under (R D : Family) := ∀ (Q : Family) (c : Col), EFLLeeg15.Lineair Q →
  (∀ L ∈ Q, L.card ≤ 4) → count Q 2 = 12 → count Q 4 = 3 → count Q 3 ≤ 18 →
  PairFib (bulk Q) c → Weight (bulk Q) c → Critical Q c R → D ⊆ P Q → EFL13Completion.Colorable Q

theorem under_row {R D : Family} (x : Fin 13) (N : EFL13Geometry.Line) (non : N.Nonempty)
    (out : x ∉ N) (sub : rowFamily x N ⊆ R)
    (ok : ProofRow D (R \ rowFamily x N) x N (fun _ => 0)) : Under R D := by
  intro Q c g cap _ _ _ pf wt crit inc
  exact False.elim (no_row g (fun L l => (cap L l).trans (by decide)) pf wt crit inc x N non out sub ok)

theorem under_odd {R D : Family} (small : (oddSites D).card + 2*(12-D.card) < 6) : Under R D := by
  intro Q c g cap p12 q3 _ _ _ _ inc
  obtain ⟨U,V,W,uv,uw,vw,eq⟩ := card_eq_three.mp q3
  have p := EFLM29Three.odd_count g cap uv uw vw eq
  have h := odd_loss inc (fun _ m => (mem_filter.mp m).2)
  change (oddSites (P Q)).card ∈ ([6,8,10,12] : List Nat) at p
  simp only [List.mem_cons,List.not_mem_nil,or_false] at p
  change (P Q).card = 12 at p12
  omega

def GraphClosed (G : Family) := ∀ Q : Family, EFLLeeg15.Lineair Q →
  (∀ L ∈ Q, L.card ≤ 4) → count Q 4 = 3 → count Q 3 ≤ 18 → P Q = G → EFL13Completion.Colorable Q

theorem under_iso {R : Family} {es dst : List Nat} (size : (rawFamily es).card = 12)
    {p q : Nat} (iv : invOK p q = true) (check : (es.map (rename p)).toFinset = dst.toFinset)
    (target : GraphClosed (rawFamily dst)) : Under R (rawFamily es) := by
  intro Q _ g cap p12 q3 few _ _ _ inc
  let σ := perm p q iv
  have iso : permFamily σ (rawFamily es) = rawFamily dst := by
    rw [raw_move]; ext L; simp only [EFLM30Two.mem_raw,← List.mem_toFinset,check]
  have equal : rawFamily es = P Q := eq_of_subset_of_card_le inc (by change (P Q).card = 12 at p12; omega)
  apply colorable_of_permFamily σ
  have gg := EFL13R6Brug.space_perm σ (show LL.Space Q from ⟨g.size,g.linear,g.cover⟩)
  have cnt (k : Nat) : count (permFamily σ Q) k = count Q k := by
    unfold count; rw [perm_filter σ Q (·=k),EFL13R6Inv.card_perm]
  apply target _ ⟨gg.size,gg.linear,gg.complete⟩ _ ((cnt _).trans q3) ((cnt _).le.trans few)
      ((perm_filter σ Q (·=2)).trans ((congrArg (permFamily σ) equal.symm).trans iso))
  intro L l; obtain ⟨M,m,rfl⟩ := mem_image.mp l; rw [card_map]; exact cap M m

def gap (es : List Nat) := (Finset.univ : Finset (Fin 13)).powersetCard 2 \ rawFamily es

theorem complete_extensions (es outside invalid : List Nat) (k : Nat) (ks : (rawFamily es).card + k = 12)
    (all : gap es ⊆ rawFamily (outside ++ invalid))
    (kill : ∀ e ∈ invalid, Under (rawFamily es) (insert (decode 13 e) (rawFamily es)))
    (remains : ∀ E ∈ (rawFamily outside).powersetCard k, Under (rawFamily es) (rawFamily es ∪ E)) :
    Excluded (rawFamily es) := by
  intro Q c g cap p12 q3 few _ pf wt crit
  let E := P Q \ rawFamily es
  have size : E.card = k := by
    change (P Q).card = 12 at p12
    dsimp only [E]; rw [card_sdiff_of_subset crit.inside,p12]; omega
  by_cases win : EFL13Completion.Colorable Q
  · exact win
  have sub : E ⊆ rawFamily outside := by
    intro L l
    obtain ⟨p,notIn⟩ := mem_sdiff.mp l
    have inGap : L ∈ gap es := mem_sdiff.mpr ⟨mem_powersetCard.mpr ⟨subset_univ _,(mem_filter.mp p).2⟩,notIn⟩
    obtain ⟨e,h,rfl⟩ := EFLM30Two.mem_raw.mp (all inGap)
    rcases List.mem_append.mp h with out | bad
    · exact EFLM30Two.mem_raw.mpr ⟨e,out,rfl⟩
    · exact False.elim (win (kill e bad Q c g cap p12 q3 few pf wt crit (insert_subset p crit.inside)))
  exact remains E (mem_powersetCard.mpr ⟨sub,size⟩) Q c g cap p12 q3 few pf wt crit
    (union_subset crit.inside sdiff_subset)
end EFLM31Three
