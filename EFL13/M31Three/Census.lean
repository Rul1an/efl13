module
public import EFL13.M31Three.CoreNormal
public import EFL13.M31Three.Relabel
@[expose] public section
namespace EFLM31Three
open Finset EFL13Geometry EFLThreeFivesM25 EFL13M32Pairs EFLM36Census EFLM31One
  EFLMixedHall EFL13RankSixCatalogue EFLRestColours EFLM36Star EFLM34Overlap
open EFLMixedPairs (bulk oddSites)

def naturalOrder : List (Fin 13) := List.finRange 13
def modelMatrix (es : List Nat) := matrix (adjacent (rawFamily es)) naturalOrder

def Root (atlas : List (List Nat)) (ds : List Nat) := ∀ m ∈ (walk 13 ds ds).filter (permitted ds),
  ∃ es ∈ atlas, modelMatrix es = m

theorem finite_root {atlas : List (List Nat)} {ds : List Nat} (keys : List (List Nat))
    (sub : ∀ es ∈ keys, es ∈ atlas)
    (eq : (walk 13 ds ds).filter (permitted ds) = keys.map modelMatrix) : Root atlas ds := by
  intro m hm
  obtain ⟨es,hit,rfl⟩ := List.mem_map.mp (eq ▸ hm)
  exact ⟨es,sub es hit,rfl⟩

def Excluded (R : Family) := ∀ (Q : Family) (seed : Col), EFLLeeg15.Lineair Q →
  (∀ L ∈ Q, L.card ≤ 4) → count Q 2 = 12 → count Q 4 = 3 → count Q 3 ≤ 18 →
  Valid (bulk Q) seed → PairFib (bulk Q) seed → Weight (bulk Q) seed → Critical Q seed R → EFL13Completion.Colorable Q

theorem profile {atlas : List (List Nat)}
    (cover : ∀ k ∈ List.range 13, ∀ ds ∈ coreDegrees k, Root atlas ds)
    (shape : ∀ es ∈ atlas, PairGraph (rawFamily es))
    (checked : ∀ es ∈ atlas, Excluded (rawFamily es))
    (Q : Family) (g : EFLLeeg15.Lineair Q) (cap : ∀ L ∈ Q, L.card ≤ 4)
    (p12 : count Q 2 = 12) (q3 : count Q 4 = 3) (few : count Q 3 ≤ 18) : EFL13Completion.Colorable Q := by
  by_contra bad
  have long : Q.filter (4 ≤ ·.card) = Q.filter (·.card = 4) :=
    filter_congr (fun L l => by have := cap L l; omega)
  obtain ⟨c,v,pf,wt⟩ := palette g.linear (fun L l => (cap L l).trans (by decide)) (few.trans (by decide))
    (by rw [long]; exact q3.le)
  obtain ⟨R,crit⟩ := minimal g c bad
  have gr : PairGraph R := fun _ h => (mem_filter.mp (crit.inside h)).2
  obtain ⟨U,V,W,uv,uw,vw,eq⟩ := card_eq_three.mp q3
  have parity := EFLM29Three.odd_count g cap uv uw vw eq
  have odd6 : 6 ≤ (oddSites (P Q)).card := by
    change (oddSites (P Q)).card ∈ ([6,8,10,12] : List Nat) at parity
    simp only [List.mem_cons,List.not_mem_nil,or_false] at parity
    omega
  have loss := odd_loss crit.inside (fun _ m => (mem_filter.mp m).2)
  change (P Q).card = 12 at p12
  rw [p12] at loss
  have bound (x : Fin 13) : deg R x ≤ 12 := by
    have le := card_le_card (filter_subset_filter (fun L => x ∈ L) crit.inside)
    have h := EFLMixedPairs.local_budget g x
    change deg R x ≤ deg (P Q) x at le
    change deg (P Q) x + _ ≤ 12 at h
    omega
  have pressure (x y : Fin 13) (e : ({x,y} : EFL13Geometry.Line) ∈ R) :
      3 ≤ deg R x / 2 + deg R y / 2 := by
    have ne : x ≠ y := by rintro rfl; have t := gr _ e; simp at t
    exact pair_pressure g (fun L l => (cap L l).trans (by decide)) pf wt crit ne e
  obtain ⟨xs,nd,all,ds,mat⟩ := normalized_core gr bound (odd6.trans loss) pressure
  have size := (card_le_card crit.inside).trans p12.le
  obtain ⟨es,mem,rep⟩ := cover R.card (List.mem_range.mpr (by omega)) _ ds _ mat
  obtain ⟨p,iso⟩ := matrix_iso gr (shape es mem) xs naturalOrder nd (by decide +kernel) all (by decide +kernel) rep
  apply bad
  apply colorable_of_permFamily p
  have gg := EFL13R6Brug.space_perm p (show LL.Space Q from ⟨g.size,g.linear,g.cover⟩)
  have cnt (k : Nat) : count (permFamily p Q) k = count Q k := by
    unfold count; rw [perm_filter p Q (·=k),EFL13R6Inv.card_perm]
  have pb : bulk (permFamily p Q) = permFamily p (bulk Q) := perm_filter p Q (3 ≤ ·)
  have cap' (L) (l : L ∈ permFamily p Q) : L.card ≤ 4 := by
    obtain ⟨M,m,rfl⟩ := mem_image.mp l; rw [card_map]; exact cap M m
  apply checked es mem _ (move p c) ⟨gg.size,gg.linear,gg.complete⟩ cap' ((cnt _).trans p12)
    ((cnt _).trans q3) ((cnt _).le.trans few)
  · rw [pb]; exact valid_move p v
  · rw [pb]; exact fibre_move p pf
  · rw [pb]; exact weight_move p wt
  · rw [← iso]; exact critical_move p crit

theorem excluded_row {R : Family} (x : Fin 13) (N : EFL13Geometry.Line) (non : N.Nonempty)
    (out : x ∉ N) (sub : rowFamily x N ⊆ R)
    (ok : ProofRow R (R \ rowFamily x N) x N (fun _ => 0)) : Excluded R := by
  intro Q c g cap _ _ _ _ pf wt crit
  exact False.elim (no_row g (fun L l => (cap L l).trans (by decide)) pf wt crit crit.inside x N non out sub ok)

theorem empty_excluded : Excluded ∅ := by
  intro Q c _ _ _ _ _ v _ _ crit
  exact False.elim (crit.fails ⟨c,by simpa using v,fun _ _ => rfl⟩)

end EFLM31Three
