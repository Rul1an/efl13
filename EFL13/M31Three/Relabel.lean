module
public import EFL13.MixedHall.CoreBounds
public import EFL13.M31One.Check
@[expose] public section

namespace EFLM31Three
open Finset EFL13Geometry EFL13M32Pairs EFLThreeFivesM25 LL EFLM34Overlap EFLM36Star
  EFLMixedHall EFL13R6Inv EFL13RankSixCatalogue EFLMixedPairs
abbrev Col := EFL13Geometry.Line → Nat
def move (p : Equiv.Perm (Fin 13)) (c : Col) : Col := c ∘ pmap p.symm
private theorem cancel (p : Equiv.Perm (Fin 13)) (L : EFL13Geometry.Line) :
    pmap p.symm (pmap p L) = L := by ext x; simp [pmap]
private theorem agree (p : Equiv.Perm (Fin 13)) (c : Col) (L : EFL13Geometry.Line) :
    move p c (pmap p L) = c L := by simp [move,cancel]
private theorem twice (p : Equiv.Perm (Fin 13)) (c : Col) : move p.symm (move p c) = c := by
  funext L
  exact agree p c L

theorem valid_move (p : Equiv.Perm (Fin 13)) {F : Family} {c : Col} (h : Valid F c) :
    Valid (permFamily p F) (move p c) := by
  constructor
  · intro N n; obtain ⟨L,l,rfl⟩ := perm_cases p F n
    rw [agree]; exact h.1 _ l
  · intro N n M m ne hit
    obtain ⟨A,a,rfl⟩ := perm_cases p F n
    obtain ⟨B,b,rfl⟩ := perm_cases p F m
    rw [agree,agree]
    apply h.2 A a B b (fun e => ne (congrArg _ e))
    rw [← not_disjoint_iff_nonempty_inter] at hit ⊢
    exact fun d => hit ((pmap_disj p A B).mpr d)

theorem ext_move (p : Equiv.Perm (Fin 13)) {B S : Family} {c : Col} (h : Extends B c S) :
    Extends (permFamily p B) (move p c) (permFamily p S) := by
  obtain ⟨z,v,eq⟩ := h
  have v' := valid_move p v
  rw [permFamily_eq,image_union] at v'
  refine ⟨_,v',?_⟩
  intro L l; obtain ⟨M,m,rfl⟩ := perm_cases p B l
  simpa only [agree] using eq M m

theorem critical_move (p : Equiv.Perm (Fin 13)) {Q R : Family} {c : Col} (h : Critical Q c R) :
    Critical (permFamily p Q) (move p c) (permFamily p R) := by
  have pb : bulk (permFamily p Q) = permFamily p (bulk Q) := EFLM31One.perm_filter p Q (3 ≤ ·)
  have pp : P (permFamily p Q) = permFamily p (P Q) := EFLM31One.perm_filter p Q (·=2)
  constructor
  · rw [pp]; exact image_mono _ h.inside
  · rw [pb]; intro e
    have old := ext_move p.symm e
    rw [EFL13R6Brug.permFamily_symm,EFL13R6Brug.permFamily_symm,twice] at old
    exact h.fails old
  · intro S ss
    let T := permFamily p.symm S
    have sub : T ⊆ R := by
      rw [← EFL13R6Brug.permFamily_symm p R]
      exact image_mono _ ss.subset
    have eq : permFamily p T = S := EFL13R6Brug.permFamily_symm p.symm S
    have strict : T ⊂ R := Finset.ssubset_iff_subset_ne.mpr ⟨sub,fun e => ss.ne (eq.symm.trans (congrArg _ e))⟩
    rw [pb,← eq]
    exact ext_move p (h.smaller T strict)

theorem fibre_move (p : Equiv.Perm (Fin 13)) {B : Family} {c : Col} (h : PairFib B c) :
    PairFib (permFamily p B) (move p c) := by
  intro L l M m N n eq eq'
  obtain ⟨A,a,rfl⟩ := perm_cases p B l
  obtain ⟨D,d,rfl⟩ := perm_cases p B m
  obtain ⟨F,f,rfl⟩ := perm_cases p B n
  simp only [agree] at eq eq'
  rcases h A a D d F f eq eq' with v|v|v <;> simp [v]

theorem weight_move (p : Equiv.Perm (Fin 13)) {B : Family} {c : Col} (h : Weight B c) :
    Weight (permFamily p B) (move p c) := by
  intro K
  rw [permFamily_eq,filter_image]
  simp only [agree]
  rw [sum_image (fun _ _ _ _ eq => pmap_inj p eq)]
  simpa only [pmap_card] using h K
end EFLM31Three
