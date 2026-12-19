module
public import EFL13.ShortEightCases.TripleCheckEight
@[expose] public section

namespace EFLShortEight
open Finset EFL13Geometry EFLShortQuadNine EFL13Completion EFL13RankSixCatalogue

structure QuadRepresentative where
  family : Family
  linear : Linear family
  triples : TripleWitnesses family
  nquads : count family 4 = 8

def quadMasksValid (ms : List Nat) : Bool :=
  ms.all (fun m => decide ((line m).card = 4) &&
    ms.all (fun n => decide (m = n ∨ (line m ∩ line n).card ≤ 1))) &&
  decide ((maskFamily ms).card = 8)

theorem quadMasks_isQuad {ms : List Nat} (h : quadMasksValid ms = true) :
    quads (maskFamily ms) = maskFamily ms := by
  obtain ⟨forallM,_⟩ := Bool.and_eq_true_iff.mp h
  apply filter_true_of_mem
  intro L l
  obtain ⟨k,kms,rfl⟩ := mem_maskFamily.mp l
  exact of_decide_eq_true (Bool.and_eq_true_iff.mp (List.all_eq_true.mp forallM k kms)).1

theorem quadMasks_linear {ms : List Nat} (h : quadMasksValid ms = true) :
    Linear (maskFamily ms) := by
  obtain ⟨forallM,_⟩ := Bool.and_eq_true_iff.mp h
  intro L hl M hm ne
  obtain ⟨k,kms,rfl⟩ := mem_maskFamily.mp hl
  obtain ⟨j,jms,rfl⟩ := mem_maskFamily.mp hm
  have a := (Bool.and_eq_true_iff.mp (List.all_eq_true.mp forallM k kms)).2
  exact (of_decide_eq_true (List.all_eq_true.mp a j jms)).resolve_left
    (fun e => ne (congrArg line e))

def mkRepresentative (ms : List Nat) (h : quadMasksValid ms = true)
    (w : ∀ T : Line, T.card = 3 → (∀ L ∈ maskFamily ms, (T ∩ L).card ≤ 1) →
      EFL13Completion.Colorable (completion (insert T (maskFamily ms)))) : QuadRepresentative where
  family := maskFamily ms
  linear := quadMasks_linear h
  triples := by
    unfold TripleWitnesses
    rw [quadMasks_isQuad h]
    exact w
  nquads := by
    change (quads (maskFamily ms)).card = 8
    rw [quadMasks_isQuad h]
    exact of_decide_eq_true (Bool.and_eq_true_iff.mp h).2

def hasQuadRepresentative (Q : Family) (rs : List QuadRepresentative) : Prop :=
  ∃ R ∈ rs, ∃ l : Label ≃ ↥(quads Q), ∃ r : Label ≃ ↥(quads R.family),
    dualBlocks l = dualBlocks r

theorem color_of_quad_catalogue {Q : Family} {rs : List QuadRepresentative}
    (rk : kindsWithTriple Q) (lin : Linear Q) (t1 : count Q 3 = 1)
    (known : hasQuadRepresentative Q rs) : EFL13Completion.Colorable Q := by
  obtain ⟨R,_,l,r,d⟩ := known
  exact color_of_quad_representative rk lin R.linear t1 l r d R.triples

end EFLShortEight
