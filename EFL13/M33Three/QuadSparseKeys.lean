module
public import EFL13.M33Three.QuadSparseData
@[expose] public section

namespace EFLTwoQuadTypes.Sparse
open EFL13Geometry EFL13M33Three EFL13M33Stars EFLPairDerivation ClaudeM36 StarIso MaskStars

def weight (c : Counts) := c.oo+c.oa+c.ob+c.oi+c.ab+c.ab
def targets (k : Nat) := representatives.filter (fun r => decide (k ≤ weight (signature 15 120 7 r)))

set_option maxHeartbeats 0
set_option maxRecDepth 8192
private theorem actual : roots.map (signature 15 120 7) = keys := by decide +kernel
private theorem finite_keys : ∀ (u : Fin 3) (a b : Fin 4) (i : Fin 2) (x : Fin 4),
    2*u.val+a.val+b.val+i.val ≤ 5 → a.val+x.val ≤ 3 → b.val+x.val ≤ 3 →
    u.val+a.val+b.val+i.val+x.val ≤ 3 → 2 ≤ u.val+a.val+b.val+i.val+x.val+x.val →
    Counts.mk u a b i x ∈ keys := by decide +kernel

theorem member {c : Counts} (o : 2*c.oo+c.oa+c.ob+c.oi ≤ 5) (a : c.oa+c.ab ≤ 3)
    (b : c.ob+c.ab ≤ 3) (i : c.oi ≤ 1) (low : c.oo+c.oa+c.ob+c.oi+c.ab ≤ 3)
    (eligible : 2 ≤ weight c) : ∃ r ∈ roots, signature 15 120 7 r = c := by
  apply List.mem_map.mp
  rw [actual]
  cases c with
  | mk u j v g x =>
    change 2*u+j+v+g ≤ 5 at o
    change j+x ≤ 3 at a
    change v+x ≤ 3 at b
    change g ≤ 1 at i
    exact finite_keys ⟨u,by omega⟩ ⟨j,by omega⟩ ⟨v,by omega⟩ ⟨g,by omega⟩ ⟨x,by omega⟩ o a b low eligible

private theorem tested : roots.all (fun r => apart (ends 7 r) &&
    StarSignature.check 15 120 7 r && (r == coreMasks 15 120 7 r)) = true := by decide +kernel

theorem geometry {r : List Nat} (hr : r ∈ roots) :
    Star (starOf (decoded r) 7) ∧ Actual.rootEqualities 15 120 7 r := by
  have h := List.all_eq_true.mp tested r hr
  simp only [Bool.and_eq_true,beq_iff_eq] at h
  have star := physical_star (p := 7) (r := r) h.1.1
  exact ⟨star,StarSignature.bridge star h.1.1 h.1.2,(congrArg decoded h.2).trans (decode_core ..)⟩

private theorem orbit_table : roots.all (fun r => representatives.contains r ||
    swaps.any (fun m => r == m.1 && representatives.contains m.2.1 &&
      weight (signature 15 120 7 r) == weight (signature 15 120 7 m.2.1) &&
      moved m.2.2 r m.2.1)) = true := by decide +kernel

theorem colour {k r} (hr : r ∈ roots) (w : k ≤ weight (signature 15 120 7 r))
    (col : ∀ s ∈ targets k, CoreSol (decoded s)) : CoreSol (decoded r) := by
  have h := List.all_eq_true.mp orbit_table r hr
  rcases Bool.or_eq_true_iff.mp h with orig | map
  · exact col r (List.mem_filter.mpr ⟨List.contains_iff_mem.mp orig,decide_eq_true w⟩)
  · obtain ⟨m,_,ok⟩ := List.any_eq_true.mp map
    simp only [Bool.and_eq_true,beq_iff_eq] at ok
    apply colour_of_mask_permutation ok.2
    exact col _ (List.mem_filter.mpr ⟨List.contains_iff_mem.mp ok.1.1.2,decide_eq_true (ok.1.2 ▸ w)⟩)

theorem sizes : (targets 2).length = 30 ∧ (targets 3).length = 23 ∧ (targets 4).length = 11 ∧
    (targets 5).length = 4 ∧ representatives.Nodup := by decide +kernel

end EFLTwoQuadTypes.Sparse
