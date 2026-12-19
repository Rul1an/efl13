module
public import EFL13.M33Three.QuadSparseAudit
@[expose] public section

namespace EFLTwoQuadTypes.Balanced
open EFL13M33Three EFL13M33Stars EFLPairDerivation ClaudeM36 StarIso

def value (c : Counts) := 3 * Sparse.weight c - c.oo
def score (r : List Nat) := value (signature 15 120 7 r)
def high (t : Nat) := remaining36.filter (fun r => t ≤ score r)
def low (t : Nat) := Sparse.representatives.filter (fun r => t ≤ score r)

private def fallback : List (List Nat) := [roots1[36],roots1[39],roots1[48],roots1[58],roots1[59]]
private theorem already {r} (mem : r ∈ fallback) : CoreSol (decoded r) := by
  simp only [fallback,List.mem_cons,List.mem_nil_iff,or_false] at mem
  rcases mem with rfl | rfl | rfl | rfl | rfl
  · exact colour36
  · exact colour39
  · exact colour48
  · exact colour58
  · exact colour59

private def covered (sources destinations : List (List Nat)) (swaps : List (List Nat × List Nat × Nat)) :=
  sources.all (fun r => destinations.contains r || swaps.any (fun m => r == m.1 &&
      destinations.contains m.2.1 && decide (score r ≤ score m.2.1) && moved m.2.2 r m.2.1))
set_option maxHeartbeats 0 in
private theorem highMap : covered roots1 (remaining36 ++ fallback) swaps20 = true := by decide +kernel
set_option maxHeartbeats 0 in
private theorem lowMap : covered Sparse.roots Sparse.representatives Sparse.swaps = true := by decide +kernel

private theorem from_map {src dst maps r t} (ok : covered src dst maps = true)
    (hr : r ∈ src) (bound : t ≤ score r)
    (col : ∀ s ∈ dst, t ≤ score s → CoreSol (decoded s)) : CoreSol (decoded r) := by
  rcases Bool.or_eq_true_iff.mp (List.all_eq_true.mp ok _ hr) with direct | via
  · exact col r (List.contains_iff_mem.mp direct) bound
  · obtain ⟨m,_,h⟩ := List.any_eq_true.mp via
    simp only [Bool.and_eq_true,beq_iff_eq,decide_eq_true_eq] at h
    exact colour_of_mask_permutation h.2 (col _ (List.contains_iff_mem.mp h.1.1.2) (bound.trans h.1.2))

theorem high_colour {t r} (hr : r ∈ roots1) (bound : t ≤ score r)
    (col : ∀ s ∈ high t, CoreSol (decoded s)) : CoreSol (decoded r) := by
  apply from_map highMap hr bound
  intro s hs b
  rcases List.mem_append.mp hs with kept | known
  · exact col s (List.mem_filter.mpr ⟨kept,decide_eq_true b⟩)
  · exact already known

theorem low_colour {t r} (hr : r ∈ Sparse.roots) (bound : t ≤ score r)
    (col : ∀ s ∈ low t, CoreSol (decoded s)) : CoreSol (decoded r) :=
  from_map lowMap hr bound (fun s hs b => col s (List.mem_filter.mpr ⟨hs,decide_eq_true b⟩))

end EFLTwoQuadTypes.Balanced
