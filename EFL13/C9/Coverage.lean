module
public import EFL13.C9.Batch0
public import EFL13.C9.Batch1
@[expose] public section

namespace EFL13C9
open EFL13Completion

private theorem close_front {a b c : EFL13C9.Row}
    {groups : List (EFL13C9.Row × List Cert)}
    (cover : (candidateRows 1).all (fun b => groups.any (fun g => decide (g.1 = b))) = true)
    (sound : List.Forall (fun g => shardCheck a g.1 g.2 = true) groups)
    (hb : b ∈ candidateRows 1) (hc : c ∈ lastRows a b) :
    Colorable (geometry (a,b,c)) := by
  obtain ⟨g, hg, he⟩ := List.any_eq_true.mp (List.all_eq_true.mp cover b hb)
  have hc' : c ∈ lastRows a g.1 := by rwa [of_decide_eq_true he]
  have result := shard_sound ((List.forall_iff_forall_mem.mp sound) g hg) hc'
  rwa [of_decide_eq_true he] at result

/-- Every assignment meeting the intrinsic normalized c9-domain
constraints gives an exact-family colouring from the existing 14 records. -/
theorem normalized_c9_colorable {k : Key} (h : Domain k) : Colorable (geometry k) := by
  rcases k with ⟨a,b,c⟩
  rcases h with ⟨ha, _, hb, hc, hcol, hused⟩
  have hb' := mem_candidates.mpr hb
  have hc' := mem_lastRows.mpr ⟨hc, hcol, hused⟩
  simp only [front, List.mem_cons, List.not_mem_nil, or_false] at ha
  rcases ha with rfl | rfl
  · exact close_front groups0_coverage groups0_sound hb' hc'
  · exact close_front groups1_coverage groups1_sound hb' hc'


end EFL13C9
