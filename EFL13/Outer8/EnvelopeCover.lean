module
public import EFL13.Outer8.Envelope
public import EFL13.Outer8.Branch
@[expose] public section
namespace EFLOuter8
open Finset EFLMask EFLRestColours EFLK8ColourScan EFL13Completion
def boxTest (s : List Nat) (past : History) (v : Nat) :=
  let boxes := (superLines s past).map mask
  scan (boxes.zip (colours boxes v)) 0
theorem box_col {s : List Nat} {past : History} {v : Nat} (ok : boxTest s past v = true) :
    Colorable (superLines s past).toFinset := by
  let bs := (superLines s past).map mask
  have col := rawSound bs (colours bs v) (length_colours ..) (ok_of_scan _ ok)
  simpa [bs,rawFamily,List.map_map,Function.comp_def] using col

def CoverNode (s remaining : List Nat) (hi : Nat) (past : History) := ∀ k : Nat → Digit,
  Legal s k → Fits past k → Restricted hi (remaining.map k) →
    LL.Space (rawFamily (lineMasks s (pack s k))) → Colorable (rawFamily (lineMasks s (pack s k)))

theorem stop {s rest : List Nat} {hi : Nat} {past : History} (bound : ∀ m ∈ s, m < 256)
    (sizes : ∀ m ∈ s, 2 ≤ (decode 8 m).card) (seen : ∀ e ∈ past, e.1 ∈ s)
    (v : Nat) (ok : boxTest s past v = true) : CoverNode s rest hi past := by
  intro k legal fits _ g
  apply color_of_enlarged g _ (box_col ok)
  intro L hl
  rcases (raw_cases s bound k L).mp hl with rfl | ⟨m,hm,rfl⟩ | ⟨a,x,free,rfl⟩
  · exact ⟨base,List.mem_toFinset.mpr (List.mem_cons_self ..),Subset.rfl,rfl,fun _ => rfl⟩
  · refine ⟨superLine past m,List.mem_toFinset.mpr (List.mem_cons_of_mem _ (List.mem_append_left _ (List.mem_map.mpr ⟨m,hm,rfl⟩))),
      inside_super legal seen fits hm,(super_cut ..).trans (cut_lifted ..).symm,?_⟩
    rw [cut_lifted];intro bad;have := sizes m hm;omega
  · refine ⟨cross a x,?_,Subset.rfl,rfl,fun _ => rfl⟩
    apply List.mem_toFinset.mpr
    apply List.mem_cons_of_mem
    apply List.mem_append_right
    apply List.mem_flatMap.mpr
    refine ⟨a,List.mem_finRange _,List.mem_map.mpr ⟨x,List.mem_filter.mpr ⟨List.mem_finRange _,free_past seen fits a x free⟩,rfl⟩⟩

theorem node_split {s ms : List Nat} (m hi : Nat) (past : History) (ds : List Nat)
    (hm : m ∈ s) (seen : ∀ e ∈ past, e.1 ∈ s ∧ e.1 ≠ m) (eq : nextDigits m hi past = ds)
    (all : everyDigit (fun d => CoverNode s ms (max hi d) ((m,d)::past)) ds) :
    CoverNode s (m::ms) hi past := by
  intro k legal fits valid g
  obtain ⟨step,tail⟩ := valid
  have correct : compatible m (k m).val past = true := by
    apply List.all_eq_true.mpr
    intro e he
    have old := fits e he
    by_cases zero : k m = 0
    · simp [zero]
    by_cases same : k m = k e.1
    · simp [legal.2 m hm e.1 (seen e he).1 (seen e he).2.symm zero same]
    · have diff : (k m).val ≠ e.2 := fun h => same (Fin.ext (h.trans old.symm))
      simp [diff]
  have mem : (k m).val ∈ nextDigits m hi past := by
    apply List.mem_filter.mpr
    refine ⟨?_,correct⟩
    split
    next big => simp [legal.1 m hm big]
    next => exact List.mem_range.mpr (lt_min (k m).isLt (by omega))
  apply everyDigit_mem ds all _ (eq ▸ mem) k legal _ tail g
  intro e he
  rcases List.mem_cons.mp he with rfl | h
  · rfl
  · exact fits e h
end EFLOuter8
