module
public import EFL13.Outer8.FreeEnvelope
@[expose] public section
namespace EFLFreeBox
open EFLOuter8 Finset EFLMask EFLRestColours EFLK8ColourScan EFL13Completion
def boxTest (except : Nat) (s : List Nat) (past : History) (v : Nat) :=
  let boxes := (EFLFreeBox.superLines except s past).map mask
  scan (boxes.zip (colours boxes v)) 0
theorem box_col {except : Nat} {s : List Nat} {past : History} {v : Nat} (ok : EFLFreeBox.boxTest except s past v = true) :
    Colorable (EFLFreeBox.superLines except s past).toFinset := by
  let bs := (EFLFreeBox.superLines except s past).map mask
  have col := rawSound bs (colours bs v) (length_colours ..) (ok_of_scan _ ok)
  simpa [bs,rawFamily,List.map_map,Function.comp_def] using col

def CoverNode (except : Nat) (s remaining : List Nat) (hi : Nat) (past : History) := ∀ k : Nat → Digit,
  EFLFreeBox.Legal except s k → Fits past k → Restricted hi (remaining.map k) →
    LL.Space (rawFamily (lineMasks s (pack s k))) → Colorable (rawFamily (lineMasks s (pack s k)))

theorem stop {except : Nat} {s rest : List Nat} {hi : Nat} {past : History} (bound : ∀ m ∈ s, m < 256)
    (sizes : ∀ m ∈ s, 2 ≤ (decode 8 m).card) (seen : ∀ e ∈ past, e.1 ∈ s)
    (v : Nat) (ok : EFLFreeBox.boxTest except s past v = true) : EFLFreeBox.CoverNode except s rest hi past := by
  intro k legal fits _ g
  apply color_of_enlarged g _ (EFLFreeBox.box_col ok)
  intro L hl
  rcases (raw_cases s bound k L).mp hl with rfl | ⟨m,hm,rfl⟩ | ⟨a,x,free,rfl⟩
  · exact ⟨base,List.mem_toFinset.mpr (List.mem_cons_self ..),Subset.rfl,rfl,fun _ => rfl⟩
  · refine ⟨EFLFreeBox.superLine except past m,List.mem_toFinset.mpr (List.mem_cons_of_mem _ (List.mem_append_left _ (List.mem_map.mpr ⟨m,hm,rfl⟩))),
      EFLFreeBox.inside_super legal seen fits hm,(EFLFreeBox.super_cut ..).trans (cut_lifted ..).symm,?_⟩
    rw [cut_lifted];intro bad;have := sizes m hm;omega
  · refine ⟨cross a x,?_,Subset.rfl,rfl,fun _ => rfl⟩
    apply List.mem_toFinset.mpr
    apply List.mem_cons_of_mem
    apply List.mem_append_right
    apply List.mem_flatMap.mpr
    refine ⟨a,List.mem_finRange _,List.mem_map.mpr ⟨x,List.mem_filter.mpr ⟨List.mem_finRange _,free_past seen fits a x free⟩,rfl⟩⟩

def next (except m top : Nat) (past : History) :=
  (if m ≠ except ∧ 3 ≤ (decode 8 m).card then [0] else List.range (min 6 (top+2))).filter (fun d => compatible m d past)

theorem node_split {except : Nat} {s ms : List Nat} (m hi : Nat) (past : History) (ds : List Nat)
    (hm : m ∈ s) (seen : ∀ e ∈ past, e.1 ∈ s ∧ e.1 ≠ m) (eq : EFLFreeBox.next except m hi past = ds)
    (all : everyDigit (fun d => EFLFreeBox.CoverNode except s ms (max hi d) ((m,d)::past)) ds) :
    EFLFreeBox.CoverNode except s (m::ms) hi past := by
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
  have mem : (k m).val ∈ EFLFreeBox.next except m hi past := by
    apply List.mem_filter.mpr
    refine ⟨?_,correct⟩
    split
    next big => simp [legal.1 m hm big.1 big.2]
    next => exact List.mem_range.mpr (lt_min (k m).isLt (by omega))
  apply everyDigit_mem ds all _ (eq ▸ mem) k legal _ tail g
  intro e he
  rcases List.mem_cons.mp he with rfl | h
  · rfl
  · exact fits e h
end EFLFreeBox
