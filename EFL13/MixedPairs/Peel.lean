module
public import EFL13.MixedPairs.Palette
public import EFL13.OneQuadSixPairs
public import EFL13.M34.Spokes
@[expose] public section

namespace EFLMixedPairs
open Finset EFL13Geometry EFLThreeFivesM25 EFLM34Overlap
abbrev Point := Fin 13

def touches (G : Family) (L : Line) := G.filter (fun N => (L ∩ N).Nonempty)

def peelOK (t : Point → Nat) (support : Line) : List Edge → Bool
  | [] => true
  | e::es => decide (t e.1 + t e.2 + ((line e ∩ support).Nonempty |> decide).toNat +
      (touches (family es) (line e)).card < 13) && peelOK t support es

private theorem touch_bound (T : Family) (e : Edge) : (touches T (line e)).card ≤ deg T e.1 + deg T e.2 := by
  apply (card_le_card (t := incident T e.1 ∪ incident T e.2) ?_).trans (card_union_le _ _)
  intro L l
  obtain ⟨l,⟨z,m⟩⟩ := mem_filter.mp l
  obtain ⟨inEdge,inL⟩ := mem_inter.mp m
  rcases mem_insert.mp inEdge with rfl | m
  · exact mem_union_left _ (mem_filter.mpr ⟨l,inL⟩)
  · obtain rfl := mem_singleton.mp m
    exact mem_union_right _ (mem_filter.mpr ⟨l,inL⟩)

private theorem touch_union (A B : Family) (L : Line) :
    (touches (A ∪ B) L).card ≤ (touches A L).card + (touches B L).card := by
  simpa only [touches,filter_union] using card_union_le (touches A L) (touches B L)

private theorem touch_support (s l : Line) :
    (touches {s} l).card = (decide (l ∩ s).Nonempty).toNat := by
  by_cases h : (l ∩ s).Nonempty
  · have eq : touches {s} l = {s} := by ext x; simp [touches]; rintro rfl; exact h
    simp [eq,h]
  · have eq : touches {s} l = ∅ := by apply eq_empty_iff_forall_notMem.mpr; intro x m; obtain ⟨m,hit⟩ := mem_filter.mp m; obtain rfl := mem_singleton.mp m; exact h hit
    simp [eq,h]

theorem peel_color (T : Family) (t : Point → Nat) (ub : ∀ x, deg T x ≤ t x) (s : Line)
    (base : EFLCritical.Colorable (T ∪ {s}) 13) (es : List Edge) (ok : peelOK t s es = true) :
    EFLCritical.Colorable ((T ∪ {s}) ∪ family es) 13 := by
  induction es with
  | nil => simpa [family] using base
  | cons e es ih =>
    obtain ⟨sz,tail⟩ := Bool.and_eq_true_iff.mp ok
    have grow : family (e::es) = insert (line e) (family es) := by simp [family]
    rw [grow,union_insert]
    apply EFLCritical.extend_of_few_neighbors (line e)
    · have h : EFLCritical.neighbors (insert (line e) ((T ∪ {s}) ∪ family es)) (line e) ⊆
          touches ((T ∪ {s}) ∪ family es) (line e) := by
        intro L l
        obtain ⟨m,hit⟩ := mem_filter.mp l
        obtain ⟨ne,m⟩ := mem_erase.mp m
        exact mem_filter.mpr ⟨(mem_insert.mp m).resolve_left ne,hit⟩
      have total := (card_le_card h).trans (touch_union _ _ _)
      have join := touch_union T {s} (line e)
      rw [touch_support] at join
      have both := touch_bound T e
      have l := ub e.1
      have r := ub e.2
      have b := of_decide_eq_true sz
      omega
    · exact EFLCritical.restrict (fun L l => (mem_insert.mp (mem_erase.mp l).2).resolve_left (mem_erase.mp l).1) (ih tail)

theorem split_support (Q T rest fixed : Family) (s : Line)
    (cover : ∀ L ∈ Q, L ∈ T ∨ L ∈ rest ∨ L ∈ fixed)
    (sub : ∀ L ∈ fixed, L ⊆ s) (ind : ∀ L ∈ fixed, ∀ M ∈ fixed, L ≠ M → Disjoint L M)
    (neS : ∀ L ∈ T ∪ rest, L ≠ s)
    (col : EFLCritical.Colorable ((T ∪ {s}) ∪ rest) 13) : EFL13Completion.Colorable Q := by
  classical
  obtain ⟨c,bnd,pr⟩ := col
  let f (L : Line) := if L ∈ fixed then s else L
  have mem (L) (l : L ∈ Q) : f L ∈ (T ∪ {s}) ∪ rest := by
    by_cases h : L ∈ fixed
    · simp [f,h]
    · rcases cover _ l with a | b | no
      · exact by simp [f,h,a]
      · exact by simp [f,h,b]
      · contradiction
  have incl (L) (l : L ∈ Q) : L ⊆ f L := by
    by_cases h : L ∈ fixed <;> simp [f,h,sub L] at *
  apply EFLM26OneQuad.to_completion
  refine ⟨fun L => c (f L),fun L l => bnd _ (mem L l),?_⟩
  intro L l M m ne hit
  apply pr _ (mem L l) _ (mem M m) _ (hit.mono (inter_subset_inter (incl L l) (incl M m)))
  have outsider (N) (n : N ∈ Q) (h : N ∉ fixed) : N ≠ s := by
    rcases cover N n with t | r | bad
    · exact neS N (mem_union_left _ t)
    · exact neS N (mem_union_right _ r)
    · contradiction
  by_cases lf : L ∈ fixed <;> by_cases mf : M ∈ fixed
  · exact False.elim (hit.ne_empty (disjoint_iff_inter_eq_empty.mp (ind _ lf _ mf ne)))
  · simpa [f,lf,mf] using (outsider M m mf).symm
  · simpa [f,lf,mf] using outsider L l lf
  · simpa [f,lf,mf] using ne
end EFLMixedPairs
