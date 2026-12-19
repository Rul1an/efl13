module
public import EFL13.M33Three.QuadSixCycleGraphPerm
@[expose] public section

namespace EFL13M33Three.SixCycles.GraphBook
open EFL13M33Stars Finset

abbrev EdgeFamily := Finset (Finset (Fin 6))
namespace EflAux0012
abbrev Slot := (Nat × Nat) × Nat
def bits (p : Slot) := mask p.1.1 ||| mask p.1.2
def selected (F : EdgeFamily) := pairs.zipIdx.filter (fun t => vertices (bits t) ∈ F)
def combine (xs : List Slot) := xs.foldr (fun t acc => mask t.2 ||| acc) 0
end EflAux0012
open EflAux0012 (Slot bits selected combine)
def encode (F : EdgeFamily) := combine (selected F) % 2^15

private theorem bit_combine (xs : List Slot) (i : Nat) :
    (combine xs).testBit i = true ↔ ∃ t ∈ xs, t.2 = i := by
  induction xs with
  | nil => simp [combine]
  | cons a xs ih =>
    change (mask a.2 ||| combine xs).testBit i = true ↔ _
    simp [Nat.testBit_or,mask,Nat.shiftLeft_eq,Nat.testBit_two_pow,ih]

private theorem at_slot {F : EdgeFamily} {t : Slot} (ht : t ∈ pairs.zipIdx) :
    (encode F).testBit t.2 = true ↔ vertices (bits t) ∈ F := by
  have bound : t.2 < 15 := (List.mem_zipIdx' ht).1
  simp only [encode,Nat.testBit_mod_two_pow,decide_eq_true bound,Bool.true_and,bit_combine]
  constructor
  · rintro ⟨s,hs,eq⟩
    obtain ⟨mem,chosen⟩ := List.mem_filter.mp hs
    have i := List.mem_zipIdx_iff_getElem?.mp ht
    have j := List.mem_zipIdx_iff_getElem?.mp mem
    rw [eq,i] at j
    have same : s = t := Prod.ext (Option.some.inj j).symm eq
    exact of_decide_eq_true (same ▸ chosen)
  · intro h
    exact ⟨t,List.mem_filter.mpr ⟨ht,decide_eq_true h⟩,rfl⟩

private theorem in_edges (F : EdgeFamily) : edges (encode F) = (selected F).map bits := by
  unfold edges selected
  congr 1
  apply List.filter_congr
  intro t ht
  exact Bool.eq_iff_iff.mpr ((at_slot ht).trans decide_eq_true_iff.symm)

private theorem all_pairs : ∀ E : Finset (Fin 6), E.card = 2 →
    E ∈ (pairs.zipIdx.map (fun t => vertices (bits t))) := by decide +kernel

theorem decode_encode (F : EdgeFamily) (pairsOnly : ∀ E ∈ F, E.card = 2) :
    graph (encode F) = F := by
  ext E
  simp only [graph,mem_image,List.mem_toFinset,in_edges,List.mem_map]
  constructor
  · rintro ⟨_,⟨t,ht,rfl⟩,rfl⟩
    exact of_decide_eq_true (List.mem_filter.mp ht).2
  · intro h
    obtain ⟨t,ht,eq⟩ := List.mem_map.mp (all_pairs E (pairsOnly E h))
    exact ⟨_,⟨t,List.mem_filter.mpr ⟨ht,decide_eq_true (eq ▸ h)⟩,rfl⟩,eq⟩

private theorem decoded_nodup (F : EdgeFamily) : ((edges (encode F)).map vertices).Nodup := by
  rw [in_edges,List.map_map]
  apply List.Sublist.nodup ((List.filter_sublist ..).map _)
  exact (by decide +kernel : (pairs.zipIdx.map (vertices ∘ bits)).Nodup)

private theorem incidence (F : EdgeFamily) (pairsOnly : ∀ E ∈ F, E.card = 2) (x : Fin 6) :
    (edges (encode F)).countP (fun e => e.testBit x.val) = (F.filter (x ∈ ·)).card := by
  let L := (edges (encode F)).map vertices
  have eq : L.toFinset = F := by
    rw [← decode_encode F pairsOnly]
    ext E
    simp [L,graph]
  have p (e : Nat) : decide (x ∈ vertices e) = e.testBit x.val := by simp [vertices]
  have h : L.countP (fun e => x ∈ e) = (edges (encode F)).countP (fun e => e.testBit x.val) := by
    simp [L,List.countP_map,Function.comp_def,p]
  rw [← h,List.countP_eq_length_filter,← eq]
  have nodup := (decoded_nodup F).filter (fun e => decide (x ∈ e))
  rw [← List.toFinset_card_of_nodup nodup]
  congr 1
  ext E
  simp [L]

/-- All simple graphs of degrees zero or two on an arbitrary six-point labelling are covered. -/
theorem normalize_family (F : EdgeFamily) (pairsOnly : ∀ E ∈ F, E.card = 2)
    (degrees : ∀ x : Fin 6, (F.filter (x ∈ ·)).card = 0 ∨ (F.filter (x ∈ ·)).card = 2) :
    ∃ t ∈ normal, ∃ σ : Equiv.Perm (Fin 6), F.image (fun E => E.map σ.toEmbedding) = graph t := by
  have v : valid (encode F) = true := by
    apply List.all_eq_true.mpr
    intro x hx
    let i : Fin 6 := ⟨x,List.mem_range.mp hx⟩
    have d := incidence F pairsOnly i
    change ((edges (encode F)).countP (fun e => e.testBit i.val) == 0 ||
      (edges (encode F)).countP (fun e => e.testBit i.val) == 2) = true
    rw [d]
    rcases degrees i with h | h <;> simp [h]
  have small : encode F < 32768 := Nat.mod_lt _ (by decide : 0 < 2^15)
  simpa only [decode_encode F pairsOnly] using graph_permutation small v

end EFL13M33Three.SixCycles.GraphBook
