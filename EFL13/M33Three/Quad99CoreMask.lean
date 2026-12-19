module
public import EFL13.M33Three.Quad99MaskBridge
public import ClaudeM36.RootDefs
@[expose] public section

namespace EFLTwoQuadTypes.MaskStars
open EFL13Geometry EFL13M33Stars EFL13RankSixCatalogue ClaudeM36 Finset

def coreMasks (a b : Nat) (p : Fin 13) (r : List Nat) : List Nat :=
  let xs := ends p.val r
  [a,b] ++ xs.map (fun m => 2^p.val ||| m) ++
    ((List.finRange 13).filter (fun x => x != p && xs.all (fun m => !m.testBit x.val))).map
      (fun x => 2^p.val ||| 2^x.val)

theorem mem_dec {s : List Nat} {L : Line} : L ∈ decoded s ↔ ∃ m ∈ s, line m = L := by
  simp [decoded]

private theorem add_point (p : Fin 13) (m : Nat) : line (2^p.val ||| m) = insert p (line m) := by
  ext x
  simp only [mem_line,Nat.testBit_or,Nat.testBit_two_pow,Bool.or_eq_true,decide_eq_true_eq,mem_insert]
  grind

private theorem single (p : Fin 13) : line (2^p.val) = {p} := by
  ext x
  simp only [mem_line,Nat.testBit_two_pow,decide_eq_true_eq,mem_singleton]
  grind

private theorem free (x : Fin 13) (s : List Nat) :
    s.all (fun m => !m.testBit x.val) = true ↔ ∀ e ∈ decoded s, x ∉ e := by
  simp [decoded, List.all_eq_true, mem_line]

theorem decode_core (a b : Nat) (p : Fin 13) (r : List Nat) :
    decoded (coreMasks a b p r) = coreOf (line a) (line b) p (starOf (decoded r) p) := by
  rw [← decode_ends]
  ext L
  simp only [coreMasks,mem_dec,List.mem_append,List.mem_cons,List.mem_nil_iff,or_false,List.mem_map,
    List.mem_filter,List.mem_finRange,true_and,Bool.and_eq_true,
    bne_iff_ne,free,coreOf,mem_union,mem_insert,mem_singleton,
    mem_image,mem_filter,mem_univ,true_and]
  constructor
  · rintro ⟨m,hm,eq⟩
    rcases hm with ((rfl | rfl) | ⟨n,hn,rfl⟩) | ⟨x,⟨hx,hf⟩,rfl⟩
    · exact Or.inl (Or.inl (Or.inl eq.symm))
    · exact Or.inl (Or.inl (Or.inr eq.symm))
    · exact Or.inl (Or.inr ⟨line n,⟨n,hn,rfl⟩,(add_point p n).symm.trans eq⟩)
    · exact Or.inr ⟨x,⟨hx,hf⟩,by simpa only [add_point,single] using eq⟩
  · rintro ((h | h) | ⟨x,⟨hx,hf⟩,hxL⟩)
    · rcases h with rfl | rfl
      · exact ⟨a,Or.inl (Or.inl (Or.inl rfl)),rfl⟩
      · exact ⟨b,Or.inl (Or.inl (Or.inr rfl)),rfl⟩
    · obtain ⟨e,he,eq⟩ := h
      obtain ⟨n,hn,rfl⟩ := he
      exact ⟨_,Or.inl (Or.inr ⟨n,hn,rfl⟩),(add_point p n).trans eq⟩
    · exact ⟨_,Or.inr ⟨x,⟨hx,hf⟩,rfl⟩, by simpa only [add_point,single] using hxL⟩

def sameMasks (r s : List Nat) : Bool := r.all s.contains && s.all r.contains
private theorem same_decoded {r s : List Nat} (h : sameMasks r s = true) : decoded r = decoded s := by
  obtain ⟨f,g⟩ := Bool.and_eq_true_iff.mp h
  have eq : r.toFinset = s.toFinset := by
    ext x
    simp only [List.mem_toFinset]
    exact ⟨fun h => List.contains_iff_mem.mp (List.all_eq_true.mp f x h),
      fun h => List.contains_iff_mem.mp (List.all_eq_true.mp g x h)⟩
  exact congrArg (fun t : Finset Nat => t.image line) eq
theorem stored0 : roots0.all (fun r => sameMasks r (coreMasks 15 240 8 r)) = true := by decide +kernel
theorem stored1 : roots1.all (fun r => sameMasks r (coreMasks 15 120 7 r)) = true := by decide +kernel
theorem core0 (r) (hr : r ∈ roots0) : decoded r = coreOf (line 15) (line 240) 8 (starOf (decoded r) 8) :=
  (same_decoded (List.all_eq_true.mp stored0 r hr)).trans (decode_core ..)
theorem core1 (r) (hr : r ∈ roots1) : decoded r = coreOf (line 15) (line 120) 7 (starOf (decoded r) 7) :=
  (same_decoded (List.all_eq_true.mp stored1 r hr)).trans (decode_core ..)
end EFLTwoQuadTypes.MaskStars
