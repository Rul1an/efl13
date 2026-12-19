module
public import EFL13.M33Three.PairDerivation
public import EFL13.M33Three.PaintedSound
public import EFL13.M33Three.PivotMap
@[expose] public section

namespace EFLPairDerivation
open EFL13M33Three EFL13M33Stars EFL13RankSixCatalogue EFL13Geometry EFL13Completion Finset EFLMask

private theorem bit_at (L : Line) (x : Fin 13) : (EFLMask.mask L).testBit x.val = true ↔ x ∈ L := by
  rw [EFLMask.testBit_mask]
  constructor
  · intro hm
    obtain ⟨a,ha,eq⟩ := Finset.mem_map.mp hm
    exact Fin.ext eq ▸ ha
  · intro hx
    exact Finset.mem_map.mpr ⟨x,hx,rfl⟩

private theorem decode_real (L : Line) : line (EFLMask.mask L) = L := by
  ext x
  exact mem_line.trans (bit_at L x)

private theorem encode_bounded {m : Nat} (small : m < 8192) : EFLMask.mask (line m) = m := by
  apply Nat.eq_of_testBit_eq
  intro i
  by_cases hi : i < 13
  · have eq := (bit_at (line m) ⟨i,hi⟩).trans mem_line
    exact Bool.eq_iff_iff.mpr eq
  · have high : m < 2^i := lt_of_lt_of_le small (Nat.pow_le_pow_right (by decide : 0 < 2) (by omega : 13 ≤ i))
    rw [Nat.testBit_lt_two_pow high]
    apply Bool.eq_false_iff.mpr
    intro bit
    rw [EFLMask.testBit_mask] at bit
    obtain ⟨x,_,eq⟩ := Finset.mem_map.mp bit
    change x.val = i at eq
    exact hi (eq ▸ x.isLt)

private theorem decode_mem {L : Line} {ms : List Nat} :
    L ∈ decoded ms ↔ ∃ m ∈ ms, line m = L := by simp [decoded]

private theorem decoded_masks {ms : List Nat} (small : bounded ms = true) :
    (decoded ms).image EFLMask.mask = ms.toFinset := by
  have inv (m) (hm : m ∈ ms) := encode_bounded (of_decide_eq_true (List.all_eq_true.mp small m hm))
  ext a
  constructor
  · rintro h
    obtain ⟨L,hL,rfl⟩ := mem_image.mp h
    obtain ⟨m,hm,rfl⟩ := decode_mem.mp hL
    simpa [inv m hm] using (List.mem_toFinset.mpr hm)
  · intro h
    have hm := List.mem_toFinset.mp h
    exact mem_image.mpr ⟨line a,decode_mem.mpr ⟨_,hm,rfl⟩,inv a hm⟩

private theorem renamed {src dst w} (ok : moved w src dst = true) (sol : CoreSol (decoded dst)) :
    CoreSol (decoded src) := by
  simp only [moved,Bool.and_eq_true,beq_iff_eq] at ok
  obtain ⟨⟨full,fw⟩,bw⟩ := ok
  obtain ⟨e,he⟩ := permutation_of_full w full
  apply core_orbit e _ sol
  ext L
  constructor
  · intro hl
    obtain ⟨S,hS,rfl⟩ := mem_image.mp hl
    obtain ⟨n,hn,rfl⟩ := decode_mem.mp hS
    exact decode_mem.mpr ⟨_,List.contains_iff_mem.mp (List.all_eq_true.mp fw _ (List.mem_map.mpr ⟨n,hn,rfl⟩)),(he n).symm⟩
  · intro hl
    obtain ⟨n,hn,rfl⟩ := decode_mem.mp hl
    obtain ⟨k,hk,eq⟩ := List.mem_map.mp (List.contains_iff_mem.mp (List.all_eq_true.mp bw _ hn))
    exact mem_image.mpr ⟨line k,decode_mem.mpr ⟨k,hk,rfl⟩,(he k).trans (congrArg line eq)⟩

private theorem split {ms x y ls} (ok : branches ms x y ls = true)
    (each : ∀ a ∈ ls, CoreSol (decoded (a::ms))) : CoreSol (decoded ms) := by
  simp only [branches,Bool.and_eq_true,decide_eq_true_eq] at ok
  obtain ⟨⟨⟨hx,hy,ne⟩,small⟩,opts⟩ := ok
  apply coreSol_of_covers
  intro Q lin cov sz required long
  obtain ⟨L,hL,lx,ly⟩ := cov ⟨x,hx⟩ ⟨y,hy⟩ (fun e => ne (congrArg Fin.val e))
  let a := EFLMask.mask L
  have ax : a.testBit x = true := (bit_at L ⟨x,hx⟩).mpr lx
  have ay : a.testBit y = true := (bit_at L ⟨y,hy⟩).mpr ly
  have available : a ∈ ms ++ EFLTree.shortMasks 13 := by
    by_cases large : 4 ≤ L.card
    · obtain ⟨m,hm,eq⟩ := decode_mem.mp (long L hL large)
      have norm := encode_bounded (of_decide_eq_true (List.all_eq_true.mp small m hm))
      have em : a = m := (congrArg EFLMask.mask eq.symm).trans norm
      exact List.mem_append_left _ (em ▸ hm)
    · have lo := sz L hL
      exact List.mem_append_right _ (EFLTree.mem_shortMasks (EFLFastCheck.short_of_card L (by omega)))
  have fit : (ms.all fun m => EFLPaintedLeaf.keep m a) = true := by
    apply List.all_eq_true.mpr
    intro m hm
    have lm := required (decode_mem.mpr ⟨m,hm,rfl⟩)
    have norm := encode_bounded (of_decide_eq_true (List.all_eq_true.mp small m hm))
    have ha : encoded Q a := ⟨L,hL,rfl⟩
    have fm : encoded Q m := ⟨line m,lm,norm⟩
    by_cases eq : m=a
    · simp [EFLPaintedLeaf.keep,eq]
    · change EFLFastCheck.fkeep m a = true
      unfold EFLFastCheck.fkeep
      by_contra bad
      simp only [Bool.or_eq_true,beq_iff_eq,decide_eq_true_eq,not_or,not_le] at bad
      obtain ⟨⟨_,two⟩,bound⟩ := bad
      have ov := EFLFastCheck.two_of_bits (x := a) bound (by rw [Nat.and_comm a m]; exact two)
      rw [EFLFastCheck.overlap_comm] at ov
      have := encoded_linear lin m a fm ha eq
      omega
  have h := List.all_eq_true.mp opts a available
  have mem : a ∈ ls := by simpa [ax,ay,fit] using h
  have cons : decoded (a::ms) = insert L (decoded ms) := by simp [decoded,a,decode_real]
  have sol := each a mem
  rw [cons] at sol
  exact sol Q lin sz (insert_subset hL required) (fun A hA big => mem_insert_of_mem (long A hA big))

theorem sound {ms} (h : Done ms) : CoreSol (decoded ms) := by
  induction h with
  | leaf small cert => exact of_painted (decoded_masks small) cert
  | rename w ok _ ih => exact renamed ok ih
  | branch x y ls ok _ ih => exact split ok ih

end EFLPairDerivation
