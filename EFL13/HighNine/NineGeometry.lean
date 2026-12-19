module
public import EFL13.HighNine.NineGround
public import EFL13.SixQuad.Normaal15
@[expose] public section

namespace EFLOuterNine
open Finset EFL13Geometry
open EFLOuter (mask bit_mask mask_injective)

def lower : Line := EFLLeeg15.ofMask 511
def quadA : Line := EFLLeeg15.ofMask 15
def quadB (meet : Bool) : Line := EFLLeeg15.ofMask (if meet then 113 else 240)
def anchors (meet : Bool) : List Nat := if meet then anchors1 else anchors0
def cands (meet : Bool) : List Nat := if meet then candidates1 else candidates0
def wits (meet : Bool) : List (Nat × Nat) := if meet then witnesses1 else witnesses0

theorem std (meet : Bool) :
    quadA.card = 4 ∧ (quadB meet).card = 4 ∧ lower.card = 9 ∧
    (quadA ∩ quadB meet).card = (if meet then 1 else 0) ∧ quadA ⊆ lower ∧ quadB meet ⊆ lower := by
  cases meet <;> decide

theorem lower_spec {x : Fin 13} : x ∈ lower ↔ x.val < 9 := by
  simp only [lower,EFLLeeg15.mem_ofMask, show (511 : Nat) = 2^9-1 by decide,
    Nat.testBit_two_pow_sub_one, decide_eq_true_eq]

theorem padded {S : Line} (small : S.card ≤ 9) :
    ∃ U : Line, S ⊆ U ∧ U.card = 9 := by
  let R := (univ : Line) \ S
  have hr : R.card = 13 - S.card := by
    rw [show R = univ \ S from rfl, card_sdiff_of_subset (subset_univ S),card_univ,Fintype.card_fin]
  obtain ⟨V, sub, hV⟩ := exists_subset_card_eq (s := R) (n := 9-S.card) (by omega)
  have dis : Disjoint S V := disjoint_left.mpr fun x hx hv => (mem_sdiff.mp (sub hv)).2 hx
  refine ⟨S ∪ V, subset_union_left, ?_⟩
  rw [card_union_of_disjoint dis,hV]
  omega

theorem anchor_normal {A B U : Line} (a : A.card = 4) (b : B.card = 4) (u : U.card = 9)
    (sa : A ⊆ U) (sb : B ⊆ U) (lin : (A ∩ B).card ≤ 1) :
    ∃ meet : Bool, ∃ e : Equiv.Perm (Fin 13),
      A.map e.toEmbedding = quadA ∧ B.map e.toEmbedding = quadB meet ∧ U.map e.toEmbedding = lower := by
  let meet := decide ((A ∩ B).card = 1)
  have mon : (A ∩ B).card = (if meet then 1 else 0) := by
    by_cases h : (A ∩ B).card = 1
    · simp [meet,h]
    · have h0 : (A ∩ B).card = 0 := by omega
      simp [meet,h0]
  have ⟨aa,bb,uu,int,aaU,bbU⟩ := std meet
  refine ⟨meet, EFLLeeg15.perm_of_numbers (a.trans aa.symm) (b.trans bb.symm) (u.trans uu.symm)
    (mon.trans int.symm) ?_ ?_ ?_⟩
  · rw [inter_eq_left.mpr sa,inter_eq_left.mpr aaU,a,aa]
  · rw [inter_eq_left.mpr sb,inter_eq_left.mpr bbU,b,bb]
  · rw [inter_eq_left.mpr ((inter_subset_left : A ∩ B ⊆ A).trans sa),
      inter_eq_left.mpr ((inter_subset_left : quadA ∩ quadB meet ⊆ quadA).trans aaU),mon,int]

private theorem clash {A L : Line} {x y : Fin 13} (ne : x ≠ y)
    (hx : x ∈ L) (hy : y ∈ L) (xa : x ∈ A) (ya : y ∈ A)
    (small : (L ∩ A).card ≤ 1) : False := by
  have sub : ({x,y} : Line) ⊆ L ∩ A :=
    insert_subset (mem_inter.mpr ⟨hx,xa⟩) (singleton_subset_iff.mpr (mem_inter.mpr ⟨hy,ya⟩))
  have b := card_le_card sub
  rw [card_pair ne] at b
  omega

theorem candidate_mem (meet : Bool) {L : Line} (l3 : L.card = 3)
    (sub : L ⊆ lower) (a : (L ∩ quadA).card ≤ 1) (b : (L ∩ quadB meet).card ≤ 1) :
    mask L ∈ cands meet := by
  have candidate : EFLOuter.gen (anchors meet) 9 3 511 = cands meet := by
    cases meet
    · exact candidate0
    · exact candidate1
  have standard : anchors meet = [mask quadA, mask (quadB meet)] := by
    cases meet <;> decide
  rw [← candidate, standard]
  have h := EFLOuter.gen_complete [mask quadA, mask (quadB meet)] 9 3 511
    (L.map Fin.valEmbedding) (by decide)
  rw [Finset.sum_map] at h
  apply h
  · intro j hj
    obtain ⟨x,hx,rfl⟩ := mem_map.mp hj
    exact lower_spec.mp (sub hx)
  · rwa [card_map]
  · intro j hj
    obtain ⟨x,hx,rfl⟩ := mem_map.mp hj
    exact EFLLeeg15.mem_ofMask.mp (sub hx)
  · intro j hj k hk ne
    obtain ⟨x,hx,rfl⟩ := mem_map.mp hj
    obtain ⟨y,hy,rfl⟩ := mem_map.mp hk
    by_contra hb
    have eq : (EFLOuter.adj [mask quadA, mask (quadB meet)] x.val).testBit y.val = true :=
      Bool.eq_true_of_not_eq_false hb
    obtain ⟨m,hm,xb,yb⟩ := (EFLOuter.testBit_adj _ _ _).mp eq
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hm
    have d : x ≠ y := fun e => ne (congrArg Fin.val e)
    rcases hm with rfl | rfl
    · exact clash d hx hy (bit_mask _ _ |>.mp xb) (bit_mask _ _ |>.mp yb) a
    · exact clash d hx hy (bit_mask _ _ |>.mp xb) (bit_mask _ _ |>.mp yb) b

theorem ofMask_mask (L : Line) : EFLLeeg15.ofMask (mask L) = L := by
  ext x
  exact EFLLeeg15.mem_ofMask.trans (bit_mask _ _)

theorem mask_ofMask {m : Nat} (small : m < 8192) : mask (EFLLeeg15.ofMask m) = m := by
  apply Nat.eq_of_testBit_eq
  intro i
  by_cases lo : i < 13
  · apply Bool.eq_iff_iff.mpr
    exact (bit_mask _ ⟨i,lo⟩).trans EFLLeeg15.mem_ofMask
  · have high : m < 2 ^ i := by
      exact small.trans_le (Nat.pow_le_pow_right (n := 2) (by decide) (by omega : 13 ≤ i))
    have absent : i ∉ (EFLLeeg15.ofMask m).map Fin.valEmbedding := by
      intro h
      obtain ⟨x, _, rfl⟩ := mem_map.mp h
      exact lo x.isLt
    have bit : (mask (EFLLeeg15.ofMask m)).testBit i = false :=
      Bool.eq_false_iff.mpr (fun h => absent ((EFLOuter.testBit_mask _ _).mp h))
    rw [bit, Nat.testBit_lt_two_pow high]

private theorem card_countBits (m : Nat) : (EFLLeeg15.ofMask m).card = NFKernel.countBits m := by
  let xs := (List.finRange 13).filter fun x => m.testBit x.val
  have hx : xs.toFinset = EFLLeeg15.ofMask m := by
    ext x
    simp [xs,EFLLeeg15.mem_ofMask]
  rw [← hx, List.toFinset_card_of_nodup (List.Nodup.filter _ (List.nodup_finRange _))]
  rfl

theorem pair_bridge (L M : Line) (lin : (L ∩ M).card ≤ 1) :
    NFKernel.pairMask 0 (mask L) (mask M) = true := by
  have eq : EFLLeeg15.ofMask (mask L &&& mask M) = L ∩ M := by
    ext x
    simp [EFLLeeg15.mem_ofMask,bit_mask]
  unfold NFKernel.pairMask
  apply decide_eq_true
  exact ⟨by rwa [← card_countBits,eq], Nat.zero_le _⟩

end EFLOuterNine
