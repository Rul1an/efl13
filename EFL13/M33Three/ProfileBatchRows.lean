module
public import EFL13.M33Three.ProfileTwoAdvance
@[expose] public section
namespace Erdos19.CutBatch
open EFLNextDec10 EFL13Geometry EFL13Completion Finset
set_option maxRecDepth 8192
set_option maxHeartbeats 1500000
def base : List TwoCut.Row := [(33, 14, 18, 0, 1), (33, 15, 15, 3, 0), (35, 15, 19, 1, 0), (35, 17, 17, 0, 1), (35, 18, 14, 3, 0), (37, 18, 18, 1, 0), (37, 20, 16, 0, 1), (37, 21, 13, 3, 0), (38, 18, 20, 0, 0), (39, 21, 17, 1, 0), (39, 23, 15, 0, 1), (39, 24, 12, 3, 0), (40, 21, 19, 0, 0), (41, 24, 16, 1, 0), (41, 26, 14, 0, 1), (41, 27, 11, 3, 0), (42, 24, 18, 0, 0), (43, 27, 15, 1, 0), (43, 29, 13, 0, 1), (43, 30, 10, 3, 0), (44, 27, 17, 0, 0), (45, 30, 14, 1, 0), (45, 32, 12, 0, 1), (45, 33, 9, 3, 0), (46, 30, 16, 0, 0), (47, 33, 13, 1, 0), (47, 35, 11, 0, 1), (47, 36, 8, 3, 0), (48, 33, 15, 0, 0), (49, 36, 12, 1, 0), (49, 38, 10, 0, 1), (49, 39, 7, 3, 0), (50, 36, 14, 0, 0), (51, 39, 11, 1, 0), (51, 41, 9, 0, 1), (51, 42, 6, 3, 0), (52, 39, 13, 0, 0), (53, 42, 10, 1, 0), (53, 44, 8, 0, 1), (53, 45, 5, 3, 0), (54, 42, 12, 0, 0), (55, 45, 9, 1, 0), (56, 45, 11, 0, 0), (57, 48, 8, 1, 0)]
def extra : List TwoCut.Row := [(38, 21, 15, 2, 0), (40, 24, 14, 2, 0), (42, 27, 13, 2, 0), (44, 30, 12, 2, 0), (46, 33, 11, 2, 0), (48, 36, 10, 2, 0), (50, 39, 9, 2, 0), (52, 42, 8, 2, 0), (54, 45, 7, 2, 0), (56, 48, 6, 2, 0)]
def todo (n : Nat) := base ++ extra.filter (fun t => decide (n < t.1))
theorem base_ok : base.Nodup ∧ base.length = 44 ∧ todo 56 = base := by decide +kernel
theorem at44 : (TwoCut.rest 44 TwoCut.other).toFinset = (todo 44).toFinset ∧
    (todo 44).Nodup ∧ (todo 44).length = 50 := by
  refine ⟨?_, ?_, ?_⟩ <;> decide +kernel
theorem at48 : (TwoCut.rest 48 TwoCut.other).toFinset = (todo 48).toFinset ∧
    (todo 48).Nodup ∧ (todo 48).length = 48 := by
  refine ⟨?_, ?_, ?_⟩ <;> decide +kernel
theorem at50 : (TwoCut.rest 50 TwoCut.other).toFinset = (todo 50).toFinset ∧
    (todo 50).Nodup ∧ (todo 50).length = 47 := by
  refine ⟨?_, ?_, ?_⟩ <;> decide +kernel
theorem at52 : (TwoCut.rest 52 TwoCut.other).toFinset = (todo 52).toFinset ∧
    (todo 52).Nodup ∧ (todo 52).length = 46 := by
  refine ⟨?_, ?_, ?_⟩ <;> decide +kernel
theorem at54 : (TwoCut.rest 54 TwoCut.other).toFinset = (todo 54).toFinset ∧
    (todo 54).Nodup ∧ (todo 54).length = 45 := by
  refine ⟨?_, ?_, ?_⟩ <;> decide +kernel
theorem at56 : (TwoCut.rest 56 TwoCut.other).toFinset = (todo 56).toFinset ∧
    (todo 56).Nodup ∧ (todo 56).length = 44 := by
  refine ⟨?_, ?_, ?_⟩ <;> decide +kernel
theorem convert_cases {n : Nat} {A B C D E F : Family → Prop}
    (eq : (TwoCut.rest n TwoCut.other).toFinset = (todo n).toFinset)
    (h : TwoCut.Cases (todo n) A B C D E F) :
    TwoCut.Cases (TwoCut.rest n TwoCut.other) A B C D E F := by
  intro Q sz lin cov cap mem
  apply h Q sz lin cov cap
  exact List.mem_toFinset.mp (eq ▸ List.mem_toFinset.mpr mem : TwoCut.row Q ∈ (todo n).toFinset)
end Erdos19.CutBatch
