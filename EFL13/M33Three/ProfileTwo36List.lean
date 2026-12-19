module
public import EFL13.M33Three.ProfileAfterFiveFour
@[expose] public section
namespace EFLNextDec10
open EFL13Geometry EFL13Completion Finset
def afterTwo36 := withoutFiveFour.erase (36,18,16,2,0)
def PendingTwo36 (Q : Family) :=
  (Q.card,count Q 2,count Q 3,count Q 4,count Q 5) ∈ afterTwo36
namespace EflAux0008
def rows : List (Nat × Nat × Nat × Nat × Nat) := [
  (33, 14, 18, 0, 1),
  (33, 15, 15, 3, 0),
  (35, 15, 19, 1, 0),
  (35, 17, 17, 0, 1),
  (35, 18, 14, 3, 0),
  (37, 18, 18, 1, 0),
  (37, 20, 16, 0, 1),
  (37, 21, 13, 3, 0),
  (38, 18, 20, 0, 0),
  (38, 21, 15, 2, 0),
  (39, 21, 17, 1, 0),
  (39, 23, 15, 0, 1),
  (39, 24, 12, 3, 0),
  (40, 21, 19, 0, 0),
  (40, 24, 14, 2, 0),
  (41, 24, 16, 1, 0),
  (41, 26, 14, 0, 1),
  (41, 27, 11, 3, 0),
  (42, 24, 18, 0, 0),
  (42, 27, 13, 2, 0),
  (43, 27, 15, 1, 0),
  (43, 29, 13, 0, 1),
  (43, 30, 10, 3, 0),
  (44, 27, 17, 0, 0),
  (44, 30, 12, 2, 0),
  (45, 30, 14, 1, 0),
  (45, 32, 12, 0, 1),
  (45, 33, 9, 3, 0),
  (46, 30, 16, 0, 0),
  (46, 33, 11, 2, 0),
  (47, 33, 13, 1, 0),
  (47, 35, 11, 0, 1),
  (47, 36, 8, 3, 0),
  (48, 33, 15, 0, 0),
  (48, 36, 10, 2, 0),
  (49, 36, 12, 1, 0),
  (49, 38, 10, 0, 1),
  (49, 39, 7, 3, 0),
  (50, 36, 14, 0, 0),
  (50, 39, 9, 2, 0),
  (51, 39, 11, 1, 0),
  (51, 41, 9, 0, 1),
  (51, 42, 6, 3, 0),
  (52, 39, 13, 0, 0),
  (52, 42, 8, 2, 0),
  (53, 42, 10, 1, 0),
  (53, 44, 8, 0, 1),
  (53, 45, 5, 3, 0),
  (54, 42, 12, 0, 0),
  (54, 45, 7, 2, 0),
  (55, 45, 9, 1, 0),
  (56, 45, 11, 0, 0),
  (56, 48, 6, 2, 0),
  (57, 48, 8, 1, 0),
  (58, 48, 10, 0, 0)]
end EflAux0008
open EflAux0008 (rows)
set_option maxRecDepth 8192 in
theorem rows55 : rows.Nodup ∧ rows.toFinset=afterTwo36.toFinset ∧ afterTwo36.Nodup ∧
    afterTwo36.length=55 ∧ (afterTwo36.filter (fun t => t.2.2.2.2=1)).length=11 := by decide +kernel
end EFLNextDec10
