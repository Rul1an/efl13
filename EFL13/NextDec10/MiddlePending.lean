module
public import EFL13.ClosedExtra
public import EFL13.LowEndpoints
public import EFL13.SkTypesMain
public import EFL13.TwoFivesTwoQuads.Result
@[expose] public section

namespace EFLNextDec10
open EFL13Geometry EFL13Completion

def middleRows : List (Nat × Nat × Nat × Nat × Nat) := [
  (33,12,20,1,0),
  (33,14,18,0,1),
  (33,15,15,3,0),
  (34,12,22,0,0),
  (34,15,17,2,0),
  (34,17,15,1,1),
  (35,15,19,1,0),
  (35,17,17,0,1),
  (35,18,14,3,0),
  (36,15,21,0,0),
  (36,18,16,2,0),
  (36,20,14,1,1),
  (37,18,18,1,0),
  (37,20,16,0,1),
  (37,21,13,3,0),
  (38,18,20,0,0),
  (38,21,15,2,0),
  (38,23,13,1,1),
  (39,21,17,1,0),
  (39,23,15,0,1),
  (39,24,12,3,0),
  (40,21,19,0,0),
  (40,24,14,2,0),
  (40,26,12,1,1),
  (41,24,16,1,0),
  (41,26,14,0,1),
  (41,27,11,3,0),
  (42,24,18,0,0),
  (42,27,13,2,0),
  (42,29,11,1,1),
  (43,27,15,1,0),
  (43,29,13,0,1),
  (43,30,10,3,0),
  (44,27,17,0,0),
  (44,30,12,2,0),
  (44,32,10,1,1),
  (45,30,14,1,0),
  (45,32,12,0,1),
  (45,33,9,3,0),
  (46,30,16,0,0),
  (46,33,11,2,0),
  (46,35,9,1,1),
  (47,33,13,1,0),
  (47,35,11,0,1),
  (47,36,8,3,0),
  (48,33,15,0,0),
  (48,36,10,2,0),
  (48,38,8,1,1),
  (49,36,12,1,0),
  (49,38,10,0,1),
  (49,39,7,3,0),
  (50,36,14,0,0),
  (50,39,9,2,0),
  (50,41,7,1,1),
  (51,39,11,1,0),
  (51,41,9,0,1),
  (51,42,6,3,0),
  (52,39,13,0,0),
  (52,42,8,2,0),
  (52,44,6,1,1),
  (53,42,10,1,0),
  (53,44,8,0,1),
  (53,45,5,3,0),
  (54,42,12,0,0),
  (54,45,7,2,0),
  (54,47,5,1,1)
]
def MiddlePending (Q : Family) : Prop :=
  (Q.card,count Q 2,count Q 3,count Q 4,count Q 5) ∈ middleRows

private theorem numeric : ∀ i : Fin 22, ∀ j : Fin 4, ∀ k : Fin 2,
    let m := 33 + i.val
    let d := 78 - m - 5*j.val - 9*k.val
    let t := d / 2
    (k.val = 0 ∨ j.val ≤ 1) → d = 2*t →
    (m,m - t - j.val - k.val,t,j.val,k.val) ∈ middleRows := by decide +kernel

theorem middle_pending (Q : Family) (sz : ∀ L ∈ Q, 2 ≤ L.card) (lin : Linear Q)
    (cov : Covers Q) (lo : 33 ≤ Q.card) (hi : Q.card ≤ 54) (cap : ∀ L ∈ Q, L.card ≤ 5)
    (fs : count Q 5 ≤ 3) (qs : count Q 4 < 5) (noExtra : ¬ closedExtra Q) :
    Colorable Q ∨ MiddlePending Q := by
  let f := count Q 5
  let q := count Q 4
  have sk (h : f = 2 ∧ 3 ≤ q ∨ f = 3 ∧ 1 ≤ q) : Colorable Q :=
    EFLSK.skeleton_types_colour Q sz lin cap h
  by_cases skCase : f = 2 ∧ 3 ≤ q ∨ f = 3 ∧ 1 ≤ q
  · exact Or.inl (sk skCase)
  by_cases two : f = 2 ∧ q = 2
  · exact Or.inl (EFLTwoFivesTwoQuads.two_fives_two_quads Q sz lin cap two.1 two.2)
  have notCases : ¬ (f = 2 ∧ q = 1 ∨ f = 3 ∧ q = 0 ∨ f = 1 ∧ (q = 2 ∨ q = 3 ∨ q = 4) ∨
      f = 2 ∧ q = 0 ∨ f = 0 ∧ q = 4) := by
    intro h
    apply noExtra
    refine ⟨cap,?_⟩
    rcases h with h | h | h | h | h
    · exact Or.inl h
    · exact Or.inr (Or.inl h)
    · exact Or.inr (Or.inr (Or.inl h))
    · exact Or.inr (Or.inr (Or.inr (Or.inl h)))
    · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inl h))))
  change f ≤ 3 at fs
  change q < 5 at qs
  have form : f < 2 ∧ q < 4 ∧ (f = 0 ∨ q ≤ 1) := by omega
  obtain ⟨mcount,pcount⟩ := EFL13Geometry.rank_five_counts sz lin cov cap
  change count Q 2 + count Q 3 + q + f = Q.card at mcount
  change count Q 2 + 3*count Q 3 + 6*q + 10*f = 78 at pcount
  let i : Fin 22 := ⟨Q.card - 33,by omega⟩
  let j : Fin 4 := ⟨q,form.2.1⟩
  let k : Fin 2 := ⟨f,form.1⟩
  have mi : 33 + i.val = Q.card := by dsimp [i]; omega
  have even : 78-Q.card-5*q-9*f = 2*count Q 3 := by omega
  have tt : (78-Q.card-5*q-9*f)/2 = count Q 3 := by omega
  have pp : Q.card - count Q 3 - q - f = count Q 2 := by omega
  have h := numeric i j k
  change (f = 0 ∨ q ≤ 1) → 78-(33+i.val)-5*q-9*f = 2*((78-(33+i.val)-5*q-9*f)/2) →
    (33+i.val,(33+i.val)-((78-(33+i.val)-5*q-9*f)/2)-q-f,(78-(33+i.val)-5*q-9*f)/2,q,f) ∈ middleRows at h
  rw [mi,tt,pp] at h
  exact Or.inr (h form.2.2 even)

end EFLNextDec10
