module
public import EFL13.M33Three.ReciprocalTwoBatchSlimChoice
@[expose] public section

namespace EFL13M33Three.QuadNine.Walk10.Few

set_option maxHeartbeats 3200000

/-- Drop the hits of point x and restore all hits with at least two witnesses. -/
def slimAway (f : ℕ → ℕ) (u : ℕ × ℕ × ℕ) (x : ℕ) : ℕ :=
  (u.1 ^^^ (u.1 &&& f x)) ||| u.2.1

def slimScan (w m : ℕ) := tripleScan (fun i => m >>> (w*i)) 9

/-- Three colours overall and at least two colours away from every point. -/
def slimBits (w : ℕ) (f : ℕ → ℕ) : ℕ :=
  let u := tripleScan f 10
  (List.range 10).foldr (fun x z => (slimScan w (slimAway f u x)).2.1 &&& z)
    (slimScan w u.1).2.2

private theorem foldMeet {g : ℕ → ℕ} {z k : ℕ} (l : List ℕ)
    (h : (l.foldr (fun x acc => g x &&& acc) z).testBit k = true) :
    z.testBit k = true ∧ ∀ x ∈ l, (g x).testBit k = true := by
  induction l with
  | nil => simpa using h
  | cons a l ih =>
    rw [List.foldr_cons,Nat.testBit_and,Bool.and_eq_true] at h
    obtain ⟨old,each⟩ := ih h.2
    refine ⟨old,?_⟩
    intro x hx
    rcases List.mem_cons.mp hx with rfl|u
    · exact h.1
    exact each _ u

private theorem slimAwayOK {f : ℕ → ℕ} (x : Fin 10) {i : ℕ}
    (hit : (slimAway f (tripleScan f 10) x.val).testBit i = true) :
    ∃ y : Fin 10, y ≠ x ∧ (f y.val).testBit i = true := by
  rw [slimAway,Nat.testBit_or,Bool.or_eq_true] at hit
  rcases hit with single|double
  · rw [Nat.testBit_xor,Nat.testBit_and] at single
    have h : (tripleScan f 10).1.testBit i = true ∧ (f x.val).testBit i = false := by
      cases e : (tripleScan f 10).1.testBit i <;> cases a : (f x.val).testBit i <;> simp_all
    obtain ⟨y,hy,b⟩ := (tripleScanOK f 10 i).1 h.1
    refine ⟨⟨y,hy⟩,?_,b⟩
    intro eq
    have e : y = x.val := congrArg Fin.val eq
    rw [e,h.2] at b
    contradiction
  obtain ⟨v,hv,u,hu,a,b⟩ := (tripleScanOK f 10 i).2.1 double
  by_cases e : v = x.val
  · exact ⟨⟨u,by omega⟩,fun eq => (show u ≠ x.val by omega) (congrArg Fin.val eq),a⟩
  exact ⟨⟨v,hv⟩,fun eq => e (congrArg Fin.val eq),b⟩

theorem slimBitsOK {w k : ℕ} {f : ℕ → ℕ}
    (hit : (slimBits w f).testBit k = true) (t : Shade) :
    ∃ x y : Fin 10, ∃ i j : Shade, x ≠ y ∧ i ≠ j ∧ i ≠ t ∧ j ≠ t ∧
      (f x.val).testBit (w*i.val+k) = true ∧ (f y.val).testBit (w*j.val+k) = true := by
  let u := tripleScan f 10
  obtain ⟨total,each⟩ := foldMeet (g := fun x => (slimScan w (slimAway f u x)).2.1)
    (z := (slimScan w u.1).2.2) (k := k) (List.range 10) hit
  let R (p : Fin 13) (i : Shade) := ∃ x : Fin 10, tenEmb x = p ∧
    (f x.val).testBit (w*i.val+k) = true
  have real (i : ℕ) (hi : i < 9) (bit : (u.1 >>> (w*i)).testBit k = true) :
      ∃ p, R p ⟨i,hi⟩ := by
    rw [Nat.testBit_shiftRight] at bit
    obtain ⟨x,hx,b⟩ := (tripleScanOK f 10 (w*i+k)).1 bit
    exact ⟨tenEmb ⟨x,hx⟩,⟨x,hx⟩,rfl,b⟩
  have three : ∃ i j l : Shade, i ≠ j ∧ i ≠ l ∧ j ≠ l ∧
      (∃ x, R x i) ∧ (∃ x, R x j) ∧ ∃ x, R x l := by
    obtain ⟨l,hl,j,hj,i,hi,a,b,c⟩ := (tripleScanOK (fun z => u.1 >>> (w*z)) 9 k).2.2 total
    exact ⟨⟨i,by omega⟩,⟨j,by omega⟩,⟨l,hl⟩,
      fun e => (Nat.ne_of_lt hi) (congrArg Fin.val e),
      fun e => (Nat.ne_of_lt (hi.trans hj)) (congrArg Fin.val e),
      fun e => (Nat.ne_of_lt hj) (congrArg Fin.val e),
      real i (by omega) a,real j (by omega) b,real l hl c⟩
  have away : ∀ p : Fin 13, (∃ u, R p u) →
      ∃ x y i j, x ≠ p ∧ y ≠ p ∧ i ≠ j ∧ R x i ∧ R y j := by
    rintro p ⟨_,x,rfl,_⟩
    let v := slimAway f u x.val
    obtain ⟨j,hj,i,hi,a,b⟩ := (tripleScanOK (fun z => v >>> (w*z)) 9 k).2.1
      (each _ (List.mem_range.mpr x.isLt))
    rw [Nat.testBit_shiftRight] at a b
    obtain ⟨y,ny,by'⟩ := slimAwayOK (f := f) x a
    obtain ⟨z,nz,bz⟩ := slimAwayOK (f := f) x b
    exact ⟨tenEmb y,tenEmb z,⟨i,by omega⟩,⟨j,hj⟩,fun e => ny (tenEmb.injective e),
      fun e => nz (tenEmb.injective e),fun e => (Nat.ne_of_lt hi) (congrArg Fin.val e),
      ⟨y,rfl,by'⟩,⟨z,rfl,bz⟩⟩
  obtain ⟨p,q,i,j,pq,ij,it,jt,⟨x,rfl,bx⟩,y,rfl,by'⟩ := slimChoice (R := R) three away t
  exact ⟨x,y,i,j,fun e => pq (congrArg tenEmb e),ij,it,jt,bx,by'⟩


end EFL13M33Three.QuadNine.Walk10.Few
