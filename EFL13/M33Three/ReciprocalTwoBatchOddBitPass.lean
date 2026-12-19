module
public import EFL13.M33Three.ReciprocalTwoBatchOddFourCells
public import Mathlib.Data.Nat.Bitwise
@[expose] public section

namespace EFL13M33Three.QuadNine.OddFour.Cells.BitPass
open Finset LL NineRows
open OddThree.OrbitRows (rows)
open EFLOuter (gen)
set_option Elab.async false
set_option maxHeartbeats 3200000
set_option maxRecDepth 8192

def usableBits (w : ℕ) (t : Rep) : List Cell → ℕ
  | [] => 0
  | z::zs => Nat.bit (usable w t z) (usableBits w t zs)

theorem weight (w : ℕ) (t : Rep) (p : List Cell) :
    (usableBits w t p).bitIndices.length = (p.filter (usable w t)).length := by
  induction p with
  | nil => simp [usableBits]
  | cons z zs ih =>
    cases h : usable w t z <;>
      simp [usableBits,h,ih]

theorem intersect (w a b : ℕ) (p : List Cell) :
    usableBits w [a,b] p = (usableBits w [a] p &&& usableBits w [b] p) := by
  induction p with
  | nil => simp [usableBits]
  | cons z zs ih =>
    have u : usable w [a,b] z = (usable w [a] z && usable w [b] z) := by
      simp only [usable,List.all_cons,List.all_nil,Bool.and_true]
    simp only [usableBits,Nat.land_bit,u,ih]

abbrev Cache := Fin 4 → ℕ
def nib (K : Cache) (j : Fin 4) (m : ℕ) := (K j >>> (5*m)) &&& 31
def four (f : Fin 4 → Bool) := f 0 && f 1 && f 2 && f 3

theorem four_ok {f : Fin 4 → Bool} (h : four f = true) (j : Fin 4) : f j = true := by
  simp only [four,Bool.and_eq_true] at h
  have e : j = 0 ∨ j = 1 ∨ j = 2 ∨ j = 3 := by omega
  rcases e with rfl|rfl|rfl|rfl
  · exact h.1.1.1
  · exact h.1.1.2
  · exact h.1.2
  · exact h.2

def correct (r : Rep) (w : ℕ) (D : Data) (K : Cache) :=
  (gen r 9 2 511).all fun m => four fun j =>
    nib K j m == usableBits w [m] (D.tray j)

def quota (K : Cache) (j : Fin 4) (n : ℕ) (t : Rep) : Bool :=
  match n,t with
  | 1,[a] => decide (3 ≤ (nib K j a).bitIndices.length)
  | 2,[a,b] => (nib K j a &&& nib K j b) != 0
  | _,_ => false

def quick (w : ℕ) (u : Shade) (D : Data) (K : Cache) (n : ℕ) (t : Rep) :=
  (t.all fun m => decide (m < 8192)) &&
    (blocked w u t || four fun j => quota K j n t || (D.bad j).contains t)

def fast (r : Rep) (w : ℕ) (u : Shade) (D : Data) (K : Cache) (n : ℕ) :=
  (rows r n).all (quick w u D K n)

theorem inside {n : ℕ} {es t : Rep} (h : t ∈ EFLSlots.matches n es) :
    ∀ a ∈ t, a ∈ es := by
  induction es generalizing n t with
  | nil =>
    cases n <;> simp [EFLSlots.matches] at h
    subst t
    simp
  | cons m es ih =>
    cases n with
    | zero =>
      simp [EFLSlots.matches] at h
      subst t
      simp
    | succ n =>
      rw [EFLSlots.matches] at h
      rcases List.mem_append.mp h with h|h
      · obtain ⟨s,hs,rfl⟩ := List.mem_map.mp h
        intro a ha
        exact List.mem_cons.mpr ((List.mem_cons.mp ha).imp_right
          (ih (List.mem_filter.mp hs).1 a))
      intro a ha
      exact List.mem_cons.mpr (Or.inr (ih h a ha))

variable {r t : Rep} {w n : ℕ} {u : Shade} {D : Data} {K : Cache}

theorem one {a : ℕ} {j : Fin 4} (eq : nib K j a = usableBits w [a] (D.tray j))
    (ok : quota K j 1 [a] = true) : pass w 1 [a] (D.tray j) = true := by
  simp only [quota,eq,weight,decide_eq_true_eq] at ok
  unfold pass
  apply decide_eq_true
  omega

theorem two {a b : ℕ} {j : Fin 4}
    (ea : nib K j a = usableBits w [a] (D.tray j))
    (eb : nib K j b = usableBits w [b] (D.tray j))
    (ok : quota K j 2 [a,b] = true) : pass w 2 [a,b] (D.tray j) = true := by
  simp only [quota,ea,eb,← intersect,bne_iff_ne] at ok
  have pos : 0 < (usableBits w [a,b] (D.tray j)).bitIndices.length := by
    by_contra h
    have e := List.length_eq_zero_iff.mp (Nat.eq_zero_of_not_pos h)
    have z := Nat.sum_map_two_pow_bitIndices (usableBits w [a,b] (D.tray j))
    rw [e] at z
    exact ok z.symm
  rw [weight] at pos
  unfold pass
  apply decide_eq_true
  omega

theorem quota_ok {j : Fin 4} (cache : correct r w D K = true)
    (m : t ∈ rows r n) (ok : quota K j n t = true) : pass w n t (D.tray j) = true := by
  have eq (a : ℕ) (ha : a ∈ t) : nib K j a = usableBits w [a] (D.tray j) :=
    beq_iff_eq.mp (four_ok (List.all_eq_true.mp cache a (inside m a ha)) j)
  unfold quota at ok
  split at ok
  · exact one (eq _ (by simp)) ok
  · exact two (eq _ (by simp)) (eq _ (by simp)) ok
  · contradiction

theorem scan_ok (cache : correct r w D K = true) (h : fast r w u D K n = true) :
    scan r w u D n = true := by
  apply List.all_eq_true.mpr
  intro t m
  have ok := List.all_eq_true.mp h t m
  simp only [quick,Bool.and_eq_true,Bool.or_eq_true,decide_eq_true_eq] at ok ⊢
  refine ⟨ok.1,ok.2.imp_right ?_⟩
  intro f j
  have v := four_ok f j
  simp only [Bool.or_eq_true,List.contains_iff_mem] at v
  exact v.imp_left (quota_ok cache m)

theorem check_ok (sh : shell D = true) (fr : free r w u D = true)
    (cache : correct r w D K = true) (a : fast r w u D K 1 = true)
    (b : fast r w u D K 2 = true) : check r w u D = true := by
  simp only [check,sh,fr,scan_ok cache a,scan_ok cache b,Bool.and_self]

end EFL13M33Three.QuadNine.OddFour.Cells.BitPass
