module
public import EFL13.M33Three.ReciprocalQuickVec
public import EFL13.M33Three.ReciprocalBalanced
public import EFL13.M33Three.ReciprocalEarly
/-!
# Paren rijen in één tabel: `Pool.via`, `Few.three`, `Few.four` en `Few.slimOK`
-/
@[expose] public section
namespace EFL13M33Three.QuadNine.Walk10.Few.Quick
open EFLLanes EFLQuick EFL13Geometry Finset Outside Batch
set_option autoImplicit false
set_option maxHeartbeats 1600000

/-- elk paar heeft een gemeenschappelijk bit, behalve paren waarvoor `free` geldt; per rij `r` alle `s` tegelijk -/
noncomputable def meets (h : ℕ) (f g : Rep → ℕ) (free : Rep → Rep → Bool) (R Z : List Rep) : Bool :=
  whole (Nat.succ h) (fun _ => 1) 10 Z fun o => force (Nat.shiftLeft o h) fun H => whole (Nat.succ h) (fun r => cut h (g r)) 10 Z fun B =>
  all (fun r => force (cut h (f r)) fun a => Bool.rec
    (all (fun s => Bool.rec (Bool.rec true false (Nat.beq (Nat.land (cut h (g s)) a) 0)) true (free r s)) Z)
    true (Nat.beq (live o H (Nat.land B (Nat.mul o a))) H)) R

theorem meets_ok {h : ℕ} {f g : Rep → ℕ} {free : Rep → Rep → Bool} {R Z : List Rep} (ok : meets h f g free R Z = true) :
    ∀ r ∈ R, ∀ s ∈ Z, free r s = true ∨ f r &&& g s &&& (2^h-1) ≠ 0 := by
  simp only [meets, force_eq, whole_eq, all_iff] at ok
  intro r hr s hs
  have ho : Is (h+1) Z _ (fun _ => 1) := is_ones (by omega)
  have hB : Is (h+1) Z _ (fun r => cut h (g r)) := Is.of _ fun _ _ => lt_top (cut_lt h _)
  have back (e : cut h (g s) &&& cut h (f r) ≠ 0) : f r &&& g s &&& (2^h-1) ≠ 0 := by
    intro z; apply e
    change (g s &&& (2^h-1)) &&& (f r &&& (2^h-1)) = 0
    have : (g s &&& (2^h-1)) &&& (f r &&& (2^h-1)) = f r &&& g s &&& (2^h-1) := by
      apply Nat.eq_of_testBit_eq; intro j
      simp only [Nat.testBit_and]
      cases (f r).testBit j <;> cases (g s).testBit j <;> simp
    rw [this, z]
  have q := ok r hr
  cases e : Nat.beq (live (pk (Nat.succ h) (fun _ => 1) Z) (Nat.shiftLeft (pk (Nat.succ h) (fun _ => 1) Z) h)
      (Nat.land (pk (Nat.succ h) (fun r => cut h (g r)) Z) (Nat.mul (pk (Nat.succ h) (fun _ => 1) Z) (cut h (f r)))))
      (Nat.shiftLeft (pk (Nat.succ h) (fun _ => 1) Z) h) with
  | true =>
    exact .inr (back (is_live_all ho (is_top ho) (hB.land (ho.const _ (lt_top (cut_lt h (f r))))) (fun _ _ => land_lt (cut_lt h (f r))) (eq_beq e) s hs))
  | false =>
    rw [e] at q
    have q := all_iff.mp q s hs
    cases fr : free r s with
    | true => exact .inl rfl
    | false =>
      right; apply back; intro z
      rw [fr, show Nat.land (cut h (g s)) (cut h (f r)) = 0 from z] at q
      cases q

/-- elk paar heeft twee verschillende gemeenschappelijke bits; per rij `r` alle `s` tegelijk -/
noncomputable def meets2 {Y : Type} (h : ℕ) (f : Rep → ℕ) (g : Y → ℕ) (R : List Rep) (Z : List Y) : Bool :=
  whole (Nat.succ h) (fun _ => 1) 10 Z fun o => force (Nat.shiftLeft o h) fun H => whole (Nat.succ h) (fun r => cut h (g r)) 10 Z fun B =>
  all (fun r => force (Nat.land B (Nat.mul o (cut h (f r)))) fun x => force (clr o H x) fun y => Nat.beq (live o H y) H) R
theorem meets2_ok {Y : Type} {h : ℕ} {f : Rep → ℕ} {g : Y → ℕ} {R : List Rep} {Z : List Y} (ok : meets2 h f g R Z = true) :
    ∀ r ∈ R, ∀ s ∈ Z, ∃ k < h, ∃ l < h, k ≠ l ∧ ((f r).testBit k = true ∧ (g s).testBit k = true) ∧ (f r).testBit l = true ∧ (g s).testBit l = true := by
  simp only [meets2, force_eq, whole_eq, all_iff] at ok
  intro r hr s hs
  have ho : Is (h+1) Z _ (fun _ => 1) := is_ones (by omega)
  have hB : Is (h+1) Z _ (fun r => cut h (g r)) := Is.of _ fun _ _ => lt_top (cut_lt h _)
  have b : ∀ p ∈ Z, cut h (g p) &&& cut h (f r) < 2^h := fun _ _ => land_lt (cut_lt h _)
  have nz := is_live_all ho (is_top ho) (is_clr ho (is_top ho) (hB.land (ho.const _ (lt_top (cut_lt h (f r))))) b) (clr_lt b) (eq_beq (ok r hr)) s hs
  obtain ⟨l, len, nd, on⟩ := clears_many (n := 1) (x := cut h (g s) &&& cut h (f r)) nz
  obtain ⟨k, m, rfl⟩ := List.length_eq_two.mp len
  have get (j : ℕ) (hj : (cut h (g s) &&& cut h (f r)).testBit j = true) : j < h ∧ (f r).testBit j = true ∧ (g s).testBit j = true := by
    have hj : ((g s &&& (2^h-1)) &&& (f r &&& (2^h-1))).testBit j = true := hj
    simp only [Nat.testBit_and, Nat.testBit_two_pow_sub_one, Bool.and_eq_true, decide_eq_true_eq] at hj
    exact ⟨hj.1.2, hj.2.1, hj.1.1⟩
  obtain ⟨k1, k2, k3⟩ := get k (on k (by simp))
  obtain ⟨m1, m2, m3⟩ := get m (on m (by simp))
  exact ⟨k, k1, m, m1, by simpa using nd, ⟨k2, k3⟩, m2, m3⟩

/-! ## Toepassingen -/
variable {D : Stripe3.Board} {roots : Rep}
def apart (f : Rep → Card10) (r s : Rep) : Bool := Nat.ble 1 (Nat.land (f r).1 (f s).1)
/-- `Cover` voor lijsten die uit rijen komen; `X` bevat alleen het lege element met alle `h` bits -/
noncomputable def coverQ (h : ℕ) (f : Rep → Card10) (roots : Rep) (b c : ℕ) : Bool :=
  meets h (fun r => (f r).2) (fun r => (f r).2) (apart f) (rows roots b) (rows roots c)
theorem cover_ok {h b c : ℕ} {f : Rep → Card10} {X : List Card10} (hX : X = [(0, 2^h-1)]) (ok : coverQ h f roots b c = true) :
    Cover X ((Pool.grow roots (10-b) b 1023).map f) ((Pool.grow roots (10-c) c 1023).map f) := by
  subst hX
  intro a ha y hy z hz _ _ yz
  obtain rfl := List.mem_singleton.mp ha
  obtain ⟨r, hr, rfl⟩ := List.mem_map.mp hy
  obtain ⟨s, hs, rfl⟩ := List.mem_map.mp hz
  rcases meets_ok ok r (rows_mem roots b r hr) s (rows_mem roots c s hs) with g | g
  · have g : 1 ≤ (f r).1 &&& (f s).1 := Nat.le_of_ble_eq_true g
    omega
  · rw [Nat.and_assoc, Nat.and_comm]; exact g

/-- `chosen` voor alle smalle rijen tegelijk, daarna alle paren -/
noncomputable def slimAll (D : Stripe3.Board) (roots : Rep) (b : ℕ) : Bool :=
  force (Nat.mul D.w 9) fun W => force (pk W (fun _ => 1) (List.range (rows roots 2).length)) fun o => force (vec W (Stripe3.pack D) (rows roots 2)) fun P =>
  force (Nat.land (vec W (possible D) (rows roots 2)) (slimV D roots W o P (rows roots 2))) fun S =>
  meets2 D.w (possible D) (fun j => Nat.shiftRight S (Nat.mul W j)) (rows roots b) (List.range (rows roots 2).length)
theorem slim_ok {b : ℕ} (ok : slimAll D roots b = true) : ∀ r ∈ rowMasks roots b, ∀ s ∈ rowMasks roots 2, slimHits D roots r s := by
  intro r hr s hs
  simp only [slimAll, force_eq] at ok
  obtain ⟨j, hj, rfl⟩ := get_row (rows_mem _ _ s hs)
  have key (k : ℕ) (hk : k < D.w) (h : (Nat.shiftRight (Nat.land (vec (D.w*9) (possible D) (rows roots 2)) (slimV D roots (D.w*9)
      (pk (D.w*9) (fun _ => 1) (List.range (rows roots 2).length)) (vec (D.w*9) (Stripe3.pack D) (rows roots 2)) (rows roots 2))) (Nat.mul (D.w*9) j)).testBit k = true) :
      (chosen D roots (rows roots 2)[j]).testBit k = true := by
    have h : Nat.testBit ((_ &&& _) >>> (D.w*9*j)) k = true := h
    rw [Nat.testBit_shiftRight, Nat.testBit_and, slim_row D roots hj hk, vec_bit _ hj (by omega)] at h
    rw [chosen, Nat.testBit_and]; exact h
  obtain ⟨k, hk, l, hl, ne, ⟨a, b⟩, c, d⟩ := meets2_ok ok r (rows_mem _ _ r hr) j (List.mem_range.mpr hj)
  exact ⟨k, hk, l, hl, ne, ⟨a, key k hk b⟩, c, key l hl d⟩
end EFL13M33Three.QuadNine.Walk10.Few.Quick
