module
public import EFL13.M33Three.ReciprocalPairTable
public import EFL13.M33Three.ReciprocalEarly
/-!
# `rows` is dezelfde lijst als `rowMasks`, ook in volgorde
-/
@[expose] public section
namespace EFL13M33Three.QuadNine.Walk10.Few
open EFLLanes
set_option maxHeartbeats 1600000

theorem top_parts {s : Nat} (pos : s ≠ 0) : s - 2^(Nat.log2 s) < 2^(Nat.log2 s) ∧
    ∀ j, s.testBit j = (decide (j = Nat.log2 s) || (s - 2^(Nat.log2 s)).testBit j) := by
  have lo : 2^(Nat.log2 s) ≤ s := Nat.log2_self_le pos
  have hi : s < 2^(Nat.log2 s+1) := Nat.lt_log2_self
  rw [Nat.pow_succ] at hi
  have a : s - 2^(Nat.log2 s) < 2^(Nat.log2 s) := by omega
  refine ⟨a, fun j => ?_⟩
  have e : s.testBit j = (2^(Nat.log2 s) * 1 + (s - 2^(Nat.log2 s))).testBit j := congrArg (fun n : Nat => n.testBit j) (by omega)
  rw [e, Nat.testBit_two_pow_mul_add _ a]
  by_cases h : j < Nat.log2 s
  · simp [h, Nat.ne_of_lt h]
  · have z : (s - 2^(Nat.log2 s)).testBit j = false :=
      Nat.testBit_lt_two_pow (Nat.lt_of_lt_of_le a (Nat.pow_le_pow_right (by decide) (by omega)))
    rw [z]
    by_cases k : j = Nat.log2 s
    · simp [k]
    · obtain ⟨d, hd⟩ : ∃ d, j - Nat.log2 s = d+1 := ⟨j - Nat.log2 s - 1, by omega⟩
      rw [hd, Nat.testBit_succ]; simp [h, k]

theorem loop_fold {α : Type} (g : Nat → α → α) : ∀ (f s : Nat) (t : α), s < 2^f →
    loop g f s t = ((List.range f).filter s.testBit).foldr g t := by
  intro f
  induction f with
  | zero => intro s t _; rfl
  | succ f ih =>
    intro s t hs
    change (force s fun s => (Bool.rec (force (Nat.log2 s) fun h => loop g f (Nat.sub s (Nat.pow 2 h)) (g h t)) t (Nat.beq s 0) : α)) = _
    rw [force_eq]
    by_cases pos : s = 0
    · subst pos
      have : (List.range (f+1)).filter (Nat.testBit 0) = [] := by simp
      rw [this]; rfl
    · have z : Nat.beq s 0 = false := by cases s with | zero => exact absurd rfl pos | succ s => rfl
      rw [z]
      change (force (Nat.log2 s) fun h => loop g f (Nat.sub s (Nat.pow 2 h)) (g h t)) = _
      rw [force_eq]
      obtain ⟨a, b⟩ := top_parts pos
      have hf : Nat.log2 s ≤ f := by
        by_contra no
        have := Nat.pow_le_pow_right (n := 2) (by decide) (show f+1 ≤ Nat.log2 s by omega)
        have := Nat.log2_self_le pos
        omega
      refine (ih (s - 2^(Nat.log2 s)) _ (Nat.lt_of_lt_of_le a (Nat.pow_le_pow_right (by decide) hf))).trans ?_
      -- de bits van s: die van de rest, en dan de hoogste
      have key : (List.range (f+1)).filter s.testBit = (List.range f).filter (s - 2^(Nat.log2 s)).testBit ++ [Nat.log2 s] := by
        have split (n : Nat) (hn : Nat.log2 s ≤ n) : (List.range (n+1)).filter s.testBit = (List.range (Nat.log2 s)).filter (s - 2^(Nat.log2 s)).testBit ++ [Nat.log2 s] := by
          induction n, hn using Nat.le_induction with
          | base =>
            rw [List.range_succ, List.filter_append]
            congr 1
            · apply List.filter_congr; intro j hj
              have := List.mem_range.mp hj
              rw [b j]; simp [Nat.ne_of_lt this]
            · simp [b]
          | succ n hn ih =>
            rw [List.range_succ, List.filter_append, ih]
            have : s.testBit (n+1) = false := by
              rw [b, Nat.testBit_lt_two_pow (Nat.lt_of_lt_of_le a (Nat.pow_le_pow_right (by decide) (by omega)))]; simp; omega
            simp [this]
        have rest (n : Nat) (hn : Nat.log2 s ≤ n) : (List.range n).filter (s - 2^(Nat.log2 s)).testBit = (List.range (Nat.log2 s)).filter (s - 2^(Nat.log2 s)).testBit := by
          induction n, hn using Nat.le_induction with
          | base => rfl
          | succ n hn ih =>
            rw [List.range_succ, List.filter_append, ih]
            simp [Nat.testBit_lt_two_pow (Nat.lt_of_lt_of_le a (Nat.pow_le_pow_right (by decide) hn))]
        rw [split f hf, rest f hf]
      rw [key, List.foldr_append]; rfl

theorem choice_list : ∀ v < 10, (EFLOuter.gen [] 10 2 1023).filter (fun e => e.testBit v) =
    ((List.range 10).filter (fun w => w != v)).map (fun w => 2^v + 2^w) := by decide +kernel
theorem pair_and : ∀ v < 10, ∀ w < 10, w ≠ v → ∀ i < 10, (2^v+2^w).testBit i = (decide (i = v) || decide (i = w)) := by decide +kernel

theorem pair_sub {v w m : Nat} (hv : v < 10) (hw : w < 10) (ne : w ≠ v) :
    ((2^v+2^w) &&& m == 2^v+2^w) = (m.testBit v && m.testBit w) := by
  rw [Bool.eq_iff_iff, beq_iff_eq, Bool.and_eq_true]
  have lt : 2^v+2^w < 2^10 := (show ∀ v < 10, ∀ w < 10, w ≠ v → 2^v+2^w < 2^10 by decide +kernel) v hv w hw ne
  constructor
  · intro e
    have on (i : Nat) (hi : i < 10) (h : (2^v+2^w).testBit i = true) : m.testBit i = true := by
      rw [← e, Nat.testBit_and, Bool.and_eq_true] at h; exact h.2
    exact ⟨on v hv (by rw [pair_and v hv w hw ne v hv]; simp), on w hw (by rw [pair_and v hv w hw ne w hw]; simp)⟩
  · rintro ⟨a, b⟩
    apply Nat.eq_of_testBit_eq; intro i
    rw [Nat.testBit_and]
    by_cases hi : i < 10
    · rw [pair_and v hv w hw ne i hi]
      by_cases i1 : i = v
      · subst i1; simp [a]
      · by_cases i2 : i = w
        · subst i2; simp [b]
        · simp [i1, i2]
    · rw [Nat.testBit_lt_two_pow (Nat.lt_of_lt_of_le lt (Nat.pow_le_pow_right (by decide) (by omega)))]; rfl

/-- `open1` beschrijft precies de toegestane buren -/
theorem open_allowed (roots : List Nat) {v w : Nat} (hv : v < 10) (hw : w < 10) :
    (open1 roots v).testBit w = (w != v && Stripe3.allowed roots (2^v+2^w)) := by
  change ((1023 - 2^v) &&& (1023 ^^^ (1023 &&& near v roots))).testBit w = _
  have pw : ∀ v < 10, ∀ w < 10, (1023 - 2^v).testBit w = (w != v) := by decide +kernel
  rw [Nat.testBit_and, pw v hv w hw, Nat.testBit_xor, Nat.testBit_and, show (1023:Nat) = 2^10-1 from rfl, Nat.testBit_two_pow_sub_one, decide_eq_true hw]
  by_cases ne : w = v
  · subst ne; simp
  · congr 1
    rw [Bool.true_and, Bool.true_xor, Bool.eq_iff_iff, Bool.not_eq_true']
    constructor
    · intro h
      refine List.all_eq_true.mpr fun r hr => ?_
      rw [bne_iff_ne]; intro e
      have := (pair_sub (m := r) hv hw ne).symm.trans (beq_iff_eq.mpr e)
      rw [Bool.and_eq_true] at this
      have on : (near v roots).testBit w = true := by
        clear h
        induction roots with
        | nil => cases hr
        | cons a l ih =>
          change (a * ((a >>> v) &&& 1) ||| near v l).testBit w = true
          rw [Nat.testBit_or, Bool.or_eq_true]
          rcases List.mem_cons.mp hr with rfl | hr
          · left
            have b := this.1
            rw [Nat.testBit_eq_decide_div_mod_eq, decide_eq_true_eq] at b
            rw [Nat.and_one_is_mod, Nat.shiftRight_eq_div_pow, b, Nat.mul_one]; exact this.2
          · exact .inr (ih hr)
      rw [on] at h; cases h
    · intro h
      by_contra no
      obtain ⟨r, hr, a, b⟩ := near_bit v w roots (by simpa using no)
      have := List.all_eq_true.mp h r hr
      rw [bne_iff_ne] at this
      exact this (beq_iff_eq.mp ((pair_sub hv hw ne).trans (by rw [a, b]; rfl)))

theorem edges_list {roots : List Nat} {m v : Nat} (hv : v < 10) : ((Pool.choices roots (v)).filter fun e => e &&& m == e) =
    if m.testBit (v) then ((List.range 10).filter (Nat.land (Nat.land m (Nat.shiftRight (nbr roots) (Nat.mul 10 (v)))) 1023).testBit).map (fun w => 2^(v) + 2^w) else [] := by
  have c : (Pool.choices roots v).filter (fun e => e &&& m == e) =
      (((EFLOuter.gen [] 10 2 1023).filter (fun e => e.testBit v)).filter (fun e => Stripe3.allowed roots e)).filter (fun e => e &&& m == e) := by
    rw [Pool.choices, List.filter_filter (p := fun e => Stripe3.allowed roots e)]
    congr 1; apply List.filter_congr; intro e _; rw [Bool.and_comm]
  rw [c, choice_list v hv, List.filter_map, List.filter_map, List.filter_filter, List.filter_filter]
  have bit (w : Nat) (hw : w < 10) : (Nat.land (Nat.land m (Nat.shiftRight (nbr roots) (Nat.mul 10 v))) 1023).testBit w =
      (m.testBit w && (w != v && Stripe3.allowed roots (2^v+2^w))) := by
    change ((m &&& (nbr roots >>> (10 * v))) &&& 1023).testBit w = _
    rw [Nat.testBit_and, Nat.testBit_and, Nat.testBit_shiftRight, show (1023:Nat) = 2^10-1 from rfl, Nat.testBit_two_pow_sub_one, decide_eq_true hw, Bool.and_true]
    have := nbr_bit roots v w hw [0,1,2,3,4,5,6,7,8,9]
    have mem : v ∈ [0,1,2,3,4,5,6,7,8,9] := by simp only [List.mem_cons, List.not_mem_nil, or_false]; omega
    change (nbr roots).testBit _ = _ at this
    rw [this, decide_eq_true mem, Bool.true_and, open_allowed roots hv hw]
  split
  · rename_i on
    congr 1; apply List.filter_congr; intro w hw
    have hw := List.mem_range.mp hw
    rw [bit w hw]
    by_cases ne : w = v
    · subst ne; simp
    · simp only [Function.comp_apply, pair_sub hv hw ne, on, Bool.true_and]
      cases m.testBit w <;> cases Stripe3.allowed roots (2^v+2^w) <;> simp [ne]
  · rename_i off
    rw [List.map_eq_nil_iff, List.filter_eq_nil_iff]
    intro w hw
    have hw := List.mem_range.mp hw
    by_cases ne : w = v
    · subst ne; simp
    · have off : m.testBit v = false := by simpa using off
      have ps := pair_sub (m := m) hv hw ne
      simp only [Function.comp_apply]
      rw [ps, off]; simp

theorem piv_lt (m : Nat) : piv m < 10 := by
  rw [← piv_eq, pivot]
  cases h : (List.range 10).find? m.testBit with
  | none => decide
  | some x => exact List.mem_range.mp (List.mem_of_find?_eq_some h)

theorem gr_eq (roots : List Nat) (q : Nat) : ∀ k m (p : List Nat → List Nat) t,
    gr (nbr roots) q k m p t = (Pool.grow roots q k m).map p ++ t := by
  induction q with
  | zero => intro k m p t; cases k <;> rfl
  | succ q ih =>
    intro k m p t
    cases k with
    | zero => rfl
    | succ k =>
      change (force m fun m => force (piv m) fun v => force (Nat.pow 2 v) fun b => force (Nat.xor m b) fun m' =>
        (Bool.rec (motive := fun _ => List (List Nat) → List (List Nat)) (fun t => t) (fun t => gr (nbr roots) q (Nat.succ k) m' p t) (Nat.ble (Nat.succ k) q)
          (Bool.rec (loop (fun w t => gr (nbr roots) q k (Nat.xor m' (Nat.pow 2 w)) (fun l => p (Nat.add b (Nat.pow 2 w) :: l)) t) 10
            (Nat.land (Nat.land m (Nat.shiftRight (nbr roots) (Nat.mul 10 v))) 1023) t) t (Nat.beq (Nat.land m b) 0)) : List (List Nat))) = _
      simp only [force_eq]
      rw [Pool.grow, piv_eq]
      have inner : (Bool.rec (loop (fun w t => gr (nbr roots) q k (Nat.xor (Nat.xor m (Nat.pow 2 (piv m))) (Nat.pow 2 w)) (fun l => p (Nat.add (Nat.pow 2 (piv m)) (Nat.pow 2 w) :: l)) t) 10
            (Nat.land (Nat.land m (Nat.shiftRight (nbr roots) (Nat.mul 10 (piv m)))) 1023) t) t (Nat.beq (Nat.land m (Nat.pow 2 (piv m))) 0) : List (List Nat)) =
          ((((Pool.choices roots (piv m)).filter fun e => e &&& m == e).flatMap fun e => (Pool.grow roots q k (m ^^^ e)).map fun r => e :: r).map p) ++ t := by
        rw [edges_list (piv_lt m)]
        have zb : Nat.beq (Nat.land m (Nat.pow 2 (piv m))) 0 = !m.testBit (piv m) := by
          cases h : m.testBit (piv m) with
          | true =>
            cases z : Nat.beq (Nat.land m (Nat.pow 2 (piv m))) 0 with
            | false => rfl
            | true =>
              have z : m &&& 2^(piv m) = 0 := Nat.eq_of_beq_eq_true z
              have := congrArg (fun n : Nat => n.testBit (piv m)) z
              simp [Nat.testBit_and, h, Nat.testBit_two_pow_self] at this
          | false =>
            have : m &&& 2^(piv m) = 0 := by
              apply Nat.eq_of_testBit_eq; intro i
              rw [Nat.testBit_and, Nat.testBit_two_pow]
              by_cases e : piv m = i
              · rw [← e, h]; simp
              · simp [e]
            rw [show Nat.land m (Nat.pow 2 (piv m)) = 0 from this]; rfl
        rw [zb]
        cases h : m.testBit (piv m) with
        | false => rfl
        | true =>
          change loop _ 10 _ t = _
          have lt : Nat.land (Nat.land m (Nat.shiftRight (nbr roots) (Nat.mul 10 (piv m)))) 1023 < 2^10 :=
            Nat.lt_of_le_of_lt (Nat.and_le_right : _ &&& 1023 ≤ _) (by decide)
          rw [loop_fold _ 10 _ t lt, ite_eq_left rfl]
          have mem : ∀ w ∈ (List.range 10).filter (Nat.land (Nat.land m (Nat.shiftRight (nbr roots) (Nat.mul 10 (piv m)))) 1023).testBit, w ≠ piv m ∧ w < 10 := by
            intro w hw
            obtain ⟨a, b⟩ := List.mem_filter.mp hw
            have a := List.mem_range.mp a
            refine ⟨?_, a⟩
            rintro rfl
            have b : ((m &&& (nbr roots >>> (10 * piv m))) &&& 1023).testBit (piv m) = true := b
            rw [Nat.testBit_and, Nat.testBit_and, Nat.testBit_shiftRight, Bool.and_eq_true, Bool.and_eq_true] at b
            have c := nbr_bit roots (piv m) (piv m) a [0,1,2,3,4,5,6,7,8,9]
            change (nbr roots).testBit _ = _ at c
            rw [c, open_allowed roots a a] at b
            simp at b
          generalize (List.range 10).filter (Nat.land (Nat.land m (Nat.shiftRight (nbr roots) (Nat.mul 10 (piv m)))) 1023).testBit = l at mem
          induction l with
          | nil => rfl
          | cons w l il =>
            rw [List.foldr_cons, il fun w hw => mem w (by simp [hw]), ih, List.map_cons, List.flatMap_cons, List.map_append, List.append_assoc, List.map_map]
            obtain ⟨ne, w10⟩ := mem w (by simp)
            have x : 2^(piv m) + 2^w = 2^(piv m) ^^^ 2^w :=
              (show ∀ v < 10, ∀ w < 10, w ≠ v → 2^v + 2^w = 2^v ^^^ 2^w by decide +kernel) _ (piv_lt m) w w10 ne
            have y : Nat.xor (Nat.xor m (Nat.pow 2 (piv m))) (Nat.pow 2 w) = m ^^^ (2^(piv m) + 2^w) := by rw [x]; exact Nat.xor_assoc ..
            rw [y]; rfl
      rw [inner, List.map_append, List.append_assoc]
      have bl : Nat.ble (Nat.succ k) q = decide (k < q) := by
        rw [Bool.eq_iff_iff, decide_eq_true_eq]; exact ⟨Nat.le_of_ble_eq_true, Nat.ble_eq_true_of_le⟩
      rw [bl]
      by_cases h : k < q
      · rw [decide_eq_true h, ite_eq_left h]
        change gr (nbr roots) q (k+1) _ p _ = _
        rw [ih, Nat.shiftLeft_eq, Nat.one_mul]; rfl
      · rw [decide_eq_false h, ite_eq_right h]; rfl

theorem rows_eq (roots : List Nat) (x : Nat) : rows roots x = rowMasks roots x := by
  change (force (nbr roots) fun T => gr T (Nat.sub 10 x) x 1023 (fun l => l) []) = _
  rw [force_eq, gr_eq]; simp [rowMasks]
/-- `Pool.pool` met de snelle opsomming -/
theorem pool_fast {roots : Rep} {D : Stripe3.Board} {x : Nat} {l : List Card10} (h : (rows roots x).map (record D) = l) : Pool.pool roots D x = l := by
  rw [rows_eq] at h; exact h
theorem tickets_fast {roots : Rep} {D : Stripe3.Board} {x : Nat} {l : List Card10} (h : (rows roots x).map (mark D) = l) : tickets roots D x = l := by
  rw [rows_eq] at h; exact h
end EFL13M33Three.QuadNine.Walk10.Few
