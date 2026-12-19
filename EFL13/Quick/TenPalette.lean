module
public import EFL13.M33Three.FastPalette
public import EFL13.Quick.LaneWide
/-!
# `FastPalette.fits` met getallen

De dertien kleurklassen staan naast elkaar in een getal; opzoeken is schuiven en maskeren.
-/
@[expose] public section
namespace EFL13M33Three.Triangle.Packed.FastPalette
open EFL13Geometry EFL13RankSixCatalogue EFL13M33Stars ExtraPalette Finset EFLQuick EFLQuick.Wide
namespace Quick

noncomputable def cls (G c : Nat) : Nat := Nat.land (Nat.shiftRight G (Nat.mul 128 c)) 340282366920938463463374607431768211455
noncomputable def baseGo (G : Nat) (base : List Nat) : List Nat → Nat → Nat → Bool :=
  List.rec (fun _ _ _ => true) (fun _ _ r fs w k => List.rec false (fun f fs' _ => Bool.rec false (r fs' (Nat.shiftRight w 4) (Nat.add k 1))
    ((fun g => Bool.rec false (Nat.beq (Nat.land f g) 0) (Nat.beq (Nat.land (Nat.shiftRight g k) 1) 1))
      (cls G (Nat.mod (Nat.land w 15) 13)))) fs) base
noncomputable def extraGo (G n : Nat) : List Nat → Nat → Bool :=
  Nat.rec (fun _ _ => true) (fun _ r es w => List.rec false (fun e es' _ => Bool.rec false (r es' (Nat.shiftRight w 4))
    ((fun c => Bool.rec true (Nat.beq (Nat.land e (cls G c)) 0) (Nat.ble c 12)) (Nat.land w 15))) es) n
noncomputable def one (base : List Nat) (n : Nat) (fixed extra : List Nat) (w : Ink) (classes : List Nat) : Bool :=
  Bool.rec false ((fun G => Bool.rec false (extraGo G n extra w.2) (baseGo G base fixed w.1 0)) (pk 128 (fun x => x) classes))
    (allL (fun x => Nat.ble x 340282366920938463463374607431768211455) classes)

theorem cls_eq {l : List Nat} (h : ∀ x ∈ l, x < 2^128) (c : Nat) : cls (pk 128 (fun x => x) l) c = (l[c]?).getD 0 := by
  change ((pk 128 (fun x => x) l) >>> (128*c)) &&& (2^128-1) = _
  rw [Nat.and_two_pow_sub_one_eq_mod]
  induction l generalizing c with
  | nil => simp [pk]
  | cons a l ih =>
    have ha := h a (by simp)
    rw [pk_cons]
    cases c with
    | zero => rw [Nat.mul_zero, Nat.shiftRight_zero, Nat.mul_add_mod, Nat.mod_eq_of_lt ha]; simp
    | succ c =>
      have := ih (fun x hx => h x (by simp [hx])) c
      rw [show 128*(c+1) = 128 + 128*c by omega, Nat.shiftRight_add, Nat.shiftRight_eq_div_pow _ 128,
        Nat.mul_add_div (by decide), Nat.div_eq_of_lt ha, Nat.add_zero, this]; simp

theorem baseGo_ok {G : Nat} : ∀ (base fs : List Nat) (w k : Nat), baseGo G base fs w k = true → ∀ d < base.length,
    ∃ f, fs[d]? = some f ∧ (cls G (((w >>> (4*d)) &&& 15) % 13)).testBit (k+d) = true ∧ f &&& cls G (((w >>> (4*d)) &&& 15) % 13) = 0
  | [], _, _, _, _ => by intro d hd; simp at hd
  | _ :: _, [], _, _, h => by cases h
  | _ :: base, f :: fs, w, k, h => by
    obtain ⟨p, q⟩ := and_rec h
    intro d hd
    cases d with
    | zero =>
      obtain ⟨x, y⟩ := and_rec p
      exact ⟨f, by simp, (has_iff _ _).mp x, Nat.eq_of_beq_eq_true y⟩
    | succ d =>
      obtain ⟨g, e, x, y⟩ := baseGo_ok base fs _ _ q d (by simpa using hd)
      have s : (w.shiftRight 4) >>> (4*d) = w >>> (4*(d+1)) := by
        change (w >>> 4) >>> (4*d) = _
        rw [← Nat.shiftRight_add, show 4 + 4*d = 4*(d+1) by omega]
      rw [s] at x y
      exact ⟨g, by simpa using e, by rwa [show k+(d+1) = k.add 1 + d by change _ = k+1+d; omega], y⟩

theorem extraGo_ok {G : Nat} : ∀ (n : Nat) (es : List Nat) (w : Nat), extraGo G n es w = true → ∀ d < n,
    ∃ e, es[d]? = some e ∧ ((w >>> (4*d)) &&& 15 < 13 → e &&& cls G ((w >>> (4*d)) &&& 15) = 0)
  | 0, _, _, _ => by intro d hd; omega
  | _+1, [], _, h => by cases h
  | n+1, e :: es, w, h => by
    obtain ⟨p, q⟩ := and_rec h
    intro d hd
    cases d with
    | zero =>
      refine ⟨e, by simp, fun lt => ?_⟩
      have lt : w &&& 15 < 13 := lt
      have p : (Bool.rec true (Nat.beq (e &&& cls G (w &&& 15)) 0) (Nat.ble (w &&& 15) 12) : Bool) = true := p
      rw [Nat.ble_eq_true_of_le (by omega)] at p
      exact Nat.eq_of_beq_eq_true p
    | succ d =>
      obtain ⟨g, eq, x⟩ := extraGo_ok n es _ q d (by omega)
      have s : (w.shiftRight 4) >>> (4*d) = w >>> (4*(d+1)) := by
        change (w >>> 4) >>> (4*d) = _
        rw [← Nat.shiftRight_add, show 4 + 4*d = 4*(d+1) by omega]
      rw [s] at x
      exact ⟨g, by simpa using eq, x⟩
end Quick

noncomputable def quickFits (base : List Nat) (n : Nat) (t : Table) (rs : List (Ink × Array Nat)) : Bool :=
  allL (fun r => Quick.one base n t.fixed.toList t.extra.toList r.1 r.2.toList) rs

theorem fits_of_quick {base : List Nat} {n : Nat} {t : Table} {rs : List (Ink × Array Nat)} (h : quickFits base n t rs = true) :
    rs.all (fun r => fits base n t r.1 r.2) = true := by
  refine List.all_eq_true.mpr fun r hr => ?_
  obtain ⟨p, q⟩ := and_rec ((allL_iff _ _).mp h r hr)
  obtain ⟨x, y⟩ := and_rec q
  have small : ∀ x ∈ r.2.toList, x < 2^128 := fun x hx => Nat.lt_succ_of_le (Nat.le_of_ble_eq_true ((allL_iff _ _).mp p x hx))
  have look (a : Array Nat) (i : Nat) : a[i]! = (a.toList[i]?).getD 0 := by
    rw [getElem!_def, ← Array.getElem?_toList]; cases a.toList[i]? <;> rfl
  have cl (c : Nat) : Quick.cls (pk 128 (fun x => x) r.2.toList) c = r.2[c]! := by rw [Quick.cls_eq small, look]
  simp only [fits, Bool.and_eq_true]
  constructor
  · refine List.all_eq_true.mpr fun v hv => ?_
    have lt : v.2 < base.length := by
      have := List.snd_lt_of_mem_zipIdx hv
      simpa using this
    obtain ⟨f, e, a, b⟩ := Quick.baseGo_ok _ _ _ _ x v.2 lt
    rw [cl, Nat.zero_add] at a
    rw [cl] at b
    have ef : t.fixed[v.2]! = f := by rw [look, e]; rfl
    have c : (col r.1.1 v.2).val = ((r.1.1 >>> (4*v.2)) &&& 15) % 13 := rfl
    simp only [c, ef, a, b, Bool.true_and, beq_self_eq_true]
  · refine List.all_eq_true.mpr fun i hi => ?_
    obtain ⟨f, e, a⟩ := Quick.extraGo_ok _ _ _ y i (List.mem_range.mp hi)
    have ef : t.extra[i]! = f := by rw [look, e]; rfl
    by_cases lt : nibble r.1.2 i < 13
    · have a := a lt
      rw [cl] at a
      have a : f &&& r.2[nibble r.1.2 i]! = 0 := a
      simp only [lt, ite_true, ef, a, beq_self_eq_true]
    · simp only [lt, ite_false]
end EFL13M33Three.Triangle.Packed.FastPalette

namespace EFL13M33Three.Triangle.Packed
open EFLQuick EFL13M33Stars
/-- gelijke verzamelingen maskers geven gelijke families -/
theorem decoded_of_quick {a b : List Nat} (h : Nat.beq (bag a) (bag b) = true) : decoded a = decoded b := by
  have e : a.toFinset = b.toFinset := by
    ext m; rw [List.mem_toFinset, List.mem_toFinset, ← bag_iff, ← bag_iff, Nat.eq_of_beq_eq_true h]
  rw [decoded, decoded, e]
theorem insert_of_quick {m : Nat} {a b : List Nat} (h : Nat.beq (bag (m :: a)) (bag b) = true) :
    insert (EFL13RankSixCatalogue.line m) (decoded a) = decoded b := by
  rw [← decoded_of_quick h]; simp [decoded]
end EFL13M33Three.Triangle.Packed
