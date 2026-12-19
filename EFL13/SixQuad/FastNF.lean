module
public import EFL13.SixQuad.NFBasis
public import Mathlib.Data.List.FinRange
@[expose] public section

namespace EFLLeeg15.FastNF

def remapOn (f : P → P) (m : Nat) : List P → Nat
  | [] => 0
  | x :: xs =>
    (if m.testBit x.val then 2 ^ (f x).val else 0) ||| remapOn f m xs

def remap (f : P → P) (m : Nat) : Nat := remapOn f m (List.finRange 13)

theorem remapOn_bit (f : P → P) (m : Nat) (xs : List P) (y : P) :
    (remapOn f m xs).testBit y.val = true ↔ ∃ x ∈ xs, m.testBit x.val = true ∧ f x = y := by
  induction xs with
  | nil => simp [remapOn]
  | cons x xs ih =>
    rw [remapOn, Nat.testBit_or, Bool.or_eq_true, ih]
    have hbTest : (if m.testBit x.val then 2 ^ (f x).val else 0).testBit y.val = true ↔
        m.testBit x.val = true ∧ (f x).val = y.val := by
      by_cases hb : m.testBit x.val = true <;> simp [hb, Nat.testBit_two_pow]
    rw [hbTest]
    simp only [List.mem_cons]
    constructor
    · rintro (⟨hb, hy⟩ | ⟨z, hz, hb, hy⟩)
      · exact ⟨x, Or.inl rfl, hb, Fin.ext hy⟩
      · exact ⟨z, Or.inr hz, hb, hy⟩
    · rintro ⟨z, rfl | hz, hb, hy⟩
      · exact Or.inl ⟨hb, congrArg Fin.val hy⟩
      · exact Or.inr ⟨z, hz, hb, hy⟩

theorem remap_image (f : P → P) (m : Nat) :
    (ofMask m).image f = ofMask (remap f m) := by
  ext y
  simp [remap, mem_ofMask, remapOn_bit]

def subset (a b : List Nat) : Bool := a.all (fun m => b.contains m)

theorem subset_sound {a b : List Nat} (h : subset a b = true) : sk a ⊆ sk b := by
  intro L hL
  obtain ⟨m, hm, rfl⟩ := mem_sk.mp hL
  exact mem_sk.mpr ⟨m, List.contains_iff_mem.mp (List.all_eq_true.mp h m hm), rfl⟩

def check (bs s : List Nat) (w : Nat × List Nat) : Bool :=
  let f := fl w.2
  let img := (reps.getD w.1 []).map (remap f)
  let target := bs ++ s
  decide ((List.ofFn f).Nodup) && subset img target && subset target img && decide (w.1 < 28)

theorem sk_image (f : P → P) (ms : List Nat) :
    (sk ms).image (fun L => L.image f) = sk (ms.map (remap f)) := by
  ext L
  simp only [Finset.mem_image, mem_sk, List.mem_map]
  constructor
  · rintro ⟨_, ⟨m, hm, rfl⟩, rfl⟩
    exact ⟨remap f m, ⟨m, hm, rfl⟩, (remap_image f m).symm⟩
  · rintro ⟨_, ⟨m, hm, rfl⟩, rfl⟩
    exact ⟨ofMask m, ⟨m, hm, rfl⟩, remap_image f m⟩

theorem check_sound {bs s : List Nat} {w : Nat × List Nat} (h : check bs s w = true) :
    witOK bs (s.map ofMask) w = true := by
  simp only [check, Bool.and_eq_true, decide_eq_true_eq] at h
  obtain ⟨⟨⟨hinj, hsub₁⟩, hsub₂⟩, hrep⟩ := h
  have heq := Finset.Subset.antisymm (subset_sound hsub₁) (subset_sound hsub₂)
  simp only [witOK, Bool.and_eq_true, decide_eq_true_eq]
  refine ⟨⟨List.nodup_ofFn.mp hinj, ?_⟩, hrep⟩
  rw [sk_image, heq]
  simp [sk, List.toFinset_append]

theorem all_sound {bs : List Nat} {ss : List (List Nat)} {ws : List (Nat × List Nat)}
    (h : allPairs (check bs) ss ws = true) :
    allPairs (witOK bs) (ss.map (List.map ofMask)) ws = true := by
  induction ss generalizing ws with
  | nil => cases ws <;> simp [allPairs] at *
  | cons s ss ih =>
    cases ws with
    | nil => simp [allPairs] at h
    | cons w ws =>
      simp only [allPairs, List.map_cons, Bool.and_eq_true] at h ⊢
      exact ⟨check_sound h.1, ih h.2⟩

end EFLLeeg15.FastNF
