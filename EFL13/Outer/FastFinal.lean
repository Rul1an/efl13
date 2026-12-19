module
public import EFL13.Outer.Fast
public import EFL13.Outer.OuterFinal
@[expose] public section

namespace EFLOuter

def inverseLabels (labs : ℕ) : ℕ :=
  (List.range 13).foldl (fun w i => w ||| (i <<< (4 * digit labs i))) 0

def quickClosed (labs inv : ℕ) (rows : List ℕ) (r : ℕ) : Bool :=
  (positions r).all fun i =>
    let v := cenN rows r - labN labs i
    let j := digit inv v.val
    r.testBit j && decide (labN labs j = v)

def quickOwners (labs : ℕ) (rows : List ℕ) (r s : ℕ) : Bool :=
  r == s || cenN rows r != cenN rows s ||
    (positions (r &&& s)).all fun i => decide (cenN rows r - labN labs i ≠ labN labs i)

def quickRefl (rep : List ℕ) (labs : ℕ) (rows : List ℕ) : Bool :=
  img labs 8191 == 8191 && rep.all (quickClosed labs (inverseLabels labs) rows) &&
    rep.all (fun r => rep.all (quickOwners labs rows r))

theorem quickRefl_sound {rep : List ℕ} {labs : ℕ} {rows : List ℕ}
    (h : quickRefl rep labs rows = true) : reflOK rep labs rows = true := by
  simp only [quickRefl, Bool.and_eq_true, List.all_eq_true] at h
  simp only [reflOK, Bool.and_eq_true, List.all_eq_true]
  refine ⟨⟨h.1.1, ?_⟩, ?_⟩
  · intro r hr i hi
    simp only [decide_eq_true_eq]
    intro bit
    have hc := h.1.2 r hr
    simp only [quickClosed, List.all_eq_true, positions, List.mem_filter, Bool.and_eq_true,
      decide_eq_true_eq] at hc
    obtain ⟨bitj, label⟩ := hc i ⟨hi,bit⟩
    simp only [List.any_eq_true, Bool.and_eq_true, decide_eq_true_eq, List.mem_range]
    exact ⟨_,digit_lt _ _,bitj,label⟩
  · intro r hr s hs
    have hw := h.2 r hr s hs
    simp only [quickOwners, Bool.or_eq_true, beq_iff_eq, bne_iff_ne] at hw
    simp only [Bool.or_eq_true, beq_iff_eq]
    rcases hw with (eq | diff) | checked
    · exact Or.inl eq
    · right
      simp only [List.all_eq_true]
      intro i _
      simp only [Bool.not_eq_true', Bool.eq_false_iff]
      intro same
      simp only [Bool.and_eq_true, decide_eq_true_eq] at same
      exact diff (sub_left_inj.mp (same.1.2.trans same.2.symm))
    · right
      simp only [List.all_eq_true]
      intro i hi
      simp only [Bool.not_eq_true', Bool.eq_false_iff]
      intro same
      simp only [Bool.and_eq_true, decide_eq_true_eq] at same
      have hm : i ∈ positions (r &&& s) := by
        simpa [positions, Nat.testBit_and] using And.intro hi same.1.1
      exact (of_decide_eq_true (List.all_eq_true.mp checked i hm)) same.1.2

def quickFinal (code : ℕ) : List ℕ → Bool
  | 0 :: labs :: rows => quickRefl (unpack 16 code) labs rows
  | 1 :: rows => litOK (unpack 16 code) rows
  | _ => false

theorem quickFinal_sound (t : Tab) (h : t.all quickFinal = true) : t.all finalOK = true := by
  induction t with
  | leaf c data =>
    match data with
    | 0 :: labs :: rows => exact quickRefl_sound h
    | 1 :: rows => exact h
    | [] | [0] | (_+2) :: _ => exact h
  | node l r hl hr =>
    simp only [Tab.all, Bool.and_eq_true] at h ⊢
    exact ⟨hl h.1, hr h.2⟩

end EFLOuter
