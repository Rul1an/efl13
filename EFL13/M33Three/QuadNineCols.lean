module
public import EFL13.M33Three.QuadNineSquare
@[expose] public section
namespace EFL13M33Three.QuadNine
open Finset EFLOuter
open EFL13Geometry (Family)
set_option maxHeartbeats 2600000
abbrev Columns := List (ℕ × ℕ)
def traceCols (T : Columns) : List (List ℕ) → ℕ → Bool
  | [],_ => true
  | r :: rs, i => (T.all (fun c => c.2.testBit i == r.contains c.1)) && traceCols T rs (i+1)
def columnsOK (k : ℕ) (T : Columns) :=
  (gen [] 9 2 511).all (fun n => (T.map Prod.fst).contains n) && traceCols T (allRows k) 0

variable {T : Columns} {k i : ℕ} {R : Family}

theorem trace_hit {rs : List (List ℕ)} {start : ℕ} {r : List ℕ}
    (ok : traceCols T rs start = true) (atR : rs[i]? = some r)
    {c : ℕ × ℕ} (mem : c ∈ T) : c.2.testBit (start+i) = true ↔ c.1 ∈ r := by
  induction rs generalizing i start with
  | nil => simp at atR
  | cons s ss ih =>
    rw [traceCols,Bool.and_eq_true] at ok
    cases i with
    | zero =>
      simp only [List.getElem?_cons_zero,Option.some.injEq] at atR
      subst s
      have h := List.all_eq_true.mp ok.1 _ mem
      simp only [beq_iff_eq] at h
      rw [Nat.add_zero,h,List.contains_iff_mem]
    | succ i =>
      rw [List.getElem?_cons_succ] at atR
      rw [show start+i.succ = start+1+i by omega]
      exact ih ok.2 atR

theorem col_exact (valid : columnsOK k T = true) (h : atRow k R i)
    {c : ℕ × ℕ} (mem : c ∈ T) : c.2.testBit i = true ↔ c.1 ∈ R.image mask := by
  obtain ⟨r,atR,e⟩ := h
  have v := trace_hit ((Bool.and_eq_true _ _).mp valid).2 atR mem
  rw [Nat.zero_add] at v
  rw [e,List.mem_toFinset]
  exact v

theorem col_exists (valid : columnsOK k T = true) (row : Row firstNine R)
    (h : atRow k R i) {e : Line} (mem : e ∈ R) :
    ∃ c ∈ T, c.1 = mask e ∧ c.2.testBit i = true := by
  have genE := genNine (row.size e mem) (row.inside _ mem) (Subset.rfl : firstNine ⊆ firstNine)
  rw [firstMask] at genE
  have hit := List.all_eq_true.mp ((Bool.and_eq_true _ _).mp valid).1 _ genE
  obtain ⟨c,m,d⟩ := List.mem_map.mp (List.contains_iff_mem.mp hit)
  exact ⟨c,m,d,(col_exact valid h m).mpr (d.symm ▸ mem_image_of_mem mask mem)⟩

theorem col_excluded (valid : columnsOK k T = true) (t : PairState)
    (m : ℕ) (mem : m ∈ T.map Prod.snd) : Square t k m := by
  obtain ⟨c,hc,rfl⟩ := List.mem_map.mp mem
  intro C D _ _ _ _ off i j x y a b
  obtain ⟨e,he,eq⟩ := mem_image.mp ((col_exact valid x hc).mp a)
  obtain ⟨f,hf,ef⟩ := mem_image.mp ((col_exact valid y hc).mp b)
  have same := mask_injective (eq.trans ef.symm)
  exact False.elim (disjoint_left.mp off he (same.symm ▸ hf))
end EFL13M33Three.QuadNine
