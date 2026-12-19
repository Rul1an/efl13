module
public import EFL13.M33Three.QuadNineCols
@[expose] public section
namespace EFL13M33Three.QuadNine
open Finset EFLOuter
open EFL13Geometry (Family)
set_option maxHeartbeats 2600000
def label (s : ℕ) (x : Point) : Shade := ⟨digit s x.val % 9,Nat.mod_lt _ (by decide)⟩
def packedOK (s : ℕ) := img s 8191 == 8191 && img s 511 == 511
def evalSum (s m : ℕ) : ℕ → ℕ
  | 0 => 0
  | n+1 => evalSum s m n + if m.testBit n then digit s n % 9 else 0
def tone (s m : ℕ) := 5 * evalSum s m 9 % 9

theorem label_ok {s : ℕ} (h : packedOK s = true) :
    Set.InjOn (label s) (↑firstNine : Set Point) := by
  simp only [packedOK,Bool.and_eq_true,beq_iff_eq] at h
  let σ := emb s h.1
  have eq : firstNine.map σ = firstNine := by
    apply mask_injective
    rw [← img_mask s σ (fun _ => rfl),firstMask,h.2]
  have low (x : Point) (hx : x ∈ firstNine) : digit s x.val < 9 := by
    have m := mem_map_of_mem σ hx
    rw [eq] at m
    obtain ⟨i,_,ht⟩ := mem_map.mp m
    change (σ x).val < 9
    rw [← ht]
    exact i.isLt
  intro x hx y hy d
  have e := congrArg Fin.val d
  change digit s x.val % 9 = digit s y.val % 9 at e
  rw [Nat.mod_eq_of_lt (low x hx),Nat.mod_eq_of_lt (low y hy)] at e
  exact σ.injective (Fin.ext e)

theorem evalSum_eq (s m n : ℕ) :
    evalSum s m n = ∑ x ∈ (range n).filter (fun i => m.testBit i), digit s x % 9 := by
  induction n with
  | zero => simp [evalSum]
  | succ n ih =>
    rw [evalSum,ih,sum_filter,sum_filter,sum_range_succ]

theorem tone_eq (s : ℕ) {e : Line} (sub : e ⊆ firstNine) :
    tone s (mask e) = (middle (label s) e).val := by
  have eq : (range 9).filter (fun i => (mask e).testBit i) = e.map Fin.valEmbedding := by
    ext x
    rw [mem_filter,testBit_mask]
    exact and_iff_right_of_imp (by
      intro hx
      obtain ⟨i,hi,rfl⟩ := mem_map.mp hx
      obtain ⟨j,_,rfl⟩ := mem_map.mp (sub hi)
      exact mem_range.mpr j.isLt)
  rw [tone,evalSum_eq,eq,sum_map]
  rfl
end EFL13M33Three.QuadNine
