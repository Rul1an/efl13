module
public import EFL13.M33Three.ReciprocalTwoBatchOddFourWindows
@[expose] public section

namespace EFL13M33Three.QuadNine.OddFour.Tables
open Finset LL NineRows OddThree.OrbitRows
open EFL13Geometry (Family)
open EFLOuter (mask img emb mask_injective img_mask)
set_option maxHeartbeats 3200000
set_option maxRecDepth 8192

/-- Root 5 has 137 three-edge representatives. -/
def jump8 (r : Rep) (heads : Layer) (t : Rep) (code : ℕ) : Bool :=
  let p := code >>> 8
  match heads[code % 256]? with
  | none => false
  | some dst => img p 8191 == 8191 && img p 511 == 511 &&
      moveEdgeOK r r p && moveEdgeOK t dst p

def jumps8 (r : Rep) (heads : Layer) : Layer → List ℕ → Bool
  | [], [] => true
  | a::as, k::ks => jump8 r heads a k && jumps8 r heads as ks
  | _, _ => false

variable {r : Rep} {heads xs ys : Layer} {cs ds : List ℕ}

theorem joinJumps8 (h : jumps8 r heads xs cs = true) (g : jumps8 r heads ys ds = true) :
    jumps8 r heads (xs ++ ys) (cs ++ ds) = true := by
  induction xs generalizing cs with
  | nil =>
    cases cs with
    | nil => exact g
    | cons => simp [jumps8] at h
  | cons a rest ih =>
    cases cs with
    | nil => simp [jumps8] at h
    | cons b tail =>
      rw [jumps8,Bool.and_eq_true] at h
      rw [List.cons_append,List.cons_append,jumps8,Bool.and_eq_true]
      exact ⟨h.1,ih h.2⟩

private theorem hit8 {t : Rep} (h : jumps8 r heads xs cs = true) (m : t ∈ xs) :
    ∃ code, jump8 r heads t code = true := by
  induction xs generalizing cs with
  | nil => simp at m
  | cons a rest ih =>
    cases cs with
    | nil => simp [jumps8] at h
    | cons b tail =>
      rw [jumps8,Bool.and_eq_true] at h
      rcases List.mem_cons.mp m with rfl|u
      · exact ⟨b,h.1⟩
      exact ih h.2 u

theorem normalized8 {n : ℕ} (tr : ∀ M ∈ base r, M.card = 3)
    (ok : jumps8 r heads (rows r n) cs = true)
    (A : Family) (v : OddThree.Eligible (base r) n A) :
    ∃ σ : Point ↪ Point, firstNine.map σ = firstNine ∧ send σ (base r) = base r ∧
      send σ A ∈ heads.map base := by
  obtain ⟨t,mt,rfl⟩ := cover tr v.1 v.2.1 v.2.2
  obtain ⟨code,h⟩ := hit8 ok mt
  simp only [jump8] at h
  split at h
  · contradiction
  next dst eq =>
    simp only [Bool.and_eq_true,beq_iff_eq] at h
    obtain ⟨⟨⟨full,nine⟩,root⟩,move⟩ := h
    refine ⟨emb _ full,?_,moveEdgeOK_sound full root,
      List.mem_map.mpr ⟨dst,List.mem_of_getElem? eq,(moveEdgeOK_sound full move).symm⟩⟩
    apply mask_injective
    rw [← img_mask (code >>> 8) _ (fun _ => rfl),firstMask,nine]

variable {i n m : ℕ} {ts : Layer}

theorem splitNorm8 (l : jumps8 r heads (win ts i n) (win cs i n) = true)
    (h : jumps8 r heads (win ts (i+n) m) (win cs (i+n) m) = true) :
    jumps8 r heads (win ts i (n+m)) (win cs i (n+m)) = true := by
  rw [winAdd,winAdd]
  exact joinJumps8 l h

theorem endNorm8 (lt : ts.length = n) (lc : cs.length = n)
    (h : jumps8 r heads (win ts 0 n) (win cs 0 n) = true) :
    jumps8 r heads ts cs = true := by
  rwa [winEnd lt,winEnd lc] at h

end EFL13M33Three.QuadNine.OddFour.Tables
