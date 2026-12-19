module
public import EFL13.M33Three.ReciprocalEntry
@[expose] public section
namespace EFL13M33Three.QuadNine.Walk10.Pool
open Finset EFLOuter
open EFL13Geometry (Family)
set_option maxHeartbeats 3200000
def choices (roots : Rep) (v : ℕ) :=
  (gen [] 10 2 1023).filter fun e => e.testBit v && Stripe3.allowed roots e

def grow (roots : Rep) : ℕ → ℕ → ℕ → List Rep
  | _,0,_ => [[]]
  | 0,_+1,_ => []
  | q+1,k+1,m =>
    let v := pivot m
    (if k < q then grow roots q (k+1) (m ^^^ (1 <<< v)) else []) ++
    ((choices roots v).filter (fun e => e &&& m == e)).flatMap fun e =>
      (grow roots q k (m ^^^ e)).map (fun r => e :: r)

variable {Y e : Line} {T R : Family} {roots : Rep}
theorem contained (h : e ⊆ Y) :
    mask e &&& mask Y = mask e ∧ mask Y ^^^ mask e = mask (Y \ e) := by
  have bit (i : ℕ) : (mask e).testBit i = true → (mask Y).testBit i = true :=
    fun m => (testBit_mask Y i).mpr (map_subset_map.mpr h ((testBit_mask e i).mp m))
  constructor
  · apply Nat.eq_of_testBit_eq
    intro i
    rw [Nat.testBit_and]
    cases t : (mask e).testBit i with
    | false => rfl
    | true => simp [bit i t]
  apply Nat.eq_of_testBit_eq
  intro i
  rw [Nat.testBit_xor]
  have sub : (mask (Y \ e)).testBit i = true ↔
      (mask Y).testBit i = true ∧ (mask e).testBit i ≠ true := by
    simp only [ne_eq,testBit_mask,map_sdiff,mem_sdiff]
  apply Bool.eq_iff_iff.mpr
  rw [sub]
  have := bit i
  cases a : (mask Y).testBit i <;> cases b : (mask e).testBit i <;> simp_all

theorem cover (ls : Stripe3.Listed T roots) (tr : ∀ M ∈ T, M.card = 3)
    (q k : ℕ) (Y : Line) (inside : Y ⊆ firstTen) (card : Y.card = k+q)
    (R : Family) (h : Row Y R) (size : R.card = k) (sub : R ⊆ net firstTen T) :
    ∃ r ∈ grow roots q k (mask Y), R.image mask = r.toFinset := by
  induction q generalizing k Y R with
  | zero =>
    have b := card_le_card h.subset
    rw [h.card,size] at b
    have := show k = 0 by omega
    rw [this] at size ⊢
    exact ⟨[],by simp [grow],by simp [card_eq_zero.mp size]⟩
  | succ q ih =>
    cases k with
    | zero => exact ⟨[],by simp [grow],by simp [card_eq_zero.mp size]⟩
    | succ k =>
      obtain ⟨x,hx,pv⟩ := firstVertex inside (card_pos.mp (by omega))
      by_cases here : x ∈ support R
      · obtain ⟨e,he,xe⟩ := mem_biUnion.mp here
        have ey := h.inside _ he
        have pick : mask e ∈ choices roots (pivot (mask Y)) := by
          have g := genTen (h.size e he) (ey.trans inside) (Subset.rfl : firstTen ⊆ firstTen)
          rw [firstMask] at g
          refine List.mem_filter.mpr ⟨g,Bool.and_eq_true_iff.mpr ⟨pv.symm ▸ (bit_mask _ _).mpr xe,?_⟩⟩
          rcases mem_union.mp (sub he) with t|t
          · have := tr _ t
            have := h.size e he
            omega
          exact Stripe3.avoids ls (mem_filter.mp t).2
        have smaller : Row (Y \ e) (R.erase e) := by
          refine ⟨?_,(h.erase e).size,(h.erase e).apart⟩
          intro f hf u hu
          obtain ⟨ne,m⟩ := mem_erase.mp hf
          exact mem_sdiff.mpr ⟨h.inside _ m hu,disjoint_left.mp (h.apart _ m _ he ne) hu⟩
        obtain ⟨r,m,eq⟩ := ih k (Y \ e) (sdiff_subset.trans inside)
          (by rw [card_sdiff_of_subset ey,h.size e he];omega) (R.erase e) smaller
          (by rw [card_erase_of_mem he,size];omega) ((erase_subset _ _).trans sub)
        refine ⟨mask e :: r,List.mem_append_right _ (List.mem_flatMap.mpr
          ⟨mask e,List.mem_filter.mpr ⟨pick,beq_iff_eq.mpr (contained ey).1⟩,
            List.mem_map.mpr ⟨r,?_,rfl⟩⟩),?_⟩
        · rw [(contained ey).2];exact m
        · conv => lhs;rw [← insert_erase he]
          rw [image_insert,eq,List.toFinset_cons]
      have smaller : Row (Y \ {x}) R := by
        refine ⟨?_,h.size,h.apart⟩
        intro f hf u hu
        refine mem_sdiff.mpr ⟨h.inside _ hf hu,?_⟩
        intro l
        exact here (mem_biUnion.mpr ⟨f,hf,mem_singleton.mp l ▸ hu⟩)
      have inY : ({x} : Line) ⊆ Y := singleton_subset_iff.mpr hx
      have count : (Y \ {x}).card = k+1+q := by rw [card_sdiff_of_subset inY,card_singleton];omega
      have lt : k < q := by
        have b := card_le_card smaller.subset
        rw [smaller.card,size] at b
        omega
      obtain ⟨r,m,eq⟩ := ih (k+1) (Y \ {x}) (sdiff_subset.trans inside) count R smaller size sub
      refine ⟨r,List.mem_append_left _ ?_,eq⟩
      have one : 1 <<< pivot (mask Y) = mask {x} := by rw [pv];simp [mask,Nat.shiftLeft_eq]
      rw [ite_eq_left lt,one,(contained inY).2]
      exact m
end EFL13M33Three.QuadNine.Walk10.Pool
