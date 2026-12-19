module
public import EFL13.M33Three.QuadNineColdPair
@[expose] public section
namespace EFL13M33Three.QuadNine.Stripe3.Two
open Cells Finset LL EFL13Completion
open EFL13Geometry (Family)
open EFLOuter (mask img digit emb img_mask mask_injective sortL)
set_option maxHeartbeats 4800000
set_option maxRecDepth 8192

def liftRows (f : List ℕ → ℕ → Bool) : List (List ℕ) → List ℕ → Bool
  | [],[] => true
  | r::rs,t::ts => f r t && liftRows f rs ts
  | _,_ => false
theorem liftRows_mem {f : List ℕ → ℕ → Bool} {xs : List (List ℕ)} {ys r : List ℕ}
    (h : liftRows f xs ys = true) (m : r ∈ xs) : ∃ t, f r t = true := by
  induction xs generalizing ys with
  | nil => simp at m
  | cons a xs ih =>
    cases ys with
    | nil => simp [liftRows] at h
    | cons b ys =>
      rw [liftRows,Bool.and_eq_true] at h
      rcases List.mem_cons.mp m with rfl|u
      · exact ⟨b,h.1⟩
      · exact ih h.2 u
def oneStep (first : List (List ℕ)) (r : List ℕ) (s : ℕ) :=
  auto s && first.contains (act s r)
def twoStep (last : PairList) (r u : List ℕ) (s : ℕ) :=
  auto s && last.contains (act s r,act s u)
def options (r : List ℕ) := coldRows.filter (fun u => (marks r &&& marks u) == 0)
variable {A B : Family} {r u : List ℕ}
theorem apartRows (ha : Listed A r) (hb : Listed B u) (d : Disjoint A B) :
    marks r &&& marks u = 0 := by
  apply Nat.eq_of_testBit_eq
  intro i
  apply Bool.eq_iff_iff.mpr
  rw [Nat.testBit_and,Bool.and_eq_true,marks_bit,marks_bit]
  simp only [Nat.zero_testBit,Bool.false_eq_true,iff_false]
  rintro ⟨a,b⟩
  have x := List.mem_toFinset.mpr a
  have y := List.mem_toFinset.mpr b
  unfold Listed at ha hb
  rw [← ha] at x
  rw [← hb] at y
  obtain ⟨M,h,rfl⟩ := mem_image.mp x
  obtain ⟨N,j,eq⟩ := mem_image.mp y
  exact disjoint_left.mp d h (mask_injective eq ▸ j)
def Path (last : PairList) := ∀ A B, Good A 4 → Good B 4 →
  (0 : Point) ∉ support A → (0 : Point) ∉ support B → Disjoint A B →
  ∃ σ : Point ↪ Point, Fixes σ ∧ ∃ q ∈ last, Listed (send σ A) q.1 ∧ Listed (send σ B) q.2
theorem chart {first : List (List ℕ)} {last : PairList} {moves : List ℕ}
    (h : liftRows (oneStep first) coldRows moves = true)
    (j : ∀ r ∈ first, ∃ ts, liftRows (twoStep last r) (options r) ts = true) : Path last := by
  intro A B ga gb ca cb d
  obtain ⟨r,m,eq⟩ := coldMember ga ca
  obtain ⟨s,w⟩ := liftRows_mem h m
  simp only [oneStep,Bool.and_eq_true,List.contains_iff_mem] at w
  obtain ⟨i,f,ren⟩ := action w.1
  obtain ⟨u,n,eq2⟩ := coldMember (gb.move f) (f.cold cb)
  have pick : u ∈ options (act s r) :=
    List.mem_filter.mpr ⟨n,beq_iff_eq.mpr (apartRows (ren eq) eq2 (send_apart i d))⟩
  obtain ⟨ts,vis⟩ := j _ w.2
  obtain ⟨t,z⟩ := liftRows_mem vis pick
  simp only [twoStep,Bool.and_eq_true,List.contains_iff_mem] at z
  obtain ⟨k,g,next⟩ := action z.1
  have chain (R : Family) : send (i.trans k) R = send k (send i R) := by
    simp only [send,image_image,Function.comp_def,map_map]
  refine ⟨i.trans k,⟨?_,?_,?_⟩,_,z.2,?_,?_⟩
  · rw [← map_map,f.nine,g.nine]
  · change k (i 0) = 0
    rw [f.zero,g.zero]
  · rw [chain,f.triples,g.triples]
  · rw [chain]
    exact next (ren eq)
  · rw [chain]
    exact next eq2
end EFL13M33Three.QuadNine.Stripe3.Two
