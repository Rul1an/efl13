module
public import EFL13.M33Three.QuadNineNextMove
@[expose] public section
namespace EFL13M33Three.QuadNine.Stripe3.Two
open Cells Finset LL EFL13Completion
open EFL13Geometry (Family)
open EFLOuter (mask img digit emb img_mask mask_injective sortL)
set_option maxHeartbeats 4800000
set_option maxRecDepth 8192
namespace Next

def firstLink (es : List ℕ) (first : List (List ℕ)) (r : List ℕ) (s : ℕ) :=
  permutes es s && first.contains (act s r)
def secondLink (es : List ℕ) (last : PairList) (r u : List ℕ) (s : ℕ) :=
  permutes es s && last.contains (act s r,act s u)
def optionsFor (es : List ℕ) (cap : ℕ) (r : List ℕ) :=
  (candidates es cap).filter (fun u => (marks r &&& marks u) == 0)
def Routes (H : Family) (cap : ℕ) (last : PairList) := ∀ A B, Valid H A 4 → Valid H B 4 →
  (0 : Point) ∉ support A → (1 < cap ∨ (0 : Point) ∉ support B) → Disjoint A B →
  ∃ σ : Point ↪ Point, Stable H σ ∧ ∃ q ∈ last, Listed (send σ A) q.1 ∧ Listed (send σ B) q.2
theorem routes_ok {first : List (List ℕ)} {last : PairList} {moves es : List ℕ} {H : Family} {cap : ℕ}
    (ls : Listed H es) (tr : ∀ M ∈ H, M.card = 3)
    (h : liftRows (firstLink es first) (candidates es 1) moves = true)
    (j : ∀ r ∈ first, ∃ ts, liftRows (secondLink es last r) (optionsFor es cap r) ts = true) :
    Routes H cap last := by
  intro A B ga gb ca cb d
  obtain ⟨r,m,eq⟩ := eligible ls tr ga 1 (.inr ca)
  obtain ⟨s,w⟩ := liftRows_mem h m
  simp only [firstLink,Bool.and_eq_true,List.contains_iff_mem] at w
  obtain ⟨i,f,ren⟩ := permutes_ok ls w.1
  obtain ⟨u,n,eq2⟩ := eligible ls tr (gb.move f) cap (by rw [f.hub];exact cb)
  have pick : u ∈ optionsFor es cap (act s r) :=
    List.mem_filter.mpr ⟨n,beq_iff_eq.mpr (apartRows (ren eq) eq2 (send_apart i d))⟩
  obtain ⟨ts,vis⟩ := j _ w.2
  obtain ⟨t,z⟩ := liftRows_mem vis pick
  simp only [secondLink,Bool.and_eq_true,List.contains_iff_mem] at z
  obtain ⟨k,g,next⟩ := permutes_ok ls z.1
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
end Next
end EFL13M33Three.QuadNine.Stripe3.Two
