module
public import EFL13.M33Three.QuadNineNextRoute
@[expose] public section
namespace EFL13M33Three.QuadNine.Stripe3.Two.Next.Twin
open Cells Finset LL EFL13Completion
open EFL13Geometry (Family)
set_option maxHeartbeats 4800000
set_option maxRecDepth 8192

abbrev Blocks := List (List ℕ × List (List ℕ))
def containsPair (blocks : Blocks) (x y : List ℕ) :=
  blocks.any (fun t => t.1 == x && t.2.contains y)
def link (es : List ℕ) (blocks : Blocks) (r u : List ℕ) (s : ℕ) :=
  permutes es s && (containsPair blocks (act s r) (act s u) ||
    containsPair blocks (act s u) (act s r))
def Found (blocks : Blocks) (A B : Family) :=
  ∃ t ∈ blocks, ∃ y ∈ t.2, Listed A t.1 ∧ Listed B y
def Route (H : Family) (cap : ℕ) (blocks : Blocks) :=
  ∀ A B, Valid H A 4 → Valid H B 4 →
  (1 < cap ∨ (0 : Point) ∉ support A) → Disjoint A B →
  ∃ σ : Point ↪ Point, Stable H σ ∧
    (Found blocks (send σ A) (send σ B) ∨ Found blocks (send σ B) (send σ A))

theorem located {blocks : Blocks} {x y : List ℕ} {A B : Family}
    (h : containsPair blocks x y = true) (ra : Listed A x) (rb : Listed B y) :
    Found blocks A B := by
  simp only [containsPair,List.any_eq_true,Bool.and_eq_true,beq_iff_eq,List.contains_iff_mem] at h
  obtain ⟨t,m,e,n⟩ := h
  exact ⟨t,m,y,n,e.symm ▸ ra,rb⟩

theorem route_ok {first : List (List ℕ)} {blocks : Blocks} {moves es : List ℕ} {H : Family} {cap : ℕ}
    (ls : Listed H es) (tr : ∀ M ∈ H, M.card = 3)
    (h : liftRows (firstLink es first) (candidates es cap) moves = true)
    (j : ∀ r ∈ first, ∃ ts, liftRows (link es blocks r) (optionsFor es 2 r) ts = true) :
    Route H cap blocks := by
  intro A B ga gb ca d
  obtain ⟨r,m,eq⟩ := eligible ls tr ga cap ca
  obtain ⟨s,w⟩ := liftRows_mem h m
  simp only [firstLink,Bool.and_eq_true,List.contains_iff_mem] at w
  obtain ⟨i,f,ren⟩ := permutes_ok ls w.1
  obtain ⟨u,n,eq2⟩ := eligible ls tr (gb.move f) 2 (.inl (by decide))
  have pick : u ∈ optionsFor es 2 (act s r) :=
    List.mem_filter.mpr ⟨n,beq_iff_eq.mpr (apartRows (ren eq) eq2 (send_apart i d))⟩
  obtain ⟨ts,vis⟩ := j _ w.2
  obtain ⟨t,z⟩ := liftRows_mem vis pick
  simp only [link,Bool.and_eq_true,Bool.or_eq_true] at z
  obtain ⟨k,g,next⟩ := permutes_ok ls z.1
  have chain (R : Family) : send (i.trans k) R = send k (send i R) := by
    simp only [send,image_image,Function.comp_def,map_map]
  refine ⟨i.trans k,⟨?_,?_,?_⟩,?_⟩
  · rw [← map_map,f.nine,g.nine]
  · change k (i 0) = 0
    rw [f.zero,g.zero]
  · rw [chain,f.triples,g.triples]
  · rw [chain,chain]
    exact z.2.imp (fun ok => located ok (next (ren eq)) (next eq2))
      (fun ok => located ok (next eq2) (next (ren eq)))
end EFL13M33Three.QuadNine.Stripe3.Two.Next.Twin
