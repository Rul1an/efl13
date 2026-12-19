module
public import EFL13.F2Q0.CoverLayers
public import Mathlib.Data.Fintype.Perm
@[expose] public section

namespace EFLF2Q0
open Finset

/-- A matching is a permutation graph restricted to a set of rows. -/
def matchingGraph (r : Finset Coord) (p : Equiv.Perm Coord) : Finset Cell :=
  r.image (fun i => (i,p i))

theorem matching_graph_complete {S : Finset Cell} (m : Matching S) :
    ∃ r : Finset Coord, ∃ p : Equiv.Perm Coord, S = matchingGraph r p := by
  obtain ⟨a,b,ab⟩ := matching_to_diag m
  let p := a.trans b.symm
  have relation (q : Cell) (hq : q ∈ S) : q.2 = p q.1 := by
    have mem : (a q.1,b q.2) ∈ diag S.card :=
      ab ▸ mem_image.mpr ⟨q,hq,rfl⟩
    obtain ⟨i,_,e⟩ := mem_image.mp mem
    have e1 : i = a q.1 := congrArg Prod.fst e
    have e2 : i = b q.2 := congrArg Prod.snd e
    change q.2 = b.symm (a q.1)
    rw [← e1,e2,b.symm_apply_apply]
  refine ⟨S.image Prod.fst,p,?_⟩
  ext q
  constructor
  · intro h
    exact mem_image.mpr ⟨q.1,mem_image.mpr ⟨q,h,rfl⟩,Prod.ext rfl (relation q h).symm⟩
  · intro h
    obtain ⟨i,hi,e⟩ := mem_image.mp h
    obtain ⟨x,hx,rfl⟩ := mem_image.mp hi
    have e' : x = q := by
      calc
        x = (x.1,p x.1) := Prod.ext rfl (relation x hx)
        _ = q := e
    exact e' ▸ hx

def matchingCandidates : Finset (Finset Cell) :=
  (((univ : Finset Coord).powerset).product (univ : Finset (Equiv.Perm Coord))).image
    (fun z => matchingGraph z.1 z.2)

theorem matching_mem_candidates {S : Finset Cell} (h : Matching S) :
    S ∈ matchingCandidates := by
  obtain ⟨r,p,rfl⟩ := matching_graph_complete h
  exact mem_image.mpr ⟨(r,p),mem_product.mpr ⟨mem_powerset.mpr (subset_univ _),mem_univ _⟩,rfl⟩

end EFLF2Q0
