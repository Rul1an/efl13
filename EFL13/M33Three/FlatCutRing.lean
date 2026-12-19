module
public import EFL13.M33Three.FlatCutShape
@[expose] public section
namespace EFL13M33Three.Outside.Regular.FlatCut
open EFL13Geometry EFL13Completion EFLFan Finset Single Reserve
variable {Q : Family} {T A B : Line} {x y h : Fin 13}
def TwoMissing (Q : Family) :=
  ∃ x ∈ low Q 2, ∃ y ∈ low Q 2, ∃ z ∈ low Q 2, x ≠ y ∧ x ≠ z ∧ y ≠ z ∧
    ({x,y} : Line) ∉ pairs Q ∧ ({x,z} : Line) ∉ pairs Q

def Ring (Q : Family) (a : Fin 13) :=
  ∃ b u v, a ≠ b ∧ a ≠ u ∧ a ≠ v ∧ b ≠ u ∧ b ≠ v ∧ u ≠ v ∧
    low Q 2 = {a,b,u,v} ∧ ({a,b} : Line) ∈ pairs Q ∧ ({b,u} : Line) ∈ pairs Q ∧
    ({u,v} : Line) ∈ pairs Q ∧ ({v,a} : Line) ∈ pairs Q

theorem ring_of_few (n : (low Q 2).card = 4) (hx : x ∈ low Q 2) (few : ¬ TwoMissing Q) :
    Ring Q x := by
  obtain ⟨b,u,v,bu,bv,uv,eq⟩ := card_eq_three.mp
    (show ((low Q 2).erase x).card = 3 by rw [card_erase_of_mem hx,n])
  obtain ⟨bx,hb⟩ := mem_erase.mp (show b ∈ (low Q 2).erase x by rw [eq]; simp)
  obtain ⟨ux,hu⟩ := mem_erase.mp (show u ∈ (low Q 2).erase x by rw [eq]; simp)
  obtain ⟨vx,hv⟩ := mem_erase.mp (show v ∈ (low Q 2).erase x by rw [eq]; simp)
  have both {p q r} (hp : p ∈ low Q 2) (hq : q ∈ low Q 2) (hr : r ∈ low Q 2)
      (pq : p ≠ q) (pr : p ≠ r) (qr : q ≠ r) :
      ({p,q} : Line) ∈ pairs Q ∨ ({p,r} : Line) ∈ pairs Q := by
    by_contra! h
    exact few ⟨p,hp,q,hq,r,hr,pq,pr,qr,h⟩
  have all : low Q 2 = {x,b,u,v} := by rw [← eq,insert_erase hx]
  have h1 := both hx hb hu bx.symm ux.symm bu
  have h2 := both hx hb hv bx.symm vx.symm bv
  have h3 := both hx hu hv ux.symm vx.symm uv
  have h4 := both hb hx hu bx bu ux.symm
  have h5 := both hb hx hv bx bv vx.symm
  have h6 := both hb hu hv bu bv uv
  have h7 := both hu hx hb ux bu.symm bx.symm
  have h8 := both hu hx hv ux uv vx.symm
  have h9 := both hu hb hv bu.symm uv bv
  have h10 := both hv hx hb vx bv.symm bx.symm
  have h11 := both hv hx hu vx uv.symm ux.symm
  have h12 := both hv hb hu bv.symm uv.symm bu
  simp only [pair_comm] at h1 h2 h3 h4 h5 h6 h7 h8 h9 h10 h11 h12
  by_cases one : ({x,b} : Line) ∈ pairs Q ∧ ({b,u} : Line) ∈ pairs Q ∧
      ({u,v} : Line) ∈ pairs Q ∧ ({v,x} : Line) ∈ pairs Q
  · exact ⟨b,u,v,bx.symm,ux.symm,vx.symm,bu,bv,uv,all,one⟩
  by_cases two : ({x,u} : Line) ∈ pairs Q ∧ ({u,b} : Line) ∈ pairs Q ∧
      ({b,v} : Line) ∈ pairs Q ∧ ({v,x} : Line) ∈ pairs Q
  · exact ⟨u,b,v,ux.symm,bx.symm,vx.symm,bu.symm,uv,bv,by rw [all,insert_comm b u],two⟩
  refine ⟨b,v,u,bx.symm,vx.symm,ux.symm,bv,bu,uv.symm,by rw [all,pair_comm u v],?_⟩
  simp only [pair_comm] at one two ⊢
  grind only
end EFL13M33Three.Outside.Regular.FlatCut
