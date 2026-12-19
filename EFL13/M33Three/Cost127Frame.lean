module
public import EFL13.M33Three.Cost127Labels
@[expose] public section
namespace EFL13M33Three.Outside.Regular.Cost127
open EFL13Geometry EFL13Completion EFLFan Finset Single Reserve
variable {Q : Family} {T A B : Line} {x y h : Fin 13}

structure Frame (Q : Family) where
  i : Fin 13
  j : Fin 13
  k : Fin 13
  a : Fin 13
  b : Fin 13
  c : Fin 13
  r : Fin 13
  t : Fin 13
  u : Fin 13
  x : Fin 13
  y : Fin 13
  v : Fin 13
  w : Fin 13
  z : Fin 13
  p : Fin 13
  q : Fin 13
  s : Fin 13
  f : Fin 13
  g : Fin 13
  h : Fin 13
  l : Fin 13
  σ : Equiv.Perm (Fin 13)
  ns : [i,j,k].toFinset = normal Q
  hs : [a,b,c,r,t].toFinset = low Q 4
  ls : [x,y,v,w,z].toFinset = low Q 2
  nn : [i,j,k].map σ = [0,1,2]
  nh : [a,b,c,r,t].map σ = [3,4,5,6,7]
  nl : [x,y,v,w,z].map σ = [8,9,10,11,12]
  first : atPt (tri Q) x = {{x,a,b},{x,c,r}}
  second : atPt (tri Q) y = {{y,a,c},{y,b,u}}
  alt : u = r ∨ u = t
  hp : p ∈ low Q 4
  hq : q ∈ low Q 4
  hS : s ∈ low Q 4
  hf : f ∈ low Q 4
  hg : g ∈ low Q 4
  hh : h ∈ low Q 4
  ll : l ∈ low Q 2
  ij : ({i,j,p} : Line) ∈ ordinary Q
  ik : ({i,k,q} : Line) ∈ ordinary Q
  jk : ({j,k,s} : Line) ∈ ordinary Q
  iv : ({i,f,v} : Line) ∈ mixed Q
  jw : ({j,g,w} : Line) ∈ mixed Q
  kl : ({k,h,l} : Line) ∈ mixed Q

theorem frame (d : Data Q) : Nonempty (Frame Q) := by
  obtain ⟨x,y,xy,px,py⟩ := untouched d
  obtain ⟨a,b,c,r,t,u,hs,fx,fy,alt⟩ := patterns d px py xy
  obtain ⟨i,j,k,v,w,f,g,ns,ij,ik,jk,lv,lw,vw,hf,hg,iv,jw⟩ := order d
  obtain ⟨z,ls⟩ := last_low d px py xy lv lw vw iv jw (by simp) (by simp)
  have ni : i ∈ normal Q := by rw [← ns]; simp
  have nj : j ∈ normal Q := by rw [← ns]; simp
  have nk : k ∈ normal Q := by rw [← ns]; simp
  obtain ⟨p,hp,pij⟩ := regular_edge d ni nj ij
  obtain ⟨q,hq,qik⟩ := regular_edge d ni nk ik
  obtain ⟨s,hS,sjk⟩ := regular_edge d nj nk jk
  obtain ⟨h,hh,l,ll,kl⟩ := third_mixed d nk
  obtain ⟨σ,nn,nh,nl⟩ := label d [i,j,k] [a,b,c,r,t] [x,y,v,w,z] rfl rfl rfl ns hs ls
  exact ⟨⟨i,j,k,a,b,c,r,t,u,x,y,v,w,z,p,q,s,f,g,h,l,σ,ns,hs,ls,nn,nh,nl,
    fx,fy,alt,hp,hq,hS,hf,hg,hh,ll,pij,qik,sjk,iv,jw,kl⟩⟩
end EFL13M33Three.Outside.Regular.Cost127
