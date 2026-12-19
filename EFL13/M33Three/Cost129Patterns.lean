module
public import EFL13.M33Three.Cost129Cross
@[expose] public section
namespace EFL13M33Three.Outside.Regular.Cost129
open EFL13Geometry EFL13Completion EFLFan Finset Single Reserve
variable {Q : Family} {T A B : Line} {x y h : Fin 13}

variable {S C D : Line} {G : Family} {a b c r t : Fin 13}

theorem other_edge (g : Fork S G y {a,c} D) (ss : S = insert t ({a,b} ∪ {c,r})) :
    D = {b,r} ∨ D = {b,t} ∨ D = {r,t} := by
  have pos (v) (m : v ∈ D) : v = b ∨ v = r ∨ v = t := by
    have u := g.other m
    have na := g.swap.apart v m
    simp only [ss,mem_insert,mem_union,mem_singleton] at u na
    tauto
  obtain ⟨i,j,ne,eq⟩ := card_eq_two.mp g.second
  have im := pos i (by simp [eq])
  have jm := pos j (by simp [eq])
  rw [eq]
  rcases im with rfl|rfl|rfl <;> rcases jm with rfl|rfl|rfl <;> first
    | contradiction
    | exact .inl rfl
    | exact .inl (pair_comm _ _)
    | exact .inr (.inl rfl)
    | exact .inr (.inl (pair_comm _ _))
    | exact .inr (.inr rfl)
    | exact .inr (.inr (pair_comm _ _))

theorem patterns (d : Data Q) (hx : x ∈ low Q 2) (hy : y ∈ low Q 2) (ne : x ≠ y) :
    ∃ a b c r t u, [a,b,c,r,t].toFinset = low Q 4 ∧
      atPt (tri Q) x = {{x,a,b},{x,c,r}} ∧ atPt (tri Q) y = {{y,a,c},{y,b,u}} ∧
      (u = r ∨ u = t) := by
  obtain ⟨A,B,f⟩ := low_fork d hx
  obtain ⟨U,V,g⟩ := low_fork d hy
  obtain ⟨C,D,k,sub⟩ := choose_cross f g d.sizes.2.2
  obtain ⟨a,b,c,r,rfl,rfl,rfl⟩ := orient f k sub (nonrepeat d hx ne f k) (nonrepeat d hx ne f.swap k)
  obtain ⟨t,ss⟩ := fifth f d.sizes.2.2
  have eq : [a,b,c,r,t].toFinset = low Q 4 := by ext; simp [ss]; tauto
  rcases other_edge k ss with e|e|e
  · exact ⟨a,b,c,r,t,r,eq,f.exactStar,by rw [k.exactStar,e],.inl rfl⟩
  · exact ⟨a,b,c,r,t,t,eq,f.exactStar,by rw [k.exactStar,e],.inr rfl⟩
  refine ⟨c,r,a,b,t,t,?_,f.swap.exactStar,?_,.inr rfl⟩
  · ext; simp [ss]; tauto
  rw [k.exactStar,e,pair_comm a c]
end EFL13M33Three.Outside.Regular.Cost129
