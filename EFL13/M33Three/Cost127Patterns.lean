module
public import EFL13.M33Three.Cost127Clean
@[expose] public section
namespace EFL13M33Three.Outside.Regular.Cost127
open EFL13Geometry EFL13Completion EFLFan Finset Single Reserve
variable {Q : Family} {T A B : Line} {x y h : Fin 13}

theorem separate (d : Data Q) (ta : A ∈ tri Q) (tb : B ∈ tri Q)
    (va : x ∈ A) (vb : x ∈ B) (ab : A ≠ B) :
    ∀ t ∈ A.erase x, t ∉ B.erase x := by
  intro t ha hb
  exact (mem_erase.mp ha).1 (card_le_one.mp (d.lin A (mem_filter.mp ta).1 B (mem_filter.mp tb).1 ab)
    t (mem_inter.mpr ⟨(mem_erase.mp ha).2,(mem_erase.mp hb).2⟩) x (mem_inter.mpr ⟨va,vb⟩))

theorem low_fork (d : Data Q) (hx : Pure Q x) :
    ∃ A B, Cost129.Fork (low Q 4) (tri Q) x A B := by
  have xv := (mem_filter.mp hx.1).2
  have no : x ∉ low Q 4 := fun m => by have := (mem_filter.mp m).2; omega
  have edge (T) (ht : T ∈ atPt (tri Q) x) :
      (T.erase x).card = 2 ∧ T.erase x ⊆ low Q 4 := by
    obtain ⟨tt,xt⟩ := mem_filter.mp ht
    exact Cost129.project no tt xt (hx.2 T tt xt)
  obtain ⟨U,V,ne,eq⟩ := card_eq_two.mp (show (atPt (tri Q) x).card = 2 from xv)
  have hu : U ∈ atPt (tri Q) x := by simp [eq]
  have hv : V ∈ atPt (tri Q) x := by simp [eq]
  obtain ⟨tu,xu⟩ := mem_filter.mp hu
  obtain ⟨tv,xv'⟩ := mem_filter.mp hv
  refine ⟨U.erase x,V.erase x,(edge U hu).1,(edge V hv).1,(edge U hu).2,(edge V hv).2,
    separate d tu tv xu xv' ne,?_⟩
  rw [insert_erase xu,insert_erase xv',eq]

theorem nonrepeat (d : Data Q) (hx : x ∈ low Q 2) (ne : x ≠ y)
    (f : Cost129.Fork (low Q 4) (tri Q) x A B) (g : Cost129.Fork (low Q 4) (tri Q) y C D) :
    C ≠ A := by
  rintro rfl
  have ax : insert x C ∈ atPt (tri Q) x := by rw [f.exactStar]; simp
  have ay : insert y C ∈ atPt (tri Q) y := by rw [g.exactStar]; simp
  have neq : insert x C ≠ insert y C := by
    intro eq
    have m : x ∈ insert y C := eq ▸ mem_insert_self _ _
    have := (mem_filter.mp (g.inside ((mem_insert.mp m).resolve_left ne))).2
    have := (mem_filter.mp hx).2
    omega
  have le := d.lin _ (mem_filter.mp (mem_filter.mp ax).1).1 _ (mem_filter.mp (mem_filter.mp ay).1).1 neq
  have sub : C ⊆ insert x C ∩ insert y C := subset_inter (subset_insert _ _) (subset_insert _ _)
  have := (card_le_card sub).trans le
  have := g.first
  omega

theorem patterns (d : Data Q) (hx : Pure Q x) (hy : Pure Q y) (ne : x ≠ y) :
    ∃ a b c r t u, [a,b,c,r,t].toFinset = low Q 4 ∧
      atPt (tri Q) x = {{x,a,b},{x,c,r}} ∧ atPt (tri Q) y = {{y,a,c},{y,b,u}} ∧
      (u = r ∨ u = t) := by
  obtain ⟨A,B,f⟩ := low_fork d hx
  obtain ⟨U,V,g⟩ := low_fork d hy
  obtain ⟨C,D,k,sub⟩ := Cost129.choose_cross f g d.sizes.2.2
  obtain ⟨a,b,c,r,rfl,rfl,rfl⟩ := Cost129.orient f k sub (nonrepeat d hx.1 ne f k) (nonrepeat d hx.1 ne f.swap k)
  obtain ⟨t,ss⟩ := Cost129.fifth f d.sizes.2.2
  have eq : [a,b,c,r,t].toFinset = low Q 4 := by ext; simp [ss]; tauto
  rcases Cost129.other_edge k ss with e|e|e
  · exact ⟨a,b,c,r,t,r,eq,f.exactStar,by rw [k.exactStar,e],.inl rfl⟩
  · exact ⟨a,b,c,r,t,t,eq,f.exactStar,by rw [k.exactStar,e],.inr rfl⟩
  refine ⟨c,r,a,b,t,t,?_,f.swap.exactStar,?_,.inr rfl⟩
  · ext; simp [ss]; tauto
  rw [k.exactStar,e,pair_comm a c]
end EFL13M33Three.Outside.Regular.Cost127
