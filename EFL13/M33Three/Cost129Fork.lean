module
public import EFL13.M33Three.Cost129Pairs
@[expose] public section
namespace EFL13M33Three.Outside.Regular.Cost129
open EFL13Geometry EFL13Completion EFLFan Finset Single Reserve
variable {Q : Family} {T A B : Line} {x y h : Fin 13}

structure Fork (S : Line) (G : Family) (v : Fin 13) (A B : Line) : Prop where
  first : A.card = 2
  second : B.card = 2
  inside : A ⊆ S
  other : B ⊆ S
  apart : ∀ t ∈ A, t ∉ B
  exactStar : atPt G v = {insert v A,insert v B}

theorem Fork.swap {S : Line} {G : Family} (f : Fork S G x A B) : Fork S G x B A :=
  ⟨f.second,f.first,f.other,f.inside,fun t m n => f.apart t n m,
   f.exactStar.trans (pair_comm _ _)⟩

theorem project {v : Fin 13} {F : Line}
    (vs : v ∉ F) (ht : T ∈ tri Q) (vt : v ∈ T) (sz : (F ∩ T).card = 2) :
    (T.erase v).card = 2 ∧ T.erase v ⊆ F := by
  have two : (T.erase v).card = 2 := by rw [card_erase_of_mem vt,(mem_filter.mp ht).2]
  have sub : F ∩ T ⊆ T.erase v := by
    intro w mw
    obtain ⟨wf,wt⟩ := mem_inter.mp mw
    exact mem_erase.mpr ⟨by rintro rfl; contradiction,wt⟩
  have eq := eq_of_subset_of_card_le sub (by omega)
  exact ⟨two,by rw [← eq]; exact inter_subset_left⟩

theorem separate (d : Data Q) (ta : A ∈ tri Q) (tb : B ∈ tri Q)
    (va : x ∈ A) (vb : x ∈ B) (ab : A ≠ B) :
    ∀ t ∈ A.erase x, t ∉ B.erase x := by
  intro t ha hb
  exact (mem_erase.mp ha).1 (card_le_one.mp (d.lin A (mem_filter.mp ta).1 B (mem_filter.mp tb).1 ab)
    t (mem_inter.mpr ⟨(mem_erase.mp ha).2,(mem_erase.mp hb).2⟩) x (mem_inter.mpr ⟨va,vb⟩))

theorem low_fork (d : Data Q) (hx : x ∈ low Q 2) :
    ∃ A B, Fork (low Q 4) (tri Q) x A B := by
  have xv := (mem_filter.mp hx).2
  have no : x ∉ low Q 4 := fun m => by have := (mem_filter.mp m).2; omega
  have edge (T) (ht : T ∈ atPt (tri Q) x) :
      (T.erase x).card = 2 ∧ T.erase x ⊆ low Q 4 := by
    obtain ⟨tt,xt⟩ := mem_filter.mp ht
    apply project no tt xt
    rcases classify d T tt with nh|hh
    · have xn : x ∉ normal Q := fun m => by have := (mem_filter.mp m).2; omega
      obtain ⟨_,sub⟩ := project xn tt xt nh.1
      obtain ⟨z,hz⟩ := card_pos.mp (show 0 < (low Q 4 ∩ T).card by omega)
      obtain ⟨zh,zt⟩ := mem_inter.mp hz
      have zx : z ≠ x := by rintro rfl; contradiction
      have := (mem_filter.mp (sub (mem_erase.mpr ⟨zx,zt⟩))).2
      have := (mem_filter.mp zh).2
      omega
    exact hh.2
  obtain ⟨U,V,ne,eq⟩ := card_eq_two.mp (show (atPt (tri Q) x).card = 2 from xv)
  have hu : U ∈ atPt (tri Q) x := by simp [eq]
  have hv : V ∈ atPt (tri Q) x := by simp [eq]
  obtain ⟨tu,xu⟩ := mem_filter.mp hu
  obtain ⟨tv,xv'⟩ := mem_filter.mp hv
  refine ⟨U.erase x,V.erase x,(edge U hu).1,(edge V hv).1,(edge U hu).2,(edge V hv).2,
    separate d tu tv xu xv' ne,?_⟩
  rw [insert_erase xu,insert_erase xv',eq]

theorem high_spokes (d : Data Q) :
    ∃ h ∈ low Q 4, ∃ i j k l, [i,j,k,l].toFinset = normal Q ∧
      ({h,i,j} : Line) ∈ tri Q ∧ ({h,k,l} : Line) ∈ tri Q := by
  obtain ⟨A,a,B,b,ne,h,m,ha,hb⟩ := repeat_high d
  have no : h ∉ normal Q := fun hn => by
    have := (mem_filter.mp hn).2
    have := (mem_filter.mp m).2
    omega
  obtain ⟨ta,na⟩ := mem_filter.mp a
  obtain ⟨tb,nb⟩ := mem_filter.mp b
  obtain ⟨ca,sa⟩ := project no ta ha na
  obtain ⟨cb,sb⟩ := project no tb hb nb
  obtain ⟨i,j,_,ea⟩ := card_eq_two.mp ca
  obtain ⟨k,l,_,eb⟩ := card_eq_two.mp cb
  refine ⟨h,m,i,j,k,l,?_,by rw [← ea,insert_erase ha]; exact ta,by rw [← eb,insert_erase hb]; exact tb⟩
  have eq : [i,j,k,l].toFinset = A.erase h ∪ B.erase h := by ext; simp [ea,eb]; tauto
  rw [eq]
  apply eq_of_subset_of_card_le (union_subset sa sb)
  rw [card_union_of_disjoint (disjoint_left.mpr (fun {_} => separate d ta tb ha hb ne _)),ca,cb,d.sizes.2.1]

end EFL13M33Three.Outside.Regular.Cost129
