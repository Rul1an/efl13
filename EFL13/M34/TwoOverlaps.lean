module
public import EFL13.M34.Reserved
@[expose] public section

namespace EFLM34Overlap
open Finset EFL13Geometry LL

def Shared (T : Family) (c : EFL13Geometry.Line → Nat) (x y : Fin 13) : Prop :=
  ∃ M ∈ T, ∃ N ∈ T, x ∈ M ∧ y ∈ N ∧ c M = c N

private theorem monochrome_pair {M N : EFL13Geometry.Line} (d : Disjoint M N) :
    ∀ A ∈ ({M,N} : Family), ∀ B ∈ ({M,N} : Family), A ≠ B → Disjoint A B := by
  intro A a B b ne
  simp only [mem_insert,mem_singleton] at a b
  rcases a with rfl | rfl <;> rcases b with rfl | rfl <;> first | exact d | exact d.symm | contradiction

/-- Two specified pair lines acquire a shared triple colour each, even if they share an endpoint. -/
theorem two_overlaps {F T : Family} (g : Space F) (sub : T ⊆ F)
    (tri : ∀ M ∈ T, M.card = 3) (few : T.card ≤ 22)
    {a b x y : Fin 13} (ab : a ≠ b) (xy : x ≠ y)
    (p : ({a,b} : EFL13Geometry.Line) ∈ F) (q : ({x,y} : EFL13Geometry.Line) ∈ F)
    (a1 : 0 < (thru T a).card) (b4 : 4 ≤ (thru T b).card)
    (x2 : 2 ≤ (thru T x).card) (y5 : 5 ≤ (thru T y).card) :
    ∃ c, Valid T c ∧ Shared T c a b ∧ Shared T c x y := by
  obtain ⟨M,m,N,n,am,bn,d⟩ := choose_overlap g sub tri ab p a1 b4
  let A : Family := {M,N}
  let R := T \ A
  have incl : R ⊆ T := sdiff_subset
  have xh := erase_disjoint (T := T) d x
  have yh := erase_disjoint (T := T) d y
  have xx : 0 < (thru R x).card := by change 0 < (thru (T \ {M,N}) x).card; omega
  have yy : 4 ≤ (thru R y).card := by change 4 ≤ (thru (T \ {M,N}) y).card; omega
  obtain ⟨U,u,V,v,xu,yv,e⟩ := choose_overlap g (incl.trans sub) (fun L l => tri L (incl l)) xy q xx yy
  let B : Family := {U,V}
  have absep : Disjoint A B := by
    apply disjoint_left.mpr
    intro L la lb
    rcases (mem_insert.mp lb) with rfl | h
    · exact (mem_sdiff.mp u).2 la
    · obtain rfl := mem_singleton.mp h
      exact (mem_sdiff.mp v).2 la
  have fr : (T \ (A ∪ B)).card ≤ 21 := by
    have incl' : T \ (A ∪ B) ⊆ T.erase M := by
      intro L hl
      obtain ⟨l,out⟩ := mem_sdiff.mp hl
      exact mem_erase.mpr ⟨fun eq => out (eq ▸ mem_union_left _ (mem_insert_self _ _)),l⟩
    have le := card_le_card incl'
    rw [card_erase_of_mem m] at le
    omega
  obtain ⟨c,valid,ca,cb⟩ := reserve_two
    (fun L l K k => g.linear L (sub l) K (sub k)) tri absep (monochrome_pair d) (monochrome_pair e) fr
  exact ⟨c,valid,⟨M,m,N,n,am,bn,(ca M (mem_insert_self _ _)).trans (ca N (mem_insert_of_mem (mem_singleton_self _))).symm⟩,
    ⟨U,incl u,V,incl v,xu,yv,(cb U (mem_insert_self _ _)).trans (cb V (mem_insert_of_mem (mem_singleton_self _))).symm⟩⟩

end EFLM34Overlap
