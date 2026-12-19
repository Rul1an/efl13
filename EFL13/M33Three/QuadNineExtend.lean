module
public import EFL13.PairCompletion
@[expose] public section
namespace EFL13M33Three.QuadNine
open Finset EFL13Geometry

/-- A row of disjoint pairs, with support inside Y. -/
structure Row (Y : Line) (R : Family) : Prop where
  inside : ∀ a ∈ R, a ⊆ Y
  size : ∀ a ∈ R, a.card = 2
  apart : ∀ a ∈ R, ∀ b ∈ R, a ≠ b → Disjoint a b

variable {Y : Line} {A B : Family}

def support (A : Family) := A.biUnion id

theorem Row.card (a : Row Y A) : (support A).card = 2*A.card := by
  have dis : (A : Set Line).PairwiseDisjoint id :=
    fun x hx y hy => a.apart x hx y hy
  rw [support,card_biUnion dis]
  calc
    _ = ∑ _x ∈ A, 2 := sum_congr rfl a.size
    _ = _ := by simp [Nat.mul_comm]

theorem Row.step (a : Row Y A) (b : Row Y B) (size : Y.card = 9)
    (low : A.card < 4) (off : Disjoint A B) :
    ∃ C, A ⊆ C ∧ Row Y C ∧ Disjoint C B ∧ C.card = A.card + 1 := by
  have sub : support A ⊆ Y := by
    intro x h
    obtain ⟨e,he,hx⟩ := mem_biUnion.mp h
    exact a.inside e he hx
  have room : 3 ≤ (Y \ support A).card := by
    rw [card_sdiff_of_subset sub,size,a.card]
    omega
  obtain ⟨T,ts,three⟩ := exists_subset_card_eq room
  obtain ⟨x,y,z,xy,xz,yz,et⟩ := card_eq_three.mp three
  subst T
  have pick : ∃ e : Line, e ⊆ Y \ support A ∧ e.card = 2 ∧ e ∉ B := by
    by_cases h : ({x,y} : Line) ∈ B
    · refine ⟨{x,z},Subset.trans (by simp) ts,card_pair xz,?_⟩
      intro g
      have ne : ({x,y} : Line) ≠ {x,z} := by
        intro e
        have m : y ∈ ({x,z} : Line) := e ▸ (by simp : y ∈ ({x,y} : Line))
        simp only [mem_insert,mem_singleton] at m
        exact m.elim (Ne.symm xy) yz
      exact disjoint_left.mp (b.apart _ h _ g ne) (by simp : x ∈ ({x,y} : Line)) (by simp)
    exact ⟨{x,y},Subset.trans (by simp) ts,card_pair xy,h⟩
  obtain ⟨e,he,pair,notB⟩ := pick
  have fresh (f) (hf : f ∈ A) : Disjoint e f := by
    apply disjoint_left.mpr
    intro w m n
    exact (mem_sdiff.mp (he m)).2 (mem_biUnion.mpr ⟨f,hf,n⟩)
  have notA : e ∉ A := by
    intro g
    have := disjoint_self.mp (fresh e g)
    simp [this] at pair
  refine ⟨insert e A,subset_insert _ _,⟨?_,?_,?_⟩,?_,card_insert_of_notMem notA⟩
  · intro f m
    rcases mem_insert.mp m with rfl|h
    · exact fun _ v => (mem_sdiff.mp (he v)).1
    exact a.inside _ h
  · intro f m
    rcases mem_insert.mp m with rfl|h
    · exact pair
    exact a.size _ h
  · intro f m g n ne
    rcases mem_insert.mp m with rfl|h <;> rcases mem_insert.mp n with rfl|t
    · exact (ne rfl).elim
    · exact fresh _ t
    · exact (fresh _ h).symm
    · exact a.apart _ h _ t ne
  · apply disjoint_left.mpr
    intro f m n
    rcases mem_insert.mp m with rfl|h
    · exact notB n
    exact disjoint_left.mp off h n

theorem Row.extend (b : Row Y B) (size : Y.card = 9)
    (a : Row Y A) (off : Disjoint A B) :
    ∃ C, A ⊆ C ∧ Row Y C ∧ Disjoint C B ∧ C.card = 4 := by
  have sub : support A ⊆ Y := by
    intro x h
    obtain ⟨e,he,hx⟩ := mem_biUnion.mp h
    exact a.inside e he hx
  have bound := card_le_card sub
  rw [a.card,size] at bound
  suffices ∀ n : ℕ, ∀ R, Row Y R → Disjoint R B → R.card + n = 4 →
      ∃ C, R ⊆ C ∧ Row Y C ∧ Disjoint C B ∧ C.card = 4 from
    this (4 - A.card) A a off (by omega)
  intro n
  induction n with
  | zero =>
    intro R u o e
    exact ⟨R,Subset.rfl,u,o,by omega⟩
  | succ n ih =>
    intro R u o e
    obtain ⟨T,s,v,d,t⟩ := Row.step u b size (by omega) o
    obtain ⟨C,j,h⟩ := ih T v d (by omega)
    exact ⟨C,Subset.trans s j,h⟩

theorem extendPair (size : Y.card = 9) (a : Row Y A) (b : Row Y B) (off : Disjoint A B) :
    ∃ C D, A ⊆ C ∧ B ⊆ D ∧ Row Y C ∧ Row Y D ∧ C.card = 4 ∧ D.card = 4 ∧ Disjoint C D := by
  obtain ⟨C,u,c,d,hc⟩ := Row.extend b size a off
  obtain ⟨D,v,e,h,hd⟩ := Row.extend c size b d.symm
  exact ⟨C,D,u,v,c,e,hc,hd,h.symm⟩

end EFL13M33Three.QuadNine
