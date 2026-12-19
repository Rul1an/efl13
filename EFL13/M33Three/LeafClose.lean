module
public import EFL13.M33Three.LeafChoose
public import EFL13.M33Three.LeafInsert
@[expose] public section
namespace EFL13M33Three.Outside.Regular.Leaf
open EFL13Geometry EFL13Completion EFLFan Finset Single Reserve FlatCut
variable {Q S : Family} {T A B : Line} {x y a b p q u v w z : Fin 13}
theorem Hard.pair (s : Hard Q A) (d : Data Q) (cov : Covers Q)
    (cap : ∀ L ∈ Q, L.card ≤ 3) (lx : x ∈ minor Q) (ly : y ∈ minor Q)
    (xy : x ≠ y) (out : x ∉ A) : ({x,y} : Line) ∈ pairs Q := by
  by_contra miss
  obtain ⟨L,lt,xl,yl⟩ := bad_pair d.lin cov cap xy miss
  have ne : L ≠ A := by grind
  have := s.other L lt ne
  have := joint d lt lx ly xy xl yl
  omega

theorem colour (d : Data Q) (f : Level Q) (cov : Covers Q)
    (sz : ∀ L ∈ Q, L.card = 2 ∨ L.card = 3) : Colorable Q := by
  by_cases all : Complete Q
  · exact complete_case d f cov sz all
  have cap (L) (hl : L ∈ Q) : L.card ≤ 3 := by have := sz L hl; omega
  obtain ⟨A,s⟩ := hard d f cov cap all
  obtain ⟨T,x,a,b,r,out⟩ := s.choose d f
  obtain ⟨mx,ma,mb⟩ := r.bounds
  have lx : x ∈ minor Q := mem_filter.mpr ⟨mem_univ _,r.dx.le.trans (by decide)⟩
  have la : a ∈ minor Q := mem_filter.mpr ⟨mem_univ _,r.da.le⟩
  have lb : b ∈ minor Q := mem_filter.mpr ⟨mem_univ _,r.db.le⟩
  have real (i) (hi : i ∈ minor Q) (j) (hj : j ∈ normal Q) := s.helper d cov cap hi hj
  rcases out with free|free
  · obtain ⟨R,ok,sub,sx,sa,sb⟩ := insert_all d f r.six mx ma mb lx la lb r.xa r.xb r.ab
      (s.pair d cov cap lx la r.xa free) (s.pair d cov cap lx lb r.xb free) real
    exact r.apply d sz ok sub sx sa sb
  obtain ⟨R,ok,sub,sa,sx,sb⟩ := insert_all d f r.six ma mx mb la lx lb r.xa.symm r.ab r.xb
    (s.pair d cov cap la lx r.xa.symm free) (s.pair d cov cap la lb r.ab free) real
  exact r.apply d sz ok sub sx sa sb

def Remainder (Q : Family) : Prop :=
  125 ≤ energy Q ∧ (Steep Q ∨
    (Pivot Q ∧ Flat Q ∧ (∀ p, degree Q p ≤ 4) ∧ hist Q = (0,1,1,8,3)))

theorem restrict (lin : Linear Q) (t : count Q 3 = 13) (cov : Covers Q)
    (sz : ∀ L ∈ Q, L.card = 2 ∨ L.card = 3)
    (domain : Domain Q) (no : ¬ Colorable Q) : Remainder Q := by
  obtain ⟨le,alt⟩ := FlatCut.restrict lin t cov sz domain no
  refine ⟨le,?_⟩
  rcases alt with steep|⟨piv,f,top,m⟩
  · exact .inl steep
  refine .inr ⟨piv,f,top,?_⟩
  simp only [FlatCut.pending,List.mem_cons,List.not_mem_nil,or_false] at m
  rcases m with e|e
  · have h : hist Q ∈ Cost127.pending := by rw [e]; simp [Cost127.pending]
    exact (no (colour ⟨lin,t,f,top,h⟩ e cov sz)).elim
  exact e
end EFL13M33Three.Outside.Regular.Leaf
