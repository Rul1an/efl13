module
public import EFL13.M33Three.FlatCutBudget
@[expose] public section
namespace EFL13M33Three.Outside.Regular.FlatCut
open EFL13Geometry EFL13Completion EFLFan Finset Single Reserve
variable {Q : Family} {T A B : Line} {x y h : Fin 13}
variable {G : Family}
structure Spent (Q G : Family) : Prop where
  sub : G ⊆ tri Q
  paid : 4 ≤ ∑ T ∈ G, fee Q T

theorem single_spent (d : Data Q) (f : FourLow Q) (ht : T ∈ tri Q) (all : T ⊆ low Q 2) : Spent Q {T} := by
  refine ⟨singleton_subset_iff.mpr ht,?_⟩
  have le := (disjoint_load d f ht).1
  have eq : (low Q 2 ∩ T).card = 3 := by rw [inter_eq_right.mpr all,(mem_filter.mp ht).2]
  rw [sum_singleton,fee]
  omega

theorem Spent.small (s : Spent Q G) (d : Data Q) (f : FourLow Q) :
    ∑ T ∈ tri Q \ G, fee Q T ≤ 1 := by
  have eq := sum_sdiff s.sub (f:=fee Q)
  rw [total_fee d f] at eq
  have := s.paid
  omega

theorem Spent.real (s : Spent Q G) (d : Data Q) (f : FourLow Q) (cov : Covers Q)
    (cap : ∀ L ∈ Q, L.card ≤ 3) (hx : x ∈ low Q 2) (hy : y ∈ low Q 2) (xy : x ≠ y)
    (sep : ∀ L ∈ G, x ∈ L → y ∉ L) : ({x,y} : Line) ∈ pairs Q := by
  by_contra miss
  obtain ⟨L,hl,xl,yl⟩ := bad_pair d.lin cov cap xy miss
  have m : L ∈ tri Q \ G := mem_sdiff.mpr ⟨hl,fun g => sep L g xl yl⟩
  have le := (single_le_sum (f:=fee Q) (fun _ _ => Nat.zero_le _) m).trans (s.small d f)
  have := joint d f hl hx hy xy xl yl
  omega

theorem Spent.pick (s : Spent Q G) (d : Data Q) (f : FourLow Q)
    (hx : x ∈ low Q 2) (free : ∀ L ∈ G, x ∉ L) :
    ∃ T ∈ tri Q, x ∈ T ∧ Six ((tri Q).erase T) ∧ ∀ p ∈ T, p ≠ x → degree Q p = 4 := by
  have sub : atPt (tri Q) x ⊆ tri Q \ G := by
    intro L hl
    obtain ⟨m,xl⟩ := mem_filter.mp hl
    exact mem_sdiff.mpr ⟨m,fun g => free L g xl⟩
  have dx : (atPt (tri Q) x).card = 2 := (mem_filter.mp hx).2
  have cheap : ∃ T ∈ atPt (tri Q) x, fee Q T = 0 := by
    by_contra! no
    have le := sum_le_sum (s:=atPt (tri Q) x) (f:=fun _ => 1) (g:=fee Q)
      (fun T ht => Nat.one_le_iff_ne_zero.mpr (no T ht))
    have cap := (sum_le_sum_of_subset sub (f:=fee Q)).trans (s.small d f)
    rw [sum_const,smul_eq_mul,dx] at le
    omega
  obtain ⟨T,ht,zero⟩ := cheap
  obtain ⟨h,xt⟩ := mem_filter.mp ht
  have pos := card_pos.mpr (show (low Q 2 ∩ T).Nonempty from ⟨x,mem_inter.mpr ⟨hx,xt⟩⟩)
  have big : 2 ≤ (high Q ∩ T).card := by unfold fee at zero; omega
  have bound : (high Q \ T).card ≤ 2 := by
    have := (low_four d f).2.1
    have := card_sdiff_add_card_inter (high Q) T
    omega
  refine ⟨T,h,xt,six_after d.lin d.count13 d.flat d.top h bound,?_⟩
  obtain ⟨a,atT,_,rest⟩ := shape d f h big
  have : x = a := by
    by_contra ne
    have := rest x xt ne
    change degree Q x = 2 at dx
    omega
  exact this.symm ▸ rest
end EFL13M33Three.Outside.Regular.FlatCut
