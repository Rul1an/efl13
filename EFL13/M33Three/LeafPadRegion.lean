module
public import EFL13.M33Three.LeafPadModulo
@[expose] public section
namespace EFL13M33Three.Outside.Regular.Leaf
open EFL13Geometry EFL13Completion EFLFan Finset Walk
variable {Q H R : Family} {L A : Line} {c : Line → C} {i : C}
namespace Pad
open EFLF3 EFL13M33Three.Outside.ShortPure Sharp
variable {p q : P} {D : Finset C} {J : Finset (C ⊕ C)}

structure Region (Q : Family) (S : Family) (F : Line) : Prop where
  graph : Dense Q S
  inner : ∀ U ∈ S, U ⊆ F
  sub : F ⊆ high Q ∪ centres Q
  three : ∀ x ∈ F, d S x = 3
  size : 7 ≤ F.card ∧ F.card ≤ 8
  same : S.card = F.card

variable {S : Family} {F : Line}
theorem region (g : Dense Q S) (non : S.Nonempty) (t : count Q 3 = 11)
    (loss2 : loss Q ≤ 2) (pos : 0 < (centres Q).card) : Region Q S (S.biUnion id) := by
  let B : Line := S.biUnion id
  have min3 (x : P) (hx : x ∈ B) : 3 ≤ d S x := by
    obtain ⟨U,u,m⟩ := mem_biUnion.mp hx
    by_contra! h
    have d := (g.lowLink u m (by omega)).1
    have positive : 0 < (twos S).card := card_pos.mpr ⟨x,mem_filter.mpr ⟨mem_univ _,d⟩⟩
    have := noTwo g t loss2
    omega
  have sub : B ⊆ high Q ∪ centres Q := by
    intro x hx
    have := (min3 x hx).trans (g.le x)
    have := g.top x
    simp only [high,centres,mem_union,mem_filter,mem_univ,true_and]
    omega
  have bound : B.card ≤ 8 := by
    have := excess g.top t
    have := (card_le_card sub).trans (card_union_le _ _)
    omega
  have inner (T) (ht : T ∈ S) : T ⊆ B := fun _ hz => mem_biUnion.mpr ⟨T,ht,hz⟩
  have eq : tri S = S := filter_true_of_mem (fun T h => (mem_filter.mp (g.sub h)).2)
  have linS : Linear S := fun T ht V hv =>
    g.lin T (mem_filter.mp (g.sub ht)).1 V (mem_filter.mp (g.sub hv)).1
  have deg (x) (hx : x ∈ B) : d S x = 3 ∧ 7 ≤ B.card := by
    have inc : support S x ⊆ B := by
      intro i hi
      obtain ⟨U,u,m⟩ := mem_biUnion.mp hi
      have j := (mem_filter.mp u).1
      change U ∈ tri S at j
      rw [eq] at j
      exact inner U j m
    have a : degree S x = d S x := by unfold degree; rw [eq]; rfl
    have := min3 x hx
    have le := card_le_card inc
    rw [support_size linS _ (by omega)] at le
    omega
  obtain ⟨U,u⟩ := non
  have := (mem_filter.mp (g.sub u)).2
  obtain ⟨x,hx⟩ := card_pos.mp (by omega : 0 < U.card)
  refine ⟨g,inner,sub,fun x h => (deg x h).1,⟨(deg x (inner U u hx)).2,bound⟩,?_⟩
  have h := incidence S B
  have val (T) (ht : T ∈ S) : (B ∩ T).card = 3 := by
    rw [inter_eq_right.mpr (inner T ht),(mem_filter.mp (g.sub ht)).2]
  have dp (x) (hx : x ∈ B) : degree S x = 3 := by unfold degree; rw [eq]; exact (deg x hx).1
  rw [sum_congr rfl dp,eq,sum_congr rfl val,sum_const,sum_const,smul_eq_mul,smul_eq_mul] at h
  change S.card = B.card
  omega

end Pad
end EFL13M33Three.Outside.Regular.Leaf
