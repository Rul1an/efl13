module
public import EFL13.M33Three.LeafPadOutside
public import EFL13.M33Three.PadShape
@[expose] public section
namespace EFL13M33Three.Outside.Regular.Leaf
open EFL13Geometry EFL13Completion EFLFan Finset Walk
variable {Q H R : Family} {L A : Line} {c : Line → C} {i : C}
namespace Pad
open EFLF3 EFL13M33Three.Outside.ShortPure Sharp
variable {p q : P} {D : Finset C} {J : Finset (C ⊕ C)}

variable {S : Family} {F : Line}
theorem Region.plane (r : Region Q S F) (zero : degree Q p = 0)
    (t : count Q 3 = 11) (loss2 : loss Q ≤ 2) :
    (centres Q).card = 2 ∧ F = high Q ∪ centres Q ∧ Plane Q F := by
  have g := r.graph
  have two : (centres Q).card = 2 := by
    have := twoMax g.sep t
    have bad : ¬ (centres Q).card ≤ 1 := r.outside zero t
    omega
  have le := excess g.top t
  have bound := card_union_le (high Q) (centres Q)
  have size := r.size
  have := card_le_card r.sub
  have seven : F.card = 7 := by omega
  refine ⟨two,eq_of_subset_of_card_le r.sub (by omega),seven,?_⟩
  intro x hx y hy _
  have linS : Linear S := fun T ht V hv =>
    g.lin T (mem_filter.mp (g.sub ht)).1 V (mem_filter.mp (g.sub hv)).1
  have eq : tri S = S := filter_true_of_mem (fun T h => (mem_filter.mp (g.sub h)).2)
  have deg : degree S x = 3 := by unfold degree; rw [eq]; exact r.three x hx
  have sub : support S x ⊆ F := by
    intro i hi
    obtain ⟨U,u,m⟩ := mem_biUnion.mp hi
    have j := (mem_filter.mp u).1
    change U ∈ tri S at j
    rw [eq] at j
    exact r.inner U j m
  have same := eq_of_subset_of_card_le sub (by rw [support_size linS x (by omega),deg,seven])
  rw [← same] at hy
  obtain ⟨T,ht,yt⟩ := mem_biUnion.mp hy
  obtain ⟨m,xt⟩ := mem_filter.mp ht
  change T ∈ tri S at m
  rw [eq] at m
  exact ⟨T,g.sub m,r.inner T m,xt,yt⟩

theorem limitZero (lin : Linear Q) (sz : ∀ T ∈ Q, 2 ≤ T.card) (cap : ∀ T ∈ Q, T.card ≤ 3)
    (t : count Q 3 = 11) (top : ∀ x, degree Q x ≤ 4) (sep : apart Q)
    (zero : degree Q p = 0) (loss2 : loss Q ≤ 2) (no : ¬ Colorable Q) :
    (centres Q).card = 2 ∧ Plane Q (high Q ∪ centres Q) := by
  have pos : 0 < (centres Q).card := by
    by_contra n
    apply no
    apply Five.degreeThree lin sz cap t.ge
    intro x
    have ne : degree Q x ≠ 4 := fun h =>
      n (card_pos.mpr ⟨x,mem_filter.mpr ⟨mem_univ _,h⟩⟩)
    have := top x
    omega
  have low (x) (ne : x ≠ p) : 2 ≤ degree Q x := by
    have split := sum_erase_add _ (fun y => 2 - degree Q y) (mem_univ p)
    have h := single_le_sum (f:=fun z => 2 - degree Q z) (fun _ _ => Nat.zero_le _)
      (mem_erase.mpr ⟨ne,mem_univ x⟩)
    unfold loss at loss2
    rw [← split,zero] at loss2
    omega
  have fail : ¬ Degenerate 5 (tri Q) :=
    fun h => no (isolated lin sz cap t top sep zero low (colour_of_degenerate h))
  unfold Degenerate at fail
  push Not at fail
  obtain ⟨S,sub,non,big⟩ := fail
  have g : Dense Q S := ⟨lin,top,sep,sub,big⟩
  obtain ⟨two,eq,pl⟩ := (region g non t loss2 pos).plane zero t loss2
  rw [eq] at pl
  exact ⟨two,pl⟩

end Pad
end EFL13M33Three.Outside.Regular.Leaf
