module
public import EFL13.M33Three.LeafPentHit
@[expose] public section
namespace EFL13M33Three.Outside.Regular.Leaf
open EFL13Geometry EFL13Completion EFLFan Finset Walk
variable {Q H R : Family} {L A : Line} {c : Line → C} {i : C}
namespace Pent
open EFLF3 EFL13M33Three.Outside.ShortPure Sharp DoubleStar
variable {x y z p : P} {U V W T D F : Line} {B S : Family} {f : Line → Line}

theorem obstruction (lin : Linear Q) (g : narrow Q x)
    (dx : degree Q x = 5) (b : (remStar Q x).card = 6)
    (inc : S ⊆ atPt (tri Q) x)
    (fail : (S.biUnion (options (remStar Q x))).card < S.card) :
    ∃ F, Plane Q F ∧ x ∈ F := by
  let R := remStar Q x
  let N := S.biUnion (options R)
  let Y := R \ N
  have sub : N ⊆ R := by
    intro V v
    obtain ⟨_,_,u⟩ := mem_biUnion.mp v
    exact (mem_filter.mp u).1
  change N.card < S.card at fail
  change R.card = 6 at b
  change (atPt (tri Q) x).card = 5 at dx
  have lim := card_le_card inc
  obtain ⟨T,t⟩ := card_pos.mp (show 0 < S.card by omega)
  have low : 2 ≤ N.card := (two g b (inc t)).trans (card_le_card
    (show options R T ⊆ N from fun _ u => mem_biUnion.mpr ⟨T,t,u⟩))
  have count : Y.card = R.card - N.card := card_sdiff_of_subset sub
  have bound (U) (u : U ∈ Y) : S.card ≤ 3 ∧ (3 ≤ S.card → U ⊆ S.biUnion id) := by
    obtain ⟨r,n⟩ := mem_sdiff.mp u
    exact hits lin inc r (fun V v clean => n (mem_biUnion.mpr ⟨V,v,mem_filter.mpr ⟨r,clean⟩⟩))
  obtain ⟨U,u⟩ := card_pos.mp (show 0 < Y.card by omega)
  have hi := (bound U u).1
  have size : S.card = 3 := by omega
  have triS (V) (v : V ∈ S) : V ∈ tri Q := (mem_filter.mp (inc v)).1
  have linS : Linear S := fun V v W w =>
    lin V (mem_filter.mp (triS _ v)).1 W (mem_filter.mp (triS _ w)).1
  have eq : (tri S).filter (x ∈ ·) = S := by
    rw [show tri S = S from filter_true_of_mem (fun V v => (mem_filter.mp (triS _ v)).2)]
    exact filter_true_of_mem (fun V v => (mem_filter.mp (inc v)).2)
  have deg : degree S x = 3 := by change ((tri S).filter (x ∈ ·)).card = 3; rw [eq,size]
  have seven := support_size linS x (by omega)
  unfold support at seven
  rw [eq,deg] at seven
  have dis : Disjoint S Y := disjoint_left.mpr fun V v m =>
    (out (mem_sdiff.mp m).1).2 (mem_filter.mp (inc v)).2
  refine ⟨S.biUnion id,saturate (H:=S ∪ Y) lin ?_ ?_ (by omega) ?_,
    mem_biUnion.mpr ⟨T,t,(mem_filter.mp (inc t)).2⟩⟩
  · exact union_subset (fun _ v => triS _ v) (fun _ v => (out (mem_sdiff.mp v).1).1)
  · rw [card_union_of_disjoint dis]
    omega
  intro V v
  rcases mem_union.mp v with m|m
  · exact fun _ hp => mem_biUnion.mpr ⟨V,m,hp⟩
  exact (bound _ m).2 size.ge

end Pent
end EFL13M33Three.Outside.Regular.Leaf
