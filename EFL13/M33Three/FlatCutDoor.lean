module
public import EFL13.M33Three.FlatCutPick
@[expose] public section
namespace EFL13M33Three.Outside.Regular.FlatCut
open EFL13Geometry EFL13Completion EFLFan Finset Single Reserve
variable {Q : Family} {T A B : Line} {x y h : Fin 13}
structure Data (Q : Family) : Prop where
  lin : Linear Q
  count13 : count Q 3 = 13
  flat : Flat Q
  top : ∀ p, degree Q p ≤ 4
  histogram : hist Q ∈ Cost127.pending

theorem Data.pos (d : Data Q) (p) : 0 < degree Q p := by
  have v := d.histogram
  simp only [hist,Prod.mk.injEq,Cost127.pending,List.mem_cons,List.not_mem_nil,or_false] at v
  have e : (low Q 0).card = 0 := by omega
  by_contra! h
  have m : p ∈ low Q 0 := mem_filter.mpr ⟨mem_univ _,by omega⟩
  rw [card_eq_zero.mp e] at m
  exact notMem_empty _ m

def Target (Q : Family) (T : Line) :=
    ((high Q).card = 4 ∧ 2 ≤ (high Q ∩ T).card ∧ (low Q 1 ∩ T).card = 0) ∨
    ((high Q).card = 3 ∧ 1 ≤ (high Q ∩ T).card ∧ Clean Q T)

theorem door (d : Data Q) :
    ∃ T ∈ tri Q, Six ((tri Q).erase T) ∧ Target Q T := by
  have v := d.histogram
  simp only [hist,Prod.mk.injEq,Cost127.pending,List.mem_cons,List.not_mem_nil,or_false] at v
  have h := congrArg Finset.card (number d.top)
  have ex : ∃ T ∈ tri Q, Target Q T := by
    by_cases fourH : (high Q).card = 4
    · obtain ⟨T,ht,two,zero⟩ := four d.count13 d.top fourH (by omega)
      exact ⟨T,ht,.inl ⟨fourH,two,zero⟩⟩
    have e : (high Q).card = 3 := by omega
    obtain ⟨T,ht,one,cl⟩ := three d.top e (by omega) (by omega) d.pos
    exact ⟨T,ht,.inr ⟨e,one,cl⟩⟩
  obtain ⟨T,ht,m⟩ := ex
  refine ⟨T,ht,six_after d.lin d.count13 d.flat d.top ht ?_,m⟩
  have := card_sdiff_add_card_inter (high Q) T
  unfold Target at m
  omega

theorem finish_pairs {S : Family} (d : Data Q)
    (sizes : ∀ L ∈ Q, L.card = 2 ∨ L.card = 3)
    (ok : Six S) (kept : (tri Q).erase T ⊆ S)
    (extra : ∀ p, 6 + (if p ∈ T then 1 else 0) ≤
      2 * degree Q p + (atPt (pairs Q ∩ S) p).card) : Colorable Q := by
  have room (p) : (atPt (pairs Q \ S) p).card + (atPt (pairs Q ∩ S) p).card ≤
      13 - (2 * degree Q p + 1) := by
    have h := pairs_bound d.lin p (d.pos p)
    have a : atPt (pairs Q \ S) p = atPt (pairs Q) p \ S := by ext; simp [atPt]; tauto
    have b : atPt (pairs Q ∩ S) p = atPt (pairs Q) p ∩ S := by ext; simp [atPt]; tauto
    rwa [a,b,card_sdiff_add_card_inter]
  apply Reserve.finish (fun L l => by have := sizes L l; omega)
    (fun L l => by have := sizes L l; omega) ok kept
  · intro p
    have := room p
    have := extra p
    omega
  intro p pt
  have := room p
  have := extra p
  rw [ite_eq_left pt] at this
  omega
end EFL13M33Three.Outside.Regular.FlatCut
