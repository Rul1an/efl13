module
public import EFL13.M33Three.LeafPadUniversal
@[expose] public section
namespace EFL13M33Three.Outside.Regular.Leaf
open EFL13Geometry EFL13Completion EFLFan Finset Walk
variable {Q H R : Family} {L A : Line} {c : Line → C} {i : C}
namespace Pad
open EFLF3 EFL13M33Three.Outside.ShortPure Sharp
variable {p q : P} {D : Finset C} {J : Finset (C ⊕ C)}

variable {S : Family} {F : Line}

theorem extendSmall (small : (nbrs S U).card ≤ 5) (six : Six (S.erase U)) :
    Six S := by
  obtain ⟨b,hb⟩ := six
  obtain ⟨i,_,free⟩ := exists_mem_notMem_of_card_lt_card
    (show ((nbrs S U).image b).card < (univ : Finset C).card by
      rw [card_univ,Fintype.card_fin]; exact (card_image_le.trans small).trans_lt (by decide))
  have miss (M : Line) (hm : M ∈ S) (ne : M ≠ U) (meet : (U ∩ M).Nonempty) :
      b M ≠ i := fun e => free (mem_image.mpr ⟨M,mem_filter.mpr ⟨hm,ne,meet⟩,e⟩)
  refine ⟨fun M => if M = U then i else b M,?_⟩
  intro X hx Y hy ne meet
  by_cases a : X = U <;> by_cases q : Y = U <;> simp only [a,q,ite_true,ite_false]
  · exact (ne (a.trans q.symm)).elim
  · subst X
    exact (miss Y hy q meet).symm
  · subst Y
    exact miss X hx a (by rwa [inter_comm])
  exact hb _ (mem_erase.mpr ⟨a,hx⟩) _ (mem_erase.mpr ⟨q,hy⟩) ne meet

theorem critical (lin : Linear Q) (top : ∀ x, degree Q x ≤ 4) (sep : apart Q)
    (sub : S ⊆ tri Q) (bad : ¬ Six S) : ∃ K, Dense Q K ∧ K.Nonempty ∧ ¬ Six K := by
  induction S using Finset.strongInductionOn with
  | _ S ih =>
    by_cases small : ∃ U ∈ S, (nbrs S U).card ≤ 5
    · obtain ⟨T,ht,h⟩ := small
      exact ih _ (erase_ssubset ht) ((erase_subset _ _).trans sub)
        (fun k => bad (extendSmall h k))
    push Not at small
    have non : S.Nonempty := by
      by_contra h
      rw [not_nonempty_iff_eq_empty.mp h] at bad
      exact bad ⟨fun _ => 0,fun _ e => (notMem_empty _ e).elim⟩
    exact ⟨S,⟨lin,top,sep,sub,small⟩,non,bad⟩

theorem Region.seven (r : Region Q S F) (bad : ¬ Six S) : Plane Q F := by
  have g := r.graph
  have linS : Linear S := fun T ht V hv =>
    g.lin T (mem_filter.mp (g.sub ht)).1 V (mem_filter.mp (g.sub hv)).1
  have eq : tri S = S := filter_true_of_mem (fun T h => (mem_filter.mp (g.sub h)).2)
  have deg (x) (hx : x ∈ F) : degree S x = 3 := by unfold degree; rw [eq]; exact r.three x hx
  have seven : F.card = 7 := by
    by_contra ne
    have len : 8 ≤ count S 3 ∧ count S 3 ≤ 13 := by
      change 8 ≤ (tri S).card ∧ (tri S).card ≤ 13
      rw [eq,r.same]
      have := r.size
      omega
    obtain ⟨b,ok⟩ := Support.six linS len (fun T ht x hx => deg x (r.inner T (eq ▸ ht) hx))
    rw [eq] at ok
    exact bad ⟨b,ok⟩
  refine ⟨seven,?_⟩
  intro x hx y hy _
  have sub : support S x ⊆ F := by
    intro i hi
    obtain ⟨U,u,m⟩ := mem_biUnion.mp hi
    have j := (mem_filter.mp u).1
    change U ∈ tri S at j
    rw [eq] at j
    exact r.inner U j m
  have same := eq_of_subset_of_card_le sub (by rw [support_size linS x (by rw [deg x hx]; decide),deg x hx,seven])
  rw [← same] at hy
  obtain ⟨T,ht,yt⟩ := mem_biUnion.mp hy
  obtain ⟨m,xt⟩ := mem_filter.mp ht
  change T ∈ tri S at m
  rw [eq] at m
  exact ⟨T,g.sub m,r.inner T m,xt,yt⟩

theorem sixOrDone (lin : Linear Q) (sz : ∀ T ∈ Q, 2 ≤ T.card) (cap : ∀ T ∈ Q, T.card ≤ 3)
    (t : count Q 3 = 11) (top : ∀ x, degree Q x ≤ 4) (sep : apart Q)
    (small : loss Q ≤ 2) : Six (tri Q) ∨ Colorable Q := by
  by_cases ok : Six (tri Q)
  · exact Or.inl ok
  right
  by_cases pos : 0 < (centres Q).card
  · obtain ⟨K,g,non,bad⟩ := critical lin top sep (Subset.refl _) ok
    exact planeEleven lin sz cap t top sep ((region g non t small pos).seven bad)
  apply Five.degreeThree lin sz cap t.ge
  intro x
  have ne : degree Q x ≠ 4 := fun h =>
    pos (card_pos.mpr ⟨x,mem_filter.mpr ⟨mem_univ _,h⟩⟩)
  have := top x
  omega

end Pad
end EFL13M33Three.Outside.Regular.Leaf
