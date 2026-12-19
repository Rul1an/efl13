module
public import EFL13.M33Three.ShortReserveDegree
@[expose] public section
namespace EFL13M33Three.Outside.Regular.Walk
open EFL13Geometry EFL13Completion EFLFan Finset
variable {Q : Family} {c : Line → C} {x y : P}

theorem starCover (lin : Linear Q) (cov : Covers Q) (sz : ∀ L ∈ Q, 2 ≤ L.card)
    (cap : ∀ L ∈ Q, L.card ≤ 3) (top : ∀ p, degree Q p ≤ 3)
    (lo : 11 ≤ count Q 3) (hi : count Q 3 ≤ 12)
    (dx : degree Q x = 0) (low : ∀ p, p ≠ x → 2 ≤ degree Q p) : Colorable Q := by
  rcases six_or_colour lin sz cap top lo hi with done|⟨six,_⟩
  · exact done
  obtain ⟨c,ok,small⟩ := balance hi six
  let Edge := fun p q : P => p ∈ weak Q ∧ q ∈ weak Q ∧ ({p,q} : Line) ∈ pairs Q
  obtain ⟨z,choice⟩ : ∃ z : C, (∃ p q, Edge p q) →
      ∃ p q, Edge p q ∧ z ∉ (atPt (tri Q) p ∪ atPt (tri Q) q).image c := by
    by_cases edge : ∃ p q, Edge p q
    · obtain ⟨p,q,e⟩ := edge
      have l : (atPt (tri Q) p).card = 2 := (mem_filter.mp e.1).2
      have r : (atPt (tri Q) q).card = 2 := (mem_filter.mp e.2.1).2
      obtain ⟨z,_,miss⟩ := exists_mem_notMem_of_card_lt_card
        (show ((atPt (tri Q) p ∪ atPt (tri Q) q).image c).card < (univ : Finset C).card by
          rw [card_univ,Fintype.card_fin]
          exact (card_image_le.trans (card_union_le _ _)).trans_lt (by omega))
      exact ⟨z,fun _ => ⟨p,q,e,miss⟩⟩
    exact ⟨0,fun h => (edge h).elim⟩
  obtain ⟨f,b,inj,all,valid,held⟩ := reserveStar ok top small lo dx z
  let H := tri Q ∪ moved Q x f
  let R := pairs Q \ moved Q x f
  have pair : Pairs R := fun _ h => (mem_filter.mp (mem_sdiff.mp h).1).2
  obtain ⟨bound,r⟩ := starDegree lin cov cap dx low inj all
  have endgame : ∃ u : Line → Fin 13, Valid (H ∪ R) u := by
    by_cases edge : ∃ p q, Edge p q
    · obtain ⟨p,q,⟨pw,qw,t⟩,miss⟩ := choice edge
      have out : ({p,q} : Line) ∉ moved Q x f := by
        intro h
        obtain ⟨i,e⟩ := (mem_filter.mp h).2
        have hx : x ∈ ({p,q} : Line) := by rw [e]; simp
        have := (mem_filter.mp pw).2
        have := (mem_filter.mp qw).2
        simp only [mem_insert,mem_singleton] at hx
        rcases hx with rfl|rfl <;> omega
      have e : ({p,q} : Line) ∈ R := mem_sdiff.mpr ⟨t,out⟩
      have fresh : ({p,q} : Line) ∉ H := by
        intro m
        have := (mem_filter.mp ((mem_union.mp m).resolve_right out)).2
        have := pair _ e
        omega
      have free : z ∉ (atPt H p ∪ atPt H q).image b := by
        intro m
        obtain ⟨T,ht,tz⟩ := mem_image.mp m
        apply miss
        rcases mem_union.mp ht with i|i
        · obtain ⟨j,l⟩ := mem_filter.mp i
          obtain ⟨s,a⟩ := held _ j tz
          exact mem_image.mpr ⟨T,mem_union_left _ (mem_filter.mpr ⟨s,l⟩),a⟩
        obtain ⟨j,l⟩ := mem_filter.mp i
        obtain ⟨s,a⟩ := held _ j tz
        exact mem_image.mpr ⟨T,mem_union_right _ (mem_filter.mpr ⟨s,l⟩),a⟩
      obtain ⟨u,hu,_⟩ := specified b valid fresh free
      have lim (v) : d (R.erase {p,q}) v ≤ 7 := by
        exact le_trans (card_le_card (filter_subset_filter _ (erase_subset _ _))) (bound v)
      obtain ⟨v,hv,_⟩ := last (fun _ m => pair _ (mem_erase.mp m).2) lim
        (broken pair (deficit top lo dx) bound r pw e) u hu
      have eq : insert {p,q} H ∪ R.erase {p,q} = H ∪ R := by
        rw [insert_union,← union_insert,insert_erase e]
      rw [eq] at hv
      exact ⟨v,hv⟩
    have th : Thin R := by
      intro p q s hp hq _ pq _
      have m := r p q hp hq pq
      exact (edge ⟨p,q,m.1,m.2,(mem_sdiff.mp pq).1⟩).elim
    obtain ⟨u,hu,_⟩ := last pair bound th b valid
    exact ⟨u,hu⟩
  obtain ⟨v,hv⟩ := endgame
  have sub : Q ⊆ H ∪ R := by
    intro T ht
    by_cases two : T.card = 2
    · by_cases m : T ∈ moved Q x f
      · exact mem_union_left _ (mem_union_right _ m)
      exact mem_union_right _ (mem_sdiff.mpr ⟨mem_filter.mpr ⟨ht,two⟩,m⟩)
    have := sz T ht
    have := cap T ht
    exact mem_union_left _ (mem_union_left _ (mem_filter.mpr ⟨ht,by omega⟩))
  refine ⟨fun T => v T.val,?_⟩
  rintro A B ne ⟨p,hp,hq⟩ h
  exact ne (Subtype.ext (hv p (mem_filter.mpr ⟨sub A.property,hp⟩)
    (mem_filter.mpr ⟨sub B.property,hq⟩) h))
end EFL13M33Three.Outside.Regular.Walk
