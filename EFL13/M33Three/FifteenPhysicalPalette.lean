module
public import EFL13.M33Three.FifteenMatchingLabels
public import EFL13.M33Three.FifteenColourLift
@[expose] public section
namespace EFL13M33Three.FifteenPalette
open EFL13Geometry EFL13Completion EFL13M33Three.Outside EFL13M33Three.NineMatch Finset

/-- Transport the three rainbow matchings and their cyclic sums to the original thirteen points. -/
theorem physical_of_book (book : ∀ {p q : Pairing}, p ∈ pairings (List.range 10) →
    q ∈ pairings (List.range 10) → ∃ l ∈ menu, legal l = true ∧ rainbow l p = true ∧ rainbow l q = true)
    {Q : Family} (lin : Linear Q) (cov : Covers Q) (sz : ∀ L ∈ Q, 2 ≤ L.card)
    (cap : ∀ L ∈ Q, L.card ≤ 3) (t : count Q 3 = 15) (away : ¬ Linked Q 3) : Colorable Q := by
  classical
  let H := highPoints Q 3
  have hc : H.card = 3 := (fifteen_structure lin t away).1
  obtain ⟨a,b,c,_,_,_,centres⟩ := card_eq_three.mp hc
  have ha : a ∈ H := centres ▸ (by simp)
  have hb : b ∈ H := centres ▸ (by simp)
  have hc : c ∈ H := centres ▸ (by simp)
  obtain ⟨A,U,ua⟩ := fifteen_coordinates lin t away ha
  obtain ⟨B,V,vb⟩ := fifteen_coordinates lin t away hb
  obtain ⟨C,W,wc⟩ := fifteen_coordinates lin t away hc
  obtain ⟨v,inj,ra,rb,rc⟩ := palette_perms book (B.trans A.symm) (C.trans A.symm)
  let f (x : Fin 13) := if h : x ∈ Hᶜ then v (A.symm ⟨x,h⟩) else 0
  have eval (x : ↥(Hᶜ)) : f x.val = v (A.symm x) := dite_eq_left x.property
  have fi : Set.InjOn f (↑(Hᶜ) : Set (Fin 13)) := by
    intro x hx y hy eq
    rw [eval ⟨x,hx⟩,eval ⟨y,hy⟩] at eq
    exact congrArg Subtype.val (A.symm.injective (inj eq))
  have liftAt {h : Fin 13} (D : Fin 10 ≃ ↥(Hᶜ)) (E : Fin 5 ≃ ↥(fan Q h))
      (coords : ∀ i, (E i).val \ H = {(D (slot i 0)).val,(D (slot i 1)).val})
      (good : FanRainbow v (D.trans A.symm)) :
      Set.InjOn (outsideColour H f) (↑(fan Q h) : Set Line) := by
    have score (i : Fin 5) : outsideColour H f (E i).val =
        v ((D.trans A.symm) (slot i 0)) + v ((D.trans A.symm) (slot i 1)) := by
      have ne : (D (slot i 0)).val ≠ (D (slot i 1)).val := by
        intro e
        have pair := finProdFinEquiv.injective (D.injective (Subtype.ext e))
        exact (by decide : (0 : Fin 2) ≠ 1) (congrArg Prod.snd pair)
      rw [outsideColour,coords,sum_pair ne,eval,eval]
      rfl
    intro L hl M hm eq
    obtain ⟨i,ei⟩ := E.surjective ⟨L,hl⟩
    obtain ⟨j,ej⟩ := E.surjective ⟨M,hm⟩
    have el : (E i).val=L := congrArg Subtype.val ei
    have em : (E j).val=M := congrArg Subtype.val ej
    rw [← el,← em,score,score] at eq
    exact el.symm.trans ((congrArg (fun z : Fin 5 => (E z).val) (good eq)).trans em)
  apply fifteen_colour_of_rainbow lin cov sz cap t away f fi
  intro h hh
  change h ∈ H at hh
  rw [centres] at hh
  simp only [mem_insert,mem_singleton] at hh
  rcases hh with rfl|rfl|rfl
  · apply liftAt A U ua
    simpa using ra
  · exact liftAt B V vb rb
  · exact liftAt C W wc rc
end EFL13M33Three.FifteenPalette
