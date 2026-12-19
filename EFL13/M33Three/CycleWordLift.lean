module
public import EFL13.M33Three.CycleWordFixed
@[expose] public section

namespace EFL13M33Three.SixCycles.WordOrder
open EFL13Geometry EFL13Completion EFL13RankSixCatalogue EFL13M33Stars

private theorem slot_back : ∀ (four : Bool) (l r : Fin 6), (slots four).all (fun xs =>
    decide (∀ x : Fin 13, back l r x ∈ xs ↔ x ∈ xs)) = true := by decide +kernel

abbrev Admissible (four : Bool) (w : Word) :=
  List.Forall₂ (fun x (xs : Word) => x ∈ xs) w (slots four)

theorem slots_natural {four : Bool} {w : Word} (h : Admissible four w) (l r : Fin 6) :
    Admissible four (w.map (anchorPerm l r)) := by
  let e := anchorPerm l r
  have move {xs : Word} (mem : xs ∈ slots four) (x : Fin 13) (hx : x ∈ xs) : e x ∈ xs := by
    have q := of_decide_eq_true (List.all_eq_true.mp (slot_back four l r) xs mem)
    apply (q (e x)).mp
    change e.symm (e x) ∈ xs
    simpa using hx
  have go {ws : Word} {ss : List Word} (ad : List.Forall₂ (fun x (xs : Word) => x ∈ xs) ws ss)
      (hs : ∀ xs ∈ ss, xs ∈ slots four) :
      List.Forall₂ (fun x (xs : Word) => x ∈ xs) (ws.map e) ss := by
    induction ad with
    | nil => exact .nil
    | cons h _ ih => exact .cons (move (hs _ (by simp)) _ h) (ih (fun xs hx => hs xs (List.mem_cons_of_mem _ hx)))
  exact go h (fun _ hx => hx)

private theorem word_len {four : Bool} {w : Word} (h : Admissible four w) :
    w.length = if four then 8 else 6 := by
  have eq := List.Forall₂.length_eq h
  cases four <;> simpa [slots] using eq

theorem legal_natural {four : Bool} {w : Word} (h : Admissible four w)
    (e : Equiv.Perm (Fin 13)) : legal four (w.map e) = legal four w := by
  have eqb (x y : Fin 13) : (e x == e y) = (x == y) := by
    by_cases hxy : x = y
    · simp [hxy]
    · have diff := fun (q : e x = e y) => hxy (e.injective q)
      simp [beq_eq_false_iff_ne.mpr diff,beq_eq_false_iff_ne.mpr hxy]
  have len := word_len h
  cases four
  · change w.length = 6 at len
    obtain _ | ⟨p0,w⟩ := w
    · simp at len
    obtain _ | ⟨p1,w⟩ := w
    · simp at len
    obtain _ | ⟨p2,w⟩ := w
    · simp at len
    obtain _ | ⟨p3,w⟩ := w
    · simp at len
    obtain _ | ⟨p4,w⟩ := w
    · simp at len
    obtain _ | ⟨p5,w⟩ := w
    · simp at len
    have nil : w = [] := List.length_eq_zero_iff.mp (by simpa using len)
    subst w
    simp [legal,bne,eqb]
  · change w.length = 8 at len
    obtain _ | ⟨p0,w⟩ := w
    · simp at len
    obtain _ | ⟨p1,w⟩ := w
    · simp at len
    obtain _ | ⟨p2,w⟩ := w
    · simp at len
    obtain _ | ⟨p3,w⟩ := w
    · simp at len
    obtain _ | ⟨p4,w⟩ := w
    · simp at len
    obtain _ | ⟨p5,w⟩ := w
    · simp at len
    obtain _ | ⟨p6,w⟩ := w
    · simp at len
    obtain _ | ⟨p7,w⟩ := w
    · simp at len
    have nil : w = [] := List.length_eq_zero_iff.mp (by simpa using len)
    subst w
    simp [legal,bne,eqb]

private theorem whole_eq {four : Bool} {w : Word} (h : Admissible four w) :
    whole (spec four w) = MaskCompletion.filled (fixed four w) := by
  have len := word_len h
  cases four
  · change w.length = 6 at len
    obtain _ | ⟨p0,w⟩ := w
    · simp at len
    obtain _ | ⟨p1,w⟩ := w
    · simp at len
    obtain _ | ⟨p2,w⟩ := w
    · simp at len
    obtain _ | ⟨p3,w⟩ := w
    · simp at len
    obtain _ | ⟨p4,w⟩ := w
    · simp at len
    obtain _ | ⟨p5,w⟩ := w
    · simp at len
    have nil : w = [] := List.length_eq_zero_iff.mp (by simpa using len)
    subst w
    exact filled_six ..
  · change w.length = 8 at len
    obtain _ | ⟨p0,w⟩ := w
    · simp at len
    obtain _ | ⟨p1,w⟩ := w
    · simp at len
    obtain _ | ⟨p2,w⟩ := w
    · simp at len
    obtain _ | ⟨p3,w⟩ := w
    · simp at len
    obtain _ | ⟨p4,w⟩ := w
    · simp at len
    obtain _ | ⟨p5,w⟩ := w
    · simp at len
    obtain _ | ⟨p6,w⟩ := w
    · simp at len
    obtain _ | ⟨p7,w⟩ := w
    · simp at len
    have nil : w = [] := List.length_eq_zero_iff.mp (by simpa using len)
    subst w
    simp [Admissible, slots, List.forall₂_cons] at h
    apply filled_four
    · rcases h.2.1 with h | h | h <;> simp_all
    · rcases h.2.2.2.1 with h | h | h <;> simp_all

/-- A raw label word for all physical long lines suffices. The colour
certificates need only cover first-use ordered words. -/
theorem lift_word {F K : Family} {four : Bool} {w : Word} (σ : Equiv.Perm (Fin 13))
    (lin : Linear F) (sz : ∀ L ∈ F, 2 ≤ L.card) (inc : K ⊆ F)
    (ex : ∀ L ∈ F, 3 ≤ L.card → L ∈ K) (raw : permFamily σ K = decoded (fixed four w))
    (ad : Admissible four w) (ok : legal four w = true)
    (paint : ∀ v, Admissible four v → ordered v → legal four v = true →
      EFLCritical.Colorable (decoded (whole (spec four v))) 12) : EFLCritical.Colorable F 12 := by
  obtain ⟨l,r,ord⟩ := normalize w
  let e := anchorPerm l r
  have valid := slots_natural ad l r
  have clr := paint _ valid ord ((legal_natural ad e).trans ok)
  rw [whole_eq valid] at clr
  apply MaskCompletion.transfer (σ.trans e) _ lin sz inc ex _ clr
  calc
    permFamily (σ.trans e) K = permFamily e (permFamily σ K) := by
      simp only [permFamily,Finset.image_image,Function.comp_def,Finset.map_map,Equiv.trans_toEmbedding]
    _ = _ := raw ▸ fixed_natural l r four w (word_len ad)

end EFL13M33Three.SixCycles.WordOrder
