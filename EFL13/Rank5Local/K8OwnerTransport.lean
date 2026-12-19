module
public import EFL13.Rank5Local.K8Canon
public import EFL13.Rank5Local.K8AvoidThree
public import EFL13.Rank5Local.K8FactorTransport
@[expose] public section
set_option linter.unusedSimpArgs false

namespace EFLK8Owners
open Finset EFLK8Twelve EFLK8Canon

abbrev Owner := Fin 28 → Option (Fin 3)
abbrev Anchor := Fin 3 ⊕ Fin 2

def row (o : Owner) (j : Fin 3) := univ.filter (fun i => o i = some j)

structure Proper (o : Owner) (f : Fin 28 → Fin 13) (h : Anchor × Fin 8 → Fin 13) : Prop where
  carried : ∀ i, o i ≠ none → f i ≠ 0
  point : ∀ i j, i ≠ j → ¬ Disjoint (ends i) (ends j) → f i ≠ f j
  owner : ∀ i j a, i ≠ j → o i = some a → o j = some a → f i ≠ f j
  positive : ∀ e, h e ≠ 0
  crossPoint : ∀ e, isCross o e → ∀ i, e.2 ∈ ends i → h e ≠ f i
  crossOwner : ∀ j x, x ∉ cov o j → ∀ i, o i = some j → h (Sum.inl j, x) ≠ f i
  crossBip : ∀ e d, isCross o e → isCross o d → e ≠ d → (e.1 = d.1 ∨ e.2 = d.2) → h e ≠ h d

theorem mem_cov {o : Owner} {x} {a} : x ∈ cov o a ↔ ∃ i, o i = some a ∧ x ∈ ends i := by
  simp [cov]

theorem vertex_load (o : Owner)
    (apart : ∀ i j a, i ≠ j → o i = some a → o j = some a → Disjoint (ends i) (ends j)) (x : Fin 8) :
    ((univ.filter (fun i => o i ≠ none)).filter (fun i => x ∈ ends i)).card ≤ 3 := by
  classical
  let S := (univ.filter (fun i => o i ≠ none)).filter (fun i => x ∈ ends i)
  have hits (i) (hi : i ∈ S) : o i = some ((o i).getD 0) := by
    have ne := (mem_filter.mp (mem_filter.mp hi).1).2
    cases e : o i with
    | none => exact (ne e).elim
    | some a => simp [e]
  have inj : Set.InjOn (fun i => (o i).getD 0) (S : Set (Fin 28)) := by
    intro i hi j hj eq
    by_contra ne
    exact disjoint_left.mp (apart i j _ ne (hits i hi) ((hits j hj).trans (congrArg some eq.symm)))
      (mem_filter.mp hi).2 (mem_filter.mp hj).2
  calc S.card = (S.image (fun i => (o i).getD 0)).card := (card_image_of_injOn inj).symm
       _ ≤ 3 := (card_le_univ _).trans_eq (Fintype.card_fin 3)

theorem transport (o : Owner) (e : Equiv.Perm (Fin 28)) (v : Equiv.Perm (Fin 8))
    (inc : ∀ i x, v x ∈ ends (e i) ↔ x ∈ ends i)
    (c : ∃ f h, Proper (fun i => o (e.symm i)) f h) : ∃ f h, Proper o f h := by
  classical
  let o' := fun i => o (e.symm i)
  have covers (j) (x) : v x ∈ cov o' j ↔ x ∈ cov o j := by
    rw [mem_cov,mem_cov]
    constructor
    · rintro ⟨i,hi,hx⟩
      exact ⟨e.symm i,hi,(inc (e.symm i) x).mp (by simpa using hx)⟩
    · rintro ⟨i,hi,hx⟩
      exact ⟨e i,by simpa [o'] using hi,(inc i x).mpr hx⟩
  let act (p : Anchor × Fin 8) := (p.1,v p.2)
  have preserves (p) : isCross o' (act p) ↔ isCross o p := by
    rcases p with ⟨a|a,x⟩
    · exact not_congr (covers a x)
    · exact Iff.rfl
  obtain ⟨f,h,P⟩ := c
  refine ⟨f ∘ e,h ∘ act,?_⟩
  constructor
  · intro i nz; exact P.carried _ (by simpa using nz)
  · intro i j ne meet
    apply P.point _ _ (e.injective.ne ne)
    intro sep
    apply meet
    exact disjoint_left.mpr fun x hi hj => disjoint_left.mp sep ((inc i x).mpr hi) ((inc j x).mpr hj)
  · intro i j a ne hi hj
    exact P.owner _ _ a (e.injective.ne ne) (by simpa using hi) (by simpa using hj)
  · intro p; exact P.positive _
  · intro p hp i hx; exact P.crossPoint _ ((preserves _).mpr hp) _ ((inc i _).mpr hx)
  · intro j x nx i hi
    exact P.crossOwner _ _ (fun hx => nx ((covers j x).mp hx)) _ (by simpa using hi)
  · intro p q hp hq ne touch
    apply P.crossBip _ _ ((preserves _).mpr hp) ((preserves _).mpr hq)
    · intro eq
      have h1 : (act p).1 = (act q).1 := congrArg Prod.fst eq
      have h2 : (act p).2 = (act q).2 := congrArg Prod.snd eq
      exact ne (Prod.ext h1 (v.injective h2))
    · exact touch.imp id (congrArg v)

theorem normalize_owner (o : Owner)
    (apart : ∀ i j a, i ≠ j → o i = some a → o j = some a → Disjoint (ends i) (ends j))
    (solve : ∀ (o' : Owner), (∀ i ∈ F0, o' i = none) →
      (∀ i j a, i ≠ j → o' i = some a → o' j = some a → Disjoint (ends i) (ends j)) →
      (∀ a, (row o' a).card = (row o a).card) → ∃ f h, Proper o' f h) :
    ∃ f h, Proper o f h := by
  classical
  obtain ⟨M,card,free,dis⟩ := EFLFreeFactor.free_factor _ (vertex_load o apart)
  obtain ⟨e,v,he,inc⟩ := EFLK8FactorTransport.normalize M card dis
  apply transport o e v inc
  apply solve
  · intro i hi
    change i ∈ F0 at hi
    rw [show F0 = M.image e from he.symm] at hi
    obtain ⟨j,hj,rfl⟩ := mem_image.mp hi
    have n := free j hj
    simpa using n
  · intro i j a ne hi hj
    have d := apart _ _ a (e.symm.injective.ne ne) hi hj
    apply disjoint_left.mpr
    intro x hxi hxj
    exact disjoint_left.mp d ((inc (e.symm i) (v.symm x)).mp (by simpa using hxi))
      ((inc (e.symm j) (v.symm x)).mp (by simpa using hxj))
  · intro a
    have eq : row (fun i => o (e.symm i)) a = (row o a).image e := by
      ext i
      simp only [row,mem_filter,mem_univ,true_and,mem_image]
      constructor
      · exact fun h => ⟨e.symm i,h,e.apply_symm_apply _⟩
      · rintro ⟨j,h,rfl⟩; simpa using h
    rw [eq,card_image_of_injective _ e.injective]

theorem all_used (o : Owner)
    (apart : ∀ i j a, i ≠ j → o i = some a → o j = some a → Disjoint (ends i) (ends j))
    (used : ∀ a, 1 ≤ (row o a).card) (total : 8 ≤ ∑ a, (row o a).card) :
    ∃ f h, Proper o f h := by
  apply normalize_owner o apart
  intro o' free dis eq
  obtain ⟨f,h,_,a,b,c,d,k,l,m⟩ := canonical_all o' free dis
    (fun j => (eq j).symm ▸ used j) (by change 8 ≤ ∑ j, (row o' j).card; simpa only [eq] using total)
  exact ⟨f,h,⟨a,b,c,d,k,l,m⟩⟩

theorem heavy (o : Owner)
    (apart : ∀ i j a, i ≠ j → o i = some a → o j = some a → Disjoint (ends i) (ends j))
    (two : ∀ a, 2 ≤ (row o a).card) (total : 8 ≤ ∑ a, (row o a).card) :
    ∃ f h, Proper o f h := by
  apply normalize_owner o apart
  intro o' free dis eq
  obtain ⟨f,h,_,a,b,c,d,k,l,m⟩ := canonical_colours o' free dis
    (fun j => (eq j).symm ▸ two j) (by change 8 ≤ ∑ j, (row o' j).card; simpa only [eq] using total)
  exact ⟨f,h,⟨a,b,c,d,k,l,m⟩⟩

end EFLK8Owners
