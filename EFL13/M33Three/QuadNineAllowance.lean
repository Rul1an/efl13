module
public import EFL13.M33Three.QuadNineSlots
public import EFL13.M33Three.QuadNineBudget
@[expose] public section

namespace EFL13M33Three.QuadNine
open Finset LL EFL13Completion
set_option maxHeartbeats 2600000
variable {F : Finset Line} {L : Line} {c : Line → Fin 13}

structure Allowance (F : Finset Line) (L : Line) (c : Line → Fin 13) where
  row : Point → Fin 4
  inj : Set.InjOn row (↑L : Set Point)
  sizes : Fin 4 → Fin 5
  same : ∀ a ∈ L, (sizes (row a)).val = r F L a
  order1 : sizes 1 ≤ sizes 0
  order2 : sizes 2 ≤ sizes 1
  order3 : sizes 3 ≤ sizes 2
  O : Fin 4 → Board
  valid : ∀ a ∈ L, ∀ z ∈ O (row a), (a,z.1) ∈ E F L ∧ low z.2 ∉ cols F L c a ∪ cols F L c z.1
  points : ∀ i, Set.InjOn Prod.fst (↑(O i) : Set Cell)
  shades : ∀ i, Set.InjOn Prod.snd (↑(O i) : Set Cell)
  first : lo (sizes 0) ≤ (O 0).card
  second : lo (sizes 1) ≤ (O 1).card
  third : lo (sizes 2) ≤ (O 2).card
  fourth : lo (sizes 3) ≤ (O 3).card

theorem Allowance.patch (s : Allowance F L c)
    (many : 11 ≤ (s.sizes 0).val+(s.sizes 1).val+(s.sizes 2).val+(s.sizes 3).val) :
    ∃ R, Patch F L c R := by
  obtain ⟨f,inj,mem⟩ := slotsChoose s.sizes s.O s.order1 s.order2 s.order3 many
    s.first s.second s.third s.fourth
  let g (i : Fin 4) (j : Fin (need (s.sizes i))) := f ⟨i,j⟩
  let R (a : Point) := univ.image (g (s.row a))
  have sub (a : Point) : R a ⊆ s.O (s.row a) := by
    intro z hz
    obtain ⟨j,_,rfl⟩ := mem_image.mp hz
    exact mem ⟨s.row a,j⟩
  refine ⟨R,?_,?_,?_,?_,?_⟩
  · exact fun a ha z hz => s.valid a ha z (sub a hz)
  · exact fun a _ => (s.points _).mono (show (↑(R a) : Set Cell) ⊆ ↑(s.O (s.row a)) from sub a)
  · exact fun a _ => (s.shades _).mono (show (↑(R a) : Set Cell) ⊆ ↑(s.O (s.row a)) from sub a)
  · intro a ha b hb z za zb
    obtain ⟨i,_,rfl⟩ := mem_image.mp za
    obtain ⟨j,_,eq⟩ := mem_image.mp zb
    exact s.inj ha hb (congrArg Sigma.fst (inj (show f ⟨s.row a,i⟩ = f ⟨s.row b,j⟩ from eq.symm)))
  · intro a ha
    have e : Function.Injective (g (s.row a)) := by
      intro i j h
      have u := inj (show f ⟨s.row a,i⟩ = f ⟨s.row a,j⟩ from h)
      simpa using u
    unfold R
    rw [card_image_of_injective _ e,card_univ,Fintype.card_fin,s.same a ha]
    unfold need
    omega
theorem Allowance.sum4 (s : Allowance F L c) (four : L.card = 4) (f : ℕ → ℕ) :
    (∑ a ∈ L, f (r F L a)) =
    f (s.sizes 0) + f (s.sizes 1) + f (s.sizes 2) + f (s.sizes 3) := by
  have full : L.image s.row = univ :=
    eq_of_subset_of_card_le (subset_univ _) (by
      rw [card_image_of_injOn s.inj, four, card_univ, Fintype.card_fin])
  calc
    _ = ∑ a ∈ L, f (s.sizes (s.row a)) := sum_congr rfl fun a ha => congrArg f (s.same a ha).symm
    _ = ∑ i ∈ L.image s.row, f (s.sizes i) := by rw [sum_image s.inj]
    _ = _ := by
      rw [full]
      simp only [Fin.sum_univ_succ, Fin.sum_univ_zero, add_zero, ← Nat.add_assoc]
      rfl

end EFL13M33Three.QuadNine
