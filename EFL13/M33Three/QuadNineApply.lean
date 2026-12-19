module
public import EFL13.M33Three.QuadNineChoose
public import EFL13.M33Three.QuadNineBudget
@[expose] public section

namespace EFL13M33Three.QuadNine
open Finset LL EFL13Completion
set_option maxHeartbeats 2600000
variable {F : Finset Line} {L : Line} {c : Line → Fin 13}

structure Supply (F : Finset Line) (L : Line) (c : Line → Fin 13) where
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
  third : boost (sizes 2) (sizes 3) ≤ (O 2).card
  fourth : boost (sizes 3) (sizes 2) ≤ (O 3).card
  joint : bonus (sizes 2) (sizes 3) ≤ (O 2 ∪ O 3).card

theorem Supply.patch (s : Supply F L c)
    (many : 8 ≤ (s.sizes 0).val+(s.sizes 1).val+(s.sizes 2).val+(s.sizes 3).val)
    (budget : need (s.sizes 0)+need (s.sizes 1)+need (s.sizes 2)+need (s.sizes 3) ≤ 8) :
    ∃ R, Patch F L c R := by
  obtain ⟨f,inj,mem⟩ := chooseTogether s.sizes s.O s.order1 s.order2 s.order3 many budget
    s.first s.second s.third s.fourth s.joint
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
end EFL13M33Three.QuadNine
