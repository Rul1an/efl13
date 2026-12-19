module
public import EFL13.FiveQuadOrders
public import EFL13.SixQuad.Reps15
public import EFL13.PairCompletion
@[expose] public section

namespace EFLFiveQuadOrbits
open Finset EFL13Geometry EFLSK

def inOrbit (Q : Family) (K : List Nat) : Prop :=
  ∃ σ : Equiv.Perm (Fin 13), Q.filter (fun L => 4 ≤ L.card) =
    (EFLLeeg15.sk K).map (EFLLeeg15.lineEmb σ)

def certified (Q : Family) : Prop := ∃ c ∈ good, inOrbit Q c.skel

theorem color {Q : Family} (size : ∀ L ∈ Q, 2 ≤ L.card) (lin : Linear Q)
    (h : certified Q) : EFL13Completion.Colorable Q := by
  obtain ⟨c,mem,σ,e⟩ := h
  apply EFLF3.subtype_colour (EFLF3.colour_of_degenerate _)
  apply star_transport c (all_good mem) Q size lin σ.symm
  have inv := EFLLeeg15.map_lineEmb_symm σ (EFLLeeg15.sk c.skel)
  rw [e]
  have changeMap : (fun x : Line => x.image σ.symm) = ⇑(EFLLeeg15.lineEmb σ.symm) := by
    funext x
    rw [EFLLeeg15.lineEmb_apply,Finset.map_eq_image]
    rfl
  rw [changeMap,← Finset.map_eq_image,inv]
  rfl

theorem split_of_normal_form (nf : EFLLeeg15.NF15) {Q : Family} (lin : Linear Q) (cap : ∀ L ∈ Q, L.card ≤ 5)
    (f1 : count Q 5 = 1) (q5 : count Q 4 = 5) :
    certified Q ∨ ∃ K ∈ remaining, inOrbit Q K := by
  let S := Q.filter (fun L => 4 ≤ L.card)
  have shape : EFLLeeg15.Skelet15 S := by
    refine ⟨?_, ?_, ?_, ?_⟩
    · intro L hL
      obtain ⟨hQ,large⟩ := mem_filter.mp hL
      have := cap L hQ
      omega
    · intro L hL M hM ne
      exact lin L (mem_filter.mp hL).1 M (mem_filter.mp hM).1 ne
    · change (S.filter (fun L => L.card = 5)).card = 1
      have eq : S.filter (fun L => L.card = 5) = Q.filter (fun L => L.card = 5) := by
        ext L
        simp only [S,mem_filter]
        constructor
        · rintro ⟨⟨hQ,_⟩,eq⟩
          exact ⟨hQ,eq⟩
        · rintro ⟨hQ,eq⟩
          exact ⟨⟨hQ,by omega⟩,eq⟩
      rwa [eq]
    · change (S.filter (fun L => L.card = 4)).card = 5
      have eq : S.filter (fun L => L.card = 4) = Q.filter (fun L => L.card = 4) := by
        ext L
        simp only [S,mem_filter]
        constructor
        · rintro ⟨⟨hQ,_⟩,eq⟩
          exact ⟨hQ,eq⟩
        · rintro ⟨hQ,eq⟩
          exact ⟨⟨hQ,by omega⟩,eq⟩
      rwa [eq]
  obtain ⟨σ,K,hK,hs⟩ := nf S shape
  have partition : EFLLeeg15.reps.all (fun K =>
      decide (K ∈ good.map Cert.skel ∨ K ∈ remaining)) = true := by decide
  have member := of_decide_eq_true (List.all_eq_true.mp partition K hK)
  rcases member with covered | r
  · obtain ⟨cert,mem,eq⟩ := List.mem_map.mp covered
    rw [← eq] at hs
    exact Or.inl ⟨cert,mem,σ,hs⟩
  · exact Or.inr ⟨K,r,σ,hs⟩

end EFLFiveQuadOrbits
