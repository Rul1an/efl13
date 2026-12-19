module
public import EFL13.M33Three.ExtraPaletteTriangle
@[expose] public section
namespace EFL13M33Three.TwoSpare
open EFL13Geometry EFL13Completion EFL13RankSixCatalogue EFL13M33Stars ExtraPalette Triangle Finset

def validBook (core : List Nat) (b : Batch) := batchOK core b &&
  b.base.all (fun r => decide (r.2.val < 11)) && b.additions.all (fun r => decide (r.2.val < 11))

def offered (books : List Batch) := books.flatMap (fun b => b.additions.map Prod.fst)

theorem solve_three {core : List Nat} (books : List Batch)
    (ok : books.all (validBook core) = true)
    (cov : ((potential core).toFinset \ (offered books).toFinset).card ≤ 2) : ThreeSol core := by
  classical
  intro D size sub _ Q lin sz inc long
  have pick : ∃ T ∈ D, T ∈ decoded (offered books) := by
    by_contra! no
    have le : D ⊆ ((potential core).toFinset \ (offered books).toFinset).image line := by
      intro L hl
      obtain ⟨m,hm,rfl⟩ := mem_image.mp (sub hl)
      exact mem_image.mpr ⟨m,mem_sdiff.mpr ⟨hm,fun h => no _ hl (mem_image_of_mem _ h)⟩,rfl⟩
    have := (card_le_card le).trans (card_image_le.trans cov)
    omega
  obtain ⟨T,ht,hitT⟩ := pick
  obtain ⟨m,hm,rfl⟩ := mem_image.mp hitT
  obtain ⟨b,hb,hm⟩ := List.mem_flatMap.mp (List.mem_toFinset.mp hm)
  obtain ⟨r,hr,rfl⟩ := List.mem_map.mp hm
  have checked := List.all_eq_true.mp ok b hb
  simp only [validBook,batchOK,Bool.and_eq_true,beq_iff_eq] at checked
  obtain ⟨⟨⟨⟨⟨corr,same⟩,sizes⟩,allowed0⟩,bound⟩,bound'⟩ := checked
  have covers : onBook b.base=completion (decoded core) := by
    rw [← MaskCompletion.physical]
    exact congrArg (fun S : Finset Nat => S.image line) same
  obtain ⟨base,proper,lists⟩ := decode_book b.base corr (by
    intro L hl
    obtain ⟨v,hv,rfl⟩ := row_mem hl
    exact of_decide_eq_true (List.all_eq_true.mp sizes v hv))
  have small := of_decide_eq_true (List.all_eq_true.mp bound' _ hr)
  have spare (L : Line) (hl : L ∈ D) (c : Fin 13) (big : 11 ≤ c.val) :
      Available (onBook b.base) base L c := by
    obtain ⟨k,_,rfl⟩ := mem_image.mp (sub hl)
    apply lists
    apply List.all_eq_true.mpr
    intro e he
    have h := of_decide_eq_true (List.all_eq_true.mp bound _ he)
    simp only [Bool.or_eq_true,bne_iff_ne]
    exact .inl (.inl (by omega))
  obtain ⟨A,B,ab,eq⟩ := card_eq_two.mp (show (D.erase (line r.1)).card=2 by
    rw [card_erase_of_mem ht,size])
  let shade := fun L : Line => if L = line r.1 then r.2 else if L = A then (11 : Fin 13) else 12
  apply extend lin (B:=onBook b.base) (E:=D)
    (fun L h e => covers ▸ retained lin sz inc long h e) base shade proper
  · intro T h
    by_cases th : T = line r.1
    · subst T
      simpa only [shade,ite_true] using lists _ _ (List.all_eq_true.mp allowed0 _ hr)
    apply spare T h
    simp only [shade,ite_eq_right th]
    split <;> decide
  · intro L hl M hm he
    have other (U) (hu : U ∈ D) (ne : U ≠ line r.1) : U = A ∨ U = B := by
      have := mem_erase.mpr ⟨ne,hu⟩
      simpa [eq] using this
    change L ∈ D at hl
    change M ∈ D at hm
    simp only [shade] at he
    split_ifs at he <;> first | omega | grind
end EFL13M33Three.TwoSpare
