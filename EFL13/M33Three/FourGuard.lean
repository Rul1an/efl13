module
public import EFL13.M33Three.FourChoice
@[expose] public section
namespace EFL13M33Three.FourSpare
open EFL13Geometry EFL13Completion EFL13RankSixCatalogue EFL13M33Stars ExtraPalette TwoSpare Finset

def validEdge (z : Line) (e : Entry) :=
  decide (e.2.val < 11 ∨ (e.2.val = 11 ∧ e.1 < 8192 ∧ line e.1 ⊆ z))

def tagged (core : List Nat) (z : Line) (b : Batch) := batchOK core b &&
  b.base.all (validEdge z) && b.additions.all (fun r => decide (r.2.val < 11))

theorem absent {m k : Nat} {z : Line} (small : m < 8192)
    (sub : line m ⊆ z) (avoid : Disjoint z (line k)) : m &&& k = 0 := by
  apply Nat.eq_of_testBit_eq
  intro i
  rw [Nat.testBit_and]
  by_cases h : m.testBit i = true
  · have lt : i < 13 := by
      by_contra! hi
      have bound : m < 2^i := lt_of_lt_of_le small (Nat.pow_le_pow_right (by decide : 0 < 2) hi)
      rw [Nat.testBit_lt_two_pow bound] at h
      contradiction
    have no : k.testBit i ≠ true := fun yes => disjoint_left.mp avoid
      (sub (show (⟨i,lt⟩ : Fin 13) ∈ line m from mem_line.mpr h)) (mem_line.mpr yes)
    simp [Bool.eq_false_iff.mpr no]
  simp [Bool.eq_false_iff.mpr h]

def Limited (u v : Fin 13) (D : Family) :=
  (D.filter (fun L => u ∈ L ∧ v ∉ L)).card ≤ 2

def Guard (u v : Fin 13) (n : Nat) (core xs : List Nat) :=
  ∀ D : Family, D.card=n → D ⊆ decoded xs → Limited u v D → Linear D →
    ∀ P : Family, Linear P → (∀ L ∈ P, 2≤L.card) → decoded core ⊆ P → D ⊆ P →
    (∀ L ∈ P, 3≤L.card → L ∈ decoded core ∪ D) → Colorable P

theorem guarded_three {xs core : List Nat} (books : List Batch) (z : Line) (u v : Fin 13)
    (ok : books.all (tagged core z) = true)
    (cover : (xs.toFinset \ (offered books).toFinset).card ≤ 2)
    (coverHot : ((xs.toFinset \ (offered books).toFinset).filter (fun k => Hot z (line k))).card ≤ 1)
    (control : ∀ k ∈ xs, Hot z (line k) → u ∈ line k ∧ v ∉ line k) :
    Guard u v 3 core xs := by
  classical
  intro D size sub count _ Q lin sz inc _ long
  have bound : (D.filter (Hot z)).card ≤ 2 := by
    refine le_trans (card_le_card ?_) (show (D.filter (fun L => u ∈ L ∧ v ∉ L)).card ≤ 2 from count)
    intro L hl
    obtain ⟨ld,hot⟩ := mem_filter.mp hl
    obtain ⟨k,mem,rfl⟩ := mem_image.mp (sub ld)
    exact mem_filter.mpr ⟨ld,control _ (List.mem_toFinset.mp mem) hot⟩
  have le : D \ decoded (offered books) ⊆ (xs.toFinset \ (offered books).toFinset).image line := by
    intro L hl
    obtain ⟨ld,no⟩ := mem_sdiff.mp hl
    obtain ⟨k,mem,rfl⟩ := mem_image.mp (sub ld)
    exact mem_image.mpr ⟨k,mem_sdiff.mpr ⟨mem,fun h => no (mem_image_of_mem _ h)⟩,rfl⟩
  have few := filter_subset_filter (Hot z) le
  rw [filter_image] at few
  obtain ⟨T,ht,hitT,A,B,ab,eq,cold⟩ := choose size bound
    ((card_le_card le).trans (card_image_le.trans cover))
    ((card_le_card few).trans (card_image_le.trans coverHot))
  obtain ⟨m,hm,rfl⟩ := mem_image.mp hitT
  obtain ⟨b,hb,hm⟩ := List.mem_flatMap.mp (List.mem_toFinset.mp hm)
  obtain ⟨r,hr,rfl⟩ := List.mem_map.mp hm
  have checked := List.all_eq_true.mp ok b hb
  simp only [tagged,batchOK,Bool.and_eq_true,beq_iff_eq] at checked
  obtain ⟨⟨⟨⟨⟨corr,same⟩,sizes⟩,allowed0⟩,bound⟩,bound'⟩ := checked
  have covers : onBook b.base=completion (decoded core) := by
    rw [← MaskCompletion.physical]
    exact congrArg (fun S : Finset Nat => S.image line) same
  obtain ⟨base,proper,lists⟩ := decode_book b.base corr (by
    intro L hl
    obtain ⟨v,hv,rfl⟩ := row_mem hl
    exact of_decide_eq_true (List.all_eq_true.mp sizes v hv))
  have small := of_decide_eq_true (List.all_eq_true.mp bound' _ hr)
  have spare (L : Line) (hl : L ∈ D) (c : Fin 13) (big : 11 ≤ c.val)
      (avoid : c.val = 11 → Disjoint z L) : Available (onBook b.base) base L c := by
    obtain ⟨k,_,rfl⟩ := mem_image.mp (sub hl)
    apply lists
    apply List.all_eq_true.mpr
    intro e he
    have h := List.all_eq_true.mp bound _ he
    simp only [validEdge,decide_eq_true_eq] at h
    simp only [Bool.or_eq_true,bne_iff_ne,beq_iff_eq]
    by_cases same : e.2 = c
    · rw [same] at h
      obtain ⟨hc,sm,sub⟩ := h.resolve_left (by omega)
      exact .inl (.inr (absent sm sub (avoid hc)))
    exact .inl (.inl same)
  let shade := fun L : Line => if L = line r.1 then r.2 else if L = A then (11 : Fin 13) else 12
  apply extend lin (B:=onBook b.base) (E:=D)
    (fun L h e => covers ▸ retained lin sz inc long h e) base shade proper
  · intro T h
    by_cases th : T = line r.1
    · subst T
      simpa only [shade,ite_true] using lists _ _ (List.all_eq_true.mp allowed0 _ hr)
    simp only [shade,ite_eq_right th]
    split
    · rename_i e; subst T; exact spare A h 11 (by decide) (fun _ => cold)
    exact spare T h 12 (by decide) (by intro bad; contradiction)
  · intro L hl M hm he
    have other (U) (hu : U ∈ D) (ne : U ≠ line r.1) : U = A ∨ U = B := by
      have := mem_erase.mpr ⟨ne,hu⟩
      simpa [eq] using this
    change L ∈ D at hl
    change M ∈ D at hm
    simp only [shade] at he
    split_ifs at he <;> first | omega | grind
end EFL13M33Three.FourSpare
