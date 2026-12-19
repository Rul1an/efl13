module
public import EFL13.M33Three.FanPart
public import EFL13.M33Three.FanHall
@[expose] public section

namespace EFLFan
open Finset
variable {V C I : Type} [DecidableEq V] [DecidableEq C] [Fintype C]
variable {F : Edges V} {c : Finset V → C}
set_option maxHeartbeats 600000
def options (F : Edges V) (v : I → V) (c : Finset V → C) (i : I) := (used F c (v i))ᶜ

omit [Fintype C] in
theorem exchange (ok : Valid F c) (a b : C) (U : Finset V)
    (closed : ∀ L ∈ duo F c a b, ∀ y ∈ L, y ∈ U → L ⊆ U) :
    ∃ e, Valid F e ∧ ∀ x z, z ∈ used F e x ↔
      (if x ∈ U then Equiv.swap a b z else z) ∈ used F c x := by
  let e := fun L : Finset V => if L ⊆ U then Equiv.swap a b (c L) else c L
  have act (x : V) (L) (hl : L ∈ atPt F x) : e L =
      if x ∈ U then Equiv.swap a b (c L) else c L := by
    obtain ⟨hf,hx⟩ := mem_filter.mp hl
    unfold e
    by_cases sub : L ⊆ U
    · rw [ite_eq_left sub,ite_eq_left (sub hx)]
    rw [ite_eq_right sub]
    split
    · rename_i h
      by_contra ne
      have hh := Equiv.eq_or_eq_of_swap_apply_ne_self (Ne.symm ne)
      exact sub (closed L (mem_filter.mpr ⟨hf,hh⟩) x hx h)
    · rfl
  refine ⟨e,?_,?_⟩
  · intro x L hl K hk he
    rw [act x L hl,act x K hk] at he
    apply ok x hl hk
    split at he
    · exact (Equiv.swap a b).injective he
    · exact he
  intro x z
  simp only [used,mem_image]
  constructor
  · rintro ⟨L,hl,rfl⟩
    refine ⟨L,hl,?_⟩
    rw [act x L hl]
    split <;> simp
  · rintro ⟨L,hl,eq⟩
    refine ⟨L,hl,?_⟩
    rw [act x L hl,eq]
    split <;> simp

variable [Fintype V]
theorem switch_lists (sz : Pairs F) (v : I → V) (inj : Function.Injective v)
    (ok : Valid F c) (S : Finset I) (a b : C)
    (freq : 2 < (S.filter fun i => b ∈ options F v c i).card) :
    ∃ e, Valid F e ∧ Change (options F v c) (options F v e) a b S := by
  let Y := S.filter fun i => b ∈ options F v c i
  have pos : 0 < Y.card := lt_trans (by decide : 0 < 2) freq
  obtain ⟨i,hi⟩ := card_pos.mp pos
  obtain ⟨si,bi⟩ := mem_filter.mp hi
  have pair : Pairs (duo F c a b) := fun L h => sz L (mem_filter.mp h).1
  obtain ⟨U,hu,lim,closed⟩ := grow pair (v i)
  have bd := ends sz ok a b U lim
  obtain ⟨e,good,act⟩ := exchange ok a b U closed
  have law (j : I) (z : C) : z ∈ options F v e j ↔
      (if v j ∈ U then Equiv.swap a b z else z) ∈ options F v c j := by
    simp only [options,mem_compl,act]
  refine ⟨e,good,?_,?_,?_,?_⟩
  · exact mem_biUnion.mpr ⟨i,si,(law i a).mpr (by simpa only [ite_eq_left hu,
      Equiv.swap_apply_left] using bi)⟩
  · by_contra lost
    have sub : Y.image v ⊆ U.filter (fun y => b ∉ used F c y) := by
      intro y hy
      obtain ⟨j,hj,rfl⟩ := mem_image.mp hy
      obtain ⟨sj,bj⟩ := mem_filter.mp hj
      refine mem_filter.mpr ⟨?_,mem_compl.mp bj⟩
      by_contra outside
      exact lost (mem_biUnion.mpr ⟨j,sj,(law j b).mpr (by rwa [ite_eq_right outside])⟩)
    have h := (card_le_card sub).trans bd
    rw [card_image_of_injective _ inj] at h
    exact freq.not_ge h
  · intro j z hz za zb
    rw [law,Equiv.swap_apply_of_ne_of_ne za zb,ite_self]
    exact hz
  · intro j hit
    rw [law,law,Equiv.swap_apply_left,Equiv.swap_apply_right]
    split <;> tauto

variable [Fintype I] [DecidableEq I]
theorem neighbour_assignment (sz : Pairs F) (v : I → V) (inj : Function.Injective v)
    (room : Fintype.card I ≤ Fintype.card C)
    (deg : ∀ i, (atPt F (v i)).card + 2 ≤ Fintype.card C)
    (existsC : ∃ c : Finset V → C, Valid F c) :
    ∃ c : Finset V → C, Valid F c ∧
       ∃ d : I → C, Function.Injective d ∧ ∀ i, d i ∉ used F c (v i) := by
  let P := fun t : I → Finset C => ∃ c, Valid F c ∧ t = options F v c
  have many : ∀ t, P t → ∀ i, 2 ≤ (t i).card := by
    rintro t ⟨c,hc,rfl⟩ i
    rw [options,card_compl,used,card_image_of_injOn (hc (v i))]
    have := deg i
    omega
  have swap : ∀ t, P t → ∀ (S : Finset I) (a b : C), a ∉ offer t S →
      2 < (S.filter fun i => b ∈ t i).card → ∃ g, P g ∧ Change t g a b S := by
    rintro t ⟨c,hc,rfl⟩ S a b _miss mult
    obtain ⟨e,he,h⟩ := switch_lists sz v inj hc S a b mult
    exact ⟨_,⟨e,he,rfl⟩,h⟩
  obtain ⟨c,hc⟩ := existsC
  obtain ⟨_,⟨e,he,rfl⟩,d,hd,mem⟩ := obtain_hall P room many swap ⟨_,c,hc,rfl⟩
  exact ⟨e,he,d,hd,fun i => mem_compl.mp (mem i)⟩
end EFLFan
