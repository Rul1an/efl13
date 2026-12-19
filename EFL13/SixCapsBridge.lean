module
public import EFL13.SixCycleGeometry
@[expose] public section

namespace SixCaps
open Finset Six

def Reservation (X : Line) (S : Fam) : Prop :=
  ∃ Z ⊆ S, Apart Z ∧ Caps X (S \ Z)

/-- A single ordinary line of size at most six already satisfies the caps. -/
theorem caps_single (X L : Line) (small : L.card ≤ 6) : Caps X {L} := by
  have le (x : P) : (star {L} x).card ≤ 1 :=
    (card_le_card (filter_subset _ _)).trans (by simp)
  have no (r : ℕ) (large : 2 ≤ r) : high X {L} r = ∅ := by
    apply eq_empty_iff_forall_notMem.mpr
    intro x hx
    have d := (mem_filter.mp hx).2
    have one := le x
    omega
  have inside : high X {L} 1 ⊆ L := by
    intro x hx
    have deg : 0 < (star {L} x).card := (mem_filter.mp hx).2
    obtain ⟨E,hE⟩ := card_pos.mp deg
    obtain ⟨he,hxE⟩ := mem_filter.mp hE
    exact mem_singleton.mp he ▸ hxE
  exact ⟨(card_le_card inside).trans small,by simp [no 2 (by decide)],
    by simp [no 3 (by decide)],by simp [no 4 (by decide)]⟩

/-- Two ordinary quadrangles require just one reserved line. -/
theorem reserve_two_quads (X L M : Line) (ne : L ≠ M) (quad : M.card = 4) :
    Reservation X {L,M} := by
  refine ⟨{L},by simp,by simp [Apart],?_⟩
  have rest : ({L,M} : Fam) \ {L} = {M} := by
    ext E
    simp only [mem_sdiff,mem_insert,mem_singleton]
    constructor
    · rintro ⟨rfl | rfl,h⟩
      · exact (h rfl).elim
      · rfl
    · rintro rfl
      exact ⟨Or.inr rfl,ne.symm⟩
  rw [rest]
  exact caps_single X M (by omega)

theorem ordinary_sdiff (X : Line) (F Z : Fam) :
    ordinary X (F \ Z) = ordinary X F \ Z := by
  ext L
  simp only [ordinary,mem_filter,mem_sdiff]
  tauto

private theorem restrict_good {X : Line} {F R : Fam} (g : Good X F) (sub : R ⊆ F) : Good X R :=
  ⟨fun L l M m => g.pair L (sub l) M (sub m),
   fun L l => g.inside L (sub l),fun L l => g.length L (sub l)⟩

/-- Feed a new reservation into the existing twelve-colour peeling theorem,
then use the thirteenth colour for the anchor and its reserved companions. -/
theorem color_with_reservation (F : Fam) (A : Line)
    (outside : (univ \ A).card = 7)
    (good : Good (univ \ A) (F.erase A))
    (reserved : Reservation (univ \ A) (ordinary (univ \ A) (F.erase A))) :
    ∃ c : ↥F → Fin 13, ∀ L M, L ≠ M →
      (∃ x, x ∈ L.val ∧ x ∈ M.val) → c L ≠ c M := by
  classical
  let X := univ \ A
  obtain ⟨Z,sub,sz,lim⟩ := reserved
  let R := F.erase A \ Z
  have hR : Good X R := restrict_good good sdiff_subset
  have hC : Caps X (ordinary X R) := by
    rw [show R = F.erase A \ Z from rfl,ordinary_sdiff]
    exact lim
  obtain ⟨c,hc⟩ := Six.reduce X outside R hR hC
  have alt (L : ↥F) (h : L.val ∉ R) : L.val = A ∨ L.val ∈ Z := by
    by_cases e : L.val = A
    · exact Or.inl e
    right
    by_contra n
    exact h (mem_sdiff.mpr ⟨mem_erase.mpr ⟨e,L.property⟩,n⟩)
  have avoids (L) (hl : L ∈ Z) (x) (hx : x ∈ L) : x ∉ A :=
    (mem_sdiff.mp ((mem_filter.mp (sub hl)).2 hx)).2
  refine ⟨fun L => if L.val ∈ R then (c L.val).castSucc else 12,?_⟩
  rintro L M diff ⟨x,hx,hm⟩ eq
  by_cases a : L.val ∈ R <;> by_cases b : M.val ∈ R <;>
    simp only [a,b,ite_true,ite_false] at eq
  · exact diff (Subtype.ext (hc _ a _ b _ hx hm
      (Fin.ext (congrArg (fun z : Fin 13 => z.val) eq))))
  · have v := congrArg Fin.val eq
    have h := (c L.val).isLt
    change (c L.val).val = 12 at v
    omega
  · have v := congrArg Fin.val eq
    have h := (c M.val).isLt
    change 12 = (c M.val).val at v
    omega
  · rcases alt L a with u | u <;> rcases alt M b with v | v
    · exact diff (Subtype.ext (u.trans v.symm))
    · exact avoids _ v _ hm (u ▸ hx)
    · exact avoids _ u _ hx (v ▸ hm)
    · exact diff (Subtype.ext (sz _ u _ v _ hx hm))

theorem color36_two_quads (F : Fam) (A : Line) (member : A ∈ F) (anchor : A.card = 6)
    (number : F.card = 36) (length : ∀ L ∈ F, 2 ≤ L.card)
    (linear : ∀ L ∈ F, ∀ M ∈ F, L ≠ M → (L ∩ M).card ≤ 1)
    (complete : ∀ x y : P, x ≠ y → ∃ L ∈ F, x ∈ L ∧ y ∈ L)
    (B C : Line) (ne : B ≠ C) (quad : C.card = 4)
    (ordinaryLines : ordinary (univ \ A) (F.erase A) = {B,C}) :
    ∃ c : ↥F → Fin 13, ∀ L M, L ≠ M →
      (∃ x, x ∈ L.val ∧ x ∈ M.val) → c L ≠ c M := by
  obtain ⟨seven,good,_,_⟩ := SixRepair.exact36_split F A member anchor number length linear complete
  apply color_with_reservation F A seven good
  rw [ordinaryLines]
  exact reserve_two_quads _ _ _ ne quad

end SixCaps
