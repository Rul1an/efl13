module
public import EFL13.M33Three.LeafReserveStep
@[expose] public section
namespace EFL13M33Three.Outside.Regular.Leaf
open EFL13Geometry EFL13Completion EFLFan Finset Walk
variable {Q H R : Family} {L A : Line} {c : Line → C} {i : C}
namespace Reserve
variable {x y p : P} {W : P → Finset C}

theorem finish (h : Ready H R L c W) :
    ∃ b : Line → Fin 13, Valid (H ∪ R) b ∧ ∀ T ∈ H, (b T).val = (c T).val := by
  induction R using Finset.strongInductionOn generalizing H c W with
  | _ R ih =>
    by_cases more : ∃ p, 8 ≤ d R p
    · obtain ⟨x,high⟩ := more
      obtain ⟨i,m,y,yl,e,miss⟩ := pick h high
      obtain ⟨b,hb,k⟩ := ih _ (erase_ssubset e) (step h m yl e miss)
      rw [insert_union,← union_insert,insert_erase e] at hb
      refine ⟨b,hb,fun T t => (k _ (mem_insert_of_mem t)).trans (congrArg Fin.val ?_)⟩
      exact ite_eq_right (fun eq : T = ({x,y} : Line) => disjoint_left.mp h.dis t (eq.symm ▸ e))
    have low (p) (eq : d R p = 7) : p ∈ L := by
      by_contra no
      have := h.outer p no
      omega
    refine Walk.last h.pair (fun p => by by_contra! a; exact more ⟨p,a⟩) ?_ c h.ok
    exact fun p q r a b d => h.inside _ (low p a) _ (low q b) _ (low r d)

theorem extend (ok : Valid H c) (dis : Disjoint H R) (pair : Pairs R)
    (small : ∀ p, d R p ≤ 7 + (W p).card) (outer : ∀ p ∉ L, d R p ≤ 6)
    (inside : ∀ p ∈ L, ∀ q ∈ L, ∀ r ∈ L, ({p,q} : Line) ∈ R → ({p,r} : Line) ∈ R → q = r)
    (req : ∀ p i, i ∈ W p → p ∈ L ∧ neighbours R p ⊆ Lᶜ ∧ i ∉ used H c p)
    (light : ∀ p i, i ∈ W p → (Lᶜ.filter fun q => i ∈ used H c q).card ≤ 6)
    (twice : ∀ i, (univ.filter fun q => i ∈ W q).card ≤ 2) :
    ∃ b : Line → Fin 13, Valid (H ∪ R) b ∧ ∀ T ∈ H, (b T).val = (c T).val := by
  refine finish (L:=L) (W:=W) ⟨ok,dis,pair,small,outer,inside,req,?_⟩
  intro p i m
  have sub : load H L c W i ⊆ (Lᶜ.filter fun q => i ∈ used H c q) ∪
      (univ.filter fun q => i ∈ W q) := by
    intro q a
    by_cases ql : q ∈ L
    · exact mem_union_right _ (by simpa [load,ql] using a)
    · exact mem_union_left _ (by simpa [load,ql] using a)
  exact (card_le_card sub).trans ((card_union_le _ _).trans (Nat.add_le_add (light _ _ m) (twice i)))

end Reserve
end EFL13M33Three.Outside.Regular.Leaf
