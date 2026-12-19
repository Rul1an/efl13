module
public import EFL13.M33Three.LeafTablePairLeft
@[expose] public section
namespace EFL13M33Three.Outside.Regular.Leaf
open EFL13Geometry EFL13Completion EFLFan Finset Walk
variable {Q H R : Family} {L A : Line} {c : Line → C} {i : C}
namespace Reserve
variable {x y p : P} {W : P → Finset C}

structure Strong (H R : Family) (L : Line) (c : Line → C) (W : P → Finset C) : Prop where
  ok : Valid H c
  dis : Disjoint H R
  pair : Pairs R
  small : ∀ p, d R p ≤ 7 + (W p).card
  outer : ∀ p ∉ L, d R p ≤ 6
  inside : ∀ p ∈ L, ∀ q ∈ L, ∀ r ∈ L, ({p,q} : Line) ∈ R → ({p,r} : Line) ∈ R →
      7 ≤ d R p → 7 ≤ d R q → 7 ≤ d R r → q = r
  localReq : ∀ p i, i ∈ W p → p ∈ L ∧ neighbours R p ⊆ Lᶜ ∧ i ∉ used H c p
  cap : ∀ p i, i ∈ W p → (load H L c W i).card ≤ 8

theorem pickStrong (h : Strong H R L c W) (high : 8 ≤ d R x) :
    ∃ i ∈ W x, ∃ y ∉ L, ({x,y} : Line) ∈ R ∧ i ∉ used H c y := by
  obtain ⟨i,m⟩ := card_pos.mp (by have := h.small x; omega : 0 < (W x).card)
  obtain ⟨xl,sub,_⟩ := h.localReq x i m
  have a : x ∈ load H L c W i := by simp [load,xl,m]
  have lt : ((load H L c W i).erase x).card < (neighbours R x).card := by
    rw [card_erase_of_mem a]
    have := h.cap x i m
    have := reach h.pair x
    omega
  obtain ⟨y,hy,no⟩ := exists_mem_notMem_of_card_lt_card lt
  have yl := mem_compl.mp (sub hy)
  refine ⟨i,m,y,yl,near.mp hy,fun mem => no (mem_erase.mpr ⟨?_,?_⟩)⟩
  · exact fun eq => yl (eq.symm ▸ xl)
  · simp [load,yl,mem]

theorem stepStrong (h : Strong H R L c W) (m : i ∈ W x) (yl : y ∉ L)
    (edge : ({x,y} : Line) ∈ R) (miss : i ∉ used H c y) :
    Strong (insert {x,y} H) (R.erase {x,y}) L (give c x y i) (take W x i) := by
  obtain ⟨xl,_,free⟩ := h.localReq _ _ m
  have before (p) (j) (a : j ∈ take W x i p) : j ∈ W p ∧ (p = x → j ≠ i) := by
    by_cases eq : p = x
    · simp [take,eq] at a
      exact ⟨eq.symm ▸ a.2,fun _ => a.1⟩
    exact ⟨by simpa [take,eq] using a,fun e => (eq e).elim⟩
  refine ⟨paint h.ok (fun e => disjoint_left.mp h.dis e edge) free miss,?_,?_,?_,?_,?_,?_,?_⟩
  · intro S a b U u
    obtain ⟨ne,g⟩ := mem_erase.mp (b u)
    exact (disjoint_left.mp h.dis ((mem_insert.mp (a u)).resolve_left ne) g).elim
  · exact fun U a => h.pair U (mem_erase.mp a).2
  · intro p
    have := h.small p
    have eq := dec edge p
    by_cases pe : p = x
    · subst p
      simp only [take,ite_true,card_erase_of_mem m]
      simp at eq
      omega
    · simp only [take,ite_eq_right pe]
      omega
  · intro p a
    have := h.outer p a
    have := dec edge p
    omega
  · intro p a q b r d e f g j k
    exact h.inside p a q b r d (mem_erase.mp e).2 (mem_erase.mp f).2
      (by have := dec edge p; omega) (by have := dec edge q; omega) (by have := dec edge r; omega)
  · intro p j a
    obtain ⟨u,v⟩ := before p j a
    obtain ⟨pl,sub,f⟩ := h.localReq p j u
    refine ⟨pl,fun q g => sub (near.mpr (mem_erase.mp (near.mp g)).2),?_⟩
    intro g
    obtain ⟨e,eq⟩ := (old g).resolve_right f
    exact v (e.resolve_right (fun k => yl (k ▸ pl))) eq.symm
  · exact fun p j a => (less xl m j).trans (h.cap p j (before p j a).1)

theorem finishStrong (h : Strong H R L c W) :
    ∃ b : Line → Fin 13, Valid (H ∪ R) b ∧ ∀ T ∈ H, (b T).val = (c T).val := by
  induction R using Finset.strongInductionOn generalizing H c W with
  | _ R ih =>
    by_cases more : ∃ p, 8 ≤ d R p
    · obtain ⟨x,high⟩ := more
      obtain ⟨i,m,y,yl,e,miss⟩ := pickStrong h high
      obtain ⟨b,hb,k⟩ := ih _ (erase_ssubset e) (stepStrong h m yl e miss)
      rw [insert_union,← union_insert,insert_erase e] at hb
      refine ⟨b,hb,fun T t => (k _ (mem_insert_of_mem t)).trans (congrArg Fin.val ?_)⟩
      exact ite_eq_right (fun eq : T = ({x,y} : Line) => disjoint_left.mp h.dis t (eq.symm ▸ e))
    have low (p) (eq : d R p = 7) : p ∈ L := by
      by_contra no
      have := h.outer p no
      omega
    refine Walk.last h.pair (fun p => by by_contra! a; exact more ⟨p,a⟩) ?_ c h.ok
    exact fun p q r a b d e f => h.inside _ (low p a) _ (low q b) _ (low r d) e f a.ge b.ge d.ge

theorem extendStrong (ok : Valid H c) (dis : Disjoint H R) (pair : Pairs R)
    (small : ∀ p, d R p ≤ 7 + (W p).card) (outer : ∀ p ∉ L, d R p ≤ 6)
    (inside : ∀ p ∈ L, ∀ q ∈ L, ∀ r ∈ L, ({p,q} : Line) ∈ R → ({p,r} : Line) ∈ R →
      7 ≤ d R p → 7 ≤ d R q → 7 ≤ d R r → q = r)
    (req : ∀ p i, i ∈ W p → p ∈ L ∧ neighbours R p ⊆ Lᶜ ∧ i ∉ used H c p)
    (light : ∀ p i, i ∈ W p → (Lᶜ.filter fun q => i ∈ used H c q).card ≤ 6)
    (twice : ∀ i, (univ.filter fun q => i ∈ W q).card ≤ 2) :
    ∃ b : Line → Fin 13, Valid (H ∪ R) b ∧ ∀ T ∈ H, (b T).val = (c T).val := by
  refine finishStrong (L:=L) (W:=W) ⟨ok,dis,pair,small,outer,inside,req,?_⟩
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
