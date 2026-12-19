module
public import EFL13.M33Three.ShortWalkSeven
@[expose] public section
namespace EFL13M33Three.Outside.Regular.Walk
open EFL13Geometry EFL13Completion EFLFan Finset
variable {Q A S : Family} {F : Line}

theorem cross (seven : F.card = 7) (shape : ∀ L ∈ S, ∃ x ∈ F, ∃ y ∈ Fᶜ, L = {x,y}) :
    ∃ c : Line → Fin 7, Valid S c := by
  let a := equivFinOfCardEq seven
  let b := equivFinOfCardEq (show Fᶜ.card = 6 by rw [card_compl,Fintype.card_fin,seven])
  let lab (p : P) := if h : p ∈ F then (a ⟨p,h⟩).val else (b ⟨p,mem_compl.mpr h⟩).val
  let c (L : Line) := (⟨(∑ p ∈ L, lab p) % 7,Nat.mod_lt _ (by decide)⟩ : Fin 7)
  have val (x) (hx : x ∈ F) (y) (hy : y ∈ Fᶜ) :
      (c {x,y}).val = ((a ⟨x,hx⟩).val + (b ⟨y,hy⟩).val) % 7 := by
    have ne : x ≠ y := fun e => mem_compl.mp hy (e ▸ hx)
    simp [c,lab,ne,hx,mem_compl.mp hy]
  refine ⟨c,?_⟩
  intro p T ht U hu eq
  obtain ⟨t,pt⟩ := mem_filter.mp ht
  obtain ⟨u,pu⟩ := mem_filter.mp hu
  obtain ⟨x,hx,y,hy,rfl⟩ := shape T t
  obtain ⟨z,hz,w,hw,rfl⟩ := shape U u
  have e := congrArg Fin.val eq
  rw [val x hx y hy,val z hz w hw] at e
  simp only [mem_insert,mem_singleton] at pt pu
  have xw : x ≠ w := fun g => mem_compl.mp hw (g ▸ hx)
  have yz : y ≠ z := fun g => mem_compl.mp hy (g.symm ▸ hz)
  rcases pt with rfl|rfl
  · have xz := pu.resolve_right xw
    subst z
    have yw : y = w := congrArg Subtype.val (b.injective (show b ⟨y,hy⟩ = b ⟨w,hw⟩ from
      Fin.ext (by omega)))
    rw [yw]
  have yw := pu.resolve_left yz
  subst w
  have xz : x = z := congrArg Subtype.val (a.injective (show a ⟨x,hx⟩ = a ⟨z,hz⟩ from
    Fin.ext (by omega)))
  rw [xz]

theorem partition (seven : F.card = 7) (sz : ∀ L ∈ Q, 2 ≤ L.card) (cap : ∀ L ∈ Q, L.card ≤ 3)
    (top : ∀ p, degree Q p ≤ 3) (sub : A ⊆ Q) (bound : ∀ p, d A p ≤ 3)
    (shape : ∀ L ∈ Q \ A, ∃ x ∈ F, ∃ y ∈ Fᶜ, L = {x,y}) : Colorable Q := by
  obtain ⟨c,h⟩ := cross seven shape
  let B := (Q \ A).filter fun L => c L = 6
  let C := (Q \ A).filter fun L => c L ≠ 6
  have hB (p) : (atPt B p).card ≤ 1 := by
    apply card_le_one.mpr
    intro T ht U hu
    obtain ⟨t,pt⟩ := mem_filter.mp ht
    obtain ⟨u,pu⟩ := mem_filter.mp hu
    exact h p (mem_filter.mpr ⟨(mem_filter.mp t).1,pt⟩)
      (mem_filter.mpr ⟨(mem_filter.mp u).1,pu⟩) ((mem_filter.mp t).2.trans (mem_filter.mp u).2.symm)
  have all (p) : d (A ∪ B) p ≤ 4 := by
    unfold d atPt
    rw [filter_union]
    exact (card_union_le _ _).trans (Nat.add_le_add (bound p) (hB p))
  have sub' : A ∪ B ⊆ Q := union_subset sub ((filter_subset _ _).trans sdiff_subset)
  have eq : A ∪ B ∪ C = Q := by
    rw [union_assoc,show B ∪ C = Q \ A by ext; simp only [B,C,mem_union,mem_filter]; tauto,union_sdiff_of_subset sub]
  rw [← eq]
  apply six_in_seven (fun T ht => sz T (sub' ht)) (fun T ht => cap T (sub' ht)) all
    (fun p => (card_le_card (filter_subset_filter _ (filter_subset_filter _ sub'))).trans (top p)) c
  · intro p T ht U hu
    have incl : atPt C p ⊆ atPt (Q \ A) p := filter_subset_filter _ (filter_subset _ _)
    exact h p (incl ht) (incl hu)
  intro T ht
  have ne : c T ≠ 6 := (mem_filter.mp ht).2
  omega
end EFL13M33Three.Outside.Regular.Walk
