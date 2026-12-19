module
public import EFL13.M33Three.NineFrame
public import EFL13.LLGreedy
@[expose] public section
namespace EFL13M33Three.NineSplit
open EFL13Geometry EFL13Completion Finset BKW
open Outside
set_option maxHeartbeats 3200000
abbrev Ink60 := Line → Fin 13
def used60 (H : Family) (g : Ink60) (x : Fin 13) := (through H x).image g
def grid60 (A B : Line) := (A ×ˢ B).image pair

theorem cross60 {A B : Line} (sep : Disjoint A B) (H : Family) (g : Ink60)
    (ok : Proper H g)
    (room : ∀ x ∈ A, ∀ y ∈ B,
      (used60 H g x ∪ used60 H g y).card + max A.card B.card ≤ 13) :
    ∃ f : Ink60, Proper (H ∪ grid60 A B) f ∧ ∀ M ∈ H, f M = g M := by
  classical
  let E := A ×ˢ B
  let Λ (e : Cell) := (used60 H g e.1 ∪ used60 H g e.2)ᶜ
  have enough (e) (he : e ∈ E) : max (degL E e.1) (degR E e.2) ≤ (Λ e).card := by
    have left : E.filter (fun t => t.1 = e.1) ⊆ B.image (fun y => (e.1,y)) := by
      intro t ht
      obtain ⟨m,eq⟩ := mem_filter.mp ht
      exact mem_image.mpr ⟨t.2,(mem_product.mp m).2,by rw [← eq]⟩
    have right : E.filter (fun t => t.2 = e.2) ⊆ A.image (fun x => (x,e.2)) := by
      intro t ht
      obtain ⟨m,eq⟩ := mem_filter.mp ht
      exact mem_image.mpr ⟨t.1,(mem_product.mp m).1,by rw [← eq]⟩
    have h := room _ (mem_product.mp he).1 _ (mem_product.mp he).2
    have l := (card_le_card left).trans card_image_le
    have r := (card_le_card right).trans card_image_le
    unfold Λ degL degR
    rw [card_compl,Fintype.card_fin]
    omega
  obtain ⟨c,good,valid⟩ := list_edge_colouring E Λ enough
  let hit (L : Line) := L ∈ grid60 A B
  have witness (L) (h : hit L) : ∃ e ∈ E, pair e = L := mem_image.mp h
  let edge (L) (h : hit L) := (witness L h).choose
  have spec (L) (h : hit L) : edge L h ∈ E ∧ pair (edge L h) = L := (witness L h).choose_spec
  let f (L : Line) := if L ∈ H then g L else if h : hit L then c (edge L h) else 0
  have old (L) (m : L ∈ H) : f L = g L := by simp only [f,ite_eq_left m]
  have fresh (L) (m : L ∈ H ∪ grid60 A B) (n : L ∉ H) :
      ∃ e ∈ E, pair e = L ∧ f L = c e := by
    have h : hit L := (mem_union.mp m).resolve_left n
    exact ⟨_,(spec L h).1,(spec L h).2,by simp only [f,ite_eq_right n,dite_eq_left h]⟩
  have mixed (M) (m : M ∈ H) (L) (l : L ∈ H ∪ grid60 A B) (n : L ∉ H)
      (cross : (M ∩ L).Nonempty) : f M ≠ f L := by
    obtain ⟨e,he,rfl,col⟩ := fresh L l n
    rw [old M m,col]
    intro eq
    apply mem_compl.mp (good e he)
    obtain ⟨x,hx⟩ := cross
    obtain ⟨a,b⟩ := mem_inter.mp hx
    simp only [pair,mem_insert,mem_singleton] at b
    rcases b with rfl|rfl
    · exact mem_union_left _ (mem_image.mpr ⟨M,mem_filter.mpr ⟨m,a⟩,eq⟩)
    exact mem_union_right _ (mem_image.mpr ⟨M,mem_filter.mpr ⟨m,a⟩,eq⟩)
  refine ⟨f,?_,old⟩
  intro L l M m ne both
  by_cases a : L ∈ H
  · by_cases b : M ∈ H
    · rw [old L a,old M b]
      exact ok _ a _ b ne both
    exact mixed L a M m b both
  by_cases b : M ∈ H
  · exact (mixed M b L l a (by rwa [inter_comm])).symm
  obtain ⟨e,he,rfl,ce⟩ := fresh L l a
  obtain ⟨t,ht,rfl,ct⟩ := fresh M m b
  rw [ce,ct]
  apply valid e he t ht (fun h => ne (congrArg pair h))
  have p := mem_product.mp he
  have q := mem_product.mp ht
  have u : e.1 ≠ t.2 := fun h => disjoint_left.mp sep p.1 (h.symm ▸ q.2)
  have v : t.1 ≠ e.2 := fun h => disjoint_left.mp sep q.1 (h.symm ▸ p.2)
  obtain ⟨x,hx⟩ := both
  simp only [pair,mem_inter,mem_insert,mem_singleton] at hx
  grind
end EFL13M33Three.NineSplit
