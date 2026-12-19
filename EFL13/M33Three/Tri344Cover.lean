module
public import EFL13.M33Three.Tri345Red
public import EFL13.M33Three.FourRepairRed
@[expose] public section
namespace EFL13M33Three.Tri344
open EFL13Geometry EFL13Completion Finset BKW NineSplit
open FourRepair Outside
variable {Q G : Family} {T X Z : Line} {x z : Fin 13}

theorem pad {y : Fin 13} (three : T.card = 3) (yt : y ∉ T)
    (small : Z.card ≤ 2) (yz : y ∉ Z) :
    ∃ p, p ≠ x ∧ p ∉ T ∧ p ∉ Z ∧ ({x,y} : Line) ⊆ {x,p} := by
  by_cases eq : y = x
  · have := card_union_le T Z
    have := card_insert_le x (T ∪ Z)
    obtain ⟨p,_,no⟩ := Tri345.fresh (show (insert x (T ∪ Z)).card < (univ : Line).card by
      rw [card_univ,Fintype.card_fin];omega)
    simp only [mem_insert,mem_union,not_or] at no
    exact ⟨p,no.1,no.2.1,no.2.2,by simp [eq]⟩
  exact ⟨y,eq,yt,yz,Subset.refl _⟩

theorem join4 (nine : Nine G) (R : Fin 4 → Family) (sep : ∀ i, SeparateLines (R i))
    (cover : ∀ L ∈ Q, L ∉ G → ∃ i, L ∈ R i) : Colorable Q := by
  classical
  obtain ⟨f,lo,pg⟩ := nine
  let pick (L : ↥Q) (l : L.val ∉ G) := (cover _ L.property l).choose
  have good (L : ↥Q) (l : L.val ∉ G) : L.val ∈ R (pick L l) :=
    (cover _ L.property l).choose_spec
  let high := fun i : Fin 4 => (⟨9+i.val,by omega⟩ : Fin 13)
  let paint (L : ↥Q) := if l : L.val ∈ G then f L.val else high (pick L l)
  have diff (L) (l : L ∈ G) (i : Fin 4) : f L ≠ high i := by
    have := lo L l
    intro eq
    rw [eq] at this
    change 9 + i.val < 9 at this
    omega
  refine ⟨paint,?_⟩
  rintro L M ne ⟨x,xl,xm⟩
  have neq : L.val ≠ M.val := fun e => ne (Subtype.ext e)
  unfold paint
  split <;> split
  · next l m => exact pg _ l _ m neq ⟨x,mem_inter.mpr ⟨xl,xm⟩⟩
  · next l _ => exact diff _ l _
  · next _ m => exact (diff _ m _).symm
  next l m =>
    intro same
    have eq : pick L l = pick M m := by
      have := congrArg Fin.val same
      change 9 + (pick L l).val = 9 + (pick M m).val at this
      exact Fin.ext (Nat.add_left_cancel this)
    exact disjoint_left.mp (sep _ _ (good L l) _ (by rw [eq];exact good M m) neq) xl xm

theorem add_sep (sep : SeparateLines G) (dis : ∀ L ∈ G, Disjoint X L) :
    SeparateLines (insert X G) := by
  intro L l M m ne
  rcases mem_insert.mp l with e|e <;> rcases mem_insert.mp m with h|h
  · exact (ne (e.trans h.symm)).elim
  · rw [e];exact dis _ h
  · rw [h];exact (dis _ e).symm
  exact sep _ e _ h ne
end EFL13M33Three.Tri344
