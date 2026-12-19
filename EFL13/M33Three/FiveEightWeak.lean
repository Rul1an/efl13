module
public import EFL13.M33Three.FiveLoad
public import EFL13.M33Three.FiveOutside

@[expose] public section
namespace EFL13M33Three.TriFive
open Tri345 FourRepair EFL13Geometry EFL13Completion Finset BKW NineSplit
open Outside Outside.Regular FiveBoard
variable {Q H : Family} {T A B C : Line} {a b c k x y z : Fin 13} {g : Line → Fin 13}

variable {W : Line} {t s : Point → Nat}

def room8 (W : Line) (s : Point → Nat) (x : Point) (j : Nat) :=
  W.card + j ≤ s x + mark W x

def remaining8 (C : Line) (s : Point → Nat) (x y : Point) :=
  (∃ w ∈ C, w ≠ x ∧ w ≠ y ∧ 5 ≤ s w) ∨ ∀ w ∈ C, w ≠ x → w ≠ y → 4 ≤ s w

def order8 (W C : Line) (s : Point → Nat) :=
  ∃ x ∈ C, ∃ y ∈ C, x ≠ y ∧ room8 W s x 1 ∧ room8 W s y 3 ∧ remaining8 C s x y

theorem marked (A C : Line) : (∑ x ∈ C, mark A x) = (A ∩ C).card := by
  unfold mark
  rw [← sum_filter,sum_const,nsmul_eq_mul,mul_one]
  have h : C.filter (fun x => x ∈ A) = A ∩ C := by ext; simp [and_comm]
  simp [h]

theorem budget8 (wa : W = A ∩ B ∩ C) (eight : C.card = 8) (both : 2 ≤ (B ∩ C).card)
    (total : ∑ x ∈ C, t x ≤ 12)
    (supply : ∀ x ∈ C, 5 + mark A x + mark B x ≤ s x + t x) :
    30 + W.card ≤ ∑ x ∈ C, s x := by
  have low := sum_le_sum supply
  rw [sum_add_distrib,sum_add_distrib,sum_add_distrib,marked,marked,sum_const,
    nsmul_eq_mul,eight] at low
  have incl : W ⊆ A ∩ C := by rw [wa];exact fun _ h => mem_inter.mpr ⟨(mem_inter.mp (mem_inter.mp h).1).1,(mem_inter.mp h).2⟩
  have := card_le_card incl
  omega

theorem weak8 (eight : C.card = 8) (one : W.card ≤ 1) (low : 30 + W.card ≤ ∑ x ∈ C, s x)
    (weak : ∀ w ∈ C, s w ≤ 4) : order8 W C s := by
  obtain ⟨x,hx,mx⟩ := exists_min_image C s (card_pos.mp (by omega))
  let D := C.erase x
  have d : D.card = 7 := by rw [show D = C.erase x by rfl,card_erase_of_mem hx,eight]
  obtain ⟨y,hy,my⟩ := exists_min_image D s (card_pos.mp (by omega))
  let E := D.erase y
  have e : E.card = 6 := by simp [E,card_erase_of_mem hy,d]
  have cy := (mem_erase.mp hy).2
  have rest (w) (h : w ∈ E) := (mem_erase.mp (mem_erase.mp h).2).2
  have sum : 30 + W.card ≤ (∑ w ∈ E, s w) + s y + s x := by
    unfold E
    rw [sum_erase_add _ _ hy]
    unfold D
    rw [sum_erase_add _ _ hx]
    exact low
  have bd : (∑ w ∈ E, s w) ≤ 24 :=
    (sum_le_sum (fun w h => weak w (rest w h))).trans (by simp [e])
  have xy := mx y cy
  have sy := weak y cy
  refine ⟨x,hx,y,cy,Ne.symm (mem_erase.mp hy).1,?_,?_,.inr ?_⟩
  · unfold room8;omega
  · unfold room8;omega
  intro w hw wx wy
  have u : w ∈ D := mem_erase.mpr ⟨wx,hw⟩
  have v : w ∈ E := mem_erase.mpr ⟨wy,u⟩
  have min := my w u
  have less : (∑ z ∈ E.erase w, s z) ≤ 20 := by
    apply (sum_le_sum (fun z hz => weak z (rest z (mem_erase.mp hz).2))).trans
    simp [card_erase_of_mem v,e]
  rw [← sum_erase_add _ _ v] at sum
  omega
end EFL13M33Three.TriFive
