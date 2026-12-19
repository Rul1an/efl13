module
public import EFL13.M33Three.Tri345Pairs
@[expose] public section
namespace EFL13M33Three.TriFive
open Tri345 FourRepair EFL13Geometry EFL13Completion Finset BKW NineSplit
open Outside Outside.Regular
variable {Q : Family} {T : Line} {a b c x y z k i : Fin 13} {g : Line → Fin 13}

theorem supplyFive (lin : Linear Q) (eq : T = {a,b,c}) (ht : T ∈ tri Q)
    (g : Line → Fin 13) (k : Fin 13) (xc : x ∈ adj Q c) :
    7 + (if x ∈ adj Q a then 1 else 0) + (if x ∈ adj Q b then 1 else 0) ≤ degree Q c +
       (avail Q T c g k x).card + (through (away Q T) x).card := by
  have ct : c ∈ T := by simp [eq]
  have e : T = {c,a,b} := by rw [eq];ext; simp only [mem_insert,mem_singleton];tauto
  have d := general_degree_bound lin e (excluded lin xc ht ct) xc
  have r := rowCount ht ct
  let I := insert k ((through (core Q T) c).image g)
  let J := (through (tri Q) x).image g
  have hI : I.card ≤ (through (core Q T) c).card + 1 :=
    (card_insert_le _ _).trans (Nat.add_le_add_right card_image_le 1)
  have hJ : J.card ≤ degree Q x := card_image_le
  have u := card_union_le I J
  have h : palette.card ≤ (avail Q T c g k x).card + (I ∪ J).card := by
    change palette.card ≤ (palette \ (I ∪ J)).card + (I ∪ J).card
    exact card_le_card_sdiff_add_card
  rw [show palette.card = 9 by decide] at h
  omega


theorem partner_mem (h : partner Q T g x i ≠ x) :
    ({x,partner Q T g x i} : Line) ∈ core Q T := by
  unfold partner at *
  split <;> rename_i u
  · exact u.choose_spec.1
  rw [dite_eq_right u] at h
  exact (h rfl).elim

theorem singleBlock (ok : Proper (core Q T) g)
    (hx : partner Q T g x i = y) (nx : y ≠ x)
    (hz : partner Q T g z i = y) (nz : y ≠ z) : x = z := by
  have nx' : partner Q T g x i ≠ x := by rw [hx];exact nx
  have nz' : partner Q T g z i ≠ z := by rw [hz];exact nz
  have a1 := partner_mem nx'
  rw [hx] at a1
  have b1 := partner_mem nz'
  have e1 := partner_spec Q T g x i nx'
  have e2 := partner_spec Q T g z i nz'
  rw [hx] at e1
  rw [hz] at b1 e2
  by_contra xz
  have diff : ({x,y} : Line) ≠ {z,y} := by
    intro e
    have mem : x ∈ ({z,y} : Line) := e ▸ mem_insert_self _ _
    simp [xz,nx.symm] at mem
  exact ok _ a1 _ b1 diff ⟨y,mem_inter.mpr ⟨by simp,by simp⟩⟩ (e1.trans e2.symm)

theorem lastFive (ok : Proper (core Q T) g)
    (U P D : Line) (size : 5 ≤ U.card) (few : (P \ D).card ≤ 4) (spent : D.card ≤ 3)
    (allowed : ∀ x ∈ U, avail Q T c g k x ⊆ P)
    (supply : ∀ x ∈ U, 4 ≤ (avail Q T c g k x).card) (y : Fin 13) :
    ∃ x ∈ U, ∃ i ∈ avail Q T c g k x, i ∉ D ∧ (partner Q T g x i = x ∨ partner Q T g x i ≠ y) := by
  have possible (x) (hx : x ∈ U) : ∃ i, i ∈ avail Q T c g k x ∧ i ∉ D :=
    fresh (by have := supply x hx; omega)
  choose! f hf hn using possible
  by_contra h
  have hit (x) (hx : x ∈ U) : partner Q T g x (f x) = y ∧ y ≠ x := by
    have no : ¬ (partner Q T g x (f x) = x ∨ partner Q T g x (f x) ≠ y) :=
      fun q => h ⟨x,hx,f x,hf x hx,hn x hx,q⟩
    grind
  have sub : U.image f ⊆ P \ D := by
    intro i hi
    obtain ⟨x,hx,rfl⟩ := mem_image.mp hi
    exact mem_sdiff.mpr ⟨allowed x hx (hf x hx),hn x hx⟩
  have inj : Set.InjOn f U := by
    intro x hx z hz e
    exact singleBlock ok (hit x hx).1 (hit x hx).2 (by rw [e]; exact (hit z hz).1) (hit z hz).2
  have le := card_le_card sub
  rw [card_image_of_injOn inj] at le
  omega
end EFL13M33Three.TriFive
