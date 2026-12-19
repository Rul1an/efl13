module
public import EFL13.M33Three.LeafTableCases
@[expose] public section
namespace EFL13M33Three.Outside.Regular.Leaf
open EFL13Geometry EFL13Completion EFLFan Finset Walk
variable {Q H R : Family} {L A : Line} {c : Line → C} {i : C}
namespace Table
open EFLF3 EFL13M33Three.Outside.ShortPure Five
variable {ι : Type} [Fintype ι] {v : ι → P}
variable {B : ι → ι → Option C} {W F : ι → Finset C} {T : Finset C}
variable {G : ι → ι → Prop} {p q : P} {U V : Line} {a b : ι}

def amount (D : ι → ℕ) (d : ℕ) := (univ.filter fun a => D a = d).card

theorem label {D : ι → ℕ} (low : ∀ a, D a ≤ 2)
    (matchD : ∀ d ≤ 2, amount D d = number Q d) :
    ∃ v : ι → P, Function.Injective v ∧ (∀ p ∉ lows v, 3 ≤ degree Q p) ∧
      ∀ a, degree Q (v a) = D a := by
  let X := fun j => univ.filter (fun a => D a = j)
  let Y := fun j => univ.filter (fun p => degree Q p = j)
  have size (j) (h : j ≤ 2) : Fintype.card ↥(X j) = Fintype.card ↥(Y j) := by
    rw [Fintype.card_coe,Fintype.card_coe]
    exact matchD j h
  let e := fun j h => Fintype.equivOfCardEq (size j h)
  let v := fun a => (e (D a) (low a) ⟨a,mem_filter.mpr ⟨mem_univ _,rfl⟩⟩).val
  have dv (a) : degree Q (v a) = D a :=
    (mem_filter.mp (e (D a) (low a) ⟨a,mem_filter.mpr ⟨mem_univ _,rfl⟩⟩).property).2
  have eq (j) (h : j ≤ 2) (a : ↥(X j)) : v a.val = (e j h a).val := by
    obtain ⟨a,m⟩ := a
    have := (mem_filter.mp m).2
    subst j
    rfl
  refine ⟨v,?_,?_,dv⟩
  · intro a b same
    have db : D b = D a := by rw [← dv,← dv,same]
    let r : ↥(X (D a)) := ⟨a,mem_filter.mpr ⟨mem_univ _,rfl⟩⟩
    let s : ↥(X (D a)) := ⟨b,mem_filter.mpr ⟨mem_univ _,db⟩⟩
    have rs : r = s := (e _ (low a)).injective
      (Subtype.ext (((eq _ (low a) r).symm.trans same).trans (eq _ (low a) s)))
    exact congrArg Subtype.val rs
  · intro p out
    by_contra! no
    have h : degree Q p ≤ 2 := by omega
    let b : ↥(Y (degree Q p)) := ⟨p,mem_filter.mpr ⟨mem_univ _,rfl⟩⟩
    obtain ⟨a,ea⟩ := (e _ h).surjective b
    exact out (mem_image.mpr ⟨a.val,mem_univ _,(eq _ h a).trans (congrArg Subtype.val ea)⟩)

theorem byCounts (lin : Linear Q) (sz : ∀ U ∈ Q, 2 ≤ U.card) (cap : ∀ U ∈ Q, U.card ≤ 3)
    (t : count Q 3 ≤ 11) (six : Six (tri Q)) {D : ι → ℕ} (h : Allows D)
    (low : ∀ a, D a ≤ 2) (m : ∀ d ≤ 2, amount D d = number Q d) : Colorable Q := by
  obtain ⟨_,inj,outer,dv⟩ := label low m
  exact reduce lin sz cap t six inj outer dv h

end Table
end EFL13M33Three.Outside.Regular.Leaf
