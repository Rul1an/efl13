module
public import EFL13.M33Three.Tri344Cover
public import EFL13.M33Three.Tri344Light
@[expose] public section
namespace EFL13M33Three.Tri344
open EFL13Geometry EFL13Completion Finset BKW NineSplit
open FourRepair Outside
variable {A B C T X Z : Line} {x y z w a b c : Fin 13}

theorem Row.onto {f : Paint} (fa : Row A f) (four : A.card = 4) (p) (hp : p ∈ A) :
    ∃ i, f i = p := by
  have eq : univ.image f = A := eq_of_subset_of_card_le
    (image_subset_iff.mpr (fun i _ => fa.inside i))
    (by rw [card_image_of_injective _ fa.inj,card_univ,Fintype.card_fin,four])
  rw [← eq] at hp
  obtain ⟨i,_,h⟩ := mem_image.mp hp
  exact ⟨i,h⟩

def band (a b c u v t : Fin 13) : Family := {{a,u},{b,v},{c,t}}

theorem allow {u v t : Fin 13} (eq : T = {a,b,c}) (d : Disjoint X T)
    (sub : X ⊆ {x,y}) (ux : u ≠ x) (uy : u ≠ y)
    (vx : v ≠ x) (vy : v ≠ y) (tx : t ≠ x) (ty : t ≠ y) :
    ∀ L ∈ band a b c u v t, Disjoint X L := by
  intro L l
  rw [disjoint_left]
  intro p xp lp
  have nt : p ∉ T := disjoint_left.mp d xp
  have mem := sub xp
  simp only [eq,band,mem_insert,mem_singleton] at l nt mem
  grind

theorem bands (sa : A.card = 4) (sb : B.card = 4) (sc : C.card = 4)
    (ab : a ≠ b) (ac : a ≠ c) (bc : b ≠ c)
    (eq : T = {a,b,c}) (dx : Disjoint X T) (dz : Disjoint Z T)
    (sx : X ⊆ {x,y}) (sz : Z ⊆ {z,w})
    (ta : ∀ p ∈ A, p ∉ T) (tb : ∀ p ∈ B, p ∉ T) (tc : ∀ p ∈ C, p ∉ T)
    (h : Place A B C x y z w) :
    ∃ R : Fin 4 → Family, (∀ i, SeparateLines (R i)) ∧ X ∈ R 0 ∧ Z ∈ R 1 ∧
      (∀ p ∈ A, ∃ i, ({a,p} : Line) ∈ R i) ∧ (∀ p ∈ B, ∃ i, ({b,p} : Line) ∈ R i) ∧
      (∀ p ∈ C, ∃ i, ({c,p} : Line) ∈ R i) := by
  obtain ⟨f,g,k,fa,gb,kc,d,h0,h1⟩ := h
  let S := fun i => band a b c (f i) (g i) (k i)
  let R := fun i : Fin 4 => if i = 0 then insert X (S i) else if i = 1 then insert Z (S i) else S i
  have inc (i) : S i ⊆ R i := by
    unfold R
    split_ifs <;> first | exact subset_insert _ _ | exact Subset.refl _
  have ok (i) : SeparateLines (S i) :=
    safe_three ab ac bc eq (ta _ (fa.inside i)) (tb _ (gb.inside i)) (tc _ (kc.inside i))
      (d i).1.symm (d i).2.1.symm (d i).2.2
  refine ⟨R,?_,by simp [R],by simp [R],?_,?_,?_⟩
  · intro i
    unfold R
    split
    · next e =>
        subst i
        obtain ⟨p,q,r,s,t,u⟩ := h0
        exact add_sep (ok 0) (allow eq dx sx p q r s t u)
    split
    · next e =>
        subst i
        obtain ⟨p,q,r,s,t,u⟩ := h1
        exact add_sep (ok 1) (allow eq dz sz p q r s t u)
    exact ok i
  · intro p hp
    obtain ⟨i,rfl⟩ := fa.onto sa p hp
    exact ⟨i,inc i (by simp [S,band])⟩
  · intro p hp
    obtain ⟨i,rfl⟩ := gb.onto sb p hp
    exact ⟨i,inc i (by simp [S,band])⟩
  intro p hp
  obtain ⟨i,rfl⟩ := kc.onto sc p hp
  exact ⟨i,inc i (by simp [S,band])⟩
end EFL13M33Three.Tri344
