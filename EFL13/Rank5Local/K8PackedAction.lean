module
public import EFL13.Rank5Local.K8Transport
@[expose] public section

namespace EFLK8Transport
open Finset LL EFLK8Rows EFLK8Rows.Encode

/-- The three bits at position 3*x are the image of the exterior vertex x. -/
def vertexAt (p : Nat) (x : X) : X := ⟨(p >>> (3*x.val)) % 8,Nat.mod_lt _ (by decide)⟩

def lo (i : Idx) : X := Fin.ofNat 8 (nth i).1
def hi (i : Idx) : X := Fin.ofNat 8 (nth i).2

def indexOf (x y : X) : Idx :=
  let a := min x.val y.val
  let b := max x.val y.val
  Fin.ofNat 28 (7*a - a*(a-1)/2 + (b-a-1))

def edgeAt (p : Nat) (i : Idx) := indexOf (vertexAt p (lo i)) (vertexAt p (hi i))

def pointAt (p : Nat) (x : P) : P :=
  if x.val < 5 then x else outLabel (vertexAt p (Fin.ofNat 8 (x.val-5)))

namespace EflAux0360
theorem parts : (∀ x : P, (∃ a : Fin 5, x = label a) ∨ ∃ y : X, x = outLabel y) ∧
    (∀ a y, label a ≠ outLabel y) ∧ Function.Injective outLabel ∧
    (∀ i, lo i ≠ hi i ∧ block i = {outLabel (lo i),outLabel (hi i)}) ∧
    (∀ x y : X, x ≠ y → block (indexOf x y) = {outLabel x,outLabel y}) ∧
    fixed = univ.image label := by decide +kernel

end EflAux0360
open EflAux0360 (parts)
theorem point_anchor (p : Nat) (a : Fin 5) : pointAt p (label a) = label a := by
  simp [pointAt,label,a.isLt]

theorem point_exterior (p : Nat) (x : X) : pointAt p (outLabel x) = outLabel (vertexAt p x) := by
  have hh : ¬ (outLabel x).val < 5 := by simp [outLabel]
  have ix : Fin.ofNat 8 ((outLabel x).val - 5) = x := by
    apply Fin.ext
    simp [outLabel,Fin.ofNat,Nat.mod_eq_of_lt x.isLt]
  simp only [pointAt,ite_eq_right hh,ix]

namespace EflAux0360
theorem point_inj (p : Nat) (h : Function.Injective (vertexAt p)) : Function.Injective (pointAt p) := by
  intro u v eq
  rcases parts.1 u with ⟨a,rfl⟩ | ⟨x,rfl⟩ <;> rcases parts.1 v with ⟨b,rfl⟩ | ⟨y,rfl⟩
  · simpa only [point_anchor] using eq
  · exact False.elim (parts.2.1 _ _ (by simpa only [point_anchor,point_exterior] using eq))
  · exact False.elim (parts.2.1 _ _ (by simpa only [point_anchor,point_exterior] using eq.symm))
  · simp only [point_exterior] at eq
    exact congrArg outLabel (h (parts.2.2.1 eq))

end EflAux0360
open EflAux0360 (point_inj)
noncomputable def asPerm (f : α → α) [Finite α] (h : Function.Injective f) : Equiv.Perm α :=
  Equiv.ofBijective f ⟨h,Finite.surjective_of_injective h⟩

namespace EflAux0360
theorem edge_image (p : Nat) (h : Function.Injective (vertexAt p)) (i : Idx) :
    (block i).map (asPerm _ (point_inj p h)).toEmbedding = block (edgeAt p i) := by
  obtain ⟨ne,eq⟩ := parts.2.2.2.1 i
  rw [eq,edgeAt,parts.2.2.2.2.1 _ _ (h.ne ne)]
  simp only [map_insert,map_singleton]
  change {pointAt p _, pointAt p _} = _
  rw [point_exterior,point_exterior]

end EflAux0360
open EflAux0360 (edge_image)
noncomputable def packed (p : Nat) (h : Function.Injective (vertexAt p)) : Action where
  point := asPerm _ (point_inj p h)
  vertex := asPerm _ h
  edge := asPerm (edgeAt p) (by
    intro i j e
    apply blocksInj
    apply map_injective (asPerm _ (point_inj p h)).toEmbedding
    rw [edge_image p h,edge_image p h,e])
  axis := by
    rw [parts.2.2.2.2.2,Finset.map_eq_image,image_image]
    congr 1
    funext a
    exact point_anchor p a
  anchors := point_anchor p
  exteriorPt := point_exterior p
  exteriorEdge := edge_image p h

theorem transferPacked (p : Nat) (h : Function.Injective (vertexAt p)) (src dst : List Nat)
    (marks : ∀ (a : Fin 5) i, mark src a i ↔ mark dst a (edgeAt p i)) :
    EFL13Completion.Colorable (EFLK8Packing.family dst) → EFL13Completion.Colorable (EFLK8Packing.family src) :=
  transfer (packed p h) src dst marks

end EFLK8Transport
