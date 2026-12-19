module
public import EFL13.PaschDec10.Result
public import Mathlib.Logic.Equiv.Fin.Basic
public import Mathlib.Logic.Equiv.Fintype
@[expose] public section

namespace EFLPasch
open Finset EFL13Geometry EFLMask

def extractBlocks : (Fin 5 ⊕ Fin 6) ⊕ Fin 2 ≃ Fin 13 :=
  (Equiv.sumCongr finSumFinEquiv (Equiv.refl _)).trans finSumFinEquiv

def anchorPoint (i : Fin 5) : Fin 13 := extractBlocks (Sum.inl (Sum.inl i))
def outsidePoint (i : Fin 6) : Fin 13 := extractBlocks (Sum.inl (Sum.inr i))

def outsideEmb : Fin 6 ↪ Fin 13 :=
  ⟨outsidePoint, fun _ _ h => Sum.inr.inj (Sum.inl.inj (extractBlocks.injective h))⟩

theorem anchor_ne_outside (i : Fin 5) (j : Fin 6) : anchorPoint i ≠ outsidePoint j := by
  intro h
  have hh := Sum.inl.inj (extractBlocks.injective h)
  cases hh

def blockPerm (r : Equiv.Perm (Fin 5)) (s : Equiv.Perm (Fin 6)) : Equiv.Perm (Fin 13) :=
  extractBlocks.symm.trans (((r.sumCongr s).sumCongr (Equiv.refl _)).trans extractBlocks)

@[simp] theorem blockPerm_anchor (r : Equiv.Perm (Fin 5)) (s : Equiv.Perm (Fin 6)) (i : Fin 5) :
    blockPerm r s (anchorPoint i) = anchorPoint (r i) := by
  simp [blockPerm,anchorPoint]

@[simp] theorem blockPerm_outside (r : Equiv.Perm (Fin 5)) (s : Equiv.Perm (Fin 6)) (i : Fin 6) :
    blockPerm r s (outsidePoint i) = outsidePoint (s i) := by
  simp [blockPerm,outsidePoint]

/-- View one local line as a line on the canonical anchor and exterior blocks. -/
def extractLine (M : Finset (Fin 6)) (a : Option (Fin 5)) : Line :=
  match a with
  | none => M.map outsideEmb
  | some i => insert (anchorPoint i) (M.map outsideEmb)

theorem mem_exterior_part {M : Finset (Fin 6)} {a : Option (Fin 5)} {i : Fin 6} :
    outsidePoint i ∈ extractLine M a ↔ i ∈ M := by
  cases a with
  | none => exact mem_map' outsideEmb
  | some j =>
    rw [extractLine,mem_insert]
    exact ⟨fun h => (mem_map' outsideEmb).mp (h.resolve_left (anchor_ne_outside j i).symm),
      fun h => Or.inr ((mem_map' outsideEmb).mpr h)⟩

theorem extractLine_blockPerm (r : Equiv.Perm (Fin 5)) (s : Equiv.Perm (Fin 6))
    (M : Finset (Fin 6)) (a : Option (Fin 5)) :
    (extractLine M a).map (blockPerm r s).toEmbedding =
      extractLine (M.map s.toEmbedding) (a.map r) := by
  have eq : outsideEmb.trans (blockPerm r s).toEmbedding = s.toEmbedding.trans outsideEmb := by
    apply Function.Embedding.ext
    intro x
    exact blockPerm_outside r s x
  cases a <;> simp [extractLine,map_map,eq]

def shapeTriple (i : Fin 4) : Finset (Fin 6) := decode 6 ([7,25,42,52][i.val]!)
def shapePair (i : Fin 3) : Finset (Fin 6) := decode 6 ([12,18,33][i.val]!)

def anchorLine : Line := decode 13 31

theorem anchorLine_perm (r : Equiv.Perm (Fin 5)) (s : Equiv.Perm (Fin 6)) :
    anchorLine.map (blockPerm r s).toEmbedding = anchorLine := by
  have spec : ∀ x : Fin 13, x ∈ anchorLine ↔ ∃ i : Fin 5, x = anchorPoint i := by decide
  ext x
  constructor
  · intro hm
    obtain ⟨y,hy,rfl⟩ := mem_map.mp hm
    obtain ⟨i,rfl⟩ := (spec y).mp hy
    exact (spec _).mpr ⟨r i,blockPerm_anchor r s i⟩
  · intro hx
    obtain ⟨i,rfl⟩ := (spec x).mp hx
    exact mem_map.mpr ⟨anchorPoint (r.symm i),(spec _).mpr ⟨_,rfl⟩,by simp⟩

def shapeLineTriple (k : Fin 5) (i : Fin 4) : Line :=
  extractLine (shapeTriple i) (if i.val < k.val then some i.succ else none)

def shapeLinePair (i : Fin 3) : Line := extractLine (shapePair i) (some 0)

def shapeFamily (k : Fin 5) : Family :=
  insert anchorLine (univ.image shapeLinePair ∪ univ.image (shapeLineTriple k))

theorem shapeFamily_spec (k : Fin 5) :
    ((core k).map (decode 13)).toFinset = shapeFamily k := by
  fin_cases k <;> decide +kernel

/-- Extend an injective partial labelling to a permutation. -/
theorem extendPartial {n : Nat} (f : Fin n → Option (Fin n))
    (inj : ∀ i j a, f i = some a → f j = some a → i = j) :
    ∃ r : Equiv.Perm (Fin n), ∀ i a, f i = some a → r i = a := by
  classical
  let S := (univ : Finset (Fin n)).filter (fun i => (f i).isSome)
  let source (x : S) : Fin n := x.val
  let target (x : S) : Fin n := (f x.val).get ((mem_filter.mp x.property).2)
  have spec (x : S) : f x.val = some (target x) := by
    simp [target]
  have ti : Function.Injective target := by
    intro x y he
    apply Subtype.ext
    exact inj _ _ _ (spec x) (he ▸ spec y)
  obtain ⟨r,hr⟩ := Equiv.Perm.exists_extending_pair source target Subtype.val_injective ti
  refine ⟨r,fun i a h => ?_⟩
  let x : S := ⟨i,mem_filter.mpr ⟨mem_univ _,by simp [h]⟩⟩
  have rr := hr x
  change r i = target x at rr
  have sp := spec x
  change f i = some (target x) at sp
  rw [h] at sp
  exact rr.trans (Option.some.inj sp).symm

end EFLPasch
