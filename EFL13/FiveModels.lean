module
public import EFL13.FiveCells
public import EFL13.Spiegel
public import EFL13.PairColour
@[expose] public section

namespace EFL68
open Finset

def five {α : Type} (a b c d e : α) : Anchor → α
  | 0 => a
  | 1 => b
  | 2 => c
  | 3 => d
  | 4 => e

structure Model where
  lines : Anchors
  centres : Anchor → Point

def Model.Good (m : Model) : Prop :=
  (∀ j, (m.lines j).card = 3) ∧ LinearAnchors m.lines ∧
  (∀ j, EFLReflection.Reflects id (m.lines j) (m.centres j)) ∧ Function.Injective m.centres

instance (m : Model) : Decidable m.Good := by
  unfold Model.Good LinearAnchors EFLReflection.Reflects Function.Injective
  infer_instance

def Model.reorder (m : Model) (p : Anchor → Anchor) : Model :=
  ⟨m.lines ∘ p,m.centres ∘ p⟩

theorem Model.Good.reorder {m : Model} (hm : m.Good) {p : Anchor → Anchor}
    (inj : Function.Injective p) : (m.reorder p).Good :=
  ⟨fun j => hm.1 (p j),fun j k ne => hm.2.1 (p j) (p k) (fun h => ne (inj h)),
    fun j => hm.2.2.1 (p j),hm.2.2.2.comp inj⟩

def masksOnPoints (A : Anchors) : List Mask := (List.finRange 13).map (kind A)

def sharedFrom (kinds : List Mask) : List Mask :=
  (List.finRange 32).filter fun m => shared m && kinds.contains m

/-- Compute the list of shared membership masks by evaluating the point-membership map once. -/
def observed (A : Anchors) : List Mask := sharedFrom (masksOnPoints A)

def remapMask (p : Anchor → Anchor) (m : Mask) : Mask :=
  (if bit m (p 0) then 1 else 0) + (if bit m (p 1) then 2 else 0) +
  (if bit m (p 2) then 4 else 0) + (if bit m (p 3) then 8 else 0) + (if bit m (p 4) then 16 else 0)

theorem observed_reorder (model : Model) (p : Anchor → Anchor) :
    observed (model.reorder p).lines = sharedFrom ((masksOnPoints model.lines).map (remapMask p)) := by
  unfold observed masksOnPoints
  rw [List.map_map]
  congr 2
  funext x
  change maskCode (EFLVenn.kind (model.lines ∘ p) x) = remapMask p (kind model.lines x)
  simp only [maskCode, EFLVenn.mem_kind, Function.comp_apply, remapMask, bit_kind]

theorem observed_eq (A : Anchors) : (observed A).toFinset = sharedSet A := by
  ext m
  have pos : 0 < signature A m ↔ ∃ p : Point, kind A p = m := by
    change 0 < (univ.filter fun p => kind A p = m).card ↔ _
    rw [card_pos]
    constructor
    · rintro ⟨p,hp⟩
      exact ⟨p,(mem_filter.mp hp).2⟩
    · rintro ⟨p,hp⟩
      exact ⟨p,mem_filter.mpr ⟨mem_univ _,hp⟩⟩
  simp [observed,sharedFrom,masksOnPoints,sharedSet,pos]

theorem coloured_of_model (F : EFLPairs.Family 13) (A : Anchors) (m : Model)
    (cert : m.Good) (same : ∀ i, signature A i = signature m.lines i)
    (size : ∀ L ∈ F, 2 ≤ L.card)
    (linear : ∀ L ∈ F, ∀ M ∈ F, L ≠ M → (L ∩ M).card ≤ 1)
    (cover : ∀ L ∈ F, 3 ≤ L.card → ∃ j, A j = L) :
    ∃ c, EFLPairs.Proper F c := by
  obtain ⟨e,matched⟩ := EFLVenn.perm_of_counts (kind A) (kind m.lines) same
  have matching (p : Point) (j : Anchor) : e p ∈ m.lines j ↔ p ∈ A j := by
    rw [← bit_kind,← bit_kind,matched p]
  classical
  let idx (L : Line) : Anchor := if h : ∃ j, A j = L then h.choose else 0
  have named {L : Line} (h : ∃ j, A j = L) : A (idx L) = L := by
    simpa only [idx, dite_eq_left h] using h.choose_spec
  let centre (L : Line) : Point := m.centres (idx L)
  refine ⟨EFLReflection.color e centre, EFLReflection.proper_of_reflections F e e.injective centre size linear ?_ ?_⟩
  · intro L member long x hx
    have line := named (cover L member long)
    have memModel (p : Point) : e p ∈ m.lines (idx L) ↔ p ∈ L := by
      simpa only [line] using matching p (idx L)
    obtain ⟨y,hy,partner⟩ := cert.2.2.1 (idx L) (e x) ((memModel x).mpr hx)
    exact ⟨e.symm y,(memModel _).mp (by simpa using hy),by simpa [centre] using partner⟩
  · intro L lf M mf ll mm x _ _ fixL fixM
    have eq : centre L = centre M := (sub_eq_iff_eq_add.mp fixL).trans (sub_eq_iff_eq_add.mp fixM).symm
    exact (named (cover L lf ll)).symm.trans ((congrArg A (cert.2.2.2 eq)).trans (named (cover M mf mm)))

end EFL68
