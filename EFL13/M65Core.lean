module
public import EFL13.FiveModels
public import EFL13.FivePackings
public import EFL13.Literal
public import EFL13.Geometry
@[expose] public section

namespace EFL65
open EFL68 Finset

abbrev Family := EFLPairs.Family 13

def anchorSize : Anchor → ℕ := five 3 3 3 3 4

def Sized (A : Anchors) : Prop := ∀ j, (A j).card = anchorSize j

instance (A : Anchors) : Decidable (Sized A) := by unfold Sized; infer_instance

private theorem shared_mass {A : Anchors} (ln : LinearAnchors A) {m : Mask}
    (hm : m ∈ sharedSet A) : signature A m = 1 := by
  obtain ⟨hs,hp⟩ := (mem_filter.mp hm).2
  have high := shared_count_le ln hs
  omega

private theorem weighted_total (A : Anchors) :
    (∑ m : Mask, weight m * signature A m) = ∑ j : Anchor, (A j).card := by
  calc
    _ = ∑ m : Mask, ∑ j ∈ univ.filter (fun j => bit m j), signature A m := by
      simp only [sum_const,Nat.nsmul_eq_mul,card_weight]
    _ = ∑ m : Mask, ∑ j : Anchor, if bit m j then signature A m else 0 := by
      simp only [sum_filter]
    _ = _ := by rw [sum_comm]; simp only [← sum_filter,card_line]

private theorem budget (A : Anchors) (ln : LinearAnchors A) (size : Sized A) :
    3 ≤ ∑ m ∈ sharedSet A, (weight m - 1) := by
  have weighted := weighted_total A
  change ∀ j, (A j).card = anchorSize j at size
  simp only [size] at weighted
  have totalSize : (∑ j : Anchor, anchorSize j) = 16 := by decide +kernel
  rw [totalSize] at weighted
  have cells := total A
  have bound : (∑ m : Mask, weight m * signature A m) ≤
      ∑ m : Mask, ((weight m - 1) * signature A m + signature A m) := by
    apply sum_le_sum
    intro m _
    rw [← Nat.succ_mul]
    exact Nat.mul_le_mul_right _ (by omega)
  rw [sum_add_distrib] at bound
  have support : (∑ m : Mask, (weight m - 1) * signature A m) =
      ∑ m ∈ sharedSet A, (weight m - 1) := by
    symm
    rw [sharedSet,sum_filter]
    apply sum_congr rfl
    intro m _
    by_cases w : 2 ≤ weight m
    · by_cases s : 0 < signature A m
      · have al : m ∈ sharedSet A := by simp [sharedSet,shared,w,s]
        simp [shared,w,shared_mass ln al]
      · simp [shared,w,show signature A m = 0 by omega]
    · simp [shared,w,show weight m - 1 = 0 by omega]
  omega

private theorem degree (A : Anchors) (ln : LinearAnchors A) (j : Anchor) :
    ((sharedSet A).filter (fun m => bit m j)).card ≤ (A j).card := by
  let T := (sharedSet A).filter (fun m => bit m j)
  calc
    T.card = ∑ m ∈ T, signature A m := by
      symm
      calc
        _ = ∑ m ∈ T, (1 : ℕ) :=
          sum_congr rfl (fun _ hm => shared_mass ln (mem_filter.mp hm).1)
        _ = _ := by simp
    _ ≤ ∑ m ∈ univ.filter (fun m => bit m j), signature A m :=
      sum_le_sum_of_subset_of_nonneg (fun _ hm => mem_filter.mpr ⟨mem_univ _,(mem_filter.mp hm).2⟩)
        (by intros; omega)
    _ = _ := card_line A j

def Feasible (row : List Mask) : Prop :=
  (∀ j : Anchor, (row.toFinset.filter (fun m => bit m j)).card ≤ anchorSize j) ∧
  3 ≤ ∑ m ∈ row.toFinset, (weight m - 1)

instance (row : List Mask) : Decidable (Feasible row) := by unfold Feasible; infer_instance

def patterns : List (List Mask) := (packings sharedMasks).filter (fun row => decide (Feasible row))

theorem sharedSet_in_patterns (A : Anchors) (ln : LinearAnchors A) (size : Sized A) :
    ∃ row ∈ patterns, row.toFinset = sharedSet A := by
  have sub : sharedSet A ⊆ sharedMasks.toFinset := by
    intro m hm
    simp [sharedMasks,(mem_filter.mp hm).2.1]
  obtain ⟨row,hr,eq⟩ := mem_packings sharedMasks sub (fun _ hm _ hn ne => sharedSet_compatible ln hm hn ne)
  have f : Feasible row := by
    unfold Feasible
    rw [eq]
    exact ⟨fun j => (degree A ln j).trans (size j).le,budget A ln size⟩
  exact ⟨row,List.mem_filter.mpr ⟨hr,decide_eq_true f⟩,eq⟩

namespace EflAux0353
def insertMask (m : Mask) : List Mask → List Mask
  | [] => [m]
  | n :: rest =>
    if m = n then n :: rest else if m < n then m :: n :: rest else n :: insertMask m rest

end EflAux0353
open EflAux0353 (insertMask)
private theorem mem_insertMask (m q : Mask) (xs : List Mask) :
    q ∈ insertMask m xs ↔ q = m ∨ q ∈ xs := by
  induction xs with
  | nil => simp [insertMask]
  | cons n xs ih =>
    by_cases same : m = n
    · subst n
      simp [insertMask]
    · by_cases before : m < n
      · simp [insertMask,same,before]
      · simp [insertMask,same,before,ih,or_left_comm]

private theorem mem_sorted (m : Mask) (xs : List Mask) :
    m ∈ xs.foldr insertMask [] ↔ m ∈ xs := by
  induction xs with
  | nil => simp
  | cons x xs ih => simp [mem_insertMask,ih]

/-- Record the shared point masks in increasing order using structural insertion. -/
def observedFast (A : Anchors) : List Mask :=
  (((List.finRange 13).map (kind A)).filter shared).foldr insertMask []

theorem observedFast_eq (A : Anchors) : (observedFast A).toFinset = sharedSet A := by
  rw [← observed_eq A]
  ext m
  simp [observedFast, observed, sharedFrom, masksOnPoints, mem_sorted, and_comm]

inductive Certificate where
  | reflection (centres : Anchor → Point)
  | literal (rows : List (Line × Point))

structure Model where
  lines : Anchors
  proof : Certificate

def Accepts (A : Anchors) : Certificate → Prop
  | .reflection centres => (∀ j, EFLReflection.Reflects id (A j) (centres j)) ∧ Function.Injective centres
  | .literal rows => EFLLiteral.Valid A rows

instance (A : Anchors) (cert : Certificate) : Decidable (Accepts A cert) := by
  cases cert <;> unfold Accepts
  · unfold EFLReflection.Reflects Function.Injective
    infer_instance
  · infer_instance

def Model.Good (m : Model) : Prop := Sized m.lines ∧ LinearAnchors m.lines ∧ Accepts m.lines m.proof

instance (m : Model) : Decidable m.Good := by unfold Model.Good LinearAnchors; infer_instance

def Model.reorder (m : Model) (p : Anchor → Anchor) : Model :=
  ⟨m.lines ∘ p, match m.proof with
  | .reflection centres => .reflection (centres ∘ p)
  | .literal rows => .literal rows⟩

theorem Model.Good.reorder {m : Model} (hm : m.Good) {p : Anchor → Anchor}
    (inj : Function.Injective p) (onto : Function.Surjective p)
    (size : ∀ i, anchorSize (p i) = anchorSize i) : (m.reorder p).Good := by
  obtain ⟨lines,proof⟩ := m
  obtain ⟨sz,linear,cert⟩ := hm
  refine ⟨fun i => (sz (p i)).trans (size i),fun j k ne => linear (p j) (p k) (fun eq => ne (inj eq)),?_⟩
  cases proof with
  | reflection centres =>
    exact ⟨fun j => cert.1 (p j),cert.2.comp inj⟩
  | literal rows => exact EFLLiteral.reorder lines rows p onto cert

private theorem colour_reflection (F : Family) (A S : Anchors) (centres : Anchor → Point)
    (e : Equiv.Perm Point) (matchLine : ∀ j p, e p ∈ S j ↔ p ∈ A j)
    (cert : Accepts S (.reflection centres))
    (size : ∀ L ∈ F, 2 ≤ L.card) (linear : EFL13Geometry.Linear F)
    (cover : ∀ L ∈ F, 3 ≤ L.card → ∃ j, A j = L) : ∃ c, EFLPairs.Proper F c := by
  classical
  let idx (L : Line) : Anchor := if h : ∃ j, A j = L then h.choose else 0
  have named {L : Line} (h : ∃ j, A j = L) : A (idx L) = L := by
    simpa only [idx, dite_eq_left h] using h.choose_spec
  let centre (L : Line) : Point := centres (idx L)
  refine ⟨EFLReflection.color e centre, EFLReflection.proper_of_reflections F e e.injective centre size linear ?_ ?_⟩
  · intro L member long x hx
    have line := named (cover L member long)
    have memModel (p : Point) : e p ∈ S (idx L) ↔ p ∈ L := by
      simpa only [line] using matchLine (idx L) p
    obtain ⟨y,hy,partner⟩ := cert.1 (idx L) (e x) ((memModel x).mpr hx)
    exact ⟨e.symm y,(memModel _).mp (by simpa using hy),by simpa [centre] using partner⟩
  · intro L lf M mf ll mm x _ _ fixL fixM
    have eq : centre L = centre M := (sub_eq_iff_eq_add.mp fixL).trans (sub_eq_iff_eq_add.mp fixM).symm
    exact (named (cover L lf ll)).symm.trans ((congrArg A (cert.2 eq)).trans (named (cover M mf mm)))

theorem colour_of_model (F : Family) (A : Anchors) (m : Model)
    (cert : m.Good) (same : ∀ i, signature A i = signature m.lines i)
    (anchors : ∀ j, A j ∈ F ∧ 3 ≤ (A j).card)
    (size : ∀ L ∈ F, 2 ≤ L.card) (linear : EFL13Geometry.Linear F)
    (cover : ∀ L ∈ F, 3 ≤ L.card → ∃ j, A j = L) : ∃ c, EFLPairs.Proper F c := by
  obtain ⟨e,matched⟩ := EFLVenn.perm_of_counts (kind A) (kind m.lines) same
  have matching (j : Anchor) (p : Point) : e p ∈ m.lines j ↔ p ∈ A j := by
    rw [← bit_kind,← bit_kind,matched p]
  obtain ⟨S,proof⟩ := m
  cases proof with
  | reflection centres => exact colour_reflection F A S centres e matching cert.2.2 size linear cover
  | literal rows => exact EFLLiteral.transfer F A S e rows cert.2.2 matching anchors size linear cover

end EFL65
