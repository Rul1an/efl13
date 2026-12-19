module
public import EFL13.FourLongGeometry
public import EFL13.Partners
public import EFL13.PairColour
public import EFL13.Geometry
@[expose] public section

namespace EFL4Long
open Finset EFLFour
open EFL13Geometry (Linear)

abbrev Family := EFLPairs.Family 13
abbrev Anchors := Fin 4 → Line

def four {α : Type} (a b c d : α) : Fin 4 → α
  | 0 => a
  | 1 => b
  | 2 => c
  | 3 => d

def LinearAnchors (S : Anchors) : Prop :=
  ∀ i j, i ≠ j → (S i ∩ S j).card ≤ 1

instance (S : Anchors) : Decidable (LinearAnchors S) := by
  unfold LinearAnchors
  infer_instance

/-- The protecting partner is fixed or shares some named long line with the
original point. Only intersecting named lines need different colours. -/
def Protected (S : Anchors) (c : Fin 4 → Point) : Prop :=
  (∀ i, ∀ x ∈ S i, c i - x = x ∨ ∃ j, x ∈ S j ∧ c i - x ∈ S j) ∧
  ∀ i j, i ≠ j → (S i ∩ S j).Nonempty → c i ≠ c j

instance (S : Anchors) (c : Fin 4 → Point) : Decidable (Protected S c) := by
  unfold Protected
  infer_instance

structure Model where
  a : Line
  b : Line
  c : Line
  d : Line
  centres : Fin 4 → Point

def Model.lines (m : Model) : Anchors := four m.a m.b m.c m.d
def Model.widths (m : Model) : Widths := EFL4Long.widths m.a m.b m.c m.d

def Model.Good (m : Model) (w : Widths) : Prop :=
  m.widths = w ∧ LinearAnchors m.lines ∧ Protected m.lines m.centres

instance (m : Model) (w : Widths) : Decidable (m.Good w) := by
  unfold Model.Good
  infer_instance

namespace EflAux0355
def points : List Point := List.finRange 13

end EflAux0355
open EflAux0355 (points)
private theorem list_count (A B C D : Line) (i : Fin 16) :
    (points.map (kind A B C D)).count i = signature A B C D i := by
  let T := points.filter fun x => kind A B C D x == i
  have nodup : T.Nodup := (List.nodup_finRange _).filter _
  have eq : T.toFinset = univ.filter (fun x => kind A B C D x = i) := by
    ext x
    simp [T,points]
  rw [List.count_eq_length_filter,List.filter_map,List.length_map]
  change T.length = _
  rw [← List.toFinset_card_of_nodup nodup,eq]
  rfl

def Model.key (m : Model) : ℕ :=
  let kinds := points.map (kind m.a m.b m.c m.d)
  word fun i => kinds.count i

theorem Model.key_eq (m : Model) : m.key = word (signature m.a m.b m.c m.d) := by
  unfold Model.key
  apply congrArg word
  funext i
  exact list_count _ _ _ _ i

theorem geometry_of_anchors {S : Anchors} (h : LinearAnchors S) :
    Shape (widths (S 0) (S 1) (S 2) (S 3)) (signature (S 0) (S 1) (S 2) (S 3)) :=
  shape _ _ _ _ (h 0 1 (by decide)) (h 0 2 (by decide)) (h 0 3 (by decide))
    (h 1 2 (by decide)) (h 1 3 (by decide)) (h 2 3 (by decide))

theorem Model.geometry {m : Model} {w : Widths} (h : m.Good w) :
    Shape w (signature m.a m.b m.c m.d) := by
  have geo := geometry_of_anchors h.2.1
  change Shape m.widths (signature m.a m.b m.c m.d) at geo
  rwa [h.1] at geo

theorem protected_transfer (F : Family) (A S : Anchors)
    (centres : Fin 4 → Point) (e : Equiv.Perm Point)
    (matched : ∀ i x, e x ∈ S i ↔ x ∈ A i)
    (cert : Protected S centres)
    (anchored : ∀ i, A i ∈ F ∧ 3 ≤ (A i).card)
    (size : ∀ L ∈ F, 2 ≤ L.card) (linear : Linear F)
    (cover : ∀ L ∈ F, 3 ≤ L.card → ∃ j, A j = L) :
    ∃ c, EFLPairs.Proper F c := by
  classical
  let idx (L : Line) : Fin 4 := if h : ∃ j, A j = L then h.choose else 0
  have named {L : Line} (h : ∃ j, A j = L) : A (idx L) = L := by
    simpa only [idx,dite_eq_left h] using h.choose_spec
  let centre (L : Line) : Point := centres (idx L)
  apply Exists.intro (EFLReflection.color e centre)
  apply EFLPartners.proper F e e.injective centre size linear
  · intro L hl big x hx
    have eq := named (cover L hl big)
    have memModel : e x ∈ S (idx L) := (matched _ _).mpr (by simpa only [eq] using hx)
    let y := e.symm (centres (idx L) - e x)
    refine ⟨y,?_,?_⟩
    · simp [y,centre]
    · rcases cert.1 (idx L) (e x) memModel with fixed | ⟨j,hxj,hyj⟩
      · exact Or.inl (e.injective (by simpa [y] using fixed))
      · exact Or.inr ⟨A j,(anchored j).1,(anchored j).2,(matched j x).mp hxj,
          (matched j y).mp (by simpa [y] using hyj)⟩
  · intro L hl M hm lbig mbig ne meet
    have l := named (cover L hl lbig)
    have m := named (cover M hm mbig)
    obtain ⟨x,hx⟩ := meet
    have distinct : idx L ≠ idx M := fun eq => ne (l.symm.trans ((congrArg A eq).trans m))
    have lx : e x ∈ S (idx L) := (matched _ _).mpr (by simpa only [l] using (mem_inter.mp hx).1)
    have mx : e x ∈ S (idx M) := (matched _ _).mpr (by simpa only [m] using (mem_inter.mp hx).2)
    exact cert.2 (idx L) (idx M) distinct ⟨e x,mem_inter.mpr ⟨lx,mx⟩⟩

def Realized (w : Widths) (k : ℕ) : Prop :=
  ∃ m : Model, m.key = k ∧ m.Good w

theorem coloured_of_realized (F : Family) (A : Anchors) (w : Widths)
    (inj : Function.Injective A) (anchored : ∀ i, A i ∈ F ∧ 3 ≤ (A i).card)
    (size : ∀ L ∈ F, 2 ≤ L.card) (linear : Linear F)
    (cover : ∀ L ∈ F, 3 ≤ L.card → ∃ j, A j = L)
    (wEq : widths (A 0) (A 1) (A 2) (A 3) = w)
    (seen : Realized w (word (signature (A 0) (A 1) (A 2) (A 3)))) : ∃ c, EFLPairs.Proper F c := by
  have al : LinearAnchors A := fun i j ne =>
    linear _ (anchored i).1 _ (anchored j).1 (fun eq => ne (inj eq))
  have geo := geometry_of_anchors al
  rw [wEq] at geo
  obtain ⟨m,key,good⟩ := seen
  have same := signature_eq_of_word geo (Model.geometry good) (key.symm.trans m.key_eq)
  obtain ⟨e,matched⟩ := perm_of_signature _ _ _ _ _ _ _ _ same
  apply protected_transfer F A m.lines m.centres e _ good.2.2 anchored size linear cover
  intro i x
  have h := mem_of_kind_eq m.a m.b m.c m.d (A 0) (A 1) (A 2) (A 3) (e x) x (matched x)
  fin_cases i
  · exact h.1
  · exact h.2.1
  · exact h.2.2.1
  · exact h.2.2.2

end EFL4Long
