module
public import EFL13.SixPatterns
@[expose] public section

namespace EFL64Geometry
open Finset

abbrev Point := Fin 13
abbrev Line := Finset Point
abbrev Anchor := Fin 7
abbrev Anchors := Anchor → Line
abbrev Mask := Fin 128

def code (s : Finset Anchor) : Mask :=
  (if 0 ∈ s then 1 else 0) + (if 1 ∈ s then 2 else 0) +
  (if 2 ∈ s then 4 else 0) + (if 3 ∈ s then 8 else 0) +
  (if 4 ∈ s then 16 else 0) + (if 5 ∈ s then 32 else 0) + (if 6 ∈ s then 64 else 0)

def bit (m : Mask) (j : Anchor) : Bool := m.val / (2 ^ j.val) % 2 == 1

private theorem code_bit : ∀ (s : Finset Anchor) (j : Anchor),
    bit (code s) j = true ↔ j ∈ s := by decide +kernel

def kind (A : Anchors) (p : Point) : Mask :=
  (if p ∈ A 0 then 1 else 0) + (if p ∈ A 1 then 2 else 0) +
  (if p ∈ A 2 then 4 else 0) + (if p ∈ A 3 then 8 else 0) +
  (if p ∈ A 4 then 16 else 0) + (if p ∈ A 5 then 32 else 0) + (if p ∈ A 6 then 64 else 0)

private theorem kind_eq (A : Anchors) (p : Point) :
    kind A p = code (EFLVenn.kind A p) := by
  simp only [kind,code,EFLVenn.mem_kind]

@[simp] theorem bit_kind (A : Anchors) (p : Point) (j : Anchor) :
    bit (kind A p) j = true ↔ p ∈ A j :=
  by rw [kind_eq,code_bit,EFLVenn.mem_kind]

def points : List Point := List.finRange 13

def kinds (A : Anchors) : List Mask := points.map (kind A)

namespace EflAux0350
def insertMask (a : Mask) : List Mask → List Mask
  | [] => [a]
  | b :: rest => if a ≤ b then a :: b :: rest else b :: insertMask a rest

def sortMasks : List Mask → List Mask
  | [] => []
  | a :: rest => insertMask a (sortMasks rest)

end EflAux0350
open EflAux0350 (insertMask sortMasks)
private theorem insert_perm (a : Mask) (l : List Mask) : (insertMask a l).Perm (a :: l) := by
  induction l with
  | nil => exact List.Perm.refl _
  | cons b tail ih =>
    by_cases h : a ≤ b
    · simp [insertMask,h]
    · simpa [insertMask,h] using (List.Perm.cons b ih).trans (List.Perm.swap a b tail)

private theorem sort_perm (l : List Mask) : (sortMasks l).Perm l := by
  induction l with
  | nil => exact List.Perm.refl _
  | cons a rest ih =>
    exact (insert_perm a (sortMasks rest)).trans (List.Perm.cons a ih)

def observed (A : Anchors) : List Mask := sortMasks (kinds A)

private theorem list_count (A : Anchors) (m : Mask) :
    (kinds A).count m = EFLVenn.count (kind A) m := by
  let T := points.filter fun x => kind A x == m
  have nodup : T.Nodup := (List.nodup_finRange _).filter _
  have eq : T.toFinset = univ.filter (fun x => kind A x = m) := by
    ext x
    simp [T,points]
  rw [List.count_eq_length_filter,kinds,List.filter_map,List.length_map]
  change T.length = _
  rw [← List.toFinset_card_of_nodup nodup,eq]
  rfl

theorem point_perm {A B : Anchors} (e : observed A = observed B) :
    ∃ p : Equiv.Perm Point, ∀ x j, p x ∈ B j ↔ x ∈ A j := by
  have sortedA := sort_perm (kinds A)
  have sortedB := sort_perm (kinds B)
  have back : (observed A).Perm (kinds B) := by
    rw [e]
    exact sortedB
  have rel : (kinds A).Perm (kinds B) := sortedA.symm.trans back
  obtain ⟨p,hp⟩ := EFLVenn.perm_of_counts (kind A) (kind B) (by
    intro m
    rw [← list_count,← list_count]
    exact rel.count_eq m)
  refine ⟨p, ?_⟩
  intro x j
  rw [← bit_kind B,← bit_kind A,hp x]

def append (A : EFL66.Anchors) (T : Line) : Anchors := Fin.lastCases T A

@[simp] theorem append_castSucc (A : EFL66.Anchors) (T : Line) (j : EFL66.Anchor) :
    append A T j.castSucc = A j := Fin.lastCases_castSucc _

@[simp] theorem append_last (A : EFL66.Anchors) (T : Line) :
    append A T (Fin.last 6) = T := Fin.lastCases_last

def triples : List Line :=
  points.flatMap fun a =>
    points.flatMap fun b =>
      points.filterMap fun c => if a < b ∧ b < c then some {a,b,c} else none

def baseCells (A : EFL66.Anchors) : List (Point × Mask) :=
  points.map fun x => (x,kind (append A ∅) x)

private theorem kind_append (A : EFL66.Anchors) (T : Line) (x : Point) :
    kind (append A T) x = kind (append A ∅) x + if x ∈ T then 64 else 0 := by
  have h0 : (0 : Anchor) = (0 : EFL66.Anchor).castSucc := rfl
  have h1 : (1 : Anchor) = (1 : EFL66.Anchor).castSucc := rfl
  have h2 : (2 : Anchor) = (2 : EFL66.Anchor).castSucc := rfl
  have h3 : (3 : Anchor) = (3 : EFL66.Anchor).castSucc := rfl
  have h4 : (4 : Anchor) = (4 : EFL66.Anchor).castSucc := rfl
  have h5 : (5 : Anchor) = (5 : EFL66.Anchor).castSucc := rfl
  have h6 : (6 : Anchor) = Fin.last 6 := rfl
  simp only [kind,h0,h1,h2,h3,h4,h5,h6,append_castSucc,append_last,
    notMem_empty,ite_false,Fin.add_zero]

def observedFrom (cells : List (Point × Mask)) (T : Line) : List Mask :=
  sortMasks (cells.map fun (x,m) => m + if x ∈ T then 64 else 0)

theorem observedFrom_eq (A : EFL66.Anchors) (T : Line) :
    observedFrom (baseCells A) T = observed (append A T) := by
  unfold observedFrom baseCells observed kinds
  rw [List.map_map]
  apply congrArg sortMasks
  apply List.map_congr_left
  intro x _
  exact (kind_append A T x).symm

def remap (p : Anchor → Anchor) (m : Mask) : Mask :=
  (if bit m (p 0) then 1 else 0) + (if bit m (p 1) then 2 else 0) +
  (if bit m (p 2) then 4 else 0) + (if bit m (p 3) then 8 else 0) +
  (if bit m (p 4) then 16 else 0) + (if bit m (p 5) then 32 else 0) + (if bit m (p 6) then 64 else 0)

def sortedRemap (cells : List Mask) (p : Anchor → Anchor) : List Mask :=
  sortMasks (cells.map (remap p))

theorem sortedRemap_eq (A : Anchors) (p : Anchor → Anchor) :
    sortedRemap (kinds A) p = observed (A ∘ p) := by
  unfold sortedRemap observed kinds
  rw [List.map_map]
  apply congrArg sortMasks
  apply List.map_congr_left
  intro x _
  change remap p (kind A x) = kind (A ∘ p) x
  simp only [remap,bit_kind]
  simp only [kind,Function.comp_apply]

private theorem ordered_three {T : Line} (h : T.card = 3) :
    ∃ a b c, a < b ∧ b < c ∧ T = {a,b,c} := by
  obtain ⟨a,b,c,ab,ac,bc,rfl⟩ := card_eq_three.mp h
  rcases lt_or_gt_of_ne ab with h | h <;> rcases lt_or_gt_of_ne ac with i | i <;>
    rcases lt_or_gt_of_ne bc with j | j
  · exact ⟨a,b,c,h,j,rfl⟩
  · exact ⟨a,c,b,i,j,by ext x; simp [or_comm]⟩
  · exact (not_lt_of_ge (le_of_lt (lt_trans i h)) j).elim
  · exact ⟨c,a,b,i,h,by ext x; simp [or_comm,or_left_comm]⟩
  · exact ⟨b,a,c,h,i,by ext x; simp [or_left_comm]⟩
  · exact (not_lt_of_ge (le_of_lt (lt_trans h i)) j).elim
  · exact ⟨b,c,a,j,i,by ext x; simp [or_comm,or_left_comm]⟩
  · exact ⟨c,b,a,j,h,by ext x; simp [or_comm,or_left_comm]⟩

theorem mem_triples {T : Line} (h : T.card = 3) : T ∈ triples := by
  obtain ⟨a,b,c,u,v,rfl⟩ := ordered_three h
  have in_points (p : Point) : p ∈ points := by simp [points]
  exact List.mem_flatMap.mpr ⟨a,in_points a,List.mem_flatMap.mpr
    ⟨b,in_points b,List.mem_filterMap.mpr ⟨c,in_points c,by simp [u,v]⟩⟩⟩

def compatibleExtra (A : EFL66.Anchors) (T : Line) : Bool :=
  (List.finRange 6).all fun j => (T ∩ A j).card ≤ 1

def extensionsFrom (A : EFL66.Anchors) (cells : List (Point × Mask)) : List (List Mask) :=
  ((triples.filter (compatibleExtra A)).map (observedFrom cells)).eraseDups

def extensions (A : EFL66.Anchors) : List (List Mask) :=
  extensionsFrom A (baseCells A)

theorem observed_mem_extensions {A : EFL66.Anchors} {T : Line} (h : T.card = 3)
    (linear : ∀ j, (T ∩ A j).card ≤ 1) : observed (append A T) ∈ extensions A := by
  have ok : compatibleExtra A T = true := by simp [compatibleExtra, List.all_eq_true,linear]
  exact List.mem_eraseDups.mpr
    (List.mem_map.mpr ⟨T,List.mem_filter.mpr ⟨mem_triples h,ok⟩,observedFrom_eq A T⟩)

end EFL64Geometry
