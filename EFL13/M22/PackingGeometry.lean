module
public import EFL13.M22.PackingSearch
public import EFL13.M22.Kernel
public import EFL13.SixQuad.Reps15
public import Mathlib.Data.Finset.Sort
@[expose] public section

namespace EFLM22Eleven
open Finset EFL13Geometry EFL13RankSixCatalogue

abbrev P := Fin 13

def bit (e : Nat) : Nat := 1 <<< e

theorem bit_test {a e : Nat} : (bit a).testBit e = true ↔ a = e := by
  simp only [bit,Nat.testBit_shiftLeft,Bool.and_eq_true,Nat.testBit_one_eq_true_iff_self_eq_zero,
    decide_eq_true_eq]
  omega

def flags (xs : List Nat) : Nat := xs.foldr (· ||| ·) 0

theorem flags_test {xs : List Nat} {e : Nat} :
    (flags xs).testBit e = true ↔ ∃ z ∈ xs, z.testBit e = true := by
  induction xs with
  | nil => simp [flags]
  | cons a xs ih =>
    change (a ||| flags xs).testBit e = true ↔ _
    simp [Nat.testBit_or,Bool.or_eq_true,ih]

def cell (x y : P) : Nat := 13 * x.val + y.val

theorem cell_eq {x y u v : P} (h : cell x y = cell u v) : x = u ∧ y = v := by
  have hx := x.isLt
  have hy := y.isLt
  have hu := u.isLt
  have hv := v.isLt
  unfold cell at h
  exact ⟨Fin.ext (by omega),Fin.ext (by omega)⟩

def paintPoints (xs : List P) : Nat := flags (xs.map (fun x => bit x.val))

theorem line_paintPoints (xs : List P) : line (paintPoints xs) = xs.toFinset := by
  ext x
  simp only [mem_line,paintPoints,flags_test,List.mem_map,List.mem_toFinset]
  constructor
  · rintro ⟨m,⟨y,hy,rfl⟩,eq⟩
    exact (Fin.ext (bit_test.mp eq) : y = x) ▸ hy
  · intro hx
    exact ⟨bit x.val, ⟨x,hx,rfl⟩,bit_test.mpr rfl⟩

def foot : List P → Nat
  | [] => 0
  | a :: xs => flags (xs.map (fun b => bit (cell a b))) ||| foot xs

def HasCell (L : Line) (e : Nat) : Prop :=
  ∃ x ∈ L, ∃ y ∈ L, x < y ∧ cell x y = e

private theorem foot_test_list {xs : List P} (ordered : xs.Pairwise (· < ·)) (e : Nat) :
    (foot xs).testBit e = true ↔ ∃ x ∈ xs, ∃ y ∈ xs, x < y ∧ cell x y = e := by
  induction xs with
  | nil => simp [foot]
  | cons a xs ih =>
    obtain ⟨above,tail⟩ := List.pairwise_cons.mp ordered
    simp only [foot,Nat.testBit_or,Bool.or_eq_true,flags_test,List.mem_map,ih tail]
    constructor
    · rintro (⟨m,⟨y,hy,rfl⟩,eq⟩ | ⟨x,hx,y,hy,lt,eq⟩)
      · exact ⟨a,List.mem_cons_self ..,y,List.mem_cons_of_mem _ hy,above y hy,bit_test.mp eq⟩
      · exact ⟨x,List.mem_cons_of_mem _ hx,y,List.mem_cons_of_mem _ hy,lt,eq⟩
    · rintro ⟨x,hx,y,hy,lt,eq⟩
      rcases List.mem_cons.mp hx with e1 | hx
      · subst x
        rcases List.mem_cons.mp hy with e2 | hy
        · subst y; exact (lt_irrefl _ lt).elim
        · exact Or.inl ⟨bit (cell a y),⟨y,hy,rfl⟩,bit_test.mpr eq⟩
      · rcases List.mem_cons.mp hy with e2 | hy
        · subst y; exact (lt_asymm lt (above x hx)).elim
        · exact Or.inr ⟨x,hx,y,hy,lt,eq⟩


def tile (xs : List P) : Tile := ⟨paintPoints xs, foot xs, xs.length == 2⟩

def encode (L : Line) : Tile := tile L.sort

theorem encode_line (L : Line) : line (encode L).mask = L := by
  simp [encode,tile,line_paintPoints]

theorem encode_pair (L : Line) : (encode L).pair = true ↔ L.card = 2 := by
  simp [encode,tile,length_sort]

theorem encode_edges (L : Line) (e : Nat) :
    (encode L).edges.testBit e = true ↔ HasCell L e := by
  change (foot L.sort).testBit e = true ↔ HasCell L e
  rw [foot_test_list (L.sortedLT_sort.pairwise)]
  simp [HasCell]

theorem encode_injective : Function.Injective encode := by
  intro L M h
  simpa only [encode_line] using congrArg (fun t : Tile => line t.mask) h

def pool : List Tile := (List.finRange 13).flatMap (fun x =>
  (List.finRange 13).flatMap (fun y => if x < y then
    tile [x,y] :: ((List.finRange 13).filter (fun z => decide (y < z))).map (fun z => tile [x,y,z])
    else []))

theorem encode_mem_pool {L : Line} (hL : L.card = 2 ∨ L.card = 3) : encode L ∈ pool := by
  have sorted : L.sort.Pairwise (· < ·) := L.sortedLT_sort.pairwise
  have length : L.sort.length = L.card := Finset.length_sort (s := L) (fun (a b : P) => a ≤ b)
  change tile L.sort ∈ pool
  rcases hL with h2 | h3
  · obtain ⟨x,y,h⟩ := List.length_eq_two.mp (length.trans h2)
    rw [h] at sorted ⊢
    have hxy : x < y := by simpa using sorted
    unfold pool
    apply List.mem_flatMap.mpr
    refine ⟨x,List.mem_finRange x,List.mem_flatMap.mpr ⟨y,List.mem_finRange y,?_⟩⟩
    simp [hxy]
  · obtain ⟨x,y,z,h⟩ := List.length_eq_three.mp (length.trans h3)
    rw [h] at sorted ⊢
    have lt : x < y ∧ x < z ∧ y < z := by simpa [and_assoc] using sorted
    unfold pool
    apply List.mem_flatMap.mpr
    refine ⟨x,List.mem_finRange x,List.mem_flatMap.mpr ⟨y,List.mem_finRange y,?_⟩⟩
    rw [ite_eq_left lt.1]
    exact List.mem_cons_of_mem _ (List.mem_map.mpr ⟨z,List.mem_filter.mpr
      ⟨List.mem_finRange z,decide_eq_true lt.2.2⟩,rfl⟩)


def points (m : Nat) : List P := (List.finRange 13).filter (fun x => m.testBit x.val)

theorem points_mem {m : Nat} {x : P} : x ∈ points m ↔ x ∈ line m := by
  simp [points,mem_line,List.mem_finRange]

private theorem sortedAll : (List.finRange 13).Pairwise (· < ·) := (List.sortedLT_finRange 13).pairwise

private theorem points_sorted (m : Nat) : (points m).Pairwise (· < ·) :=
  sortedAll.filter _

def completeEdges := foot (List.finRange 13)
def blocked (K : List Nat) := flags (K.map (fun m => foot (points m)))
def initial (K : List Nat) := completeEdges ^^^ blocked K

theorem initial_spec (K : List Nat) (e : Nat) :
    (initial K).testBit e = true ↔ HasCell univ e ∧ ¬ ∃ m ∈ K, HasCell (line m) e := by
  have full : completeEdges.testBit e = true ↔ HasCell univ e := by
    change (foot (List.finRange 13)).testBit e = true ↔ _
    rw [foot_test_list sortedAll]
    simp [HasCell,List.mem_finRange]
  have block : (blocked K).testBit e = true ↔ ∃ m ∈ K, HasCell (line m) e := by
    simp only [blocked,flags_test,List.mem_map]
    constructor
    · rintro ⟨v,⟨m,hm,rfl⟩,hv⟩
      exact ⟨m,hm,by simpa only [HasCell, ← points_mem] using (foot_test_list (points_sorted m) e).mp hv⟩
    · rintro ⟨m,hm,hc⟩
      exact ⟨_,⟨m,hm,rfl⟩,(foot_test_list (points_sorted m) e).mpr (by simpa only [HasCell,points_mem] using hc)⟩
  have incl (h : ∃ m ∈ K, HasCell (line m) e) : HasCell univ e := by
    obtain ⟨m,_,x,_,y,_,lt,eq⟩ := h
    exact ⟨x,mem_univ _,y,mem_univ _,lt,eq⟩
  by_cases b : (blocked K).testBit e = true
  · have f := full.mpr (incl (block.mp b))
    simp [initial,b,f,block.mp b]
  · have hf := Bool.eq_false_of_not_eq_true b
    simp [initial,hf,full,show ¬ ∃ m ∈ K, HasCell (line m) e from fun h => b (block.mpr h)]

end EFLM22Eleven
