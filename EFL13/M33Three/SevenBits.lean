module
public import EFL13.M33Three.SevenGrow
@[expose] public section
namespace EFL13M33Three.Seven
open EFL13Geometry EFL13Completion EFL13RankSixCatalogue EFL13M33Stars Outside Outside.Regular Finset
def raw (w i : Nat) := (w >>> (4*i)) &&& 15

def inverse (a b : Nat) := (List.range 13).all (fun i =>
  decide (raw a i < 13) && raw b (raw a i) == i)

def shift (w m : Nat) (xs : List Nat) : Nat :=
  xs.foldr (fun i acc => if m.testBit i then (1 <<< raw w i) ||| acc else acc) 0

def turn (w m : Nat) := shift w m (List.range 13)

theorem shift_bit (w m k : Nat) (xs : List Nat) :
    (shift w m xs).testBit k = true ↔ ∃ i ∈ xs, m.testBit i = true ∧ k = raw w i := by
  induction xs with
  | nil => simp [shift]
  | cons i xs ih =>
    change (if m.testBit i then (1 <<< raw w i) ||| shift w m xs else shift w m xs).testBit k = true ↔ _
    by_cases h : m.testBit i = true
    · simp [h,Nat.one_shiftLeft,Nat.testBit_two_pow,ih]
      grind
    simp [h,ih]

theorem point_spec {w b : Nat} (h : inverse w b = true) (p : Fin 13) :
    (TenTwo.point w p).val = raw w p.val ∧ TenTwo.point b (TenTwo.point w p) = p := by
  have check := List.all_eq_true.mp h _ (List.mem_range.mpr p.isLt)
  simp only [Bool.and_eq_true,beq_iff_eq,decide_eq_true_eq] at check
  have eq : (TenTwo.point w p).val = raw w p.val := Nat.mod_eq_of_lt check.1
  refine ⟨eq,Fin.ext ?_⟩
  change raw b (TenTwo.point w p).val % 13 = p.val
  rw [eq,check.2,Nat.mod_eq_of_lt p.isLt]

theorem move_mask {w b : Nat} (h : inverse w b = true) (m : Nat) :
    line (turn w m) = (line m).image (TenTwo.point w) := by
  ext p
  rw [mem_line,turn,shift_bit,mem_image]
  constructor
  · rintro ⟨i,hi,yes,eq⟩
    let x : Fin 13 := ⟨i,List.mem_range.mp hi⟩
    exact ⟨x,mem_line.mpr yes,Fin.ext ((point_spec h x).1.trans eq.symm)⟩
  rintro ⟨x,hx,rfl⟩
  exact ⟨x.val,List.mem_range.mpr x.isLt,mem_line.mp hx,(point_spec h x).1⟩

theorem moved {w b : Nat} (h : inverse w b = true) (xs : List Nat)
    (σ : Equiv.Perm (Fin 13)) (e : ∀ i, σ i = TenTwo.point w i) :
    decoded (xs.map (turn w)) = permFamily σ (decoded xs) := by
  have eq : (xs.map (turn w)).toFinset = xs.toFinset.image (turn w) := by ext; simp
  simp only [decoded,eq,permFamily,image_image]
  apply image_congr
  intro m _
  change line (turn w m) = (line m).map σ.toEmbedding
  rw [move_mask h,map_eq_image]
  exact image_congr (fun i _ => (e i).symm)
end EFL13M33Three.Seven
