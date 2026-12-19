module
public import Mathlib.Data.Fintype.BigOperators
public import EFL13.M33Three.FiveBans
public import EFL13.M33Three.TriFiveSupply

@[expose] public section
namespace EFL13M33Three.FiveBoard
open EFL13Geometry EFL13Completion Finset BKW

abbrev Kind := Bool × Bool × Bool
abbrev Point := Fin 13
def flags (A B C : Line) (x : Point) : Kind := (decide (x ∈ A),decide (x ∈ B),decide (x ∈ C))
def code (p : Shape) (x : Point) : Kind :=
  if x.val < width p then (short p x.val,mid p x.val,long p x.val)
  else (false,false,false)
def pop (f : Point → Kind) (z : Kind) : Nat := (univ.filter (fun x => f x = z)).card

theorem same {f g : Point → Kind} (h : ∀ i, pop f i = pop g i) :
    ∃ e : Equiv.Perm Point, ∀ x, g (e x) = f x := by
  have count (z : Kind) : Fintype.card {x // f x = z} = Fintype.card {x // g x = z} := by
    rw [Fintype.card_subtype,Fintype.card_subtype]
    exact h z
  let e := fun z => Fintype.equivOfCardEq (count z)
  exact ⟨Equiv.ofFiberEquiv e,Equiv.ofFiberEquiv_map e⟩

def good (p : Shape) := p.n ≤ 4 ∧ p.a ≤ p.n ∧ p.b + p.n ≤ 4 ∧
  p.c + p.n ≤ 4 ∧ p.a+p.b+p.c+p.d = 2
instance (p : Shape) : Decidable (good p) := by unfold good; infer_instance

def want (p : Shape) : Kind → Nat
  | (true,true,true) => p.a
  | (true,true,false) => p.b
  | (true,false,true) => p.c
  | (true,false,false) => p.d
  | (false,true,true) => p.n-p.a
  | (false,true,false) => 4-p.n-p.b
  | (false,false,true) => 4-p.n-p.c
  | (false,false,false) => 5+p.n-p.d

theorem profile {A B C : Line} (ha : A.card = 2) (hb : B.card = 4) (hc : C.card = 4) :
    ∃ p : Shape, good p ∧ ∀ z, pop (flags A B C) z = want p z := by
  let f := flags A B C
  have parts (t : Finset Kind) : ∑ j ∈ t, pop f j = (univ.filter (fun x => f x ∈ t)).card :=
    sum_card_fiberwise_eq_card_filter _ _ _
  have s (d : Kind → Bool) :
      (∑ a : Bool, ∑ b : Bool, ∑ c : Bool, if d (a,b,c) then pop f (a,b,c) else 0) =
        (univ.filter (fun x => d (f x))).card := by
    have e := parts (univ.filter (fun z => d z))
    rw [sum_filter,Fintype.sum_prod_type] at e
    simpa [Fintype.sum_prod_type] using e
  have x := s Prod.fst
  have y := s (fun z => z.2.1)
  have z := s (fun z => z.2.2)
  have w := s (fun _ => true)
  simp only [Fintype.sum_bool, ite_true, Bool.false_eq_true, ite_false, Nat.add_zero] at x y z w
  have xa : (univ.filter (fun i => (f i).1)).card = 2 := by simpa [f,flags] using ha
  have yb : (univ.filter (fun i => (f i).2.1)).card = 4 := by simpa [f,flags] using hb
  have zc : (univ.filter (fun i => (f i).2.2)).card = 4 := by simpa [f,flags] using hc
  rw [xa] at x
  rw [yb] at y
  rw [zc] at z
  simp only [filter_true,card_univ,Fintype.card_fin] at w
  refine ⟨⟨pop f (true,true,true)+pop f (false,true,true),
    pop f (true,true,true),pop f (true,true,false),pop f (true,false,true),pop f (true,false,false)⟩,?_,?_⟩
  · unfold good
    dsimp only
    omega
  rintro ⟨i,j,k⟩
  change pop f _ = _
  cases i <;> cases j <;> cases k <;> simp only [want] <;> omega
end EFL13M33Three.FiveBoard
