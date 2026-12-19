module
public import EFL13.M33Three.LeafCrossPiece
@[expose] public section
namespace EFL13M33Three.Cross.Grid
variable {base edges a b : List Nat} {u v : Piece} {f : Bool} {c : Nat → Nat}

theorem Paint.proper (col : Paint base a b f c) (hu : Ready base a b u) (hv : Ready base a b v)
    (adj : Adjacent a b u v) (eq : c (u.tag f) = c (v.tag f)) : u = v := by
  apply hu.same (f := f) hv
  rcases adj with ⟨p,hp,x,y⟩|⟨h,x,y⟩
  · exact col.outside p hp _ (hu.inPile x f) _ (hv.inPile y f) eq
  · have inject : UniqueOn c (arm (row a b h) (direction f h)) := by
      cases h
      · exact col.left
      · exact col.right
    exact inject _ (hu.inArm x f) _ (hv.inArm y f) eq

def paint13 (c : Nat → Nat) (f : Bool) : Option Piece → Fin 13
  | none => 12
  | some t => ⟨c (t.tag f) % 13, Nat.mod_lt _ (by decide)⟩

theorem Paint.read (col : Paint base a b f c) (hu : Ready base a b u) :
    (paint13 c f (some u)).val = c (u.tag f) ∧ c (u.tag f) < 12 := by
  obtain ⟨p,hp,x⟩ := hu.somewhere
  have sm := col.low p hp _ (hu.inPile x f)
  exact ⟨Nat.mod_eq_of_lt (by omega : c (u.tag f) < 13),sm⟩

def Use (base a b : List Nat) : Option Piece → Prop
  | none => True
  | some t => Ready base a b t

def Touch (a b : List Nat) : Option Piece → Option Piece → Prop
  | some t, some s => Adjacent a b t s
  | _, _ => True

def Realized (base a b : List Nat) :=
  ∃ k : Option Piece → Fin 13, k none = 12 ∧
    ∀ x y, Use base a b x → Use base a b y → Touch a b x y → k x = k y → x = y

theorem Valid.realize (v : Valid base edges) (ma : Fits edges a) (mb : Fits edges b) :
    Realized base a b := by
  obtain ⟨g,k,col⟩ := v.paint ma mb
  refine ⟨paint13 k g,rfl,?_⟩
  intro x y hx hy meet eq
  have e := congrArg Fin.val eq
  cases x with
  | none =>
    cases y with
    | none => rfl
    | some t =>
      obtain ⟨r,lt⟩ := col.read (u:=t) hy
      rw [r] at e
      exact False.elim (Nat.ne_of_lt lt e.symm)
  | some t =>
    obtain ⟨r,lt⟩ := col.read (u:=t) hx
    rw [r] at e
    cases y with
    | none => exact False.elim (Nat.ne_of_lt lt e)
    | some s =>
      rw [(col.read (u:=s) hy).1] at e
      exact congrArg some (col.proper hx hy meet e)

theorem Valid.transport {I : Type} {meets : I → I → Prop}
    (v : Valid base edges) (ma : Fits edges a) (mb : Fits edges b)
    (slot : I → Option Piece) (allow : ∀ i, Use base a b (slot i))
    (inj : ∀ i j, slot i = slot j → i = j)
    (inc : ∀ i j, meets i j → Touch a b (slot i) (slot j)) :
    ∃ c : I → Fin 13, ∀ i j, i ≠ j → meets i j → c i ≠ c j := by
  obtain ⟨k,_,ok⟩ := v.realize ma mb
  exact ⟨fun i => k (slot i),fun i j ne m e => ne (inj i j (ok _ _ (allow i) (allow j) (inc i j m) e))⟩

end EFL13M33Three.Cross.Grid
