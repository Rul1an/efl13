module
public import EFL13.M33Three.LeafCrossTint
public import EFL13.M33Three.LeafCrossJoin
@[expose] public section
namespace EFL13M33Three.Cross

structure Sides where
  left : List Tint
  right : List Tint

def Sides.ok (s : Sides) (i : Nat) (flip : Bool) :=
  ((if flip then s.right else s.left).map (Tint.read i)).Nodup

def Sides.mask (n : Nat) (s : Sides) :=
  let top := 2^n - 1
  2^n * rowsGood top s.right + rowsGood top s.left

theorem rowsBound (n : Nat) (xs : List Tint) : rowsGood (2^n-1) xs < 2^n := by
  induction xs with
  | nil => rw [rowsGood]; have := Nat.two_pow_pos n; omega
  | cons x xs ih => rw [rowsGood]; exact Nat.lt_of_le_of_lt Nat.and_le_right ih

theorem Sides.read {n i : Nat} {s : Sides} (hi : i < n) :
    ((s.mask n).testBit i = true → s.ok i false) ∧
    ((s.mask n).testBit (i+n) = true → s.ok i true) := by
  simp only [mask,Nat.testBit_two_pow_mul_add _ (rowsBound n s.left),ite_eq_left hi,
    ite_eq_right (show ¬i+n<n by omega),Nat.add_sub_cancel]
  exact ⟨fun h => rowsRead h,fun h => rowsRead h⟩

def Served (n : Nat) (x y : Sides) : Prop :=
  ∃ i < n, ∃ f : Bool, x.ok i f ∧ y.ok i (!f)

theorem served {n : Nat} {x y : Sides} (h : Joint n (x.mask n) (y.mask n)) :
    Served n x y := by
  obtain ⟨i,hi,hit⟩ := h
  rcases hit with ⟨l,r⟩ | ⟨r,l⟩
  · exact ⟨i,hi,false,(Sides.read hi).1 l,(Sides.read hi).2 r⟩
  · exact ⟨i,hi,true,(Sides.read hi).2 r,(Sides.read hi).1 l⟩

theorem fromTables {n : Nat} {rows : List (List Nat)} {tab : List (List Sides)}
    (bind : tab.map (List.map (Sides.mask n)) = rows)
    (all : ∀ {a b : Nat}, a ∈ rows.flatten → b ∈ rows.flatten → Joint n a b)
    {x y : Sides} (hx : x ∈ tab.flatten) (hy : y ∈ tab.flatten) : Served n x y := by
  have inside {s : Sides} (h : s ∈ tab.flatten) : s.mask n ∈ rows.flatten := by
    obtain ⟨r,m,p⟩ := List.mem_flatten.mp h
    rw [← bind]
    exact List.mem_flatten.mpr ⟨_,List.mem_map.mpr ⟨r,m,rfl⟩,List.mem_map.mpr ⟨s,p,rfl⟩⟩
  exact served (all (inside hx) (inside hy))

end EFL13M33Three.Cross
