module
public import EFL13.M33Three.LeafCrossPoint
@[expose] public section

namespace EFL13M33Three.Cross.Grid

def select : Nat → Nat → List Nat → List (List Nat)
  | 0, _, _ => [[]]
  | _+1, _, [] => []
  | k+1, u, a::as =>
    let tail := select (k+1) u as
    if u &&& a == 0 then (select k (u ||| a) as).map (a :: ·) ++ tail else tail
termination_by structural _ _ as => as

def spoke (f : Bool) (p : Nat) := (if f then 4096 else 2048) + 2^p

def arm (es : List Nat) (f : Bool) :=
  es ++ ((List.range 10).filter (fun p => !(es.any (fun e => e.testBit p)))).map (spoke f)

def side (c : Nat → Tint) (es : List Nat) : Sides :=
  ⟨(arm es false).map c, (arm es true).map c⟩

def pile (base : List Nat) (p : Nat) :=
  base.filter (fun m => m.testBit p) ++
    if p < 10 then [spoke false p,spoke true p] else []

def views (c : Nat → Tint) (base : List Nat) :=
  (List.range 11).map fun p => (pile base p).map c

def trays (c : Nat → Tint) (edges : List Nat) :=
  (select 3 0 edges).map (side c)

def Valid (base edges : List Nat) : Prop :=
  ∃ (n : Nat) (c : Nat → Tint), ∀ x ∈ trays c edges, ∀ y ∈ trays c edges,
    ∃ i < n, ∃ f : Bool, x.ok i f ∧ y.ok i (!f) ∧ ∀ p ∈ views c base, PointGood i p

theorem verify {n : Nat} {base edges : List Nat} (c : Nat → Tint) {rows : List (List Nat)}
    (all : ∀ {a b : Nat}, a ∈ rows.flatten → b ∈ rows.flatten → Joint n a b)
    (tags : (trays c edges).map (Sides.mask n) = rows.flatten)
    (pts : (views c base).all (pointTest n)) : Valid base edges := by
  refine ⟨n,c,?_⟩
  intro x hx y hy
  apply atPoints pts
  apply served
  apply all <;> rw [← tags]
  · exact List.mem_map.mpr ⟨x,hx,rfl⟩
  · exact List.mem_map.mpr ⟨y,hy,rfl⟩

end EFL13M33Three.Cross.Grid
