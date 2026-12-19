module
public import EFL13.M33Three.LeafCrossSelect
@[expose] public section
namespace EFL13M33Three.Cross.Grid

def UniqueOn (c : Nat → Nat) (xs : List Nat) :=
  ∀ a ∈ xs, ∀ b ∈ xs, c a = c b → a = b

theorem unique {xs : List Nat} {c : Nat → Nat} (h : (xs.map c).Nodup) : UniqueOn c xs := by
  induction xs with
  | nil => simp [UniqueOn]
  | cons u us ih =>
    obtain ⟨avoid,tail⟩ := List.nodup_cons.mp h
    intro a ha b hb eq
    rcases List.mem_cons.mp ha with rfl|ha2 <;> rcases List.mem_cons.mp hb with rfl|hb2
    · rfl
    · exact (avoid (List.mem_map.mpr ⟨b,hb2,eq.symm⟩)).elim
    · exact (avoid (List.mem_map.mpr ⟨a,ha2,eq⟩)).elim
    · exact ih tail _ ha2 _ hb2 eq

structure Paint (base a b : List Nat) (f : Bool) (c : Nat → Nat) : Prop where
  outside : ∀ p < 11, UniqueOn c (pile base p)
  low : ∀ p < 11, ∀ t ∈ pile base p, c t < 12
  left : UniqueOn c (arm a f)
  right : UniqueOn c (arm b (!f))

theorem atArm {es : List Nat} {c : Nat → Tint} {i : Nat} {f : Bool}
    (h : (side c es).ok i f) : UniqueOn (fun t => Tint.read i (c t)) (arm es f) := by
  apply unique
  cases f <;> simpa only [Sides.ok,side,Bool.false_eq_true,ite_true,ite_false,List.map_map,
    Function.comp_def] using h

theorem Valid.paint {base edges a b : List Nat} (v : Valid base edges)
    (ma : Fits edges a) (mb : Fits edges b) :
    ∃ (f : Bool) (c : Nat → Nat), Paint base a b f c := by
  obtain ⟨n,k,h⟩ := v
  obtain ⟨i,_,f,l,r,ext⟩ := h (side k a) (List.mem_map.mpr ⟨a,ma.mem,rfl⟩)
    (side k b) (List.mem_map.mpr ⟨b,mb.mem,rfl⟩)
  have atPt (p) (hp : p < 11) : PointGood i ((pile base p).map k) :=
    ext _ (List.mem_map.mpr ⟨p,List.mem_range.mpr hp,rfl⟩)
  refine ⟨f,fun t => Tint.read i (k t),?_,?_,atArm l,atArm r⟩
  · intro p hp
    apply unique
    simpa only [List.map_map,Function.comp_def] using (atPt p hp).1
  · intro p hp t mem
    exact (atPt p hp).2 (k t) (List.mem_map.mpr ⟨t,mem,rfl⟩)

end EFL13M33Three.Cross.Grid
