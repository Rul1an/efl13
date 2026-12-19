module
public import EFL13.M33Three.Select
public import EFL13.M33Three.StarGeometry
@[expose] public section

namespace EFL13M33Stars
open EFL13Geometry EFL13RankSixCatalogue Finset

abbrev ptMask (x y : Fin 13) := mask x.val ||| mask y.val

theorem point_bit (x y : Nat) : (mask x).testBit y = decide (x=y) := by
  simp [mask,Nat.shiftLeft_eq,Nat.testBit_two_pow]

theorem actual_pair (p x : Fin 13) : line (ptMask p x) = {p,x} := by
  ext v
  simp only [mem_line,Nat.testBit_or,Bool.or_eq_true,point_bit,decide_eq_true_eq,
    Fin.val_inj,mem_insert,mem_singleton]
  grind

theorem actual_triple (p x y : Fin 13) : atPoint p (ptMask x y) = {p,x,y} := by
  ext v
  simp only [atPoint,mem_line,Nat.testBit_or,Bool.or_eq_true,point_bit,decide_eq_true_eq,
    Fin.val_inj,mem_insert,mem_singleton]
  grind

/-- Every actual triple at the pivot determines a candidate two-point mask. -/
theorem incident_triple (p : Fin 13) (T : Line) (ht : T.card = 3) (hp : p ∈ T) :
    ∃ x y : Fin 13, x ≠ p ∧ y ≠ p ∧ x ≠ y ∧ atPoint p (ptMask x y) = T := by
  have two : (T.erase p).card = 2 := by rw [card_erase_of_mem hp,ht]
  obtain ⟨x,y,ne,eq⟩ := card_eq_two.mp two
  have hx : x ∈ T.erase p := by simp [eq]
  have hy : y ∈ T.erase p := by simp [eq]
  refine ⟨x,y,(mem_erase.mp hx).1,(mem_erase.mp hy).1,ne,?_⟩
  rw [actual_triple,← eq,insert_erase hp]

def legalComplete (as : List Nat) (p : Fin 13) : Prop :=
  ∀ x y : Fin 13, x ≠ p → y ≠ p → x ≠ y →
    (∀ a ∈ as, ((atPoint p (ptMask x y)) ∩ line a).card ≤ 1) →
    ptMask x y ∈ legalEdges as p

theorem triple_selected (as : List Nat) (p : Fin 13) (legal : legalComplete as p)
    (Q : Family) (lin : Linear Q) (anchors : ∀ a ∈ as, line a ∈ Q ∧ (line a).card = 4)
    {T : Line} (t : T ∈ Q) (size : T.card = 3) (hp : p ∈ T) :
    ∃ e ∈ (legalEdges as p).filter (chosen Q p), atPoint p e = T := by
  obtain ⟨x,y,hx,hy,ne,h⟩ := incident_triple p T size hp
  have allowed := legal x y hx hy ne (fun a ha => by
    obtain ⟨aQ,sa⟩ := anchors a ha
    rw [h]
    exact lin T t _ aQ (fun eq => by rw [eq,sa] at size; contradiction))
  exact ⟨_,List.mem_filter.mpr ⟨allowed,by simpa only [chosen,h,decide_eq_true_eq] using t⟩,h⟩

theorem used_bit (xs : List Nat) (acc x : Nat) :
    (xs.foldl (· ||| ·) acc).testBit x = true ↔ acc.testBit x = true ∨ ∃ n ∈ xs, n.testBit x = true := by
  induction xs generalizing acc with
  | nil => simp
  | cons a xs ih =>
    rw [List.foldl_cons,ih]
    simp only [Nat.testBit_or,Bool.or_eq_true,List.mem_cons]
    grind

end EFL13M33Stars
