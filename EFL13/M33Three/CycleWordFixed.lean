module
public import EFL13.M33Three.CycleWordDomain
public import EFL13.M33Three.MaskCompletion
@[expose] public section

namespace EFL13M33Three.SixCycles.WordOrder
open EFL13Geometry EFL13Completion EFL13RankSixCatalogue EFL13M33Stars Finset

def triple (a b c : Fin 13) := mask a.val ||| mask b.val ||| mask c.val
def fixed : Bool → Word → List Nat
  | true, [a,b,c,d,i,j,k,l] =>
    [15,120,triple a b 7,triple c d 8,triple i 9 10,triple j 10 11,triple k 11 12,triple l 12 9]
  | false, [a,b,c,d,e,f] =>
    [15,120,triple a 7 8,triple b 8 9,triple c 9 10,triple d 10 11,triple e 11 12,triple f 12 7]
  | _, _ => []

theorem filled_six (a b c d e f : Fin 13) :
    whole (spec false [a,b,c,d,e,f]) = MaskCompletion.filled (fixed false [a,b,c,d,e,f]) := rfl

theorem filled_four (a b c d i j k l : Fin 13) (hb : 4 ≤ b.val ∧ b.val ≤ 6)
    (hd : 4 ≤ d.val ∧ d.val ≤ 6) :
    whole (spec true [a,b,c,d,i,j,k,l]) = MaskCompletion.filled (fixed true [a,b,c,d,i,j,k,l]) := by
  let m := 3*a.val+(b.val-4)
  let n := 3*c.val+(d.val-4)
  change MaskCompletion.filled [15,120,mask (m/3) ||| mask (4+m%3) ||| mask 7,
    mask (n/3) ||| mask (4+n%3) ||| mask 8,triple i 9 10,triple j 10 11,triple k 11 12,triple l 12 9] = _
  have am : m/3 = a.val := by dsimp [m]; omega
  have bm : 4+m%3 = b.val := by dsimp [m]; omega
  have cn : n/3 = c.val := by dsimp [n]; omega
  have dn : 4+n%3 = d.val := by dsimp [n]; omega
  rw [am,bm,cn,dn]
  rfl

private theorem three : ∀ a b c : Fin 13, line (triple a b c) = {a,b,c} := by decide +kernel

private theorem quad_back : ∀ l r, (line 15).image (back l r) = line 15 ∧
    (line 120).image (back l r) = line 120 := by decide +kernel

theorem quad_map (l r : Fin 6) :
    (line 15).map (anchorPerm l r).toEmbedding = line 15 ∧
    (line 120).map (anchorPerm l r).toEmbedding = line 120 := by
  have both (X : Line) (h : X.image (back l r) = X) :
      X.map (anchorPerm l r).toEmbedding = X := by
    have old : X.map (anchorPerm l r).symm.toEmbedding = X := by rw [map_eq_image]; exact h
    calc
      X.map (anchorPerm l r).toEmbedding = (X.map (anchorPerm l r).symm.toEmbedding).map (anchorPerm l r).toEmbedding := congrArg _ old.symm
      _ = X := by ext x; simp
  exact ⟨both _ (quad_back l r).1,both _ (quad_back l r).2⟩

private theorem triple_map (e : Equiv.Perm (Fin 13)) (a b c : Fin 13) :
    (line (triple a b c)).map e.toEmbedding = line (triple (e a) (e b) (e c)) := by
  simp only [three,map_insert,map_singleton,Equiv.coe_toEmbedding]

private theorem decode_cons (m : Nat) (ls : List Nat) : decoded (m :: ls) = insert (line m) (decoded ls) := by
  simp [decoded]

theorem fixed_natural (l r : Fin 6) (four : Bool) (w : Word) (len : w.length = if four then 8 else 6) :
    permFamily (anchorPerm l r) (decoded (fixed four w)) =
       decoded (fixed four (w.map (anchorPerm l r))) := by
  let e := anchorPerm l r
  have q := quad_map l r
  have ht (i : Fin 13) (hi : 7 ≤ i.val) : e i = i := fixes_outside l r i hi
  have h7 := ht 7 (by decide)
  have h8 := ht 8 (by decide)
  have h9 := ht 9 (by decide)
  have h10 := ht 10 (by decide)
  have h11 := ht 11 (by decide)
  have h12 := ht 12 (by decide)
  change permFamily e (decoded (fixed four w)) = decoded (fixed four (w.map e))
  have q1 : (line 15).map e.toEmbedding = line 15 := q.1
  have q2 : (line 120).map e.toEmbedding = line 120 := q.2
  have empty : decoded [] = ∅ := by simp [decoded]
  cases four
  · change w.length = 6 at len
    obtain _ | ⟨p0,w⟩ := w
    · simp at len
    obtain _ | ⟨p1,w⟩ := w
    · simp at len
    obtain _ | ⟨p2,w⟩ := w
    · simp at len
    obtain _ | ⟨p3,w⟩ := w
    · simp at len
    obtain _ | ⟨p4,w⟩ := w
    · simp at len
    obtain _ | ⟨p5,w⟩ := w
    · simp at len
    have nil : w = [] := List.length_eq_zero_iff.mp (by simpa using len)
    subst w
    simp only [fixed,List.map_cons,List.map_nil,decode_cons,permFamily,image_insert,empty,image_empty,triple_map,q1,q2,h7,h8,h9,h10,h11,h12]
  · change w.length = 8 at len
    obtain _ | ⟨p0,w⟩ := w
    · simp at len
    obtain _ | ⟨p1,w⟩ := w
    · simp at len
    obtain _ | ⟨p2,w⟩ := w
    · simp at len
    obtain _ | ⟨p3,w⟩ := w
    · simp at len
    obtain _ | ⟨p4,w⟩ := w
    · simp at len
    obtain _ | ⟨p5,w⟩ := w
    · simp at len
    obtain _ | ⟨p6,w⟩ := w
    · simp at len
    obtain _ | ⟨p7,w⟩ := w
    · simp at len
    have nil : w = [] := List.length_eq_zero_iff.mp (by simpa using len)
    subst w
    simp only [fixed,List.map_cons,List.map_nil,decode_cons,permFamily,image_insert,empty,image_empty,triple_map,q1,q2,h7,h8,h9,h10,h11,h12]
end EFL13M33Three.SixCycles.WordOrder
