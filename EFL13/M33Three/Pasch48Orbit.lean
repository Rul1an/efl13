module
public import EFL13.M33Three.Pasch48.Book
public import EFL13.M33Three.Pasch54Frame
public import EFL13.M33Three.NineMatchFrame
@[expose] public section

namespace EFL13M33Three.Pasch48
open EFL13Geometry EFL13RankSixCatalogue EFL13M33Stars Outside Finset

def vertex (w : List Nat) (j : Fin 6) : Fin 13 :=
  SixAB.outsidePt (Fin.ofNat 6 (w[j.val]!))
def lineAt (w : List Nat) (i : Fin 4) : Line :=
  (univ.filter (fun j => i ∈ Pasch54.ends j)).image (vertex w)
private theorem ins_perm (x : Nat) (xs : List Nat) : (ins x xs).Perm (x :: xs) := by
  induction xs with
  | nil => exact List.Perm.refl _
  | cons y ys ih =>
    simp only [ins]
    split
    · exact List.Perm.refl _
    · exact (ih.cons y).trans (List.Perm.swap _ _ _)

private theorem sort_perm (xs : List Nat) : (xs.foldr ins []).Perm xs := by
  induction xs with
  | nil => exact .nil
  | cons x xs ih => exact (ins_perm x _).trans (ih.cons x)

private theorem triple_bits : ∀ a b c : Fin 6, line ((0 ||| 2^a.val ||| 2^b.val ||| 2^c.val)*128) =
    {SixAB.outsidePt a,SixAB.outsidePt b,SixAB.outsidePt c} := by decide +kernel

private def atPts (i : Fin 4) := univ.filter (fun j => i ∈ Pasch54.ends j)

private theorem block0 : atPts 0 = {0,1,2} := by decide +kernel
private theorem bits0 (w : List Nat) : permMask w 7 = (0 ||| 2^w[0]! ||| 2^w[1]! ||| 2^w[2]!) := rfl
private theorem block1 : atPts 1 = {0,3,4} := by decide +kernel
private theorem bits1 (w : List Nat) : permMask w 25 = (0 ||| 2^w[0]! ||| 2^w[3]! ||| 2^w[4]!) := rfl
private theorem block2 : atPts 2 = {1,3,5} := by decide +kernel
private theorem bits2 (w : List Nat) : permMask w 42 = (0 ||| 2^w[1]! ||| 2^w[3]! ||| 2^w[5]!) := rfl
private theorem block3 : atPts 3 = {2,4,5} := by decide +kernel
private theorem bits3 (w : List Nat) : permMask w 52 = (0 ||| 2^w[2]! ||| 2^w[4]! ||| 2^w[5]!) := rfl

private theorem renamed (w : List Nat) (hw : w.Perm (List.range 6)) :
    univ.image (lineAt w) = decoded ((outerCode w).map (fun x => x*128)) := by
  let v (i : Fin 6) := Fin.ofNat 6 w[i.val]!
  have len : w.length = 6 := by simpa using hw.length_eq
  have vval (i : Fin 6) : (v i).val = w[i.val]! := by
    have idx : i.val < w.length := by omega
    have bounded : w[i.val] < 6 := List.mem_range.mp (hw.mem_iff.mp (List.getElem_mem idx))
    change w[i.val]! % 6 = w[i.val]!
    rw [getElem!_pos w i.val idx]
    exact Nat.mod_eq_of_lt bounded
  have code := (sort_perm (([7,25,42,52] : List Nat).map (permMask w))).map (fun x => x*128)
  have rearrange : decoded ((outerCode w).map (fun x => x*128)) =
      decoded ((([7,25,42,52] : List Nat).map (permMask w)).map (fun x => x*128)) := by
    exact congrArg (Finset.image line) (List.toFinset_eq_of_perm _ _ code)
  rw [rearrange]
  have all4 : (univ : Finset (Fin 4)) = {0,1,2,3} := by decide +kernel
  rw [all4]
  change _ = decoded [permMask w 7*128,permMask w 25*128,permMask w 42*128,permMask w 52*128]
  change (Finset.image (fun i => (atPts i).image (vertex w)) {0,1,2,3}) = _
  simp only [image_insert,image_singleton,block0,block1,block2,block3,decoded,List.toFinset_cons,
    List.toFinset_nil,image_empty,bits0,bits1,bits2,bits3]
  have t7 := triple_bits (v 0) (v 1) (v 2)
  simp only [vval] at t7
  change line ((0 ||| 2^w[0]! ||| 2^w[1]! ||| 2^w[2]!) * 128) = {vertex w 0,vertex w 1,vertex w 2} at t7
  have t25 := triple_bits (v 0) (v 3) (v 4)
  simp only [vval] at t25
  change line ((0 ||| 2^w[0]! ||| 2^w[3]! ||| 2^w[4]!) * 128) = {vertex w 0,vertex w 3,vertex w 4} at t25
  have t42 := triple_bits (v 1) (v 3) (v 5)
  simp only [vval] at t42
  change line ((0 ||| 2^w[1]! ||| 2^w[3]! ||| 2^w[5]!) * 128) = {vertex w 1,vertex w 3,vertex w 5} at t42
  have t52 := triple_bits (v 2) (v 4) (v 5)
  simp only [vval] at t52
  change line ((0 ||| 2^w[2]! ||| 2^w[4]! ||| 2^w[5]!) * 128) = {vertex w 2,vertex w 4,vertex w 5} at t52
  rw [t7,t25,t42,t52]
  rfl

/-- Apply an independently chosen anchor numbering to any exterior Pasch frame. -/
theorem exterior_word {Q D : Family} {O : Line} (lin : Linear Q) (inc : D ⊆ Q)
    (four : D.card = 4) (six : O.card = 6) (twice : ∀ x ∈ O, hits D x = 2)
    (all : ∀ T ∈ D, T ⊆ O) (σ : Equiv.Perm (Fin 13))
    (so : O.map σ.toEmbedding = NineMatch.exterior) :
    ∃ d ∈ bank, permFamily σ D = decoded (d.map (fun x => x*128)) := by
  classical
  obtain ⟨u,v,incidence⟩ := Pasch54.coordinates lin inc four six twice
  have decode : ∀ x ∈ NineMatch.exterior, ∃ i : Fin 6, x = SixAB.outsidePt i := by decide +kernel
  have label (j : Fin 6) : ∃ k, σ (v.symm j).val = SixAB.outsidePt k := by
    apply decode
    rw [← so]
    exact mem_map_of_mem σ.toEmbedding (v.symm j).property
  choose h hh using label
  have inj : Function.Injective h := by
    intro i j eq
    exact v.symm.injective (Subtype.ext (σ.injective ((hh i).trans ((congrArg SixAB.outsidePt eq).trans (hh j).symm))))
  let w := (List.finRange 6).map (fun i => (h i).val)
  have noDup : w.Nodup := (List.nodup_finRange _).map
    (show Function.Injective (fun i => (h i).val) from fun i j eq => inj (Fin.ext eq))
  have perm : w.Perm (List.range 6) := by
    apply (List.perm_ext_iff_of_nodup noDup List.nodup_range).mpr
    intro x
    constructor
    · intro hx
      obtain ⟨i,_,rfl⟩ := List.mem_map.mp hx
      exact List.mem_range.mpr (h i).isLt
    · intro hx
      let k : Fin 6 := ⟨x,List.mem_range.mp hx⟩
      obtain ⟨i,hi⟩ := Finite.surjective_of_injective inj k
      exact List.mem_map.mpr ⟨i,List.mem_finRange i,congrArg Fin.val hi⟩
  have value (j : Fin 6) : vertex w j = SixAB.outsidePt (h j) := by
    simp [vertex,w]
  have send (x : ↥O) : σ x.val = vertex w (v x) := by
    rw [value,← hh,v.symm_apply_apply]
  have match_line (i : Fin 4) : (u i).val.map σ.toEmbedding = lineAt w i := by
    ext z
    constructor
    · intro h
      obtain ⟨x,hx,rfl⟩ := mem_map.mp h
      let p : ↥O := ⟨x,all _ (u i).property hx⟩
      exact mem_image.mpr ⟨v p,mem_filter.mpr ⟨mem_univ _,(incidence p i).mp hx⟩,(send p).symm⟩
    · intro h
      obtain ⟨j,hj,rfl⟩ := mem_image.mp h
      let x := v.symm j
      have idx : v x = j := v.apply_symm_apply j
      exact mem_map.mpr ⟨x.val,(incidence x i).mpr (idx ▸ (mem_filter.mp hj).2),
        (send x).trans (congrArg (vertex w) idx)⟩
  refine ⟨outerCode w,covered w perm,?_⟩
  rw [← renamed w perm]
  ext T
  constructor
  · intro h
    obtain ⟨L,hl,rfl⟩ := mem_image.mp h
    let l : ↥D := ⟨L,hl⟩
    have back : (u (u.symm l)).val = L := congrArg Subtype.val (u.apply_symm_apply l)
    exact mem_image.mpr ⟨u.symm l,mem_univ _,(match_line _).symm.trans (congrArg (fun S : Line => S.map σ.toEmbedding) back)⟩
  · intro h
    obtain ⟨i,_,rfl⟩ := mem_image.mp h
    exact mem_image.mpr ⟨(u i).val,(u i).property,match_line i⟩
end EFL13M33Three.Pasch48
