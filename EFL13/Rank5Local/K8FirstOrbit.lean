module
public import EFL13.Rank5Local.K8Matchings
public import EFL13.Rank5Local.K8Cost
@[expose] public section

namespace EFLK8Rows.FirstOrbit
open Finset LL Encode
abbrev Slots (k : ℕ) := Fin k × Fin 2

def draw {k : ℕ} (f : Slots k → P) : Finset Line :=
  univ.image (fun i => (univ : Finset (Fin 2)).image (fun j => f (i,j)))

private theorem layout (R : Finset Line) (sub : R ⊆ edges fixed)
    (apart : ∀ B ∈ R, ∀ C ∈ R, B ≠ C → Disjoint B C) :
    ∃ f : Slots R.card → P, Function.Injective f ∧ (∀ t, f t ∉ fixed) ∧ draw f = R := by
  classical
  let e := (R.equivFinOfCardEq rfl).symm
  have two (i : Fin R.card) : (e i).val.card = 2 := (mem_powersetCard.mp (sub (e i).property)).2
  let v (i : Fin R.card) := ((e i).val.equivFinOfCardEq (two i)).symm
  let f (z : Slots R.card) : P := (v z.1 z.2).val
  have roweq (i : Fin R.card) :
      (univ : Finset (Fin 2)).image (fun j => f (i,j)) = (e i).val := by
    ext x
    constructor
    · intro h
      obtain ⟨j,_,rfl⟩ := mem_image.mp h
      exact (v i j).property
    · intro h
      obtain ⟨j,hj⟩ := (v i).surjective ⟨x,h⟩
      exact mem_image.mpr ⟨j,mem_univ _,congrArg Subtype.val hj⟩
  refine ⟨f,?_,?_,?_⟩
  · rintro ⟨i,j⟩ ⟨k,l⟩ eq
    change (v i j).val = (v k l).val at eq
    have same : i = k := by
      by_contra ne
      have diff : (e i).val ≠ (e k).val := fun h => ne (e.injective (Subtype.ext h))
      have dis := apart _ (e i).property _ (e k).property diff
      exact disjoint_left.mp dis (v i j).property (eq.symm ▸ (v k l).property)
    subst k
    exact Prod.ext rfl ((v i).injective (Subtype.ext eq))
  · intro t
    exact (mem_sdiff.mp ((mem_powersetCard.mp (sub (e t.1).property)).1 (v t.1 t.2).property)).2
  · ext B
    constructor
    · intro h
      obtain ⟨i,_,rfl⟩ := mem_image.mp h
      exact (roweq i).symm ▸ (e i).property
    · intro h
      obtain ⟨i,eq⟩ := e.surjective ⟨B,h⟩
      exact mem_image.mpr ⟨i,mem_univ _,(roweq i).trans (congrArg Subtype.val eq)⟩

namespace EflAux0358
def outsidePoint {k : ℕ} (bound : k ≤ 4) (t : Slots k) : P :=
  ⟨5 + (if t.2 = 0 then t.1.val else 2*k-1-t.1.val),by split <;> have := t.1.isLt <;> omega⟩

end EflAux0358
open EflAux0358 (outsidePoint)
def standard (k : ℕ) (bound : k ≤ 4) := draw (outsidePoint bound)

private theorem addFive {k : ℕ} (f : Slots k → P) (inj : Function.Injective f)
    (away : ∀ z, f z ∉ fixed) :
    Function.Injective (Sum.elim (fun a : ↥fixed => a.val) f) := by
  rintro (a | x) (b | y) eq
  · exact congrArg Sum.inl (Subtype.ext eq)
  · change a.val = f y at eq
    exact (away y (eq ▸ a.property)).elim
  · change f x = b.val at eq
    exact (away x (eq.symm ▸ b.property)).elim
  · exact congrArg Sum.inr (inj eq)

/-- A single matching has one orbit for each possible size under the exterior S₈. -/
theorem normalize (R : Finset Line) (sub : R ⊆ edges fixed)
    (apart : ∀ B ∈ R, ∀ C ∈ R, B ≠ C → Disjoint B C) :
    ∃ (bound : R.card ≤ 4) (p : Equiv.Perm P), (∀ a ∈ fixed, p a = a) ∧
      (standard R.card bound).image (fun B => B.map p.toEmbedding) = R := by
  classical
  obtain ⟨f,inj,away,recover⟩ := layout R sub apart
  let t (z : Slots R.card) : ↥(univ \ fixed) := ⟨f z,mem_sdiff.mpr ⟨mem_univ _,away z⟩⟩
  have sz := Fintype.card_le_of_injective t (fun x y eq => inj (congrArg Subtype.val eq))
  have eight : (univ \ fixed).card = 8 := by decide +kernel
  simp only [Slots,Fintype.card_prod,Fintype.card_fin,Fintype.card_coe,eight] at sz
  have bound : R.card ≤ 4 := by omega
  have oi : Function.Injective (outsidePoint bound) := by
    rintro ⟨i,j⟩ ⟨a,b⟩ eq
    have n := congrArg (fun z : P => z.val) eq
    simp only [outsidePoint] at n
    have hj := j.isLt
    have hb := b.isLt
    have hi := i.isLt
    have ha := a.isLt
    have relation : i.val = a.val ∧ j.val = b.val := by
      fin_cases j <;> fin_cases b <;> norm_num at n ⊢ <;> omega
    obtain ⟨left,right⟩ := relation
    exact Prod.ext (Fin.ext left) (Fin.ext right)
  have belongs : ∀ x : P, x ∈ fixed ↔ x.val < 5 := by decide +kernel
  have ofree (z : Slots R.card) : outsidePoint bound z ∉ fixed := by
    rw [belongs]
    change ¬5+_ < 5
    omega
  obtain ⟨p,hp⟩ := Equiv.Perm.exists_extending_pair _ _ (addFive _ oi ofree) (addFive _ inj away)
  have action (z : Slots R.card) : p (outsidePoint bound z) = f z := hp (.inr z)
  refine ⟨bound,p,fun a ha => hp (.inl ⟨a,ha⟩),?_⟩
  refine Eq.trans ?_ recover
  unfold standard draw
  rw [image_image]
  congr 1
  funext i
  ext x
  constructor
  · intro h
    obtain ⟨y,hy,rfl⟩ := mem_map.mp h
    obtain ⟨j,_,rfl⟩ := mem_image.mp hy
    exact mem_image.mpr ⟨j,mem_univ _,(action (i,j)).symm⟩
  · intro h
    obtain ⟨j,_,rfl⟩ := mem_image.mp h
    exact mem_map.mpr ⟨_,mem_image.mpr ⟨j,mem_univ _,rfl⟩,action (i,j)⟩

def initialCodes : List Nat := [1,132,8720,297024]
def code (R : Finset Line) := EFLMask.mask (univ.filter (fun j : Fin 28 => block j ∈ R))

theorem standardCodes (k : ℕ) (pos : 0 < k) (bound : k ≤ 4) :
    code (standard k bound) ∈ initialCodes := by
  interval_cases k <;> first | omega | (revert bound; decide +kernel)

/-- At the root the four stored archive keys suffice after a permutation fixing all five anchors. -/
theorem firstCode (g : Space F) (hl : L ∈ F) (five : L.card = 5)
    (pairs : EFLK8Star.pairSystem F L) (u : P) (hu : u ∈ L) (empty : r F L u = 0)
    (others : ∀ a ∈ L, a ≠ u → r F L a ≠ 0) :
    ∃ (p : Equiv.Perm P) (ms : List Nat), Admissible ms ∧
      ms[0]?.getD 0 ∈ initialCodes ∧ (F.card ≤ 54 → 8 ≤ ∑ i : Fin 4, (bits ms i).card) ∧
      EFLK8Packing.family ms = EFL13RankSixCatalogue.permFamily p F := by
  classical
  obtain ⟨p,ll,pg,unused,occupied,ordered⟩ := orderedGeometry g hl five pairs u hu empty others
  let G := EFL13RankSixCatalogue.permFamily p F
  have gg : Space G := EFL13R6Brug.space_perm _ g
  let R := row G fixed (low 0)
  have anchor (i : Fin 4) : low i ∈ fixed := mem_insert_of_mem (mem_image.mpr ⟨_,mem_univ _,rfl⟩)
  obtain ⟨bound,q,fix,mapped⟩ := normalize R (filter_subset _ _) (fun _ hb _ hc => EFLK8Rows.matching gg (anchor 0) hb hc)
  let H := EFL13RankSixCatalogue.permFamily q.symm G
  have hh : Space H := EFL13R6Brug.space_perm _ gg
  have stay (a : P) (ah : a ∈ fixed) : q.symm a = a := by
    apply q.injective
    rw [Equiv.apply_symm_apply,fix a ah]
  have axis : fixed.map q.symm.toEmbedding = fixed := by
    ext x
    constructor
    · intro h
      obtain ⟨y,hy,rfl⟩ := mem_map.mp h
      simpa only [Equiv.coe_toEmbedding,stay y hy] using hy
    · intro h
      exact mem_map.mpr ⟨x,h,stay x h⟩
  have hl' : fixed ∈ H := axis ▸ mem_image.mpr ⟨fixed,ll,rfl⟩
  have pg' : EFLK8Star.pairSystem H fixed := axis ▸ perm_pairs q.symm G fixed pg gg ll
  have move (a : P) (ah : a ∈ fixed) :
      (row G fixed a).image (fun B => B.map q.symm.toEmbedding) = row H fixed a := by
    simpa only [axis,stay a ah,H] using map_rows q.symm G fixed a
  have empty' : row H fixed 4 = ∅ := by rw [← move 4 (mem_insert_self _ _),unused,image_empty]
  have legalH : Admissible (pack H) := by
    apply legal hh
    · intro i
      rw [← move _ (anchor i),Finset.image_nonempty]
      exact occupied i
    · intro i j ij
      simp only [← move _ (anchor i),← move _ (anchor j),card_image_of_injective _ (map_injective _)]
      exact ordered ij
  have back := congrArg (fun S : Finset Line => S.image (fun B => B.map q.symm.toEmbedding)) mapped
  have first : standard R.card bound = row H fixed (low 0) := by
    rw [← move _ (anchor 0)]
    have cancel (B : Line) : (B.map q.toEmbedding).map q.symm.toEmbedding = B := by simp [map_map]
    rw [image_image] at back
    change (standard R.card bound).image (fun B => (B.map q.toEmbedding).map q.symm.toEmbedding) = _ at back
    simpa only [cancel,image_id'] using back
  have root : (pack H)[0]?.getD 0 = code (row H fixed (low 0)) := rfl
  refine ⟨p.trans q.symm,pack H,legalH,?_,?_,?_⟩
  · rw [root,← first]
    exact standardCodes _ (card_pos.mpr (occupied 0)) bound
  · intro limit
    apply at_least_eight hh hl' pg' empty'
    change (EFL13RankSixCatalogue.permFamily q.symm (EFL13RankSixCatalogue.permFamily p F)).card ≤ 54
    simp only [EFL13RankSixCatalogue.permFamily,card_image_of_injective _ (map_injective _)]
    exact limit
  · exact (packed_eq hh hl' pg' empty').trans (EFL13R6Brug.permFamily_trans p q.symm F)

end EFLK8Rows.FirstOrbit
