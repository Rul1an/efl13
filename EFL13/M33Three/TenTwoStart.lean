module
public import EFL13.M33Three.TenMissingPartition
public import EFL13.M33Three.TenFanWord
public import Mathlib.Logic.Equiv.Fintype

@[expose] public section
namespace EFL13M33Three.TenTwo
open EFL13Geometry EFL13RankSixCatalogue EFL13M33Three.Outside EFL13M33Stars Finset
abbrev Slots (d : Nat) := Fin 2 ⊕ (Fin d × Fin 2)
def address {d : Nat} (small : d ≤ 5) : Slots d → Fin 13
  | .inl x => ⟨x.val,by omega⟩
  | .inr (i,j) => ⟨2+2*i.val+j.val,by have := i.isLt; have := j.isLt; omega⟩

private theorem address_inj {d} (small : d ≤ 5) : Function.Injective (address small) := by
  intro u v eq
  cases u with
  | inl x =>
    cases v with
    | inl y =>
      have h := congrArg (fun z : Fin 13 => z.val) eq
      exact congrArg Sum.inl (Fin.ext h)
    | inr y =>
      have h := congrArg Fin.val eq
      change x.val = 2+2*y.1.val+y.2.val at h
      have := x.isLt
      omega
  | inr x =>
    cases v with
    | inl y =>
      have h := congrArg Fin.val eq
      change 2+2*x.1.val+x.2.val = y.val at h
      have := y.isLt
      omega
    | inr y =>
      have h := congrArg Fin.val eq
      change 2+2*x.1.val+x.2.val = 2+2*y.1.val+y.2.val at h
      have := x.2.isLt
      have := y.2.isLt
      exact congrArg Sum.inr (Prod.ext (Fin.ext (by omega)) (Fin.ext (by omega)))

def redLine {d} (small : d ≤ 5) (i : Fin d) : Line :=
  {0,address small (.inr (i,0)),address small (.inr (i,1))}
def redFamily {d} (small : d ≤ 5) : Family := univ.image (redLine small)

/-- Normalize the complete first star with its second, forbidden hub at coordinate one. -/
theorem first_fan {Q : Family} (lin : Linear Q) (apart : ¬ Linked Q 2) {a b : Fin 13}
    (ne : a ≠ b) (ha : 2 < degree Q a) (hb : 2 < degree Q b)
    {d : Nat} (da : degree Q a=d) (small : d ≤ 5) :
    ∃ σ : Equiv.Perm (Fin 13), σ a=0 ∧ σ b=1 ∧ permFamily σ (fan Q a) = redFamily small := by
  classical
  let F := fan Q a
  let pick := (equivFinOfCardEq (show F.card=d from da)).symm
  have info (L : ↥F) : L.val ∈ Q ∧ L.val.card=3 ∧ a ∈ L.val ∧ b ∉ L.val := by
    obtain ⟨t,pa⟩ := mem_filter.mp L.property
    exact ⟨(mem_filter.mp t).1,(mem_filter.mp t).2,pa,fun pb => apart ⟨L.val,t,a,pa,b,pb,ne,ha,hb⟩⟩
  have size (i : Fin d) : ((pick i).val.erase a).card=2 := by
    rw [card_erase_of_mem (info _).2.2.1,(info _).2.1]
  let ends (i : Fin d) := (equivFinOfCardEq (size i)).symm
  let hub (j : Fin 2) := if j=0 then a else b
  let orig : Slots d → Fin 13
    | .inl j => hub j
    | .inr (i,j) => (ends i j).val
  have zeros (j : Fin 2) : j=0 ∨ j=1 := (by decide : ∀ j : Fin 2,j=0 ∨ j=1) j
  have different (j : Fin 2) (i : Fin d) (k : Fin 2) : hub j ≠ (ends i k).val := by
    rcases zeros j with rfl|rfl
    · exact (mem_erase.mp (ends i k).property).1.symm
    · intro eq
      have bv : b = (ends i k).val := eq
      exact (info (pick i)).2.2.2 (bv ▸ (mem_erase.mp (ends i k).property).2)
  have inj : Function.Injective orig := by
    intro x y eq
    cases x with
    | inl x =>
      cases y with
      | inl y =>
        rcases zeros x with rfl|rfl <;> rcases zeros y with rfl|rfl
        · rfl
        · exact (ne eq).elim
        · exact (ne eq.symm).elim
        · rfl
      | inr y => exact (different x y.1 y.2 eq).elim
    | inr x =>
      cases y with
      | inl y => exact (different y x.1 x.2 eq.symm).elim
      | inr y =>
        obtain ⟨i,j⟩ := x
        obtain ⟨k,l⟩ := y
        change (ends i j).val=(ends k l).val at eq
        have ik : i=k := by
          by_contra v
          have diff : (pick i).val ≠ (pick k).val := fun e => v (pick.injective (Subtype.ext e))
          have dis := EFL13M33Three.punctured_disjoint lin a (info (pick i)).1 (info (pick k)).1
            (info _).2.2.1 (info _).2.2.1 diff
          exact disjoint_left.mp dis (ends i j).property (eq ▸ (ends k l).property)
        subst k
        exact congrArg Sum.inr (Prod.ext rfl ((ends i).injective (Subtype.ext eq)))
  let f : Slots d ↪ Fin 13 := ⟨orig,inj⟩
  let g : Slots d ↪ Fin 13 := ⟨address small,address_inj small⟩
  let rel := f.toEquivRange.symm.trans g.toEquivRange
  let σ := rel.extendSubtype
  have labels (x : Slots d) : σ (orig x)=address small x := by
    change rel.extendSubtype (f x)=g x
    rw [Equiv.extendSubtype_apply_of_mem rel (f x) ⟨x,rfl⟩]
    change g (f.toEquivRange.symm (f.toEquivRange x))=g x
    rw [Equiv.symm_apply_apply]
  have atHub : σ a=0 := labels (.inl 0)
  have placed (i : Fin d) : (pick i).val.map σ.toEmbedding = redLine small i := by
    have old : (pick i).val = insert a ((pick i).val.erase a) := (insert_erase (info _).2.2.1).symm
    have ex : (pick i).val.erase a = {(ends i 0).val,(ends i 1).val} := by
      ext x
      constructor
      · intro hx
        obtain ⟨j,e⟩ := (ends i).surjective ⟨x,hx⟩
        have val : (ends i j).val=x := congrArg Subtype.val e
        rcases zeros j with rfl|rfl <;> simp [← val]
      · intro hx
        rcases mem_insert.mp hx with e|e
        · exact e ▸ (ends i 0).property
        · exact (mem_singleton.mp e) ▸ (ends i 1).property
    rw [ex] at old
    have p0 : σ (ends i 0).val = _ := labels (.inr (i,0))
    have p1 : σ (ends i 1).val = _ := labels (.inr (i,1))
    rw [old]
    simp [redLine,atHub,p0,p1]
  refine ⟨σ,atHub,labels (.inl 1),?_⟩
  ext L
  constructor
  · intro l
    obtain ⟨T,ht,rfl⟩ := mem_image.mp l
    obtain ⟨i,ei⟩ := pick.surjective ⟨T,ht⟩
    have vv : (pick i).val=T := congrArg Subtype.val ei
    exact mem_image.mpr ⟨i,mem_univ _,(placed i).symm.trans (congrArg (fun M => M.map σ.toEmbedding) vv)⟩
  · intro l
    obtain ⟨i,_,rfl⟩ := mem_image.mp l
    exact mem_image.mpr ⟨_,(pick i).property,placed i⟩
end EFL13M33Three.TenTwo
