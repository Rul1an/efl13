module
public import EFL13.M33Three.TenLinkedRows
public import EFL13.M33Three.TenTwoStart

@[expose] public section
namespace EFL13M33Three.LinkedStar
open EFL13Geometry EFL13RankSixCatalogue EFL13M33Stars Outside Finset
abbrev Slots (n : Nat) := Option (Fin (n+1) × Fin 2)
def addr {n : Nat} (sm : n ≤ 4) : Slots n → Fin 13
  | none => 0
  | some (i,j) => ⟨1+2*i.val+j.val,by have := i.isLt; have := j.isLt; omega⟩
private theorem inj {n : Nat} (sm : n ≤ 4) : Function.Injective (addr sm) := by
  intro u v eq
  cases u with
  | none =>
    cases v with
    | none => rfl
    | some y =>
      have h := congrArg Fin.val eq
      change 0=1+2*y.1.val+y.2.val at h
      omega
  | some x =>
    cases v with
    | none =>
      have h := congrArg Fin.val eq
      change 1+2*x.1.val+x.2.val=0 at h
      omega
    | some y =>
      have h := congrArg Fin.val eq
      change 1+2*x.1.val+x.2.val=1+2*y.1.val+y.2.val at h
      have := x.2.isLt
      have := y.2.isLt
      exact congrArg some (Prod.ext (Fin.ext (by omega)) (Fin.ext (by omega)))
def spoke {n : Nat} (sm : n ≤ 4) (i : Fin (n+1)) : Line :=
  {0,addr sm (some (i,0)),addr sm (some (i,1))}
def red {n : Nat} (sm : n ≤ 4) : Family := univ.image (spoke sm)

/-- Fix the ordered three points of the common triple, and normalize the entire first fan. -/
theorem first {Q : Family} (lin : Linear Q) {a b c : Fin 13} (ab : a ≠ b) (ac : a ≠ c)
    (bc : b ≠ c) (common : {a,b,c} ∈ tri Q) {n : Nat}
    (da : degree Q a=n+1) (sm : n ≤ 4) :
    ∃ σ : Equiv.Perm (Fin 13), σ a=0 ∧ σ b=1 ∧ σ c=2 ∧ permFamily σ (fan Q a)=red sm := by
  classical
  let F := fan Q a
  let T : Line := {a,b,c}
  have ht : T ∈ F := mem_filter.mpr ⟨common,mem_insert_self _ _⟩
  let raw := (equivFinOfCardEq (show F.card=n+1 from da)).symm
  let pick := (Equiv.swap 0 (raw.symm ⟨T,ht⟩)).trans raw
  have zero : pick 0=⟨T,ht⟩ := by simp [pick]
  have info (i : Fin (n+1)) : (pick i).val ∈ Q ∧ (pick i).val.card=3 ∧ a ∈ (pick i).val := by
    obtain ⟨tr,h⟩ := mem_filter.mp (pick i).property
    exact ⟨(mem_filter.mp tr).1,(mem_filter.mp tr).2,h⟩
  have size (i : Fin (n+1)) : ((pick i).val.erase a).card=2 := by rw [card_erase_of_mem (info i).2.2,(info i).2.1]
  let ends0 (i : Fin (n+1)) := (equivFinOfCardEq (size i)).symm
  have pb : b ∈ (pick 0).val.erase a := by rw [zero]; simp [T,ab.symm]
  let anchor := (ends0 0).symm ⟨b,pb⟩
  let ends (i : Fin (n+1)) := (Equiv.swap 0 anchor).trans (ends0 i)
  have eb : (ends 0 0).val=b := by simp [ends,anchor]
  have choices : ∀ j : Fin 2,j=0 ∨ j=1 := by decide
  have ec : (ends 0 1).val=c := by
    have hc : c ∈ (pick 0).val.erase a := by rw [zero]; simp [T,ac.symm]
    obtain ⟨j,h⟩ := (ends 0).surjective ⟨c,hc⟩
    have eq : (ends 0 j).val=c := congrArg Subtype.val h
    rcases choices j with rfl|rfl
    · exact (bc (eb.symm.trans eq)).elim
    · exact eq
  let orig : Slots n → Fin 13
    | none => a
    | some (i,j) => (ends i j).val
  have distinct : Function.Injective orig := by
    intro x y e
    cases x with
    | none =>
      cases y with
      | none => rfl
      | some y => exact ((mem_erase.mp (ends y.1 y.2).property).1 e.symm).elim
    | some x =>
      cases y with
      | none => exact ((mem_erase.mp (ends x.1 x.2).property).1 e).elim
      | some y =>
        obtain ⟨i,j⟩ := x
        obtain ⟨k,l⟩ := y
        change (ends i j).val=(ends k l).val at e
        have ik : i=k := by
          by_contra v
          have diff : (pick i).val ≠ (pick k).val := fun h => v (pick.injective (Subtype.ext h))
          have dis := EFL13M33Three.punctured_disjoint lin a (info i).1 (info k).1 (info _).2.2 (info _).2.2 diff
          exact disjoint_left.mp dis (ends i j).property (e ▸ (ends k l).property)
        subst k
        exact congrArg some (Prod.ext rfl ((ends i).injective (Subtype.ext e)))
  let f : Slots n ↪ Fin 13 := ⟨orig,distinct⟩
  let g : Slots n ↪ Fin 13 := ⟨addr sm,inj sm⟩
  let rel := f.toEquivRange.symm.trans g.toEquivRange
  let σ := rel.extendSubtype
  have labels (x : Slots n) : σ (orig x)=addr sm x := by
    change rel.extendSubtype (f x)=g x
    rw [Equiv.extendSubtype_apply_of_mem rel (f x) ⟨x,rfl⟩]
    change g (f.toEquivRange.symm (f.toEquivRange x))=g x
    rw [Equiv.symm_apply_apply]
  have sa : σ a=0 := labels none
  have moved (i : Fin (n+1)) : (pick i).val.map σ.toEmbedding = spoke sm i := by
    have two : (pick i).val.erase a={(ends i 0).val,(ends i 1).val} := by
      ext x
      constructor
      · intro hx
        obtain ⟨j,q⟩ := (ends i).surjective ⟨x,hx⟩
        have eq : (ends i j).val=x := congrArg Subtype.val q
        rcases choices j with rfl|rfl <;> simp [← eq]
      · intro h
        rcases mem_insert.mp h with e|e
        · exact e ▸ (ends i 0).property
        · exact (mem_singleton.mp e) ▸ (ends i 1).property
    have h := (insert_erase (info i).2.2).symm
    rw [two] at h
    have q0 : σ (ends i 0).val = _ := labels (some (i,0))
    have q1 : σ (ends i 1).val = _ := labels (some (i,1))
    rw [h]
    simp [spoke,sa,q0,q1]
  refine ⟨σ,sa,eb ▸ labels (some (0,0)),ec ▸ labels (some (0,1)),?_⟩
  ext L
  constructor
  · intro l
    obtain ⟨M,hm,rfl⟩ := mem_image.mp l
    obtain ⟨i,h⟩ := pick.surjective ⟨M,hm⟩
    exact mem_image.mpr ⟨i,mem_univ _,(moved i).symm.trans (congrArg (fun z : ↥F => z.val.map σ.toEmbedding) h)⟩
  · intro l
    obtain ⟨i,_,rfl⟩ := mem_image.mp l
    exact mem_image.mpr ⟨_,(pick i).property,moved i⟩
end EFL13M33Three.LinkedStar
