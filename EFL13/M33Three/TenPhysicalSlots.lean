module
public import Mathlib.Data.Fintype.Sum
public import EFL13.M33Three.TenMissingPartition
public import Mathlib.Data.Fintype.EquivFin

@[expose] public section
namespace EFL13M33Three.TenSlots
open EFL13Geometry EFL13M33Three.Outside Finset

abbrev Slots := Fin 3 ⊕ (Fin 4 ⊕ (Fin 4 ⊕ Fin 2))
def address : Slots → Fin 13
  | .inl i => ⟨i.val,by omega⟩
  | .inr (.inl i) => ⟨3+i.val,by omega⟩
  | .inr (.inr (.inl i)) => ⟨7+i.val,by omega⟩
  | .inr (.inr (.inr i)) => ⟨11+i.val,by omega⟩

def ga (i : Fin 4) := address (.inr (.inl i))
def gb (i : Fin 4) := address (.inr (.inr (.inl i)))
def gc (i : Fin 2) := address (.inr (.inr (.inr i)))
def zoneA : Line := univ.image ga
def zoneB : Line := univ.image gb
def zoneC : Line := univ.image gc

private theorem bij : Function.Bijective address := by decide +kernel

/-- Turn cardinalities of the physical missing classes into one permutation of all 13 points. -/
theorem physical_slots {Q : Family} (lin : Linear Q) (t : count Q 3 = 10)
    (apart : ¬ Linked Q 2) (three : (highPoints Q 2).card=3) :
    ∃ a b c : Fin 13, ∃ σ : Equiv.Perm (Fin 13), highPoints Q 2={a,b,c} ∧
      σ a=0 ∧ σ b=1 ∧ σ c=2 ∧
      (missedAt Q a).map σ.toEmbedding=zoneA ∧
      (missedAt Q b).map σ.toEmbedding=zoneB ∧
      (missedAt Q c).map σ.toEmbedding=zoneC := by
  classical
  obtain ⟨_,_,a,b,c,_,_,_,hh,da,db,dc⟩ := ten_three_hubs lin t apart three
  have ha : a ∈ highPoints Q 2 := hh ▸ (by simp)
  have hb : b ∈ highPoints Q 2 := hh ▸ (by simp)
  have hc : c ∈ highPoints Q 2 := hh ▸ (by simp)
  have na := missing_size lin apart three ha
  have nb := missing_size lin apart three hb
  have nc := missing_size lin apart three hc
  rw [da] at na
  rw [db] at nb
  rw [dc] at nc
  let A := (equivFinOfCardEq (show (missedAt Q a).card=4 from na)).symm
  let B := (equivFinOfCardEq (show (missedAt Q b).card=4 from nb)).symm
  let C := (equivFinOfCardEq (show (missedAt Q c).card=2 from nc)).symm
  let center (i : Fin 3) := if i=0 then a else if i=1 then b else c
  let orig : Slots → Fin 13
    | .inl i => center i
    | .inr (.inl i) => (A i).val
    | .inr (.inr (.inl i)) => (B i).val
    | .inr (.inr (.inr i)) => (C i).val
  have all : Function.Surjective orig := by
    intro x
    by_cases h : x ∈ highPoints Q 2
    · rw [hh] at h
      simp only [mem_insert,mem_singleton] at h
      rcases h with rfl|rfl|rfl
      · exact ⟨.inl 0,rfl⟩
      · exact ⟨.inl 1,rfl⟩
      · exact ⟨.inl 2,rfl⟩
    · have one := unique_missing_hub lin t apart three (mem_compl.mpr h)
      obtain ⟨p,hp⟩ := card_pos.mp (by omega : 0 < ((highPoints Q 2).filter (fun h => x ∈ missedAt Q h)).card)
      obtain ⟨inh,miss⟩ := mem_filter.mp hp
      rw [hh] at inh
      simp only [mem_insert,mem_singleton] at inh
      rcases inh with rfl|rfl|rfl
      · obtain ⟨i,e⟩ := A.surjective ⟨x,miss⟩
        exact ⟨.inr (.inl i),show (A i).val=x from congrArg Subtype.val e⟩
      · obtain ⟨i,e⟩ := B.surjective ⟨x,miss⟩
        exact ⟨.inr (.inr (.inl i)),show (B i).val=x from congrArg Subtype.val e⟩
      · obtain ⟨i,e⟩ := C.surjective ⟨x,miss⟩
        exact ⟨.inr (.inr (.inr i)),show (C i).val=x from congrArg Subtype.val e⟩
  let dst := Equiv.ofBijective address bij
  let src := Equiv.ofBijective orig ⟨(Finite.injective_iff_surjective_of_equiv dst).mpr all,all⟩
  let σ := src.symm.trans dst
  have label (k : Slots) : σ (orig k) = address k := by
    change dst (src.symm (src k)) = dst k
    rw [Equiv.symm_apply_apply]
  have zone {d : Nat} {S : Line} (pick : Fin d ≃ ↥S) (g : Fin d → Fin 13)
      (placed : ∀ i, σ (pick i).val = g i) : S.map σ.toEmbedding=univ.image g := by
    ext x
    constructor
    · intro hx
      obtain ⟨v,hv,rfl⟩ := mem_map.mp hx
      obtain ⟨i,ei⟩ := pick.surjective ⟨v,hv⟩
      have m : (pick i).val=v := congrArg Subtype.val ei
      exact mem_image.mpr ⟨i,mem_univ _,(placed i).symm.trans (congrArg σ m)⟩
    · intro hx
      obtain ⟨i,_,rfl⟩ := mem_image.mp hx
      exact (placed i) ▸ mem_map_of_mem σ.toEmbedding (pick i).property
  exact ⟨a,b,c,σ,hh,label (.inl 0),label (.inl 1),label (.inl 2),
    zone A ga (fun i => label (.inr (.inl i))),
    zone B gb (fun i => label (.inr (.inr (.inl i)))),
    zone C gc (fun i => label (.inr (.inr (.inr i))))⟩
end EFL13M33Three.TenSlots
