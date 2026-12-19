module
public import EFL13.M33Three.QuadNineDuo
@[expose] public section
namespace EFL13M33Three.QuadNine
open Finset EFLOuter
open EFL13Geometry (Family)
set_option maxHeartbeats 2600000
def nineEmb : Fin 9 ↪ P := ⟨fun i => ⟨i.val,by omega⟩,fun i j h => Fin.ext (congrArg (fun z : P => z.val) h)⟩
def firstNine := univ.map nineEmb
theorem firstMask : mask firstNine = 511 := by decide +kernel

theorem labelNine {Y : Line} (size : Y.card = 9) :
    ∃ τ : P ↪ P, mask (Y.map τ) = 511 := by
  classical
  let f : Fin 9 ↪ P := (Y.equivFinOfCardEq size).symm.toEmbedding.trans
    (Function.Embedding.subtype (· ∈ Y))
  let rel := f.toEquivRange.symm.trans nineEmb.toEquivRange
  let τ : P ↪ P := rel.extendSubtype.toEmbedding
  have lab (i : Fin 9) : τ (f i) = nineEmb i := by
    change rel.extendSubtype (f i) = nineEmb i
    rw [Equiv.extendSubtype_apply_of_mem rel (f i) ⟨i,rfl⟩]
    change nineEmb (f.toEquivRange.symm (f.toEquivRange i)) = _
    rw [Equiv.symm_apply_apply]
  have sub : firstNine ⊆ Y.map τ := by
    intro x h
    obtain ⟨i,_,rfl⟩ := mem_map.mp h
    exact mem_map.mpr ⟨f i,((Y.equivFinOfCardEq size).symm i).property,lab i⟩
  have eq : firstNine = Y.map τ := eq_of_subset_of_card_le sub (by
    rw [firstNine,card_map,card_map,size,card_univ,Fintype.card_fin])
  exact ⟨τ,by rw [← eq,firstMask]⟩

theorem normalPair {Y : Line} {A B : Family} (size : Y.card = 9)
    (a : Row Y A) (b : Row Y B) (sa : A.card = 4) (sb : B.card = 4) (off : Disjoint A B) :
    ∃ t ∈ duo8, ∃ σ : P ↪ P, Y.map σ = firstNine ∧ reprOf A σ t.1 ∧ reprOf B σ t.2 := by
  obtain ⟨τ,h⟩ := labelNine size
  let R : Duo := fun i => if i then B else A
  have rows : ∀ i, Row Y (R i) := by intro i;cases i;exact a;exact b
  have count : ∀ i, (∅ : Family).card + plan.count i = (R i).card := by
    intro i
    cases i
    · exact (by decide : (∅ : Family).card + plan.count false = 4).trans sa.symm
    · exact (by decide : (∅ : Family).card + plan.count true = 4).trans sb.symm
  have start : matchRep Y (fun _ => ∅) τ ([],[]) := by
    refine ⟨h,?_⟩
    intro i
    cases i <;> simp [reprOf,view]
  obtain ⟨t,mt,σ,k,r⟩ := duoRoute Y R (fun _ => ∅) τ rows off (fun _ => empty_subset _) count start
  exact ⟨t,mt,σ,mask_injective (k.trans firstMask.symm),r false,r true⟩
end EFL13M33Three.QuadNine
