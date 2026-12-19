module
public import EFL13.M33Three.ExtraPaletteBook
@[expose] public section
namespace EFL13M33Three.ExtraPalette
open EFL13Geometry EFL13Completion EFL13RankSixCatalogue EFL13M33Stars Finset

/-- Two added triples with disjoint supports can reuse a colour. -/
theorem extend_proper {Q B E : Family} (lin : Linear Q) (contain : ∀ L ∈ Q, L ∉ E → L ∈ B)
    (base shade : Line → Fin 13)
    (proper : ∀ L ∈ B, ∀ T ∈ B, L ≠ T → (L ∩ T).Nonempty → base L ≠ base T)
    (avail : ∀ T ∈ E, Available B base T (shade T))
    (extra : ∀ L ∈ E, ∀ T ∈ E, L ≠ T → (L ∩ T).Nonempty → shade L ≠ shade T) :
    Colorable Q := by
  classical
  let c (L : ↥Q) := if L.val ∈ E then shade L.val else base L.val
  refine ⟨c,?_⟩
  intro L T ne meet
  have neq : L.val ≠ T.val := fun e => ne (Subtype.ext e)
  obtain ⟨p,hp,ht⟩ := meet
  have non : (L.val ∩ T.val).Nonempty := ⟨p,mem_inter.mpr ⟨hp,ht⟩⟩
  have one : (L.val ∩ T.val).card=1 := Nat.le_antisymm (lin _ L.property _ T.property neq) (card_pos.mpr non)
  by_cases lh : L.val ∈ E <;> by_cases th : T.val ∈ E
  · simpa [c,lh,th] using extra L.val lh T.val th neq non
  · have eq : (T.val ∩ L.val).card=1 := (congrArg card (inter_comm _ _)).trans one
    simpa [c,lh,th] using (avail L.val lh _ (contain _ T.property th) eq).symm
  · simpa [c,lh,th] using avail T.val th _ (contain _ L.property lh) one
  · simpa [c,lh,th] using proper _ (contain _ L.property lh) _ (contain _ T.property th) neq non

/-- Small certificates may omit candidates except for the actual additions. -/
theorem from_two_books (b e : List Entry) (ok : correct b=true) (ec : correct e=true)
    (sizes : ∀ L ∈ onBook b, 2≤L.card)
    (admit : ∀ r ∈ e, allowed b r.1 r.2 = true)
    {Q : Family} (lin : Linear Q) (contain : ∀ L ∈ Q, L ∉ onBook e → L ∈ onBook b) : Colorable Q := by
  classical
  obtain ⟨base,proper,lists⟩ := decode_book b ok sizes
  let pick (L : Line) (hl : L ∈ onBook e) := (row_mem hl).choose
  have spec (L : Line) (hl : L ∈ onBook e) : pick L hl ∈ e ∧ line (pick L hl).1=L := (row_mem hl).choose_spec
  let colour (L : Line) := if hl : L ∈ onBook e then (pick L hl).2 else 0
  apply extend_proper lin contain base colour proper
  · intro T ht
    have result := lists _ _ (admit _ (spec T ht).1)
    rw [(spec T ht).2] at result
    simpa [colour,ht] using result
  · intro L hl T ht ne non same
    have eq : (pick L hl).2=(pick T ht).2 := by simpa [colour,hl,ht] using same
    have v := List.all_eq_true.mp (List.all_eq_true.mp ec _ (spec L hl).1) _ (spec T ht).1
    simp only [Bool.or_eq_true,bne_iff_ne,beq_iff_eq] at v
    rcases v with (bad|id)|dis
    · exact bad eq
    · exact ne ((spec L hl).2.symm.trans ((congrArg line id).trans (spec T ht).2))
    · obtain ⟨x,hx⟩ := non
      obtain ⟨a,c⟩ := mem_inter.mp hx
      rw [← (spec L hl).2] at a
      rw [← (spec T ht).2] at c
      have bit := congrArg (fun w : Nat => w.testBit x.val) dis
      simp [Nat.testBit_and,mem_line.mp a,mem_line.mp c] at bit
end EFL13M33Three.ExtraPalette
