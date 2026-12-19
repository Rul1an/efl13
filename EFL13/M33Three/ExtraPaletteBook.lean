module
public import EFL13.M33Three.ExtraPalette
@[expose] public section
namespace EFL13M33Three.ExtraPalette
open EFL13Geometry EFL13Completion EFL13RankSixCatalogue EFL13M33Stars Finset

abbrev Entry := Nat × Fin 13
def onBook (b : List Entry) := decoded (b.map Prod.fst)
def correct (b : List Entry) := b.all (fun r => b.all (fun t =>
  r.2 != t.2 || r.1 == t.1 || r.1 &&& t.1 == 0))
def allowed (b : List Entry) (t : Nat) (k : Fin 13) :=
  b.all (fun r => r.2 != k || r.1 &&& t == 0 || r.1 &&& t == r.1)

theorem row_mem {b : List Entry} {L : Line} (hl : L ∈ onBook b) :
    ∃ r ∈ b, line r.1=L := by
  obtain ⟨m,hm,eq⟩ := mem_image.mp hl
  obtain ⟨r,hr,rfl⟩ := List.mem_map.mp (List.mem_toFinset.mp hm)
  exact ⟨r,hr,eq⟩

private theorem meets_bits {m n : Nat} (meet : (line m ∩ line n).Nonempty) : m &&& n ≠ 0 := by
  obtain ⟨x,hx⟩ := meet
  obtain ⟨a,b⟩ := mem_inter.mp hx
  intro eq
  have bit := congrArg (fun w : Nat => w.testBit x.val) eq
  simp [Nat.testBit_and,mem_line.mp a,mem_line.mp b] at bit

/-- One physical base colouring witnesses every list entry verified for this book. -/
theorem decode_book (b : List Entry) (ok : correct b=true)
    (size : ∀ L ∈ onBook b, 2 ≤ L.card) :
    ∃ base : Line → Fin 13,
      (∀ L ∈ onBook b, ∀ T ∈ onBook b, L ≠ T → (L ∩ T).Nonempty → base L ≠ base T) ∧
      ∀ t k, allowed b t k = true → Available (onBook b) base (line t) k := by
  classical
  let row (L : Line) (hl : L ∈ onBook b) := (row_mem hl).choose
  have spec (L : Line) (hl : L ∈ onBook b) : row L hl ∈ b ∧ line (row L hl).1=L := (row_mem hl).choose_spec
  let c (L : Line) := if hl : L ∈ onBook b then (row L hl).2 else 0
  refine ⟨c,?_,?_⟩
  · intro L hl M hm ne meet eq
    have same : (row L hl).2=(row M hm).2 := by simpa [c,hl,hm] using eq
    have val := List.all_eq_true.mp (List.all_eq_true.mp ok _ (spec _ hl).1) _ (spec _ hm).1
    simp only [Bool.or_eq_true, bne_iff_ne, beq_iff_eq] at val
    rcases val with (bad|id)|dis
    · exact bad same
    · exact ne ((spec _ hl).2.symm.trans ((congrArg line id).trans (spec _ hm).2))
    · exact meets_bits (by rwa [(spec _ hl).2,(spec _ hm).2]) dis
  · intro t k good L hl one same
    have eq : (row L hl).2=k := by simpa [c,hl] using same
    have val := List.all_eq_true.mp good _ (spec _ hl).1
    simp only [Bool.or_eq_true,bne_iff_ne,beq_iff_eq] at val
    rcases val with (bad|empty)|sub
    · exact bad eq
    · have h : (L ∩ line t).Nonempty := card_pos.mp (by omega)
      exact meets_bits (by rwa [(spec _ hl).2]) empty
    · have subset : L ⊆ line t := by
        intro x hx
        rw [← (spec _ hl).2] at hx
        have bit := congrArg (fun w : Nat => w.testBit x.val) sub
        simp [Nat.testBit_and,mem_line.mp hx] at bit
        exact mem_line.mpr bit
      rw [inter_eq_left.mpr subset] at one
      have := size L hl
      omega
end EFL13M33Three.ExtraPalette
