module
public import EFL13.M33Three.ExtraPaletteBook
public import EFL13.M33Three.TenTwoTerminal
@[expose] public section
namespace EFL13M33Three.ExtraPalette
open EFL13Geometry EFL13Completion EFL13RankSixCatalogue EFL13M33Stars Finset

structure Batch where
  base : List Entry
  additions : List Entry

def batchOK (core : List Nat) (b : Batch) :=
  correct b.base && (b.base.map Prod.fst).toFinset == (MaskCompletion.filled core).toFinset &&
  b.base.all (fun r => decide (2 ≤ (line r.1).card)) && b.additions.all (fun r => allowed b.base r.1 r.2)

theorem one_from_batch {core : List Nat} {b : Batch} (tested : batchOK core b = true)
    {r : Entry} (member : r ∈ b.additions) {Q : Family}
    (lin : Linear Q) (sz : ∀ L ∈ Q, 2 ≤ L.card) (inc : decoded core ⊆ Q)
    (long : ∀ L ∈ Q, 3 ≤ L.card → L ∈ decoded core ∪ {line r.1}) : Colorable Q := by
  simp only [batchOK,Bool.and_eq_true,beq_iff_eq] at tested
  obtain ⟨⟨⟨ok,same⟩,sizes⟩,add⟩ := tested
  have covers : onBook b.base=completion (decoded core) := by
    rw [← MaskCompletion.physical]
    exact congrArg (fun S : Finset Nat => S.image line) same
  obtain ⟨c,proper,lists⟩ := decode_book b.base ok (by
    intro L hl
    obtain ⟨v,hv,rfl⟩ := row_mem hl
    exact of_decide_eq_true (List.all_eq_true.mp sizes v hv))
  apply extend lin (B:=onBook b.base) (E:={line r.1})
    (fun L h e => covers ▸ retained lin sz inc long h e) c (fun _ => r.2) proper
  · intro T ht
    rw [mem_singleton.mp ht]
    exact lists _ _ (List.all_eq_true.mp add _ member)
  · intro x hx y hy _
    exact (mem_singleton.mp hx).trans (mem_singleton.mp hy).symm

def potential (core : List Nat) := TenTwo.lowMasks.filter
  (fun t => core.all (fun m => decide ((line t ∩ line m).card ≤ 1)))

theorem one_from_table {core : List Nat} (books : List Batch) (valid : books.all (batchOK core)=true)
    (cov : (potential core).toFinset ⊆ (books.flatMap (fun b => b.additions.map Prod.fst)).toFinset)
    {t : Nat} (ht : t ∈ potential core) {Q : Family} (lin : Linear Q)
    (sz : ∀ L ∈ Q, 2 ≤ L.card) (inc : decoded core ⊆ Q)
    (long : ∀ L ∈ Q, 3 ≤ L.card → L ∈ decoded core ∪ {line t}) : Colorable Q := by
  have h := List.mem_toFinset.mp (cov (List.mem_toFinset.mpr ht))
  obtain ⟨b,hb,hm⟩ := List.mem_flatMap.mp h
  obtain ⟨r,hr,rt⟩ := List.mem_map.mp hm
  exact one_from_batch (List.all_eq_true.mp valid _ hb) hr lin sz inc (rt ▸ long)
end EFL13M33Three.ExtraPalette
