module
public import EFL13.Outer8.Encode
public import EFL13.Outer8.FiveCover
@[expose] public section
namespace EFLOuter8
open Finset EFLMask EFLRestColours LL EFL13Rank5
def extDegree (s : List Nat) (x : Pt) := ((sys s).filter (x ∈ ·)).card

theorem raw_degree (s : List Nat) (bound : ∀ m ∈ s, m < 256) (key : Nat → Fin 6)
    (F : Finset LL.Line) (eq : F = rawFamily (lineMasks s (pack s key))) (g : LL.Space F) (x : Pt) :
    d F base (outPoint x) ≤ extDegree s x := by
  let A := thru (Anc F base) (outPoint x)
  let O := thru (Out F base) (outPoint x)
  have dis : Disjoint A O := anc_disjoint_out.mono (filter_subset _ _) (filter_subset _ _)
  have split {M : LL.Line} (h : M ∈ A ∪ O) : M ∈ F ∧ outPoint x ∈ M ∧ 2 ≤ (cut outPoint M).card := by
    have cardeq : (cut outPoint M).card = (M \ base).card := by rw [← cuts,card_map]
    rcases mem_union.mp h with a | o
    · obtain ⟨anc,xm⟩ := mem_thru.mp a
      obtain ⟨mf,_,_,two⟩ := mem_filter.mp anc
      exact ⟨mf,xm,cardeq ▸ two⟩
    · obtain ⟨out,xm⟩ := mem_thru.mp o
      obtain ⟨mf,n⟩ := mem_filter.mp out
      rw [sdiff_eq_left.mpr n] at cardeq
      exact ⟨mf,xm,cardeq ▸ g.size M mf⟩
  have cmp : (A ∪ O).card ≤ ((sys s).filter (x ∈ ·)).card := by
    apply LL.countVia _ _ (fun M b => cut outPoint M = b)
    · intro M m
      obtain ⟨mf,xm,two⟩ := split m
      have cs := (raw_cases s bound key M).mp (eq ▸ mf)
      have proj : cut outPoint M ∈ sys s := by
        rcases cs with rfl | ⟨l,h,rfl⟩ | ⟨a,y,_,rfl⟩
        · rw [show cut outPoint base = ∅ by decide +kernel] at two;simp at two
        · rw [cut_lifted];exact List.mem_toFinset.mpr (List.mem_map.mpr ⟨l,h,rfl⟩)
        · rw [cut_cross] at two;omega
      exact ⟨_,mem_filter.mpr ⟨proj,(mem_cut ..).mpr xm⟩,rfl⟩
    · intro M m N n b _ a c
      obtain ⟨mf,_,two⟩ := split m
      exact unique_fibre g mf (split n).1 two Subset.rfl (a.trans c.symm).subset
  rw [card_union_of_disjoint dis] at cmp
  exact cmp

def fixedLines (ms : List Nat) := (ms.map top).toFinset
theorem from_masks {s : List Nat} (bound : ∀ m ∈ s, m < 256) (key : Nat → Fin 6)
    {F : Finset LL.Line} (eq : F = rawFamily (lineMasks s (pack s key))) (g : LL.Space F) (bf : base ∈ F)
    (short : ∀ M ∈ F, M ≠ base → M.card ≤ 4) (owner : Owner F s key) (ms : List Nat)
    (known : ∀ m ∈ ms, m ∈ s ∧ key m = 0)
    (matchR : ∀ M ∈ fixedLines ms, ∀ N ∈ fixedLines ms, M ≠ N → Disjoint M N)
    (deg : ∀ x, extDegree s x ≤ 5)
    (cover : ∀ x, extDegree s x = 5 → outPoint x ∈ EFLA5.covM (fixedLines ms)) : EFL13Completion.Colorable F := by
  have atOut (z : LL.P) (hz : z ∉ base) : ∃ x, outPoint x = z := by simpa [partition] using hz
  refine EFLOuterFive.degree_five_cover g bf (by decide +kernel) short ?_ ?_ matchR ?_
  · intro z hz
    obtain ⟨x,rfl⟩ := atOut z hz
    exact (raw_degree s bound key F eq g x).trans (deg x)
  ·
    intro M m
    obtain ⟨l,h,rfl⟩ := List.mem_map.mp (List.mem_toFinset.mp m)
    obtain ⟨hs,zero⟩ := known l h
    have mem := (owner l hs).1
    rw [zero,lifted,small_empty,union_empty] at mem
    exact mem_filter.mpr ⟨mem,top_out _⟩
  ·
    intro z hz dz
    obtain ⟨x,rfl⟩ := atOut z hz
    have le := raw_degree s bound key F eq g x
    exact cover x (by have := deg x;omega)
end EFLOuter8
