module
public import EFL13.F2Q0.CoverGeometry
public import Mathlib.Data.Finset.Max
@[expose] public section

namespace EFLF2Q0
open Finset EFL13Geometry

abbrev Coord := Fin 4
abbrev Ticket := Coord × Coord × Coord

def rowPt (i : Coord) : Fin 13 := ⟨1+i.val, by omega⟩
def colPt (i : Coord) : Fin 13 := ⟨5+i.val, by omega⟩
def symPt (i : Coord) : Fin 13 := ⟨9+i.val, by omega⟩

def ticketLine (p : Ticket) : EFL13Geometry.Line :=
  {rowPt p.1,colPt p.2.1,symPt p.2.2}

def ticketMask (p : Ticket) : Nat := EFLMask.mask (ticketLine p)

def Latin (S : Finset Ticket) : Prop :=
  ∀ p ∈ S, ∀ q ∈ S, p ≠ q →
    (p.1 = q.1 → p.2.1 ≠ q.2.1 ∧ p.2.2 ≠ q.2.2) ∧
    (p.2.1 = q.2.1 → p.2.2 ≠ q.2.2)

private theorem row_col_ne : ∀ i j : Coord, rowPt i ≠ colPt j := by decide +kernel
private theorem row_sym_ne : ∀ i j : Coord, rowPt i ≠ symPt j := by decide +kernel
private theorem col_sym_ne : ∀ i j : Coord, colPt i ≠ symPt j := by decide +kernel
private theorem row_inj : Function.Injective rowPt := by decide +kernel
private theorem col_inj : Function.Injective colPt := by decide +kernel
private theorem sym_inj : Function.Injective symPt := by decide +kernel

theorem ticketLine_inj : Function.Injective ticketLine := by
  intro p q eq
  have a : rowPt p.1 ∈ ticketLine q := eq ▸ mem_insert_self _ _
  have b : colPt p.2.1 ∈ ticketLine q := eq ▸ mem_insert_of_mem (mem_insert_self _ _)
  have c : symPt p.2.2 ∈ ticketLine q := eq ▸
    mem_insert_of_mem (mem_insert_of_mem (mem_singleton_self _))
  simp only [ticketLine,mem_insert,mem_singleton] at a b c
  have ar := (a.resolve_right (fun h => h.elim (row_col_ne _ _) (row_sym_ne _ _)))
  have bc := (b.resolve_left (fun h => row_col_ne _ _ h.symm)).resolve_right (col_sym_ne _ _)
  have cs := (c.resolve_left (fun h => row_sym_ne _ _ h.symm)).resolve_left
    (fun h => col_sym_ne _ _ h.symm)
  exact Prod.ext (row_inj ar) (Prod.ext (col_inj bc) (sym_inj cs))

theorem ticketMask_inj : Function.Injective ticketMask :=
  EFLMask.mask_injective.comp ticketLine_inj

theorem latin_of_mem {F : Nat → Prop} (lin : EFLTree.Linear 13 F) {S : Finset Ticket}
    (inside : ∀ p ∈ S, F (ticketMask p)) : Latin S := by
  intro p hp q hq ne
  have low := lin _ _ (inside p hp) (inside q hq) (fun e => ne (ticketMask_inj e))
  change EFLTree.overlap 13 (EFLMask.mask (ticketLine p)) (EFLMask.mask (ticketLine q)) ≤ 1 at low
  rw [EFLMask.overlap_mask] at low
  have a : p.1 = q.1 → rowPt p.1 ∈ ticketLine p ∩ ticketLine q := by
    intro e
    simp [ticketLine,e]
  have b : p.2.1 = q.2.1 → colPt p.2.1 ∈ ticketLine p ∩ ticketLine q := by
    intro e
    simp [ticketLine,e]
  have c : p.2.2 = q.2.2 → symPt p.2.2 ∈ ticketLine p ∩ ticketLine q := by
    intro e
    simp [ticketLine,e]
  have only {x y : Fin 13} (hx : x ∈ ticketLine p ∩ ticketLine q)
      (hy : y ∈ ticketLine p ∩ ticketLine q) (ne : x ≠ y) : False := by
    have le := card_le_card (insert_subset hx (singleton_subset_iff.mpr hy))
    rw [card_pair ne] at le
    omega
  exact ⟨fun h => ⟨fun k => only (a h) (b k) (row_col_ne _ _),
    fun k => only (a h) (c k) (row_sym_ne _ _)⟩,
    fun h k => only (b h) (c k) (col_sym_ne _ _)⟩

private def ticketUniverse : Finset Ticket :=
  univ.biUnion fun i => univ.biUnion fun j => univ.image fun k => (i,j,k)

private theorem allTickets (p : Ticket) : p ∈ ticketUniverse := by
  exact mem_biUnion.mpr ⟨p.1, mem_univ _, mem_biUnion.mpr ⟨p.2.1, mem_univ _,
    mem_image.mpr ⟨p.2.2, mem_univ _, rfl⟩⟩⟩

def MaximalLatin (S : Finset Ticket) : Prop :=
  Latin S ∧ ∀ p, p ∉ S → ¬ Latin (insert p S)

theorem maximal_extension {S : Finset Ticket} (hs : Latin S) :
    ∃ T : Finset Ticket, S ⊆ T ∧ MaximalLatin T := by
  classical
  let configs := ticketUniverse.powerset.filter (fun T => S ⊆ T ∧ Latin T)
  have ok : S ∈ configs := mem_filter.mpr ⟨mem_powerset.mpr (fun p _ => allTickets p),subset_refl _,hs⟩
  obtain ⟨T,ht,max⟩ := exists_max_image configs Finset.card ⟨S,ok⟩
  obtain ⟨sub,lat⟩ := (mem_filter.mp ht).2
  refine ⟨T,sub,lat,fun p pnot la => ?_⟩
  have other : insert p T ∈ configs := mem_filter.mpr ⟨mem_powerset.mpr (fun p _ => allTickets p),
    sub.trans (subset_insert _ _),la⟩
  have v := max (insert p T) other
  rw [card_insert_of_notMem pnot] at v
  omega

theorem maximal_for_family {F : Nat → Prop} (lin : EFLTree.Linear 13 F) :
    ∃ T : Finset Ticket, MaximalLatin T ∧ ∀ p, F (ticketMask p) → p ∈ T := by
  classical
  let S := ticketUniverse.filter (fun p => F (ticketMask p))
  have L : Latin S := latin_of_mem lin (fun _ m => (mem_filter.mp m).2)
  obtain ⟨T,sub,h⟩ := maximal_extension L
  exact ⟨T,h,fun p b => sub (mem_filter.mpr ⟨allTickets p,b⟩)⟩

end EFLF2Q0
