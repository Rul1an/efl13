module
public import EFL13.F2Q0.CoverLatin
public import EFL13.Outer.OuterBits
public import EFL13.F2Q0.Data00
@[expose] public section

namespace EFLF2Q0
open Finset EFL13Geometry

def anchorMasks (apart : Bool) : List Nat := [firstMask,secondMask apart]

def rawCandidates (apart : Bool) : List Nat :=
  anchorMasks apart ++ EFLOuter.gen (anchorMasks apart) 13 2 8191 ++
    EFLOuter.gen (anchorMasks apart) 13 3 8191

private theorem anchors_bound : ∀ apart : Bool, ∀ n ∈ anchorMasks apart, n < 8192 := by
  decide +kernel

theorem base_to_raw {apart : Bool} {a : Nat} (h : BaseDomain apart a) :
    a ∈ rawCandidates apart := by
  rcases h with f | f | ⟨bound,length,oa,ob⟩
  · simp [rawCandidates,anchorMasks,f]
  · simp [rawCandidates,anchorMasks,f]
  · let D := EFLMask.decode 13 a
    have dmask : EFLMask.mask D = a := EFLMask.mask_decode (by exact bound)
    have dsize : D.card = 2 ∨ D.card = 3 := by
      rw [← dmask,EFLMask.overlap_mask,inter_self] at length
      exact length
    have g (k : Nat) (len : D.card = k) : a ∈ EFLOuter.gen (anchorMasks apart) 13 k 8191 := by
      have c := EFLOuter.gen_complete (anchorMasks apart) 13 k 8191 (D.map Fin.valEmbedding) le_rfl
        (fun x hx => by obtain ⟨y,_,rfl⟩ := mem_map.mp hx; exact y.isLt)
        (by rw [card_map,len])
        (fun x hx => by obtain ⟨y,_,rfl⟩ := mem_map.mp hx; exact EFLOuter.testBit_full y.isLt)
        (by
          intro x hx y hy ne
          apply Bool.eq_false_iff.mpr
          intro bit
          obtain ⟨r,rr,rx,ry⟩ := (EFLOuter.testBit_adj _ _ _).mp bit
          obtain ⟨u,ud,rfl⟩ := mem_map.mp hx
          obtain ⟨v,vd,rfl⟩ := mem_map.mp hy
          let K := EFLMask.decode 13 r
          have ku : u ∈ K := mem_filter.mpr ⟨mem_univ _,rx⟩
          have kv : v ∈ K := mem_filter.mpr ⟨mem_univ _,ry⟩
          have km : EFLMask.mask K = r := EFLMask.mask_decode (by exact anchors_bound apart r rr)
          have o : EFLTree.overlap 13 a r ≤ 1 := by
            simp only [anchorMasks,List.mem_cons,List.mem_nil_iff,or_false] at rr
            rcases rr with rfl | rfl
            · exact oa
            · exact ob
          rw [← dmask,← km,EFLMask.overlap_mask] at o
          have sub : ({u,v} : EFL13Geometry.Line) ⊆ D ∩ K :=
            insert_subset (mem_inter.mpr ⟨ud,ku⟩)
              (singleton_subset_iff.mpr (mem_inter.mpr ⟨vd,kv⟩))
          have two := card_le_card sub
          rw [card_pair (fun e => ne (congrArg Fin.val e))] at two
          omega)
      have eq : (∑ x ∈ D.map Fin.valEmbedding, 2^x) = a := by
        rw [sum_map,← dmask]
        rfl
      rwa [eq] at c
    rcases dsize with d | d
    · exact List.mem_append_left _ (List.mem_append_right _ (g 2 d))
    · exact List.mem_append_right _ (g 3 d)

private theorem active00_checked : (rawCandidates true).toFinset = active00.toFinset := by
  decide +kernel

theorem disjoint_row {F : Nat → Prop} (base : ∀ a, F a → BaseDomain true a) :
    ∀ a, F a → a ∈ active00 := by
  intro a ha
  have b := List.mem_toFinset.mpr (base_to_raw (base a ha))
  rw [active00_checked] at b
  exact List.mem_toFinset.mp b

def ticketIncluded (layers : List Nat) (p : Ticket) : Bool :=
  ((layers[p.2.2.val]?).getD 0).testBit (4*p.1.val+p.2.1.val)

def numberedTicket (p : Fin 64) : Ticket :=
  (⟨p.val/16,by omega⟩,⟨p.val/4%4,by omega⟩,⟨p.val%4,by omega⟩)

def ticketNumber (p : Ticket) : Fin 64 :=
  ⟨16*p.1.val + 4*p.2.1.val + p.2.2.val,by omega⟩

private theorem numbered_ticket : ∀ p : Ticket, numberedTicket (ticketNumber p) = p := by
  have check : ∀ i j k : Fin 4, numberedTicket (ticketNumber (i,j,k)) = (i,j,k) := by
    decide +kernel
  exact fun p => check p.1 p.2.1 p.2.2

def allTickets : List Ticket := List.ofFn numberedTicket

theorem mem_allTickets (p : Ticket) : p ∈ allTickets := by
  exact List.mem_ofFn.mpr ⟨ticketNumber p,numbered_ticket p⟩

def ticketMasks : List Nat := allTickets.map ticketMask

def fixedIntersect : List Nat :=
  (rawCandidates false).filter (fun a => !(ticketMasks.contains a))

def selectedMasks (layers : List Nat) : List Nat :=
  fixedIntersect ++ (allTickets.filter (ticketIncluded layers)).map ticketMask

theorem selected_row {F : Nat → Prop} {layers : List Nat}
    (base : ∀ a, F a → BaseDomain false a)
    (tickets : ∀ p, F (ticketMask p) → ticketIncluded layers p = true) :
    ∀ a, F a → a ∈ selectedMasks layers := by
  intro a ha
  by_cases trans : ∃ p, ticketMask p = a
  · obtain ⟨p,rfl⟩ := trans
    exact List.mem_append_right _ (List.mem_map.mpr ⟨p,
      List.mem_filter.mpr ⟨mem_allTickets p,tickets p ha⟩,rfl⟩)
  · apply List.mem_append_left
    apply List.mem_filter.mpr
    refine ⟨base_to_raw (base a ha),?_⟩
    have empty : ¬ a ∈ ticketMasks := fun h =>
      trans (by obtain ⟨p,_,e⟩ := List.mem_map.mp h; exact ⟨p,e⟩)
    simp [List.contains_eq_mem,empty]

end EFLF2Q0
