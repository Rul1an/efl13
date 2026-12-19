module
public import EFL13.M30Two.Reserve
@[expose] public section
namespace EFLM30Two.Placement
open Finset EFL13Geometry EFLThreeFivesM25 EFLMixedPairs EFLRestColours EFLMask EFLM30Two.Reserve
def xor (a b : Line) := (a \ b) ∪ (b \ a)
def other (E : Family) (u : Nat) := xor (decode 13 u) (oddSites E)
def clean (es : List Nat) (u : Line) := es.all (fun e => !decide (decode 13 e ⊆ u))
def quadMasks := (List.finRange 13).flatMap (fun a => (List.finRange 13).flatMap (fun b =>
  if a < b then (List.finRange 13).flatMap (fun c => if b < c then
    ((List.finRange 13).filter (fun d => decide (c<d))).map (fun d =>
      mask ({a,b,c,d} : Line)) else []) else []))
private theorem quad_cover : ∀ i : Fin 8192, (decode 13 i).card = 4 → i.val ∈ quadMasks := by
  intro i sz
  obtain ⟨a,b,c,d,ab,ac,ad,bc,bd,cd,eq⟩ := card_eq_four.mp sz
  have sorted : ∃ w x y z : Fin 13, w < x ∧ x < y ∧ y < z ∧ ({a,b,c,d} : Line) = {w,x,y,z} := by
    let order := (decode 13 i).sort
    have len : order.length=4 := by simpa [order] using sz
    have decomp (ls : List (Fin 13)) (h : ls.length = 4) : ∃ w x y z, ls = [w,x,y,z] := by
      cases ls with
      | nil => simp at h
      | cons w t =>
        cases t with
        | nil => simp at h
        | cons x t =>
          cases t with
          | nil => simp at h
          | cons y t =>
            cases t with
            | nil => simp at h
            | cons z t =>
              cases t with
              | nil => exact ⟨w,x,y,z,rfl⟩
              | cons k ks => simp at h
    obtain ⟨w,x,y,z,list⟩ := decomp order len
    have sort := (decode 13 i).sortedLT_sort.pairwise
    change order.Pairwise (· < ·) at sort
    rw [list] at sort
    simp only [List.pairwise_cons,List.mem_cons,List.not_mem_nil,false_implies,
      forall_const] at sort
    refine ⟨w,x,y,z,?_,?_,?_,?_⟩
    · tauto
    · tauto
    · tauto
    · rw [← eq,← Finset.sort_toFinset (decode 13 i) (· ≤ ·)]
      change order.toFinset = _
      simp [list]
  obtain ⟨w,x,y,z,wx,xy,yz,line⟩ := sorted
  unfold quadMasks
  apply List.mem_flatMap.mpr
  refine ⟨w,List.mem_finRange _,List.mem_flatMap.mpr ⟨x,List.mem_finRange _,?_⟩⟩
  rw [ite_eq_left wx]
  apply List.mem_flatMap.mpr
  refine ⟨y,List.mem_finRange _,?_⟩
  rw [ite_eq_left xy]
  exact List.mem_map.mpr ⟨z,List.mem_filter.mpr ⟨List.mem_finRange _,decide_eq_true yz⟩,by rw [← line,← eq,mask_decode i.isLt]⟩

def good (es : List Nat) (u : Nat) :=
  let v := other (rawFamily es) u
  decide (v.card = 4) && decide (u < mask v) && clean es (decode 13 u) && clean es v
def available (es : List Nat) := (quadMasks.filter (good es)).map (fun u =>
  es ++ [u,mask (other (rawFamily es) u)])

theorem complete {Q : Family} (g : EFLLeeg15.Lineair Q) (cap : ∀ L ∈ Q, L.card ≤ 4)
    {es : List Nat} (de : pairs Q = rawFamily es) (two : count Q 4 = 2) :
    ∃ k ∈ available es, Q.filter (fun L => L.card ≠ 3) = rawFamily k := by
  obtain ⟨A,B,diff,eq⟩ := card_eq_two.mp two
  have choose : ∃ U V : Line, mask U < mask V ∧ U ≠ V ∧ EFLM30Two.cuts Q = {U,V} := by
    rcases lt_or_gt_of_ne (mask_injective.ne diff) with h | h
    · exact ⟨A,B,h,diff,eq⟩
    · exact ⟨B,A,h,diff.symm,eq.trans (pair_comm ..)⟩
  obtain ⟨U,V,lt,ne,qs⟩ := choose
  have uq : U ∈ EFLM30Two.cuts Q := qs ▸ mem_insert_self _ _
  have vq : V ∈ EFLM30Two.cuts Q := qs ▸ mem_insert_of_mem (mem_singleton_self _)
  have su : U.card=4 := (mem_filter.mp uq).2
  have sv : V.card=4 := (mem_filter.mp vq).2
  have o := EFLM30Two.quad_symmetric_diff g cap ne qs
  have oth : other (rawFamily es) (mask U) = V := by
    unfold other xor
    rw [← de,decode_mask,o]
    ext x;by_cases u : x ∈ U <;> by_cases v : x ∈ V <;> simp [u,v]
  have no (Z : Line) (z : Z ∈ EFLM30Two.cuts Q) : clean es Z = true := by
    apply List.all_eq_true.mpr
    intro m hm
    have e : decode 13 m ∈ pairs Q := de ▸ EFLM30Two.mem_raw.mpr ⟨m,hm,rfl⟩
    obtain ⟨eq',sz⟩ := mem_filter.mp e
    have four := (mem_filter.mp z).2
    have ne' : decode 13 m ≠ Z := by intro h;rw [h] at sz;omega
    have bound := g.linear _ eq' _ (mem_filter.mp z).1 ne'
    simp only [Bool.not_eq_true',decide_eq_false_iff_not]
    intro sub
    rw [inter_eq_left.mpr sub,sz] at bound;omega
  refine ⟨es++[mask U,mask V],List.mem_map.mpr ⟨mask U,List.mem_filter.mpr ⟨?_,?_⟩,by rw [oth]⟩,?_⟩
  · apply quad_cover ⟨mask U,mask_lt U⟩
    simpa using su
  · simp [good,oth,decode_mask,sv,lt,no U uq,no V vq]
  · have combined : Q.filter (fun L => L.card ≠ 3) = pairs Q ∪ EFLM30Two.cuts Q := by
      ext L
      simp only [pairs,EFLM30Two.cuts,mem_filter,mem_union]
      constructor
      · rintro ⟨l,n⟩
        have := g.size L l;have := cap L l;rcases (by omega : L.card=2 ∨ L.card=4) with h|h
        · exact .inl ⟨l,h⟩
        · exact .inr ⟨l,h⟩
      · rintro (⟨l,h⟩|⟨l,h⟩) <;> exact ⟨l,by omega⟩
    rw [combined,de,qs]
    simp [rawFamily]
end EFLM30Two.Placement
