module
public import EFL13.M36.Seed
@[expose] public section

namespace EFLM36Star
open Finset EFL13Geometry EFL13M32Pairs EFLThreeFivesM25 LL EFLM34Overlap

def tagged (a : Edge) (x y : Fin 13) := (x == a.1 && y == a.2) || (x == a.2 && y == a.1)
def gainAt (tags : List Edge) (x y : Fin 13) := (tags.any (fun e => tagged e x y)).toNat

theorem gain_shared {F : Family} {c : EFL13Geometry.Line → Nat} {tags : List Edge}
    (chosen : ∀ a ∈ tags, Shared F c a.1 a.2) : sharedLower F c (gainAt tags) := by
  intro x y
  unfold gainAt
  cases h : tags.any (fun e => tagged e x y) with
  | false => exact Nat.zero_le _
  | true =>
    obtain ⟨e,mem,pos⟩ := List.any_eq_true.mp h
    obtain ⟨M,m,N,n,xm,yn,eq⟩ := chosen e mem
    have left : c M ∈ atColors F c e.1 := mem_image.mpr ⟨M,mem_thru.mpr ⟨m,xm⟩,rfl⟩
    have right : c M ∈ atColors F c e.2 := mem_image.mpr ⟨N,mem_thru.mpr ⟨n,yn⟩,eq.symm⟩
    simp only [tagged,Bool.or_eq_true,Bool.and_eq_true,beq_iff_eq] at pos
    change 0 < _
    apply card_pos.mpr
    rcases pos with ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩
    · exact ⟨_,mem_inter.mpr ⟨left,right⟩⟩
    · exact ⟨_,mem_inter.mpr ⟨right,left⟩⟩

theorem shared_plan {Q : Family} (g : EFLLeeg15.Lineair Q) (rk : ∀ L ∈ Q, L.card ≤ 3)
    {tags : List Edge} {c : EFL13Geometry.Line → Nat} (valid : Valid (T Q) c)
    (fib : PairFib (T Q) c) (use : ∀ a ∈ tags, Shared (T Q) c a.1 a.2)
    (xs : List (Fin 13)) (ok : rowsOK (P Q) (gainAt tags) ∅ xs = true) : EFL13Completion.Colorable Q := by
  apply rows_sound g rk _ xs (empty_subset _) (c := c) (by simpa using valid) fib _ ok
  simpa using gain_shared use

theorem one_plan {Q : Family} (g : EFLLeeg15.Lineair Q) (rk : ∀ L ∈ Q, L.card ≤ 3)
    (few : (T Q).card ≤ 21) (a : Edge) (ne : a.1 ≠ a.2) (e : line a ∈ P Q)
    (lo : 0 < (thru (T Q) a.1).card) (hi : 4 ≤ (thru (T Q) a.2).card)
    (xs : List (Fin 13)) (ok : rowsOK (P Q) (gainAt [a]) ∅ xs = true) : EFL13Completion.Colorable Q := by
  obtain ⟨c,v,p,_,s⟩ := one_seed g rk few ne e lo hi
  apply shared_plan g rk v p _ xs ok
  intro b mem
  obtain rfl := List.mem_singleton.mp mem
  exact s

theorem two_plan {Q : Family} (g : EFLLeeg15.Lineair Q) (rk : ∀ L ∈ Q, L.card ≤ 3)
    (few : (T Q).card ≤ 22) (a b : Edge) (na : a.1 ≠ a.2) (nb : b.1 ≠ b.2)
    (ea : line a ∈ P Q) (eb : line b ∈ P Q)
    (lo : 0 < (thru (T Q) a.1).card) (hi : 4 ≤ (thru (T Q) a.2).card)
    (lo' : 2 ≤ (thru (T Q) b.1).card) (hi' : 5 ≤ (thru (T Q) b.2).card)
    (xs : List (Fin 13)) (ok : rowsOK (P Q) (gainAt [a,b]) ∅ xs = true) : EFL13Completion.Colorable Q := by
  have tri (L) (l : L ∈ T Q) : L.card = 3 := le_antisymm (rk _ (mem_filter.mp l).1) (mem_filter.mp l).2
  obtain ⟨c,v,p,s,t⟩ := paired_overlaps (F := Q) ⟨g.size,g.linear,g.cover⟩ (filter_subset _ _) tri few
    na nb (mem_filter.mp ea).1 (mem_filter.mp eb).1 lo hi lo' hi'
  apply shared_plan g rk v p _ xs ok
  intro e mem
  simp only [List.mem_cons,List.not_mem_nil,or_false] at mem
  rcases mem with rfl | rfl
  · exact s
  · exact t
end EFLM36Star
