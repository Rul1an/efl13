module
public import EFL13.M33Three.ShortWalkSeven
@[expose] public section

namespace EFL13M33Three.Outside.Regular.Core14
open EFL13Geometry EFL13Completion EFLFan Finset

/-- Distinct lines through x use disjoint parts of a set K avoiding x. -/
private theorem boundHits {S : Family} (lin : Linear S) (x : Fin 13)
    (K : Line) (avoid : x ∉ K) (k : ℕ)
    (many : ∀ M ∈ atPt S x, k ≤ (M ∩ K).card) :
    (atPt S x).card * k ≤ K.card := by
  have dis (M) (m : M ∈ atPt S x) (N) (n : N ∈ atPt S x) (ne : M ≠ N) :
      Disjoint (M ∩ K) (N ∩ K) := by
    obtain ⟨sm,xm⟩ := mem_filter.mp m
    obtain ⟨sn,xn⟩ := mem_filter.mp n
    apply disjoint_left.mpr
    intro y ym yn
    have eq := card_le_one.mp (lin M sm N sn ne)
      y (mem_inter.mpr ⟨(mem_inter.mp ym).1,(mem_inter.mp yn).1⟩)
      x (mem_inter.mpr ⟨xm,xn⟩)
    exact avoid (eq ▸ (mem_inter.mp ym).2)
  have sub : (atPt S x).biUnion (fun M => M ∩ K) ⊆ K := by
    intro y h
    obtain ⟨M,_,ym⟩ := mem_biUnion.mp h
    exact (mem_inter.mp ym).2
  have size := card_le_card sub
  rw [card_biUnion dis] at size
  simpa only [sum_const,smul_eq_mul] using (sum_le_sum many).trans size

theorem localShape (S : Family) (H : Line) (lin : Linear S)
    (sz : ∀ M ∈ S, M.card = 3) (non : S.Nonempty)
    (large : ∀ M ∈ S, 10 ≤ ∑ p ∈ M, (atPt S p).card)
    (high : ∀ p, p ∈ H ↔ 4 ≤ (atPt S p).card)
    (le : H.card ≤ 3) (cap : ∀ p ∈ H, (atPt S p).card + H.card ≤ 7) :
    H.card = 3 ∧ ∀ p, p ∉ H → (atPt S p).card = 0 ∨ (atPt S p).card = 3 := by
  have meets (M) (m : M ∈ S) : (M ∩ H).Nonempty := by
    by_contra no
    have small (p) (pm : p ∈ M) : (atPt S p).card ≤ 3 := by
      have low : p ∉ H := fun ph => no ⟨p,mem_inter.mpr ⟨pm,ph⟩⟩
      have := mt (high p).mpr low
      omega
    have h := (large M m).trans (sum_le_sum small)
    rw [sum_const,smul_eq_mul,sz M m] at h
    omega
  have bound (p) (lo : p ∉ H) : (atPt S p).card ≤ H.card := by
    simpa only [mul_one] using boundHits lin p H lo 1
      (fun M m => card_pos.mpr (meets M (mem_filter.mp m).1))
  -- A line with a single high point saturates both low degrees.
  have single (M) (m : M ∈ S) (one : (M ∩ H).card ≤ 1) :
      H.card = 3 ∧ ∀ p ∈ M, p ∉ H → (atPt S p).card = 3 := by
    obtain ⟨x,hx⟩ := meets M m
    obtain ⟨xm,xh⟩ := mem_inter.mp hx
    have low (p) (pm : p ∈ M.erase x) : (atPt S p).card ≤ H.card :=
      bound p (fun ph => (mem_erase.mp pm).1
        (card_le_one.mp one p (mem_inter.mpr ⟨(mem_erase.mp pm).2,ph⟩) x hx))
    obtain ⟨y,z,ne,pair⟩ := card_eq_two.mp
      (show (M.erase x).card = 2 by rw [card_erase_of_mem xm,sz M m])
    have by' := low y (by simp [pair])
    have bz := low z (by simp [pair])
    have bx := cap x xh
    have room := large M m
    rw [← add_sum_erase _ _ xm,pair,sum_insert (by simp [ne]),sum_singleton] at room
    refine ⟨by omega,?_⟩
    intro p pm ph
    have inPair : p ∈ M.erase x := mem_erase.mpr ⟨fun e => ph (e.symm ▸ xh),pm⟩
    rw [pair,mem_insert,mem_singleton] at inPair
    rcases inPair with rfl | rfl <;> omega
  have three : H.card = 3 := by
    obtain ⟨M,m⟩ := non
    obtain ⟨x,hx⟩ := meets M m
    have xh := (mem_inter.mp hx).2
    have heavy := (high x).mp xh
    by_contra ne
    have crowded (N) (n : N ∈ atPt S x) : 1 ≤ (N ∩ H.erase x).card := by
      have many : 1 < (N ∩ H).card := not_le.mp fun one =>
        ne (single N (mem_filter.mp n).1 one).1
      have split : N ∩ H.erase x = (N ∩ H).erase x := by
        ext p
        simp only [mem_inter,mem_erase]
        tauto
      rw [split,card_erase_of_mem (mem_inter.mpr ⟨(mem_filter.mp n).2,xh⟩)]
      omega
    have h := boundHits lin x (H.erase x) (notMem_erase _ _) 1 crowded
    rw [card_erase_of_mem xh] at h
    omega
  refine ⟨three,?_⟩
  intro p lo
  by_cases zero : (atPt S p).card = 0
  · exact Or.inl zero
  right
  have floor : 2 ≤ (atPt S p).card := by
    obtain ⟨M,m⟩ := card_pos.mp (Nat.pos_of_ne_zero zero)
    obtain ⟨sm,pm⟩ := mem_filter.mp m
    have max4 (x) (_ : x ∈ M.erase p) : (atPt S x).card ≤ 4 := by
      by_cases h : x ∈ H
      · have := cap x h
        omega
      exact (bound x h).trans (by omega)
    have h := large M sm
    rw [← add_sum_erase _ _ pm] at h
    have b := sum_le_sum max4
    rw [sum_const,smul_eq_mul,card_erase_of_mem pm,sz M sm] at b
    omega
  by_contra ne
  have many (M) (m : M ∈ atPt S p) : 2 ≤ (M ∩ H).card := by
    by_contra! h
    obtain ⟨sm,pm⟩ := mem_filter.mp m
    exact ne ((single M sm (by omega)).2 p pm lo)
  have := boundHits lin p H lo 2 many
  omega

end EFL13M33Three.Outside.Regular.Core14
