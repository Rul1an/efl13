module
public import EFL13.M33Three.FiveExtraDonor

@[expose] public section
namespace EFL13M33Three.Vacancy
open Finset
variable {X U : Finset Point} {G : Board}

theorem protectedRow (eight : X.card = 8) (three : U.card = 3)
    (inside : ∀ z ∈ G, z.1 ∈ X) (small : ∀ x ∈ X, (fibre G x).card ≤ 4)
    (wide : ∀ x ∈ U, 2 ≤ (fibre G x).card) (p : Point)
    (many : (18 ≤ G.card ∧ 3 ≤ (fibre G p).card) ∨
      (15 ≤ G.card ∧ ∃ x ∈ X, 3 ≤ (fibre G x).card)) (guarded : Bool)
    (protect : guarded = true → 18 ≤ G.card) :
    ∃ A ⊆ G, TripleRow A ∧ (∀ x ∈ U, 2 ≤ (fibre (G \ A) x).card) ∧
      (guarded = true → 3 ≤ (fibre G p).card → 3 ≤ (fibre (G \ A) p).card) := by
  have pick := donorPick eight three inside small p many guarded protect
  obtain ⟨x,_,_,gx,dx,tx⟩ := pick ∅ (by simp)
  obtain ⟨y,_,ny,gy,dy,ty⟩ := pick {x} (by simp)
  simp only [mem_singleton] at ny
  obtain ⟨z,_,nz,gz,dz,tz⟩ := pick {x,y} (by rw [card_pair (Ne.symm ny)])
  simp only [mem_insert,mem_singleton,not_or] at nz
  rw [card_pair (Ne.symm ny)] at dz
  rw [card_singleton] at dy
  rw [card_empty] at dx
  obtain ⟨c,hc⟩ := card_pos.mp (by omega : 0 < (fibre G z).card)
  obtain ⟨b,hb,bc⟩ := freshShade (fibre G y) {c} (by rw [card_singleton];omega)
  simp only [mem_singleton] at bc
  obtain ⟨a,ha,na⟩ := freshShade (fibre G x) {b,c} (by rw [card_pair bc];omega)
  simp only [mem_insert,mem_singleton,not_or] at na
  let A : Board := {(x,a),(y,b),(z,c)}
  have sub : A ⊆ G := insert_subset_iff.mpr ⟨(mem_filter.mp ha).2,
    insert_subset_iff.mpr ⟨(mem_filter.mp hb).2,singleton_subset_iff.mpr (mem_filter.mp hc).2⟩⟩
  have ok : TripleRow A := by
    constructor
    · simp [A,(Ne.symm ny),(Ne.symm nz.1),(Ne.symm nz.2)]
    · intro p hp q hq eq
      change p ∈ A at hp
      change q ∈ A at hq
      simp only [A,mem_insert,mem_singleton] at hp hq
      rcases hp with rfl|rfl|rfl <;> rcases hq with rfl|rfl|rfl <;>
        first | rfl | grind
    · intro p hp q hq eq
      change p ∈ A at hp
      change q ∈ A at hq
      simp only [A,mem_insert,mem_singleton] at hp hq
      rcases hp with rfl|rfl|rfl <;> rcases hq with rfl|rfl|rfl <;>
        first | rfl | grind
  have keepOne (u : Point) (k : ℕ) (start : k ≤ (fibre G u).card)
      (enough : ∀ v, (u,v) ∈ A → k+1 ≤ (fibre G u).card) :
      k ≤ (fibre (G \ A) u).card := by
    by_cases used : ∃ v, (u,v) ∈ A
    · obtain ⟨v,hv⟩ := used
      have le := enough v hv
      have keep : (fibre G u).erase v ⊆ fibre (G \ A) u := by
        intro w hw
        obtain ⟨ne,m⟩ := mem_erase.mp hw
        exact mem_filter.mpr ⟨mem_univ _,mem_sdiff.mpr ⟨(mem_filter.mp m).2,
          fun hw => ne (Prod.mk.inj (ok.pts hw hv rfl)).2⟩⟩
      exact (le_trans (by omega : k ≤ (fibre G u).card - 1) pred_card_le_card_erase).trans
        (card_le_card keep)
    apply start.trans
    apply card_le_card
    intro w hw
    exact mem_filter.mpr ⟨mem_univ _,mem_sdiff.mpr ⟨(mem_filter.mp hw).2,
      fun h => used ⟨w,h⟩⟩⟩
  refine ⟨A,sub,ok,?_,?_⟩
  · intro u hu
    apply keepOne u _ (wide u hu)
    intro v hv
    simp only [A,mem_insert,mem_singleton,Prod.mk.injEq] at hv
    rcases hv with ⟨rfl,_⟩|⟨rfl,_⟩|⟨rfl,_⟩
    · exact tx hu
    · exact ty hu
    · exact tz hu
  · intro g start
    apply keepOne p _ start
    intro v hv
    simp only [A,mem_insert,mem_singleton,Prod.mk.injEq] at hv
    rcases hv with ⟨e,_⟩|⟨e,_⟩|⟨e,_⟩
    · exact gx g e.symm
    · exact gy g e.symm
    · exact gz g e.symm

end EFL13M33Three.Vacancy
