module
public import EFL13.M33Three.FifteenUnlinked
@[expose] public section
namespace EFL13M33Three.Outside
open EFL13Geometry Finset

abbrev fan (Q : Family) (p : Fin 13) := (tri Q).filter (p ∈ ·)

/-- Each of the three high points sees every one of the ten low points exactly once. -/
theorem fifteen_fan {Q : Family} (lin : Linear Q) (t : count Q 3 = 15)
    (absent : ¬ Linked Q 3) {p : Fin 13} (hp : p ∈ highPoints Q 3) :
    (fan Q p).card = 5 ∧
    (∀ L ∈ fan Q p, (L.erase p).card = 2 ∧ L.erase p ⊆ (highPoints Q 3)ᶜ) ∧
    (∀ L ∈ fan Q p, ∀ M ∈ fan Q p, L ≠ M → Disjoint (L.erase p) (M.erase p)) ∧
    (fan Q p).biUnion (fun L => L.erase p) = (highPoints Q 3)ᶜ := by
  let H := highPoints Q 3
  obtain ⟨hc,deg,_,every⟩ := fifteen_structure lin t absent
  have n : (fan Q p).card = 5 := deg p hp
  have span (L) (hl : L ∈ fan Q p) : (L.erase p).card = 2 ∧ L.erase p ⊆ Hᶜ := by
    obtain ⟨lt,pl⟩ := mem_filter.mp hl
    have alone : H ∩ L = {p} := by
      obtain ⟨x,e⟩ := card_eq_one.mp (every L lt)
      have xeq : p=x := mem_singleton.mp (e ▸ mem_inter.mpr ⟨hp,pl⟩)
      simpa only [xeq] using e
    refine ⟨by rw [card_erase_of_mem pl,(mem_filter.mp lt).2],?_⟩
    intro x hx
    apply mem_compl.mpr
    intro xh
    have mem : x ∈ H ∩ L := mem_inter.mpr ⟨xh,(mem_erase.mp hx).2⟩
    rw [alone,mem_singleton] at mem
    exact (mem_erase.mp hx).1 mem
  have dis (L) (l : L ∈ fan Q p) (M) (m : M ∈ fan Q p) (ne : L ≠ M) :
      Disjoint (L.erase p) (M.erase p) :=
    EFL13M33Three.punctured_disjoint lin p (mem_filter.mp (mem_filter.mp l).1).1
      (mem_filter.mp (mem_filter.mp m).1).1 (mem_filter.mp l).2 (mem_filter.mp m).2 ne
  refine ⟨n,span,dis,eq_of_subset_of_card_le ?_ ?_⟩
  · intro x hx
    obtain ⟨L,hl,xl⟩ := mem_biUnion.mp hx
    exact (span L hl).2 xl
  · rw [card_biUnion dis,sum_congr rfl (fun L h => (span L h).1),sum_const,smul_eq_mul,n,card_compl,hc]
    decide

theorem fifteen_hub_pair {Q : Family} (lin : Linear Q) (cov : Covers Q)
    (cap : ∀ L ∈ Q, L.card ≤ 3) (t : count Q 3 = 15) (absent : ¬ Linked Q 3)
    {p x : Fin 13} (hp : p ∈ highPoints Q 3) (ne : p ≠ x) :
    ({p,x} : Line) ∈ Q ↔ x ∈ highPoints Q 3 := by
  obtain ⟨_,span,_,full⟩ := fifteen_fan lin t absent hp
  rw [EFL13M33Three.forced_pair lin cov ne]
  constructor
  · intro no
    by_contra xlow
    have mem := mem_compl.mpr xlow
    rw [← full] at mem
    obtain ⟨L,hl,hx⟩ := mem_biUnion.mp mem
    obtain ⟨lt,pl⟩ := mem_filter.mp hl
    obtain ⟨l,sz⟩ := mem_filter.mp lt
    exact no ⟨L,l,pl,(mem_erase.mp hx).2,sz.ge⟩
  · rintro xh ⟨L,hl,pl,xl,big⟩
    have lt : L ∈ tri Q := mem_filter.mpr ⟨hl,Nat.le_antisymm (cap L hl) big⟩
    have outside := (span L (mem_filter.mpr ⟨lt,pl⟩)).2 (mem_erase.mpr ⟨ne.symm,xl⟩)
    exact mem_compl.mp outside xh

end EFL13M33Three.Outside
