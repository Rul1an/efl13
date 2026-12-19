module
public import EFL13.M33Three.OutsideIncidence
public import EFL13.M33Three.PairBranch
@[expose] public section

namespace EFL13M33Three.Outside
open EFL13Geometry EFL13Completion Finset

/-- Adding missing pairs preserves the actual set of triples and hence all triple degrees. -/
theorem tri_completion (Q : Family) : tri (completion Q) = tri Q := by
  ext L
  simp only [tri,mem_filter]
  constructor
  · rintro ⟨hl,sz⟩
    rcases mem_union.mp hl with old | new
    · exact ⟨old,sz⟩
    · have := (mem_missing.mp new).1
      omega
  · exact fun ⟨hl,sz⟩ => ⟨subset_completion Q hl,sz⟩

def unused (S : Family) (p : Fin 13) : Line :=
  (univ.erase p).filter fun x => ∀ A ∈ S, p ∈ A → x ∉ A

/-- Residual triples through p consume disjoint pairs of its unused neighbours. -/
theorem residual_degree {S Q : Family} (lin : Linear Q) (sub : S ⊆ Q) (p : Fin 13) :
    degree (Q \ S) p ≤ (unused S p).card / 2 := by
  let T := (tri (Q \ S)).filter (p ∈ ·)
  have parts {A} (h : A ∈ T) : A ∈ Q ∧ A ∉ S ∧ A.card = 3 ∧ p ∈ A := by
    obtain ⟨ht,hp⟩ := mem_filter.mp h
    obtain ⟨hd,hs⟩ := mem_filter.mp ht
    exact ⟨(mem_sdiff.mp hd).1,(mem_sdiff.mp hd).2,hs,hp⟩
  have two (A) (h : A ∈ T) : (A.erase p).card = 2 := by
    rw [card_erase_of_mem (parts h).2.2.2,(parts h).2.2.1]
  have dis (A) (ha : A ∈ T) (B) (hb : B ∈ T) (ne : A ≠ B) :=
    EFL13M33Three.punctured_disjoint lin p (parts ha).1 (parts hb).1
      (parts ha).2.2.2 (parts hb).2.2.2 ne
  have incl : T.biUnion (fun A => A.erase p) ⊆ unused S p := by
    intro x hx
    obtain ⟨A,ha,hx⟩ := mem_biUnion.mp hx
    have ne := (mem_erase.mp hx).1
    refine mem_filter.mpr ⟨mem_erase.mpr ⟨ne,mem_univ _⟩,?_⟩
    intro B hb hp hxb
    have dj := EFL13M33Three.punctured_disjoint lin p (parts ha).1 (sub hb)
      (parts ha).2.2.2 hp (fun eq => (parts ha).2.1 (eq ▸ hb))
    exact disjoint_left.mp dj hx (mem_erase.mpr ⟨ne,hxb⟩)
  have bound := card_le_card incl
  rw [card_biUnion dis, sum_congr rfl two, sum_const, smul_eq_mul] at bound
  change T.card ≤ _
  omega

theorem residual_bound {S Q : Family} (lin : Linear Q) (sub : S ⊆ Q) :
    3 * count (Q \ S) 3 ≤ ∑ p, (unused S p).card / 2 := by
  have total := incidence (Q \ S) univ
  have three (A) (ha : A ∈ tri (Q \ S)) : (univ ∩ A).card = 3 := by
    simpa only [univ_inter] using (mem_filter.mp ha).2
  rw [sum_congr rfl three, sum_const, smul_eq_mul] at total
  have bound := sum_le_sum (s := (univ : Line)) (fun p _ => residual_degree lin sub p)
  change 3 * (tri (Q \ S)).card ≤ _
  omega

end EFL13M33Three.Outside
