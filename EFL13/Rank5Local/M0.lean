module
public import Mathlib.Data.Finset.Card
public import Mathlib.Algebra.BigOperators.Group.Finset.Basic
public import Mathlib.Tactic
@[expose] public section

namespace EFLRank5Local
open Finset
open scoped BigOperators

variable {X : Type*} [Fintype X] [DecidableEq X]

/-- The pencil of extended-space lines at an exterior point. -/
def m0Pencil (S : Finset (Finset X)) (x : X) : Finset (Finset X) :=
  S.filter (x ∈ ·)

/-- The matching and the two bounds used by the M0 candidate filter. -/
structure M0Valid (S : Finset (Finset X)) (anc : Finset X → Option (Fin 5))
    (u v : X) (base : Finset X) (M : Finset (Finset X)) : Prop where
  subset : M ⊆ S
  free : ∀ L ∈ M, anc L = none
  matching : (M : Set (Finset X)).PairwiseDisjoint id
  shape : M = {base} ∨ (M.card ≤ 2 ∧
    ∀ L ∈ M, (u ∈ L ∧ v ∉ L) ∨ (v ∈ L ∧ u ∉ L))
  cap_u : ((m0Pencil S u).erase base \ M).card ≤ if base ∈ M then 6 else 5
  cap_v : ((m0Pencil S v).erase base \ M).card ≤ if base ∈ M then 6 else 5

omit [Fintype X] in
private theorem eq_of_two {S : Finset (Finset X)}
    (lin : ∀ L ∈ S, ∀ K ∈ S, L ≠ K → (L ∩ K).card ≤ 1)
    {L K : Finset X} (hL : L ∈ S) (hK : K ∈ S) {z y : X} (zy : z ≠ y)
    (zL : z ∈ L) (yL : y ∈ L) (zK : z ∈ K) (yK : y ∈ K) : L = K := by
  by_contra ne
  have sub : ({z,y} : Finset X) ⊆ L ∩ K := by
    simp [insert_subset_iff, zL,yL,zK,yK]
  have two := card_le_card sub
  rw [card_pair zy] at two
  have := lin L hL K hK ne
  omega

private theorem degree_and_pair {S : Finset (Finset X)}
    (eight : Fintype.card X = 8)
    (size : ∀ L ∈ S, 2 ≤ L.card)
    (lin : ∀ L ∈ S, ∀ K ∈ S, L ≠ K → (L ∩ K).card ≤ 1)
    (z : X) :
    (m0Pencil S z).card ≤ 7 ∧
      ((m0Pencil S z).card = 7 → ∀ L ∈ m0Pencil S z, L.card = 2) := by
  let P := m0Pencil S z
  have parts : (P : Set (Finset X)).PairwiseDisjoint (fun L => L.erase z) := by
    intro L hL K hK ne
    obtain ⟨lS,zL⟩ := mem_filter.mp (mem_coe.mp hL)
    obtain ⟨kS,zK⟩ := mem_filter.mp (mem_coe.mp hK)
    refine disjoint_left.mpr ?_
    intro y yl yk
    obtain ⟨yz,yL⟩ := mem_erase.mp yl
    exact ne (eq_of_two lin lS kS yz.symm zL yL zK (mem_of_mem_erase yk))
  have sub : P.biUnion (fun L => L.erase z) ⊆ (univ : Finset X).erase z := by
    intro y hy
    obtain ⟨L,_,h⟩ := mem_biUnion.mp hy
    exact mem_erase.mpr ⟨(mem_erase.mp h).1,mem_univ _⟩
  have bound := card_le_card sub
  rw [card_biUnion parts, card_erase_of_mem (mem_univ z), card_univ, eight] at bound
  have each (L) (hL : L ∈ P) : 1 ≤ (L.erase z).card := by
    obtain ⟨lS,zL⟩ := mem_filter.mp hL
    rw [card_erase_of_mem zL]
    have := size L lS
    omega
  have lower := sum_le_sum each
  simp at lower
  have bP : P.card ≤ 7 := by omega
  refine ⟨bP, fun eq L hL => ?_⟩
  change P.card = 7 at eq
  have off : (P.erase L).card ≤ ∑ K ∈ P.erase L, (K.erase z).card := by
    have := sum_le_sum (s := P.erase L) (fun K hK => each K (mem_of_mem_erase hK))
    simpa using this
  have split := sum_erase_add P (fun K => (K.erase z).card) hL
  have hc : (P.erase L).card = 6 := by rw [card_erase_of_mem hL,eq]
  rw [hc] at off
  obtain ⟨_,zL⟩ := mem_filter.mp hL
  rw [card_erase_of_mem zL] at split
  have one := each L hL
  rw [card_erase_of_mem zL] at one
  omega

private theorem high_avoids {S : Finset (Finset X)} {anc : Finset X → Option (Fin 5)}
    (eight : Fintype.card X = 8)
    (size : ∀ L ∈ S, 2 ≤ L.card)
    (lin : ∀ L ∈ S, ∀ K ∈ S, L ≠ K → (L ∩ K).card ≤ 1)
    (apart : ∀ L ∈ S, ∀ K ∈ S, L ≠ K → ∀ a, anc L = some a → anc K = some a → Disjoint L K)
    {z y : X} (zy : z ≠ y) (hi : (m0Pencil S z).card = 7)
    {D : Finset X} (dS : D ∈ S) (zD : z ∈ D) (yD : y ∈ D) :
    ∃ L ∈ S, z ∈ L ∧ y ∉ L ∧ anc L = none ∧ L.card = 2 := by
  let P := m0Pencil S z
  let A := P.filter (fun L => anc L ≠ none)
  let F := P.filter (fun L => anc L = none)
  have anchored : A.card ≤ 5 := by
    suffices h : A.card ≤ (univ : Finset (Fin 5)).card by simpa using h
    apply card_le_card_of_injOn (fun L => (anc L).getD 0)
    · intro L _
      exact mem_univ _
    · intro L hL K hK eq
      obtain ⟨lP,lA⟩ := mem_filter.mp hL
      obtain ⟨kP,kA⟩ := mem_filter.mp hK
      obtain ⟨lS,zL⟩ := mem_filter.mp lP
      obtain ⟨kS,zK⟩ := mem_filter.mp kP
      cases hl : anc L with
      | none => exact (lA hl).elim
      | some a =>
        cases hk : anc K with
        | none => exact (kA hk).elim
        | some b =>
          simp [hl,hk] at eq
          subst b
          by_contra ne
          exact (disjoint_left.mp (apart L lS K kS ne a hl hk)) zL zK
  have dis : Disjoint A F := by
    exact disjoint_left.mpr (fun _ hm hn => (mem_filter.mp hm).2 (mem_filter.mp hn).2)
  have union : A ∪ F = P := by
    ext L
    by_cases h : anc L = none <;> simp [A,F,h]
  have total : A.card + F.card = P.card := by
    rw [← card_union_of_disjoint dis,union]
  have two : 2 ≤ F.card := by
    change P.card = 7 at hi
    omega
  obtain ⟨L,hL,ne⟩ := exists_mem_ne (by omega : 1 < F.card) D
  obtain ⟨lP,fr⟩ := mem_filter.mp hL
  obtain ⟨lS,zL⟩ := mem_filter.mp lP
  exact ⟨L,lS,zL,fun yL => ne (eq_of_two lin lS dS zy zL yL zD yD),fr,
    (degree_and_pair eight size lin z).2 hi L lP⟩

omit [Fintype X] in
private theorem cap_erase {P : Finset (Finset X)} {base : Finset X} (hb : base ∈ P)
    (M : Finset (Finset X)) {n : ℕ} (h : P.card ≤ n+1) :
    ((P.erase base) \ M).card ≤ n := by
  have b : ((P.erase base) \ M).card ≤ (P.erase base).card := card_le_card sdiff_subset
  rw [card_erase_of_mem hb] at b
  omega

omit [Fintype X] in
private theorem cap_remove {P M : Finset (Finset X)} {base L : Finset X}
    (hb : base ∈ P) (hL : L ∈ P) (Lne : L ≠ base) (sel : L ∈ M)
    (h : P.card ≤ 7) : ((P.erase base) \ M).card ≤ 5 := by
  have sub : ((P.erase base) \ M) ⊆ (P.erase base).erase L := by
    intro K hK
    obtain ⟨inP,no⟩ := mem_sdiff.mp hK
    exact mem_erase.mpr ⟨fun eq => no (eq.symm ▸ sel),inP⟩
  have b := card_le_card sub
  rw [card_erase_of_mem (mem_erase.mpr ⟨Lne,hL⟩),card_erase_of_mem hb] at b
  omega

/-- The M0 filter is nonempty for every distinguished pair of an eight-point space.
The bound is 6 when their line is selected, and 5 otherwise, at both points. -/
theorem exists_valid_m0 {S : Finset (Finset X)} {anc : Finset X → Option (Fin 5)}
    (eight : Fintype.card X = 8)
    (size : ∀ L ∈ S, 2 ≤ L.card)
    (lin : ∀ L ∈ S, ∀ K ∈ S, L ≠ K → (L ∩ K).card ≤ 1)
    (covers : ∀ z y : X, z ≠ y → ∃ D ∈ S, z ∈ D ∧ y ∈ D)
    (apart : ∀ L ∈ S, ∀ K ∈ S, L ≠ K → ∀ a, anc L = some a → anc K = some a → Disjoint L K)
    {u v : X} (uv : u ≠ v) :
    ∃ base ∈ S, u ∈ base ∧ v ∈ base ∧ ∃ M, M0Valid S anc u v base M := by
  obtain ⟨base,bs,ub,vb⟩ := covers u v uv
  refine ⟨base,bs,ub,vb,?_⟩
  have bu : base ∈ m0Pencil S u := mem_filter.mpr ⟨bs,ub⟩
  have bv : base ∈ m0Pencil S v := mem_filter.mpr ⟨bs,vb⟩
  have du := (degree_and_pair eight size lin u).1
  have dv := (degree_and_pair eight size lin v).1
  by_cases fr : anc base = none
  · refine ⟨{base}, singleton_subset_iff.mpr bs, ?_, ?_, Or.inl rfl, ?_, ?_⟩
    · intro L hL
      rwa [mem_singleton.mp hL]
    · intro L hL K hK ne
      exact (ne ((mem_singleton.mp (mem_coe.mp hL)).trans
        (mem_singleton.mp (mem_coe.mp hK)).symm)).elim
    · simpa only [mem_singleton_self, ite_true] using cap_erase bu {base} du
    · simpa only [mem_singleton_self, ite_true] using cap_erase bv {base} dv
  have valid (M : Finset (Finset X)) (sub : M ⊆ S) (free : ∀ L ∈ M, anc L = none)
      (matching : (M : Set (Finset X)).PairwiseDisjoint id)
      (small : M.card ≤ 2)
      (shape : ∀ L ∈ M, (u ∈ L ∧ v ∉ L) ∨ (v ∈ L ∧ u ∉ L))
      (selU : (m0Pencil S u).card = 7 → ∃ L ∈ M, u ∈ L ∧ v ∉ L)
      (selV : (m0Pencil S v).card = 7 → ∃ L ∈ M, v ∈ L ∧ u ∉ L) :
      M0Valid S anc u v base M := by
    have nb : base ∉ M := fun hm => fr (free _ hm)
    refine ⟨sub,free,matching,Or.inr ⟨small,shape⟩,?_ ,?_⟩
    · simp only [nb, ite_false]
      by_cases h : (m0Pencil S u).card = 7
      · obtain ⟨L,hm,hu,hv⟩ := selU h
        exact cap_remove bu (mem_filter.mpr ⟨sub hm,hu⟩) (fun eq => hv (eq.symm ▸ vb)) hm du
      · exact cap_erase bu M (by omega)
    · simp only [nb, ite_false]
      by_cases h : (m0Pencil S v).card = 7
      · obtain ⟨L,hm,hv,hu⟩ := selV h
        exact cap_remove bv (mem_filter.mpr ⟨sub hm,hv⟩) (fun eq => hu (eq.symm ▸ ub)) hm dv
      · exact cap_erase bv M (by omega)
  by_cases hu : (m0Pencil S u).card = 7 <;> by_cases hv : (m0Pencil S v).card = 7
  · obtain ⟨L,ls,lu,lv,lf,lc⟩ := high_avoids eight size lin apart uv hu bs ub vb
    obtain ⟨w,wl,wu⟩ := exists_mem_ne (by omega : 1 < L.card) u
    have wv : w ≠ v := fun e => lv (e ▸ wl)
    have pair : ({u,w} : Finset X) = L := by
      apply eq_of_subset_of_card_le
      · simp [insert_subset_iff,lu,wl]
      · simp [card_pair wu.symm,lc]
    obtain ⟨D,ds,vd,wd⟩ := covers v w wv.symm
    obtain ⟨K,ks,kv,kw,kf,_⟩ := high_avoids eight size lin apart wv.symm hv ds vd wd
    have ku : u ∉ K := fun h =>
      fr ((eq_of_two lin ks bs uv.symm kv h vb ub) ▸ kf)
    have dk : Disjoint L K := by
      rw [← pair]
      simp [disjoint_left,ku,kw]
    have ne : L ≠ K := fun e => lv (e.symm ▸ kv)
    refine ⟨{L,K}, valid {L,K} ?_ ?_ ?_ (by simp [card_pair ne]) ?_ ?_ ?_⟩
    · simp [insert_subset_iff,ls,ks]
    · intro A h
      rcases mem_insert.mp h with rfl | h
      · exact lf
      · rwa [mem_singleton.mp h]
    · intro A hA B hB diff
      simp only [mem_coe,mem_insert,mem_singleton] at hA hB
      rcases hA with rfl | rfl <;> rcases hB with rfl | rfl
      · contradiction
      · exact dk
      · exact dk.symm
      · contradiction
    · intro A h
      simp only [mem_insert,mem_singleton] at h
      rcases h with rfl | rfl
      · exact Or.inl ⟨lu,lv⟩
      · exact Or.inr ⟨kv,ku⟩
    · exact fun _ => ⟨L,mem_insert_self ..,lu,lv⟩
    · exact fun _ => ⟨K,mem_insert_of_mem (mem_singleton_self _),kv,ku⟩
  · obtain ⟨L,ls,lu,lv,lf,_⟩ := high_avoids eight size lin apart uv hu bs ub vb
    refine ⟨{L},valid {L} (singleton_subset_iff.mpr ls) ?_ ?_ (by simp) ?_ ?_ (fun h => (hv h).elim)⟩
    · simp [lf]
    · simp
    · simpa using Or.inl ⟨lu,lv⟩
    · exact fun _ => ⟨L,mem_singleton_self _,lu,lv⟩
  · obtain ⟨K,ks,kv,ku,kf,_⟩ := high_avoids eight size lin apart uv.symm hv bs vb ub
    refine ⟨{K},valid {K} (singleton_subset_iff.mpr ks) ?_ ?_ (by simp) ?_ (fun h => (hu h).elim) ?_⟩
    · simp [kf]
    · simp
    · simpa using Or.inr ⟨kv,ku⟩
    · exact fun _ => ⟨K,mem_singleton_self _,kv,ku⟩
  · refine ⟨∅,valid ∅ (empty_subset _) (by simp) ?_ (by simp) (by simp)
      (fun h => (hu h).elim) (fun h => (hv h).elim)⟩
    intro L h
    simp at h

/-- The same result for a supplied line through the distinguished pair. -/
theorem exists_valid_m0_for {S : Finset (Finset X)} {anc : Finset X → Option (Fin 5)}
    (eight : Fintype.card X = 8)
    (size : ∀ L ∈ S, 2 ≤ L.card)
    (lin : ∀ L ∈ S, ∀ K ∈ S, L ≠ K → (L ∩ K).card ≤ 1)
    (covers : ∀ z y : X, z ≠ y → ∃ D ∈ S, z ∈ D ∧ y ∈ D)
    (apart : ∀ L ∈ S, ∀ K ∈ S, L ≠ K → ∀ a, anc L = some a → anc K = some a → Disjoint L K)
    {u v : X} (uv : u ≠ v) {base : Finset X} (bs : base ∈ S)
    (ub : u ∈ base) (vb : v ∈ base) :
    ∃ M, M0Valid S anc u v base M := by
  obtain ⟨B,hB,hu,hv,M,hM⟩ := exists_valid_m0 eight size lin covers apart uv
  exact ⟨M, eq_of_two lin hB bs uv hu hv ub vb ▸ hM⟩

end EFLRank5Local
