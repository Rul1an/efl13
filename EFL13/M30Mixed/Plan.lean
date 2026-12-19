module
public import EFL13.M30Mixed.Peel
public import EFL13.M27.Matching
@[expose] public section

namespace EFLM30Mixed
open Finset EFL13Geometry EFLThreeFivesM25 EFLM34Overlap EFLMixedPairs EFLRestColours EFLMask

attribute [local instance 2500] Finset.decidableDforallFinset

structure Plan where
  groups : List (Nat × List Nat)
  tail : List Edge

def Plan.supports (p : Plan) := rawFamily (p.groups.map Prod.fst)

def Plan.rep (p : Plan) (L : Line) : Line :=
  match p.groups.find? (fun row => decide (L ∈ rawFamily row.2)) with
  | none => L
  | some row => decode 13 row.1

def Plan.Valid (K : Family) (p : Plan) : Prop :=
  p.supports.card ≤ 3 ∧
  (∀ L ∈ K, p.rep L ∈ p.supports ∪ family p.tail ∧ L ⊆ p.rep L ∧ (p.rep L).card ≠ 3) ∧
  (∀ L ∈ K, ∀ M ∈ K, L ≠ M → p.rep L = p.rep M → Disjoint L M) ∧
  peel (budget K) p.supports p.tail = true
instance (K : Family) (p : Plan) : Decidable (p.Valid K) := by
  unfold Plan.Valid
  infer_instance

private theorem reserve_palette {T S : Family} (base : EFLCritical.Colorable T 10)
    (few : S.card ≤ 3) : EFLCritical.Colorable (T ∪ S) 13 := by
  classical
  obtain ⟨c,bnd,proper⟩ := base
  let idx := Fintype.equivFin ↥S
  let d (L : Line) := if h : L ∈ S then 10 + (idx ⟨L,h⟩).val else c L
  have rest (L : Line) (l : L ∈ T ∪ S) (n : L ∉ S) := (mem_union.mp l).resolve_right n
  have small (L : Line) (l : L ∈ S) : (idx ⟨L,l⟩).val < S.card := by
    simpa using (idx ⟨L,l⟩).isLt
  refine ⟨d,fun L l => ?_,fun L l M m ne hit eq => ?_⟩
  · by_cases s : L ∈ S
    · simp only [d,dite_eq_left s]
      have := small L s
      omega
    · simpa only [d,dite_eq_right s] using (bnd _ (rest _ l s)).trans (by decide : 10 < 13)
  · by_cases a : L ∈ S <;> by_cases b : M ∈ S
    · simp only [d,dite_eq_left a,dite_eq_left b,Nat.add_right_inj] at eq
      exact ne (congrArg Subtype.val (idx.injective (Fin.ext eq)))
    · simp only [d,dite_eq_left a,dite_eq_right b] at eq
      have := bnd _ (rest _ m b)
      omega
    · simp only [d,dite_eq_right a,dite_eq_left b] at eq
      have := bnd _ (rest _ l a)
      omega
    · exact proper _ (rest _ l a) _ (rest _ m b) ne hit (by simpa [d,a,b] using eq)

/-- Any completion of the certified nontriple skeleton admits thirteen colours. -/
theorem Plan.sound {Q K : Family} (g : EFLLeeg15.Lineair Q)
    (sk : Q.filter (fun L => L.card ≠ 3) = K) (few : count Q 3 ≤ 18)
    (p : Plan) (ok : p.Valid K) : EFL13Completion.Colorable Q := by
  let T := EFLM30Two.threeLines Q
  obtain ⟨three,shape,fibres,steps⟩ := ok
  have tcol := EFLM27Structural.triples_colorable_ten T
    (fun L l M m => g.linear L (mem_filter.mp l).1 M (mem_filter.mp m).1)
    (fun _ m => (mem_filter.mp m).2) few
  obtain ⟨c,bd,pr⟩ := peel_sound T p.supports (budget K)
    (fun x => (triple_degree g sk x).le) (reserve_palette tcol three) p.tail steps
  let f (L : Line) := if L.card = 3 then L else p.rep L
  have inK (L : Line) (l : L ∈ Q) (h : L.card ≠ 3) : L ∈ K := sk ▸ mem_filter.mpr ⟨l,h⟩
  have inside (L : Line) (l : L ∈ Q) : f L ∈ (T ∪ p.supports) ∪ family p.tail := by
    by_cases h : L.card = 3
    · simp only [f, ite_eq_left h]
      exact mem_union_left _ (mem_union_left _ (mem_filter.mpr ⟨l,h⟩))
    · simp only [f,ite_eq_right h]
      rcases mem_union.mp (shape L (inK L l h)).1 with a|a
      · exact mem_union_left _ (mem_union_right _ a)
      · exact mem_union_right _ a
  have sub (L : Line) (l : L ∈ Q) : L ⊆ f L := by
    by_cases h : L.card = 3
    · simp [f,h]
    · simpa only [f,ite_eq_right h] using (shape L (inK L l h)).2.1
  apply EFLM26OneQuad.to_completion
  refine ⟨fun L => c (f L),fun L l => bd _ (inside L l),fun L l M m ne hit => ?_⟩
  apply pr _ (inside L l) _ (inside M m) _ (hit.mono (inter_subset_inter (sub L l) (sub M m)))
  intro eq
  by_cases a : L.card = 3 <;> by_cases b : M.card = 3 <;> simp [f,a,b] at eq
  · exact ne eq
  · exact (shape M (inK M m b)).2.2 (eq ▸ a)
  · exact (shape L (inK L l a)).2.2 (eq.symm ▸ b)
  · exact hit.ne_empty (disjoint_iff_inter_eq_empty.mp (fibres _ (inK L l a) _ (inK M m b) ne eq))

def Sol (K : List Nat) := ∀ Q : Family, EFLLeeg15.Lineair Q →
  Q.filter (fun L => L.card ≠ 3) = rawFamily K → count Q 3 ≤ 18 → EFL13Completion.Colorable Q

theorem cons_solved {K : List Nat} {Ks : List (List Nat)} (h : Sol K)
    (hs : ∀ i ∈ Ks, Sol i) : ∀ i ∈ K::Ks, Sol i := by
  intro i hi
  rcases List.mem_cons.mp hi with rfl | m
  · exact h
  · exact hs i m

end EFLM30Mixed
