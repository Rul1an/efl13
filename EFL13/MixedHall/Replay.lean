module
public import EFL13.MixedHall.Palette
public import EFL13.M36.Rows
@[expose] public section

namespace EFLMixedHall
open Finset EFL13Geometry EFL13M32Pairs EFLThreeFivesM25 LL EFLM34Overlap EFLM36Star EFLMixedPairs
attribute [local instance 2500] Finset.decidableDforallFinset

abbrev Step := Fin 13 × EFL13Geometry.Line
def check (P G : Family) : List Step → Bool
  | [] => decide (P ⊆ G)
  | (x,N)::rest => decide (x ∉ N ∧ rowFamily x N ⊆ P \ G) &&
    rowOK P G x N (fun _ _ => 0) && check P (G ∪ rowFamily x N) rest

private theorem run {Q : Family} (g : EFLLeeg15.Lineair Q) (rk : ∀ L ∈ Q, L.card ≤ 5)
    (steps : List Step) {G : Family} (sub : G ⊆ P Q)
    {c : EFL13Geometry.Line → Nat} (valid : Valid (bulk Q ∪ G) c)
    (paired : PairFib (bulk Q) c) (weight : Weight (bulk Q) c)
    (ok : check (P Q) G steps = true) : EFL13Completion.Colorable Q := by
  induction steps generalizing G c with
  | nil =>
    apply EFLM26OneQuad.to_completion
    apply EFLCritical.restrict (F := bulk Q ∪ G) _ ⟨c,valid⟩
    intro L l
    by_cases two : L.card=2
    · exact mem_union_right _ ((of_decide_eq_true ok : P Q ⊆ G) (mem_filter.mpr ⟨l,two⟩))
    · have h := g.size L l
      exact mem_union_left _ (mem_filter.mpr ⟨l,by omega⟩)
  | cons step steps ih =>
    obtain ⟨x,N⟩ := step
    obtain ⟨pre,next⟩ := Bool.and_eq_true_iff.mp ok
    obtain ⟨shape,room⟩ := Bool.and_eq_true_iff.mp pre
    obtain ⟨out,inc⟩ := (of_decide_eq_true shape : x ∉ N ∧ rowFamily x N ⊆ P Q \ G)
    have leaf (y) (h : y ∈ N) : spoke x y ∈ P Q ∧ spoke x y ∉ G :=
      mem_sdiff.mp (inc (mem_image_of_mem _ h))
    have fresh (y) (h : y ∈ N) : spoke x y ∉ bulk Q ∪ G := by
      intro clash
      rcases mem_union.mp clash with b | p
      · have d := (mem_filter.mp (leaf y h).1).2
        have lo := (mem_filter.mp b).2
        omega
      · exact (leaf y h).2 p
    have gv : Valid G c := ⟨fun L l => valid.1 L (mem_union_right _ l),
      fun L l M m => valid.2 L (mem_union_right _ l) M (mem_union_right _ m)⟩
    have cert : ProofRow (P Q) G x N (fun _ => 0) := by
      exact (of_decide_eq_true room : ∀ U ∈ N.powerset, U.Nonempty → numerical (P Q) G x U (fun _ => 0))
    have gp : PairGraph G := fun _ h => (mem_filter.mp (sub h)).2
    obtain ⟨d,inj,free⟩ := EFLMixedHall.hall_row g rk paired weight gp gv x N (fun _ => 0)
      (fun _ _ => Nat.zero_le _) cert
    obtain ⟨c',v',agr⟩ := extend_row valid (fun h => out h) fresh d inj free
    have same (L) (l : L ∈ bulk Q) : c' L = c L := agr L (mem_union_left _ l)
    have pf : PairFib (bulk Q) c' := by
      intro L l M m Z z eq ez
      rw [same L l,same M m] at eq
      rw [same L l,same Z z] at ez
      exact paired L l M m Z z eq ez
    have wt : Weight (bulk Q) c' := by
      intro B
      have eq := filter_congr (s := bulk Q) (p := fun L => c' L ∈ B) (q := fun L => c L ∈ B)
        (fun L l => by rw [same L l])
      rw [eq]; exact weight B
    exact ih (union_subset sub (fun L h => (mem_sdiff.mp (inc h)).1))
      (by simpa only [union_assoc] using v') pf wt next

theorem certificate {Q : Family} (g : EFLLeeg15.Lineair Q) (rk : ∀ L ∈ Q, L.card ≤ 5)
    (few : count Q 3 ≤ 20) (long : (Q.filter (4 ≤ ·.card)).card ≤ 3) (steps : List Step)
    (ok : check (P Q) ∅ steps = true) : EFL13Completion.Colorable Q := by
  obtain ⟨c,v,paired,weight⟩ := palette g.linear (fun L l => (rk L l).trans (by decide)) few long
  exact run g rk steps (empty_subset _) (c := c) (by simpa using v) paired weight ok

end EFLMixedHall
