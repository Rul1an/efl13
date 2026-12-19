module
public import EFL13.M33Three.ReciprocalTwoBatchMono39
@[expose] public section
namespace EFL13M33Three.QuadNine.Mono39
open Finset LL EFL13Completion
open EFL13Geometry (Family)
set_option maxHeartbeats 3200000
variable {T : Family} {R : Rows4}

/-- Every maximal board with a short row must account for at least 21 pairs. -/
theorem maximalPairFloor (tri : ∀ M ∈ T, M.card = 3) (valid : ValidRows T R)
    (full : MaximalRows T R) (small : mass R < 8) :
    21 ≤ 3 * T.card + mass R := by
  obtain ⟨i,short⟩ : ∃ i, (R i).card ≤ 1 := by
    by_contra! h
    have low : (∑ _j : Fin 4, 2 : ℕ) ≤ mass R :=
      sum_le_sum (fun j _ => h j)
    simp at low
    omega
  let Y := firstNine \ support (R i)
  have ys : 7 ≤ Y.card := by
    have bound := le_card_sdiff (support (R i)) firstNine
    rw [(valid.rows i).card, show firstNine.card = 9 by decide +kernel] at bound
    exact (show 7 ≤ 9 - 2 * (R i).card by omega).trans bound
  let blocked := T.biUnion fun M => M.powersetCard 2
  let used := univ.biUnion R
  have b : blocked.card ≤ 3 * T.card := by
    apply le_trans card_biUnion_le
    simp only [card_powersetCard]
    apply le_of_eq
    calc
      (∑ M ∈ T, M.card.choose 2) = ∑ _M ∈ T, (3 : ℕ) := sum_congr rfl fun M m => by rw [tri M m]; decide
      _ = 3 * T.card := by simp [Nat.mul_comm]
  have u : used.card ≤ mass R := card_biUnion_le
  have sub : Y.powersetCard 2 ⊆ blocked ∪ used := by
    intro e he
    obtain ⟨inside,two⟩ := mem_powersetCard.mp he
    have incl : e ⊆ firstNine := fun _ h => (mem_sdiff.mp (inside h)).1
    by_contra he'
    obtain ⟨free,fresh⟩ := not_or.mp (mt mem_union.mpr he')
    have onNet : e ∈ net firstNine T := by
      refine mem_union.mpr (.inr (mem_filter.mpr ⟨mem_powersetCard.mpr ⟨incl,two⟩,?_⟩))
      exact fun M m sub' => free (mem_biUnion.mpr ⟨M,m,mem_powersetCard.mpr ⟨sub',two⟩⟩)
    obtain ⟨d,m,touch⟩ := full e onNet incl two
      (fun j used' => fresh (mem_biUnion.mpr ⟨j,mem_univ _,used'⟩)) i
    exact touch (disjoint_left.mpr fun x hx hd =>
      (mem_sdiff.mp (inside hx)).2 (mem_biUnion.mpr ⟨d,m,hd⟩))
  have bound := (card_le_card sub).trans (card_union_le _ _)
  rw [card_powersetCard] at bound
  exact le_trans (show 21 ≤ Y.card.choose 2 from Nat.choose_le_choose 2 ys)
    (bound.trans (Nat.add_le_add b u))

theorem growRows {R : Rows4} (tri : ∀ M ∈ T, M.card = 3) {d : ℕ}
    (cap : d ≤ 8) (slack : 3*T.card + d ≤ 21) (valid : ValidRows T R) (lim : mass R ≤ d) :
    ∃ U : Rows4, ValidRows T U ∧ (∀ i, R i ⊆ U i) ∧ mass U = d := by
  by_cases done : mass R = d
  · exact ⟨R,valid,fun _ => Subset.rfl,done⟩
  rcases extendOrMaximal valid with ⟨S,ok,more,inc⟩|blocked
  · obtain ⟨U,h,sub,size⟩ := growRows tri cap slack ok (by omega)
    exact ⟨U,h,fun i => (more i).trans (sub i),size⟩
  have := maximalPairFloor tri valid blocked (by omega)
  omega
termination_by d - mass R
decreasing_by omega

def PaletteAt (T : Family) (d : ℕ) (extra : (Line → Shade) → Shade → Prop) : Prop :=
  ∀ U : Rows4, ValidRows T U → Antitone (fun i => (U i).card) → mass U = d →
    ∃ c u, Works firstNine T c ∧ extra c u ∧ ∀ i, Fits c u (U i)

theorem PaletteAt.below {extra : (Line → Shade) → Shade → Prop} {d : ℕ}
    (bank : PaletteAt T d extra) (tri : ∀ M ∈ T, M.card = 3)
    (cap : d ≤ 8) (slack : 3*T.card + d ≤ 21) (valid : ValidRows T R) (lim : mass R ≤ d) :
    ∃ c u, Works firstNine T c ∧ extra c u ∧ ∀ i, Fits c u (R i) := by
  obtain ⟨U,h,sub,size⟩ := growRows tri cap slack valid lim
  let v (i : Fin 4) := OrderDual.toDual (U i).card
  let π := Tuple.sort v
  let W : Rows4 := fun i => U (π i)
  have ord : Antitone (fun i => (W i).card) := fun _ _ ij => Tuple.monotone_sort v ij
  have ok : ValidRows T W := ⟨fun _ => h.rows _,fun _ => h.sub _,
    fun _ _ ne => h.apart _ _ (π.injective.ne ne)⟩
  have m : mass W = d := (Equiv.sum_comp π (fun i => (U i).card)).trans size
  obtain ⟨c,u,works,e,fits⟩ := bank W ok ord m
  refine ⟨c,u,works,e,fun i => ?_⟩
  have f : Fits c u (U i) := by simpa only [W,Equiv.apply_symm_apply] using fits (π.symm i)
  exact f.restrictRows (sub i)

end EFL13M33Three.QuadNine.Mono39
