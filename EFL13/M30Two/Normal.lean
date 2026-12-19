module
public import EFL13.M31One.Normal
public import EFL13.M30Two.Degrees
@[expose] public section
namespace EFLM30Two.Normal
open Finset EFL13Geometry EFLThreeFivesM25 EFL13M32Pairs EFLM36Census EFLM31One
private theorem row_weight {α : Type*} (f : α → Bool) (xs : List α) :
    weight (xs.map f) = (xs.filter f).length := by
  induction xs with
  | nil => rfl
  | cons x xs ih => cases h : f x <;> simp [h,weight,ih,Nat.add_comm]

private theorem no_loop {G : Family} (gp : PairGraph G) (x : Point) : adjacent G x x = false := by
  apply decide_eq_false
  intro m
  have two := gp _ m
  simp at two

private theorem full_weight {G : Family} (gp : PairGraph G) (xs : List Point) (nd : xs.Nodup)
    (full : xs.toFinset = univ) (x : Point) : weight (rowBits (adjacent G) x xs) = deg G x := by
  rw [rowBits,row_weight,← List.toFinset_card_of_nodup (nd.filter _), List.toFinset_filter,full,← card_around gp x]
  congr 1
  ext y
  simp only [around,mem_filter,mem_univ,true_and]
  change decide _ = true ↔ _
  rw [decide_eq_true_eq]
  exact ⟨fun h => ⟨fun e => by subst y; have a := gp _ h; simp at a,h⟩,And.right⟩

private theorem sum_keys (f : Point → Nat) (xs : List Point) (nd : xs.Nodup) :
    (xs.map f).sum = ∑ x ∈ xs.toFinset, f x := by
  induction xs with
  | nil => simp
  | cons x xs ih =>
    obtain ⟨fresh,rest⟩ := List.nodup_cons.mp nd
    simp [fresh,ih rest]


def degreeRoots (pairs : Nat) := (degreeRows 13 12 (2*pairs)).filter (fun ds => [6,8].contains (ds.filter odd).length)

theorem normalized {G : Family} (gp : PairGraph G) (k : Nat) (num : G.card = k)
    (bound : ∀ x, deg G x ≤ 12) (oddCount : (EFLMixedPairs.oddSites G).card ∈ ([6,8] : List Nat)) :
    ∃ xs : List Point, xs.Nodup ∧ xs.toFinset = univ ∧ xs.map (deg G) ∈ degreeRoots k ∧
      matrix (adjacent G) xs ∈ walk 13 (xs.map (deg G)) (xs.map (deg G)) := by
  obtain ⟨xs,nd,full,rank⟩ := normalized_listing G
  have len : xs.length = 13 := by rw [← List.toFinset_card_of_nodup nd,full]; decide
  have sum : (xs.map (deg G)).sum = 2*k := by rw [sum_keys _ _ nd,full,total_degree gp,num]
  have sort : (xs.map (deg G)).Pairwise (· ≥ ·) := List.pairwise_map.mpr (ranked_sorted rank)
  have rt := degreeRows_complete _ 12 sort (by intro d m; obtain ⟨x,_,rfl⟩ := List.mem_map.mp m; exact bound _)
  rw [List.length_map,len,sum] at rt
  have count : ((xs.map (deg G)).filter odd).length ∈ ([6,8] : List Nat) := by
    rw [List.filter_map,List.length_map,← List.toFinset_card_of_nodup (nd.filter _),List.toFinset_filter,full]
    simpa [odd,EFLMixedPairs.oddSites,Function.comp_def] using oddCount
  have sym (x y : Point) : adjacent G x y = adjacent G y x := by simp only [adjacent,pair_comm x y]
  have mat := walk_complete _ sym (no_loop gp) xs (deg G) rank
  have degs : remaining (adjacent G) xs = xs.map (deg G) := List.map_congr_left (fun x _ => full_weight gp xs nd full x)
  rw [len,degs] at mat
  exact ⟨xs,nd,full,List.mem_filter.mpr ⟨rt,List.contains_iff_mem.mpr count⟩,mat⟩
theorem odds_two {Q : Family} (g : EFLLeeg15.Lineair Q) (cap : ∀ L ∈ Q, L.card ≤ 4)
    {U V : Line} (ne : U ≠ V) (eq : EFLM30Two.cuts Q = {U,V}) :
    (EFLMixedPairs.oddSites (EFLMixedPairs.pairs Q)).card ∈ ([6,8] : List Nat) := by
  rw [EFLM30Two.quad_symmetric_diff g cap ne eq]
  have hu : U ∈ EFLM30Two.cuts Q := eq ▸ mem_insert_self _ _
  have hv : V ∈ EFLM30Two.cuts Q := eq ▸ mem_insert_of_mem (mem_singleton_self _)
  have sizeU : U.card = 4 := (mem_filter.mp hu).2
  have sizeV : V.card = 4 := (mem_filter.mp hv).2
  have meet := g.linear U (mem_filter.mp hu).1 V (mem_filter.mp hv).1 ne
  have dis : Disjoint (U \ V) (V \ U) := disjoint_left.mpr (fun x hx hy => (mem_sdiff.mp hx).2 (mem_sdiff.mp hy).1)
  have a := card_sdiff_add_card_inter U V
  have b := card_sdiff_add_card_inter V U
  rw [inter_comm V U] at b
  rw [card_union_of_disjoint dis]
  simp only [List.mem_cons,List.not_mem_nil,or_false]
  omega
end EFLM30Two.Normal
