module
public import EFL13.M36Census.Tree
@[expose] public section

namespace EFLM36Census
open Finset EFL13Geometry EFLThreeFivesM25 EFL13M32Pairs

def roots : Nat → Nat → Nat → List (List Nat)
  | 0,_,s => if s = 0 then [[]] else []
  | n+1,cap,s => ((List.range (min cap s + 1)).filter (fun d => d%2 == 0)).flatMap
      (fun d => (roots n d (s-d)).map (d::·))

theorem roots_complete (ds : List Nat) (cap : Nat) (sort : ds.Pairwise (· ≥ ·))
    (bounds : ∀ d ∈ ds, d ≤ cap ∧ d % 2 = 0) : ds ∈ roots ds.length cap ds.sum := by
  induction ds generalizing cap with
  | nil => simp [roots]
  | cons d ds ih =>
    obtain ⟨le,even⟩ := bounds d (by simp)
    obtain ⟨top,rest⟩ := List.pairwise_cons.mp sort
    have tail := ih d rest (fun z hz => ⟨top _ hz,(bounds z (by simp [hz])).2⟩)
    simp only [List.length_cons,List.sum_cons,roots,List.mem_flatMap]
    refine ⟨d,List.mem_filter.mpr ⟨List.mem_range.mpr (by omega),by simp [even]⟩,?_⟩
    exact List.mem_map.mpr ⟨ds,by simpa using tail,rfl⟩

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

theorem normalized_walk {G : Family} (gp : PairGraph G) (fifteen : G.card = 15)
    (even : ∀ x, deg G x % 2 = 0) (bound : ∀ x, deg G x ≤ 12) :
    ∃ xs : List Point, xs.Nodup ∧ xs.toFinset = univ ∧
      xs.map (deg G) ∈ roots 13 12 30 ∧ matrix (adjacent G) xs ∈ walk 13 (xs.map (deg G)) (xs.map (deg G)) := by
  obtain ⟨xs,nd,full,rank⟩ := normalized_listing G
  have len : xs.length = 13 := by rw [← List.toFinset_card_of_nodup nd,full]; decide
  have sum : (xs.map (deg G)).sum = 30 := by rw [sum_keys _ _ nd,full,total_degree gp,fifteen]
  have sort : (xs.map (deg G)).Pairwise (· ≥ ·) := List.pairwise_map.mpr (ranked_sorted rank)
  have rt := roots_complete _ 12 sort (by
    intro d m; obtain ⟨x,_,rfl⟩ := List.mem_map.mp m; exact ⟨bound _,even _⟩)
  rw [List.length_map,len,sum] at rt
  have sym (x y : Point) : adjacent G x y = adjacent G y x := by simp only [adjacent,pair_comm x y]
  have mat := walk_complete _ sym (no_loop gp) xs (deg G) rank
  have degs : remaining (adjacent G) xs = xs.map (deg G) := List.map_congr_left (fun x _ => full_weight gp xs nd full x)
  exact ⟨xs,nd,full,rt,by rwa [len,degs] at mat⟩
end EFLM36Census
