module
public import EFL13.M36Census.Tree
public import EFL13.MixedPairs.OneQuad
@[expose] public section

namespace EFLM31One
open Finset EFL13Geometry EFLThreeFivesM25 EFL13M32Pairs EFLM36Census
def degreeRows : Nat → Nat → Nat → List (List Nat)
  | 0,_,s => if s = 0 then [[]] else []
  | n+1,cap,s => (List.range (min cap s + 1)).flatMap
      (fun d => (degreeRows n d (s-d)).map (d::·))

theorem degreeRows_complete (ds : List Nat) (cap : Nat) (sort : ds.Pairwise (· ≥ ·))
    (bounds : ∀ d ∈ ds, d ≤ cap) : ds ∈ degreeRows ds.length cap ds.sum := by
  induction ds generalizing cap with
  | nil => simp [degreeRows]
  | cons d ds ih =>
    have le := bounds d (by simp)
    obtain ⟨top,rest⟩ := List.pairwise_cons.mp sort
    have tail := ih d rest (fun z hz => top _ hz)
    simp only [List.length_cons,List.sum_cons,degreeRows,List.mem_flatMap]
    refine ⟨d,List.mem_range.mpr (by omega),?_⟩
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


def odd (d : Nat) := d%2 == 1

def accepts : List Nat → Matrix → Bool
  | d::ds,b::m => (!(odd d) || (List.zipWith (fun k a => !(odd k && a)) ds b).all id) && accepts ds m
  | [],[] => true
  | _,_ => false

private theorem compatible (G : Family) (ind : ∀ x y, odd (deg G x) = true → odd (deg G y) = true → adjacent G x y = false)
    (xs : List Point) : accepts (xs.map (deg G)) (matrix (adjacent G) xs) = true := by
  induction xs with
  | nil => rfl
  | cons x xs ih =>
    simp only [List.map_cons,matrix,accepts,ih,Bool.and_true,Bool.or_eq_true,Bool.not_eq_true']
    by_cases h : odd (deg G x) = true
    · right
      have aux (ys : List Point) : (List.zipWith (fun k a => !(odd k && a)) (ys.map (deg G)) (rowBits (adjacent G) x ys)).all id = true := by
        induction ys with
        | nil => rfl
        | cons y ys ih =>
          by_cases b : odd (deg G y) = true
          · simp [rowBits,b,ind x y h b] at ih ⊢; exact ih
          · simp [rowBits,Bool.eq_false_iff.mpr b] at ih ⊢; exact ih
      exact aux xs
    · left; exact Bool.eq_false_iff.mpr h

def allowedRoots := (degreeRows 13 12 18).filter (fun ds => (ds.filter odd).length == 4)

theorem normalized {G : Family} (gp : PairGraph G) (nine : G.card = 9)
    (bound : ∀ x, deg G x ≤ 12) (quad : (EFLMixedPairs.oddSites G).card = 4)
    (ind : ∀ x y, odd (deg G x) = true → odd (deg G y) = true → adjacent G x y = false) :
    ∃ xs : List Point, xs.Nodup ∧ xs.toFinset = univ ∧ xs.map (deg G) ∈ allowedRoots ∧
      matrix (adjacent G) xs ∈ (walk 13 (xs.map (deg G)) (xs.map (deg G))).filter (accepts (xs.map (deg G))) := by
  obtain ⟨xs,nd,full,rank⟩ := normalized_listing G
  have len : xs.length = 13 := by rw [← List.toFinset_card_of_nodup nd,full]; decide
  have sum : (xs.map (deg G)).sum = 18 := by rw [sum_keys _ _ nd,full,total_degree gp,nine]
  have sort : (xs.map (deg G)).Pairwise (· ≥ ·) := List.pairwise_map.mpr (ranked_sorted rank)
  have rt := degreeRows_complete _ 12 sort (by intro d m; obtain ⟨x,_,rfl⟩ := List.mem_map.mp m; exact bound _)
  rw [List.length_map,len,sum] at rt
  have count : ((xs.map (deg G)).filter odd).length = 4 := by
    rw [List.filter_map,List.length_map,← List.toFinset_card_of_nodup (nd.filter _),List.toFinset_filter,full]
    simpa [odd,EFLMixedPairs.oddSites,Function.comp_def] using quad
  have sym (x y : Point) : adjacent G x y = adjacent G y x := by simp only [adjacent,pair_comm x y]
  have mat := walk_complete _ sym (no_loop gp) xs (deg G) rank
  have degs : remaining (adjacent G) xs = xs.map (deg G) := List.map_congr_left (fun x _ => full_weight gp xs nd full x)
  rw [len,degs] at mat
  exact ⟨xs,nd,full,List.mem_filter.mpr ⟨rt,by simp [count]⟩,List.mem_filter.mpr ⟨mat,compatible G ind xs⟩⟩
end EFLM31One
