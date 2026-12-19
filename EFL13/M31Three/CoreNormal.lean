module
public import EFL13.MixedHall.CoreBounds
public import EFL13.M29Three.Rows
@[expose] public section

namespace EFLM31Three
open Finset EFL13Geometry EFLThreeFivesM25 EFL13M32Pairs EFLM36Census EFLM31One
  EFLMixedHall LL EFLM36Star
open EFLMixedPairs (oddSites)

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


def compatibleDegree (d e : Nat) : Bool := decide (3 ≤ d/2 + e/2)

def degreeCap (ds : List Nat) (d : Nat) := decide
  (d + (compatibleDegree d d).toNat ≤ (ds.filter (compatibleDegree d)).length)

def coreDegrees (k : Nat) := (degreeRows 13 12 (2*k)).filter fun ds =>
  decide (6 ≤ (ds.filter odd).length + 2*(12-k)) && ds.all (degreeCap ds)

def permitted : List Nat → Matrix → Bool
  | d::ds,b::m => ((List.zipWith (fun e bit => !bit || compatibleDegree d e) ds b).all id) && permitted ds m
  | [],[] => true
  | _,_ => false

theorem normalized_core {G : Family} (gp : PairGraph G) (bound : ∀ x, deg G x ≤ 12)
    (odds : 6 ≤ (oddSites G).card + 2*(12-G.card))
    (pressure : ∀ x y, ({x,y} : EFL13Geometry.Line) ∈ G → 3 ≤ deg G x / 2 + deg G y / 2) :
    ∃ xs : List Point, xs.Nodup ∧ xs.toFinset = univ ∧ xs.map (deg G) ∈ coreDegrees G.card ∧
      matrix (adjacent G) xs ∈ (walk 13 (xs.map (deg G)) (xs.map (deg G))).filter (permitted (xs.map (deg G))) := by
  obtain ⟨xs,nd,full,rank⟩ := normalized_listing G
  have len : xs.length = 13 := by rw [← List.toFinset_card_of_nodup nd,full]; decide
  have sum : (xs.map (deg G)).sum = 2*G.card := by rw [sum_keys _ _ nd,full,total_degree gp]
  have sort : (xs.map (deg G)).Pairwise (· ≥ ·) := List.pairwise_map.mpr (ranked_sorted rank)
  have rt := degreeRows_complete _ 12 sort (by intro d m; obtain ⟨x,_,rfl⟩ := List.mem_map.mp m; exact bound _)
  rw [List.length_map,len,sum] at rt
  have lens (f : Nat → Bool) : ((xs.map (deg G)).filter f).length =
      (univ.filter (fun x => f (deg G x))).card := by
    rw [List.filter_map,List.length_map,← List.toFinset_card_of_nodup (nd.filter _),List.toFinset_filter,full]
    rfl
  have capAll : (xs.map (deg G)).all (degreeCap (xs.map (deg G))) = true := by
    apply List.all_eq_true.mpr
    intro d m
    obtain ⟨x,_,rfl⟩ := List.mem_map.mp m
    simp only [degreeCap,decide_eq_true_eq,lens]
    let B := univ.filter (fun y => compatibleDegree (deg G x) (deg G y))
    have incl : around G x ⊆ B := by
      intro y h
      exact mem_filter.mpr ⟨mem_univ _,decide_eq_true (pressure x y (mem_filter.mp h).2.2)⟩
    have d := card_around gp x
    by_cases h : compatibleDegree (deg G x) (deg G x) = true
    · have xx : x ∈ B := mem_filter.mpr ⟨mem_univ _,h⟩
      have out : x ∉ around G x := fun hit => (mem_filter.mp hit).2.1 rfl
      have le := card_le_card (insert_subset xx incl)
      rw [card_insert_of_notMem out,d] at le
      simpa only [h,Bool.toNat_true] using le
    · have le := card_le_card incl
      rw [d] at le
      simpa only [Bool.eq_false_iff.mpr h,Bool.toNat_false,Nat.add_zero] using le
  have ok (x y : Point) : (!adjacent G x y || compatibleDegree (deg G x) (deg G y)) = true := by
    by_cases h : ({x,y} : EFL13Geometry.Line) ∈ G
    · simp [adjacent,h,compatibleDegree,pressure x y h]
    · simp [adjacent,h]
  have all (ys : List Point) : permitted (ys.map (deg G)) (matrix (adjacent G) ys) = true := by
    induction ys with
    | nil => rfl
    | cons x ys ih =>
      have zip (zs : List Point) : (List.zipWith (fun e bit => !bit || compatibleDegree (deg G x) e)
          (zs.map (deg G)) (rowBits (adjacent G) x zs)).all id = true := by
        induction zs with
        | nil => rfl
        | cons z zs iz => simp [rowBits,ok]
      simp only [List.map_cons,matrix,permitted,zip,ih,Bool.and_self]
  have sym (x y : Point) : adjacent G x y = adjacent G y x := by simp only [adjacent,pair_comm x y]
  have mat := walk_complete _ sym (no_loop gp) xs (deg G) rank
  have degs : remaining (adjacent G) xs = xs.map (deg G) := List.map_congr_left (fun x _ => full_weight gp xs nd full x)
  rw [len,degs] at mat
  refine ⟨xs,nd,full,List.mem_filter.mpr ⟨rt,Bool.and_eq_true_iff.mpr ⟨?_,capAll⟩⟩,
    List.mem_filter.mpr ⟨mat,all xs⟩⟩
  rw [decide_eq_true_eq,lens]
  simpa [oddSites,odd] using odds

end EFLM31Three
