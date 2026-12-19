module
public import EFL13.M33Three.QuadNineNineDirect
@[expose] public section

namespace EFL13M33Three.QuadNine.NineRows
open Finset LL
open EFLMask (decode mask mask_decode decode_mask)

def masksOf (q : Four) : Rep :=
  7680 :: (q.1.map (· + 512) ++ q.2.1.map (· + 1024) ++
           q.2.2.1.map (· + 2048) ++ q.2.2.2.map (· + 4096))

def smallRows (q : Four) :=
  (q.1 ++ q.2.1 ++ q.2.2.1 ++ q.2.2.2).all (fun n => decide (n < 512))

private theorem anchorMask (i : Fin 4) {n : ℕ} (h : n < 512) :
    insert (Clique.top i) (decode 13 n) = decode 13 (n + 2^(Clique.top i).val) := by
  have large : 512 ≤ 2^(Clique.top i).val :=
    Nat.pow_le_pow_right (by decide : 0 < 2) (show 9 ≤ (Clique.top i).val from Nat.le_add_right _ _)
  have miss : Clique.top i ∉ decode 13 n := by
    intro m
    exact Bool.false_ne_true ((Nat.testBit_lt_two_pow (h.trans_le large)).symm.trans (mem_filter.mp m).2)
  have eq : mask (insert (Clique.top i) (decode 13 n)) = n + 2^(Clique.top i).val := by
    rw [mask,sum_insert miss]
    change 2^(Clique.top i).val + mask (decode 13 n) = _
    rw [mask_decode (n := 13) (show n < 2^13 by omega),Nat.add_comm]
  exact (decode_mask _).symm.trans (congrArg (decode 13) eq)

private theorem anchorRow (i : Fin 4) (r : Rep) (h : r.all (fun n => decide (n < 512)) = true) :
    (base r).image (fun e => insert (Clique.top i) e) =
      base (r.map (· + 2^(Clique.top i).val)) := by
  have bound (n) (hn : n ∈ r) := of_decide_eq_true (List.all_eq_true.mp h n hn)
  ext e
  constructor
  · intro m
    obtain ⟨f,hf,rfl⟩ := mem_image.mp m
    obtain ⟨n,hn,rfl⟩ := List.mem_map.mp (List.mem_toFinset.mp hf)
    exact List.mem_toFinset.mpr (List.mem_map.mpr ⟨_,List.mem_map.mpr ⟨n,hn,rfl⟩,
      (anchorMask i (bound n hn)).symm⟩)
  · intro m
    obtain ⟨k,hk,rfl⟩ := List.mem_map.mp (List.mem_toFinset.mp m)
    obtain ⟨n,hn,rfl⟩ := List.mem_map.mp hk
    exact mem_image.mpr ⟨_,List.mem_toFinset.mpr (List.mem_map.mpr ⟨n,hn,rfl⟩),
      anchorMask i (bound n hn)⟩

private theorem baseAppend (a b : Rep) : base (a ++ b) = base a ∪ base b := by
  rw [base,List.map_append,List.toFinset_append]
  rfl

theorem masksOf_eq {q : Four} (h : smallRows q = true) :
    Clique.model (named q) = base (masksOf q) := by
  simp only [smallRows,List.all_append,Bool.and_eq_true] at h
  obtain ⟨⟨⟨a,b⟩,c⟩,d⟩ := h
  have long : decode 13 7680 = ({9,10,11,12} : Line) := by decide +kernel
  have four : (univ : Finset (Fin 4)) = {0,1,2,3} := by decide +kernel
  have head (s : Rep) : base (7680 :: s) = insert ({9,10,11,12} : Line) (base s) := by
    rw [base,List.map_cons,List.toFinset_cons,long]
    rfl
  rw [Clique.model,four,masksOf,head,baseAppend,baseAppend,baseAppend]
  simp only [biUnion_insert,singleton_biUnion,union_assoc]
  rw [show named q 0 = base q.1 from rfl,show named q 1 = base q.2.1 from rfl,
    show named q 2 = base q.2.2.1 from rfl,show named q 3 = base q.2.2.2 from rfl,
    anchorRow 0 _ a,anchorRow 1 _ b,anchorRow 2 _ c,anchorRow 3 _ d]
  rfl

end EFL13M33Three.QuadNine.NineRows
