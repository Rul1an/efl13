module
public import EFL13.M36Census.Transport
@[expose] public section

namespace EFLM36Census
open Finset EFL13Geometry EFLThreeFivesM25 EFL13M32Pairs EFLM34Overlap

structure Template where
  graph : Family
  pairs : PairGraph graph
  color : colors graph

structure Witness where
  model : Template
  order : List Point

def Witness.mat (w : Witness) := matrix (adjacent w.model.graph) w.order
def Witness.valid (w : Witness) := decide (w.order.Nodup ∧ w.order.length = 13)

theorem Witness.cover (w : Witness) (ok : w.valid = true) : covered w.mat := by
  obtain ⟨nd,len⟩ := (of_decide_eq_true ok : w.order.Nodup ∧ w.order.length = 13)
  refine ⟨w.model.graph,w.order,w.model.pairs,w.model.color,nd,?_,rfl⟩
  apply eq_univ_of_card
  rwa [List.toFinset_card_of_nodup nd]

def Node (pre : Matrix) (n : Nat) (ks ds : List Nat) : Prop :=
  ∀ m ∈ walk n ks ds, covered (pre ++ m)

theorem node_leaf (pre : Matrix) (n : Nat) (ks ds : List Nat) (ws : List Witness)
    (ok : ws.all Witness.valid = true)
    (eq : (walk n ks ds).map (pre ++ ·) = ws.map Witness.mat) : Node pre n ks ds := by
  intro m mem
  have h : pre ++ m ∈ ws.map Witness.mat := eq ▸ List.mem_map.mpr ⟨m,mem,rfl⟩
  obtain ⟨w,h,rfl'⟩ := List.mem_map.mp h
  exact rfl' ▸ w.cover (List.all_eq_true.mp ok w h)

def children (n : Nat) (ks ds : List Nat) : List Bits :=
  match ks, ds with
  | _::tail,d::rest => if (d::rest).all (· ≤ n) then
      (choices rest d).filter (fun bs => decide ((growKeys tail bs).Pairwise (· ≥ ·))) else []
  | _,_ => []

theorem node_step (pre : Matrix) (n : Nat) (k d : Nat) (ks ds : List Nat)
    (childrenOK : ∀ bs ∈ children n (k::ks) (d::ds),
      Node (pre ++ [bs]) n (growKeys ks bs) (deduct ds bs)) :
    Node pre (n+1) (k::ks) (d::ds) := by
  intro m mem
  simp only [walk] at mem
  split at mem
  next room =>
    obtain ⟨bs,choice,memb⟩ := List.mem_flatMap.mp mem
    split at memb
    next sorted =>
      obtain ⟨rest,h,rfl⟩ := List.mem_map.mp memb
      have child : bs ∈ children n (k::ks) (d::ds) := by
        simp [children,room,choice,sorted]
      simpa using childrenOK bs child rest h
    next => contradiction
  next => contradiction

theorem profile_of_roots (all : ∀ ds ∈ roots 13 12 30, Node [] 13 ds ds)
    {Q : Family} (g : EFLLeeg15.Lineair Q) (rk : ∀ L ∈ Q, L.card ≤ 3) (fifteen : (P Q).card = 15)
    (few : (T Q).card ≤ 21) : EFL13Completion.Colorable Q := by
  have gp : PairGraph (P Q) := fun _ h => (mem_filter.mp h).2
  have degree (x : Point) : deg (P Q) x + 2 * (LL.thru (T Q) x).card = 12 := split_degree g rk x
  obtain ⟨xs,nd,full,root,mem⟩ := normalized_walk gp fifteen (fun x => by have := degree x; omega)
    (fun x => by have := degree x; omega)
  exact color_of_covered gp xs nd full (by simpa using all _ root _ mem) g rk few rfl
end EFLM36Census
