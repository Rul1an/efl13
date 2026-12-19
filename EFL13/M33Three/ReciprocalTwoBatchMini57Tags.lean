module
public import EFL13.M33Three.ReciprocalTwoBatchMini57Words
@[expose] public section
namespace EFL13M33Three.QuadNine.OddTwo.Small
open Finset LL
open EFLOuter (mask mask_injective bit_mask)
open Stripe3 (Listed edges listed_edges clash)
open EFL13Geometry (Family)
set_option maxHeartbeats 3200000
abbrev Tags := List (Cell × ℕ)
def picked (p : Tags) (k : ℕ) : Board :=
  ((p.filter (fun t => t.2.testBit k)).map Prod.fst).toFinset

theorem mem_pick {p : Tags} {k : ℕ} {z : Cell} :
    z ∈ picked p k ↔ ∃ t ∈ p, t.2.testBit k = true ∧ t.1 = z := by
  simp only [picked,List.mem_toFinset,List.mem_map,List.mem_filter,and_assoc]

def quota (w : ℕ) : ℕ → Tags → ℕ
  | 0, _ => w
  | _+1, [] => 0
  | n+1, t::p => (t.2 &&& quota w n p) ||| quota w (n+1) p

theorem quotaOK {p : Tags} {w k n : ℕ} (nd : (p.map Prod.fst).Nodup)
    (bit : (quota w n p).testBit k = true) : n ≤ (picked p k).card := by
  induction p generalizing n with
  | nil => cases n <;> simp [quota] at bit ⊢
  | cons t p ih =>
    rw [List.map_cons,List.nodup_cons] at nd
    cases n with
    | zero => omega
    | succ n =>
      rw [quota,Nat.testBit_or,Nat.testBit_and,Bool.or_eq_true,Bool.and_eq_true] at bit
      rcases bit with ⟨hit,b⟩|b
      · have sub : insert t.1 (picked p k) ⊆ picked (t::p) k := by
          intro z m
          apply mem_pick.mpr
          rcases mem_insert.mp m with rfl|s
          · exact ⟨t,List.mem_cons_self,hit,rfl⟩
          obtain ⟨u,h,i,j⟩ := mem_pick.mp s
          exact ⟨u,List.mem_cons_of_mem _ h,i,j⟩
        have fresh : t.1 ∉ picked p k := by
          intro m
          obtain ⟨u,h,_,e⟩ := mem_pick.mp m
          exact nd.1 (List.mem_map.mpr ⟨u,h,e⟩)
        have lim := card_le_card sub
        rw [card_insert_of_notMem fresh] at lim
        exact (Nat.succ_le_succ (ih nd.2 b)).trans lim
      apply (ih nd.2 b).trans
      apply card_le_card
      intro z m
      obtain ⟨u,h,i,j⟩ := mem_pick.mp m
      exact mem_pick.mpr ⟨u,List.mem_cons_of_mem _ h,i,j⟩

def need (n : ℕ) := if n ≤ 1 then 5 - 2*n else 0

def validTags (w n : ℕ) (pool : CellList) (p : Tags) : Bool :=
  decide (p.map Prod.fst).Nodup && (quota w (need n) p == w) &&
  p.all (fun t => pool.contains t.1 && p.all (fun u =>
    t.1 == u.1 || (t.1.1 != u.1.1 && t.1.2 != u.1.2) || (t.2 &&& u.2) == 0))

def apartTags (p q : Tags) : Bool := p.all fun t => q.all fun u =>
    t.1 != u.1 || (t.2 &&& u.2) == 0

theorem validTagsOK {w n k : ℕ} {pool : CellList} {p : Tags}
    (good : validTags w n pool p = true) (b : w.testBit k = true) :
    picked p k ⊆ pool.toFinset ∧
    Set.InjOn Prod.fst (↑(picked p k) : Set Cell) ∧
    Set.InjOn Prod.snd (↑(picked p k) : Set Cell) ∧
    need n ≤ (picked p k).card := by
  simp only [validTags,Bool.and_eq_true,decide_eq_true_eq,beq_iff_eq,
    List.all_eq_true,List.contains_iff_mem,Bool.or_eq_true,bne_iff_ne] at good
  have inj (z) (hz : z ∈ picked p k) (v) (hv : v ∈ picked p k) :
      z = v ∨ (z.1 ≠ v.1 ∧ z.2 ≠ v.2) := by
    obtain ⟨t,h,a,rfl⟩ := mem_pick.mp hz
    obtain ⟨u,l,c,rfl⟩ := mem_pick.mp hv
    exact ((good.2 t h).2 u l).resolve_right (fun e => clash e a c)
  refine ⟨?_,fun z hz v hv eq => (inj z hz v hv).resolve_right (fun h => h.1 eq),
    fun z hz v hv eq => (inj z hz v hv).resolve_right (fun h => h.2 eq),
    quotaOK (w:=w) good.1.1 (by rwa [good.1.2])⟩
  intro z hz
  obtain ⟨t,h,_,rfl⟩ := mem_pick.mp hz
  exact List.mem_toFinset.mpr (good.2 t h).1

theorem apartTagsOK {p q : Tags} {k : ℕ} (good : apartTags p q = true) :
    Disjoint (picked p k) (picked q k) := by
  simp only [apartTags,List.all_eq_true,Bool.or_eq_true,bne_iff_ne,beq_iff_eq] at good
  apply disjoint_left.mpr
  intro z a b
  obtain ⟨t,h,c,rfl⟩ := mem_pick.mp a
  obtain ⟨u,l,d,e⟩ := mem_pick.mp b
  exact clash ((good t h u l).resolve_left (not_not.mpr e.symm)) c d

def avoid (w : ℕ) (p : Tags) (bad : Cell → Bool) : ℕ :=
  p.foldr (fun t acc => if bad t.1 then acc ^^^ (acc &&& t.2) else acc) w

theorem avoidOK {w k : ℕ} {p : Tags} {bad : Cell → Bool}
    (hit : (avoid w p bad).testBit k = true) : ∀ z ∈ picked p k, bad z = false := by
  intro z hz
  obtain ⟨t,h,b,rfl⟩ := mem_pick.mp hz
  clear hz
  induction p with
  | nil => simp at h
  | cons u p ih =>
    change (if bad u.1 then (avoid w p bad) ^^^ (avoid w p bad &&& u.2)
      else avoid w p bad).testBit k = true at hit
    by_cases v : bad u.1 = true
    · simp only [v,↓reduceIte,Nat.testBit_xor,Nat.testBit_and] at hit
      have use : (avoid w p bad).testBit k = true ∧ u.2.testBit k = false := by
        cases e : (avoid w p bad).testBit k <;> cases f : u.2.testBit k <;>
          simp [e,f] at hit ⊢
      rcases List.mem_cons.mp h with rfl|m
      · exact (Bool.false_ne_true (use.2.symm.trans b)).elim
      exact ih use.1 m
    simp only [v] at hit
    rcases List.mem_cons.mp h with rfl|m
    · exact Bool.eq_false_iff.mpr v
    exact ih hit m
end EFL13M33Three.QuadNine.OddTwo.Small
