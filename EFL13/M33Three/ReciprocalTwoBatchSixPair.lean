module
public import EFL13.M33Three.ReciprocalPairAll
@[expose] public section
namespace EFL13M33Three.QuadNine.Walk10.Few
open Batch
set_option maxHeartbeats 4800000

def sixSignal (D : Stripe3.Board) (r : Rep) (Z : List Card10) (n : ℕ) :=
  tile (D.w+1) (possible D r) n &&& pack (D.w+1) Prod.snd Z

def sixTest (D : Stripe3.Board) (X : List Rep) (n : ℕ) :=
  let Z := X.map (cardOf D)
  let f := flags D.w Z
  decide (Z.length ≤ 2^n) &&
    X.all (fun r => decide (r.length ≤ 3) && (twoFlags D.w Z (sixSignal D r Z n) &&& f == f))

theorem sixOK {D : Stripe3.Board} {X : List Rep} {n : ℕ}
    (ok : sixTest D X n = true) : ∀ r ∈ X, ∀ s ∈ X, hits D r s := by
  intro r mr s ms
  unfold sixTest at ok
  obtain ⟨len,all⟩ := Bool.and_eq_true_iff.mp ok
  let Z := X.map (cardOf D)
  have size : Z.length ≤ 2^n := of_decide_eq_true len
  have mem : cardOf D s ∈ Z := List.mem_map.mpr ⟨s,ms,rfl⟩
  obtain ⟨j,hj,pos⟩ := position mem (D.w+1)
  obtain ⟨rl,check⟩ := Bool.and_eq_true_iff.mp (List.all_eq_true.mp all r mr)
  have r3 : r.length ≤ 3 := of_decide_eq_true rl
  have s3 : s.length ≤ 3 := of_decide_eq_true (Bool.and_eq_true_iff.mp (List.all_eq_true.mp all s ms)).1
  have atJ (i : ℕ) (hi : i < D.w) :
      (sixSignal D r Z n).testBit ((D.w+1)*j+i) = true →
      (pairSignal D r s).testBit i = true := by
    have lt : i < D.w+1 := by omega
    have bound := hj.trans_le size
    unfold sixSignal pairSignal
    rw [ite_eq_left (show r.length+s.length ≤ 6 by omega)]
    simp only [Nat.testBit_and,tile_bit _ lt bound,pos _ _ lt,cardOf]
    exact id
  have eq := congrArg (fun u : ℕ => u.testBit ((D.w+1)*j+D.w)) (beq_iff_eq.mp check)
  rw [Nat.testBit_and,flagsOK D.w hj,Bool.and_true] at eq
  obtain ⟨i,hi,l,hl,ne,a,b⟩ := twoFlags_sound hj eq
  exact ⟨i,hi,l,hl,ne,atJ i hi a,atJ l hl b⟩

end EFL13M33Three.QuadNine.Walk10.Few
