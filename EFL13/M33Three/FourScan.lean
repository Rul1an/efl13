module
public import EFL13.M33Three.TwoSpare
@[expose] public section
namespace EFL13M33Three.FourSpare
open EFL13Geometry EFL13Completion EFL13RankSixCatalogue EFL13M33Stars ExtraPalette TwoSpare Finset
def slot (e : Entry) := e.1 <<< (13*e.2.val)

def scan (used : Nat) : List Entry → Bool
  | [] => true
  | r :: rs => (slot r &&& used == 0) && scan (used ||| slot r) rs

theorem clear {rs : List Entry} {used : Nat} (h : scan used rs = true) :
    ∀ e ∈ rs, slot e &&& used = 0 := by
  induction rs generalizing used with
  | nil => simp
  | cons r rs ih =>
    obtain ⟨eq,next⟩ := Bool.and_eq_true_iff.mp h
    intro e he
    rcases List.mem_cons.mp he with rfl|mem
    · exact beq_iff_eq.mp eq
    have := ih next _ mem
    rw [Nat.and_or_distrib_left] at this
    exact (Nat.or_eq_zero_iff.mp this).1

theorem safe {rs : List Entry} {used : Nat} (h : scan used rs = true) :
    ∀ e ∈ rs, ∀ f ∈ rs, e ≠ f → slot e &&& slot f = 0 := by
  induction rs generalizing used with
  | nil => simp
  | cons r rs ih =>
    obtain ⟨_,next⟩ := Bool.and_eq_true_iff.mp h
    have prior (e) (he : e ∈ rs) : slot e &&& slot r = 0 := by
      have := clear next e he
      rw [Nat.and_or_distrib_left] at this
      exact (Nat.or_eq_zero_iff.mp this).2
    intro e he f hf ne
    rcases List.mem_cons.mp he with rfl|m <;> rcases List.mem_cons.mp hf with eq|n
    · exact (ne eq.symm).elim
    · rw [Nat.and_comm]; exact prior f n
    · rw [eq]; exact prior e m
    exact ih next _ m _ n ne

theorem valid_scan {rs : List Entry} (h : scan 0 rs = true) : correct rs = true := by
  apply List.all_eq_true.mpr
  intro e he
  apply List.all_eq_true.mpr
  intro f hf
  simp only [Bool.or_eq_true,bne_iff_ne,beq_iff_eq]
  by_cases a : e.2 = f.2
  · by_cases b : e.1 = f.1
    · exact .inl (.inr b)
    have z := safe h e he f hf (fun eq => b (congrArg Prod.fst eq))
    simp only [slot,a,← Nat.shiftLeft_and_distrib,Nat.shiftLeft_eq_zero_iff] at z
    exact .inr z
  exact .inl (.inl a)

def paint : List Nat → Nat → List Entry
  | [],_ => []
  | t::ts,k => (t,Fin.ofNat 13 (k%11)) :: paint ts (k/11)

theorem masks (ts : List Nat) (k : Nat) : (paint ts k).map Prod.fst = ts := by
  induction ts generalizing k with
  | nil => rfl
  | cons t ts ih => simp [paint,ih]

theorem limit (ts : List Nat) (k : Nat) : (paint ts k).all (fun e => decide (e.2.val < 11)) = true := by
  induction ts generalizing k with
  | nil => rfl
  | cons t ts ih =>
    apply Bool.and_eq_true_iff.mpr
    refine ⟨decide_eq_true ?_,ih _⟩
    change (k%11)%13 < 11
    omega
end EFL13M33Three.FourSpare
