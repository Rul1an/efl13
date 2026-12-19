module
public import EFL13.M33Three.QuadNineKey
@[expose] public section
namespace EFL13M33Three.QuadNine
open Finset EFLOuter
open EFL13Geometry (Family)
set_option maxHeartbeats 3200000
abbrev Entry := ℕ × ℕ
def stripe (s m : ℕ) (c : Entry) := (c.2 &&& m) <<< (945 * tone s c.1)
def scan (s u m : ℕ) : Columns → ℕ → Bool
  | [],_ => true
  | c :: cs,used =>
    let z := stripe s m c
    (z == 0 || (tone s c.1 != u && (z &&& used) == 0)) && scan s u m cs (used ||| z)
variable {s u m i z : ℕ} {a b : Entry} {T : Columns}

theorem stripe_bit (s : ℕ) (h : a.2.testBit i = true) (hit : m.testBit i = true) :
    (stripe s m a).testBit (945*tone s a.1+i) = true := by
  rw [stripe,Nat.testBit_shiftLeft,Nat.add_sub_cancel_left,Nat.testBit_and,h,hit]
  simp

theorem clearBit (h : scan s u m T z = true) (mem : a ∈ T)
    (hi : a.2.testBit i = true) (hit : m.testBit i = true) :
    tone s a.1 ≠ u ∧ z.testBit (945*tone s a.1+i) = false := by
  induction T generalizing z with
  | nil => contradiction
  | cons c cs ih =>
    simp only [scan,Bool.and_eq_true,Bool.or_eq_true,beq_iff_eq,bne_iff_ne] at h
    rcases List.mem_cons.mp mem with rfl|t
    · have bit := stripe_bit s hi hit
      rcases h.1 with zero|⟨ne,d⟩
      · simp [zero] at bit
      · refine ⟨ne,?_⟩
        have v := congrArg (fun w : ℕ => w.testBit (945*tone s a.1+i)) d
        simpa [Nat.testBit_and,bit] using v
    · obtain ⟨n,d⟩ := ih h.2 t
      rw [Nat.testBit_or,Bool.or_eq_false_iff] at d
      exact ⟨n,d.1⟩

theorem scan_inj (h : scan s u m T z = true) (ma : a ∈ T) (mb : b ∈ T)
    (ha : a.2.testBit i = true) (hb : b.2.testBit i = true) (hit : m.testBit i = true)
    (eq : tone s a.1 = tone s b.1) : a = b := by
  induction T generalizing z with
  | nil => contradiction
  | cons c cs ih =>
    simp only [scan,Bool.and_eq_true] at h
    rcases List.mem_cons.mp ma with rfl|v <;> rcases List.mem_cons.mp mb with rfl|w
    · rfl
    · have d := (clearBit h.2 w hb hit).2
      rw [← eq,Nat.testBit_or,stripe_bit s ha hit] at d
      simp at d
    · have d := (clearBit h.2 v ha hit).2
      rw [eq,Nat.testBit_or,stripe_bit s hb hit] at d
      simp at d
    · exact ih h.2 v w

theorem scan_rain {R : Family} {k : ℕ} {v : Shade} (valid : columnsOK k T = true)
    (h : scan s v.val m T z = true) (row : Row firstNine R) (atR : atRow k R i)
    (hit : m.testBit i = true) : Rainbow (label s) v R := by
  constructor
  · intro e he f hf d
    obtain ⟨a,ma,ea,ha⟩ := col_exists valid row atR he
    obtain ⟨b,mb,eb,hb⟩ := col_exists valid row atR hf
    have eq : tone s a.1 = tone s b.1 := by
      rw [ea,eb,tone_eq s (row.inside e he),tone_eq s (row.inside f hf),d]
    exact mask_injective (ea.symm.trans ((congrArg Prod.fst (scan_inj h ma mb ha hb hit eq)).trans eb))
  · intro e he d
    obtain ⟨a,ma,ea,ha⟩ := col_exists valid row atR he
    apply (clearBit h ma ha hit).1
    rw [ea,tone_eq s (row.inside e he),d]
end EFL13M33Three.QuadNine
