module
public import EFL13.M33Three.ReciprocalHands
@[expose] public section
namespace EFL13M33Three.Outside.SmallBook.Seven
open EFL13Geometry EFL13Completion EFLMask Finset
variable {Q : Family}
set_option maxHeartbeats 6400000

abbrev Duo := ℕ × ℕ
def edge (i j : I) := 2^(1+i.val) + 2^(1+j.val)
def duo (a b c d : I) : Duo :=
  (min (edge a b) (edge c d),max (edge a b) (edge c d))
def choices (i : I) : List Duo :=
  match i.val with
  | 0 => [(12,48),(12,80),(12,96),(20,40),(20,72),(20,96),(24,36),(24,68),(24,96),(36,72),(36,80),(40,68),(40,80),(48,68),(48,72)]
  | 1 => [(10,48),(10,80),(10,96),(18,40),(18,72),(18,96),(24,34),(24,66),(24,96),(34,72),(34,80),(40,66),(40,80),(48,66),(48,72)]
  | 2 => [(6,48),(6,80),(6,96),(18,36),(18,68),(18,96),(20,34),(20,66),(20,96),(34,68),(34,80),(36,66),(36,80),(48,66),(48,68)]
  | 3 => [(6,40),(6,72),(6,96),(10,36),(10,68),(10,96),(12,34),(12,66),(12,96),(34,68),(34,72),(36,66),(36,72),(40,66),(40,68)]
  | 4 => [(6,24),(6,72),(6,80),(10,20),(10,68),(10,80),(12,18),(12,66),(12,80),(18,68),(18,72),(20,66),(20,72),(24,66),(24,68)]
  | _ => [(6,24),(6,40),(6,48),(10,20),(10,36),(10,48),(12,18),(12,34),(12,48),(18,36),(18,40),(20,34),(20,40),(24,34),(24,36)]

set_option maxHeartbeats 24000000 in
theorem enough : ∀ i a b c d : I, apart i a b c d → duo a b c d ∈ choices i := by
  unfold apart
  decide +kernel

def wing (i : I) := 2^(7+i.val)
def three (i : I) (r : Duo) : List ℕ :=
  [wing i + (1 + 2^(1+i.val)), wing i + r.1, wing i + r.2]
def push (r : Duo) (u : List ℕ) := r.1 :: r.2 :: u
def free (u : List ℕ) (r : Duo) := !u.contains r.1 && !u.contains r.2
def grow : List I → List ℕ → List ℕ → List (List ℕ)
  | [],_,a => [a]
  | i::is,u,a => ((choices i).filter (free u)).flatMap
      (fun r => grow is (push r u) (three i r ++ a))
def start : Duo := (12,48)
def seconds := (choices 1).filter (free (push start []))
def layer (r : Duo) := grow [2,3,4,5] (push r (push start [])) (three 1 r ++ three 0 start)

def valid (ts : List ℕ) (v : ℕ) :=
  decide (ts.length = 18) && decide ts.Nodup &&
    ok (ts,(EFLPacked.readClasses 13 v).1)
def zip : List (List ℕ) → List ℕ → Bool
  | [],[] => true
  | t::ts,v::vs => valid t v && zip ts vs
  | _,_ => false

def Certified (t : List ℕ) := t.length = 18 ∧ t.Nodup ∧ ∃ g, ok (t,g) = true
theorem zip_ok {ts : List (List ℕ)} {vs : List ℕ} (h : zip ts vs = true) :
    ∀ t ∈ ts, Certified t := by
  induction ts generalizing vs with
  | nil => simp
  | cons a rest ih =>
    cases vs with
    | nil => simp [zip] at h
    | cons b tail =>
      rw [zip,Bool.and_eq_true] at h
      intro t m
      rcases List.mem_cons.mp m with rfl|u
      · have val := h.1
        simp only [valid,Bool.and_eq_true,decide_eq_true_eq] at val
        exact ⟨val.1.1,val.1.2,_,val.2⟩
      exact ih h.2 t u

def Layers := ∀ r ∈ seconds, ∀ t ∈ layer r, Certified t
end EFL13M33Three.Outside.SmallBook.Seven
