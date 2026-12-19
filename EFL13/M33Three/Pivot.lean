module
public import EFL13.M33Three.Matchings
@[expose] public section
namespace EFL13M33Stars

abbrev mask (x : Nat) := 1 <<< x
def points := List.range 13

def legalEdges (anchors : List Nat) (p : Nat) : List Nat := points.flatMap fun x =>
  (points.filter (fun y => x < y && x != p && y != p && anchors.all (fun a =>
    let k := a &&& (mask p ||| mask x ||| mask y)
    k &&& (k - 1) == 0))).map (fun y => mask x ||| mask y)

def image (w m : Nat) : Nat := points.foldl (fun acc x =>
  if m.testBit x then acc ||| mask ((w >>> (4*x)) &&& 15) else acc) 0

def core (as : List Nat) (p : Nat) (es : List Nat) : List Nat :=
  let fixed := (as.filter (fun a => a.testBit p)) ++ es.map (fun e => mask p ||| e)
  let used := fixed.foldl (· ||| ·) (mask p)
  as ++ es.map (fun e => mask p ||| e) ++
    (points.filter (fun x => !used.testBit x)).map (fun x => mask p ||| mask x)

/-- A bijection of the thirteen points fixes the pivot and each anchor, and the
image of the full fixed core, including the forced pairs, equals the archived root. -/
def accepts (as : List Nat) (p : Nat) (roots : List (List Nat)) (m : List Nat) (w : Nat × Nat) : Bool :=
  let f := image w.2
  match roots[w.1]? with
  | none => false
  | some target =>
    let mapped := (core as p m).map f
    f 8191 == 8191 && f (mask p) == mask p && as.all (fun a => f a == a) &&
      mapped.all target.contains && target.all mapped.contains

def validate (ok : List Nat → Nat × Nat → Bool) : List (List Nat) → List (Nat × Nat) → Bool
  | [], [] => true
  | m::ms, w::ws => ok m w && validate ok ms ws
  | _, _ => false

theorem witness_of_validate (ok : List Nat → Nat × Nat → Bool)
    {ms ws} (h : validate ok ms ws = true) {m} (hm : m ∈ ms) : ∃ w, ok m w = true := by
  induction ms generalizing ws with
  | nil => simp at hm
  | cons a tail ih =>
    cases ws with
    | nil => simp [validate] at h
    | cons w rest =>
      obtain ⟨hw,ht⟩ := Bool.and_eq_true_iff.mp h
      rcases List.mem_cons.mp hm with rfl | hm
      · exact ⟨w,hw⟩
      · exact ih ht hm

theorem covers_star (as : List Nat) (p : Nat) (roots : List (List Nat)) (ws : List (Nat × Nat))
    (h : validate (accepts as p roots) (enumerate (legalEdges as p)) ws = true)
    (chosen : Nat → Bool) (disj : ((legalEdges as p).filter chosen).Pairwise (fun a b => a &&& b = 0)) :
    ∃ w, accepts as p roots ((legalEdges as p).filter chosen) w = true :=
  witness_of_validate _ h (covers_filter _ chosen disj)

end EFL13M33Stars
