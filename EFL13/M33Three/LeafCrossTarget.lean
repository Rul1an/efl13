module
public import EFL13.M33Three.LeafCrossNorm
@[expose] public section
namespace EFL13M33Three.Cross.Norm

structure Target where
  id : Nat
  a : Nat
  b : Nat
  c : Nat
  d : Nat

def Target.lines (w : Target) := [w.a,w.b,w.c,w.d]
def Target.kind (w : Target) (p : Nat) : Kind :=
  (w.a.testBit p,w.b.testBit p,w.c.testBit p,w.d.testBit p)
def Target.pop (w : Target) (k : Kind) :=
  ((List.range 13).filter fun p => w.kind p == k).length

def Target.accept (w : Target) (lib : List (List Nat)) (s : Sig) (z : Kind) :=
  let ref := lib[w.id]?.getD []
  (w.lines.all fun t => decide (t < 2048) && ref.contains t) &&
  (ref.all fun t => w.lines.contains t) &&
  (w.kind 10 == z) &&
  (kinds.all fun k => w.pop k == s.want k)

def jobs (ss : List Sig) : List (Sig × Kind) :=
  ss.flatMap fun s => (kinds.filter s.mark).map fun z => (s,z)

def validate (lib : List (List Nat)) : List (Sig × Kind) → List Target → Bool
  | [], [] => true
  | (s,z)::ts, w::ws => w.accept lib s z && validate lib ts ws
  | _, _ => false

def Won (lib : List (List Nat)) (ss : List Sig) :=
  ∀ s ∈ ss, ∀ z, s.mark z → ∃ w : Target, w.accept lib s z

theorem validateSound {lib : List (List Nat)} {js : List (Sig × Kind)} {ws : List Target}
    (ok : validate lib js ws) {s z} (m : (s,z) ∈ js) : ∃ w : Target, w.accept lib s z := by
  induction js generalizing ws with
  | nil => simp at m
  | cons p ps ih =>
    obtain ⟨i,j⟩ := p
    cases ws with
    | nil => simp [validate] at ok
    | cons w tail =>
      obtain ⟨h,t⟩ := Bool.and_eq_true_iff.mp ok
      rcases List.mem_cons.mp m with e|k
      · cases e
        exact ⟨w,h⟩
      · exact ih t k

theorem win {lib : List (List Nat)} {ss : List Sig} (ws : List Target)
    (ok : validate lib (jobs ss) ws) : Won lib ss := by
  intro s h z m
  exact validateSound ok (List.mem_flatMap.mpr ⟨s,h,List.mem_map.mpr
    ⟨z,List.mem_filter.mpr ⟨memKinds z,m⟩,rfl⟩⟩)

end EFL13M33Three.Cross.Norm
