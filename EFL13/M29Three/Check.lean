module
public import EFL13.M29Three.Geometry
public import EFL13.M29Three.Move
@[expose] public section
namespace EFLM29Three.Check
open Finset EFL13Geometry EFL13Completion EFLRestColours EFLM29Three.Geometry EFLM29Three.Move EFLM30Two.Transport
abbrev Entry := (Nat × Nat × Nat) × Nat × Nat × Nat
def verify (es : List Nat) (classes : List (List Nat)) (r : Entry) :=
  match classes[r.2.1]? with
  | none => false
  | some dst => invOK r.2.2.1 r.2.2.2 && decide (((es++triple r.1).map (rename r.2.2.1)).toFinset = dst.toFinset)
theorem verify_sound (es : List Nat) (classes : List (List Nat)) (ok : ∀ k ∈ classes, Sol k)
    (r : Entry) (hit : verify es classes r = true) : Sol (es++triple r.1) := by
  unfold verify at hit
  split at hit
  · contradiction
  next dst eq =>
    obtain ⟨iv,im⟩ := Bool.and_eq_true_iff.mp hit
    exact transfer iv (of_decide_eq_true im) (ok dst (List.mem_of_getElem? eq))

def part (os flags : Nat) (sources qs : List Nat) := sources.flatMap (fun a =>
  ((qs.filter (admissible flags os a)).map (fun b => (a,b,ends os a b))))
def Covered (es : List Nat) (ts : List (Nat × Nat × Nat)) :=
  ∀ t ∈ ts, Sol (es++triple t)
theorem certify (es : List Nat) (classes : List (List Nat)) (ok : ∀ k ∈ classes, Sol k)
    {ts} (rs : List Entry) (all : rs.all (verify es classes) = true) (cover : ts = rs.map Prod.fst) :
    Covered es ts := by
  intro t ht
  obtain ⟨r,hr,rfl⟩ := List.mem_map.mp (cover ▸ ht)
  exact verify_sound es classes ok r (List.all_eq_true.mp all _ hr)
theorem join (es : List Nat) (o f : Nat) (qs : List Nat) (xs : List (List Nat))
    (eq : qs = xs.flatten) (ok : ∀ as ∈ xs, Covered es (part o f as qs)) : Covered es (placements o f qs) := by
  intro t ht
  obtain ⟨a,ha,mem⟩ := List.mem_flatMap.mp ht
  obtain ⟨as,has,hin⟩ := List.mem_flatten.mp (eq ▸ ha)
  exact ok as has t (List.mem_flatMap.mpr ⟨a,hin,mem⟩)

def GraphOK (D : Family) := ∀ Q : Family, EFLLeeg15.Lineair Q → (∀ L ∈ Q, L.card ≤ 4) →
  count Q 4 = 3 → count Q 3 ≤ 20 → EFLMixedPairs.pairs Q = D → Colorable Q
theorem apply_space (es : List Nat) (bound : ∀ m ∈ es, m < 8192) (qs : List Nat) (f o : Nat)
    (eq : qs = quads es) (ff : f = bits qs) (oo : o = EFLMask.mask (EFLMixedPairs.oddSites (rawFamily es)))
    (done : Covered es (placements o f qs)) : GraphOK (rawFamily es) := by
  intro Q g cap q3 _ de
  obtain ⟨t,mt,sk⟩ := covers g cap q3 bound de
  subst o f qs
  exact done t mt Q g sk
end EFLM29Three.Check
