module
public import EFL13.M33Three.LeafCrossMove
@[expose] public section
namespace EFL13M33Three.Cross.Norm
open Grid
def slots (t os : List Nat) := os.flatMap fun a =>
  ((os.filter fun b => decide (a < b) && compatible a b && capped (a::b::t))).map fun b => (a,b)

abbrev Ticket := (Nat × Nat) × Move
def ticket (t : List Nat) (r : Ticket) := r.2.check (r.1.1::r.1.2::t)
def Covered (t : List Nat) := ∀ a b, Listed t a b → ∃ w : Move, w.check (a::b::t)


theorem replay {α β : Type} {bank : List (α × β)} {xs : List α}
    (f : α → β → Bool) (all : xs = bank.map Prod.fst)
    (ok : bank.all (fun r => f r.1 r.2)) (v : α) (m : v ∈ xs) :
    ∃ w, f v w = true := by
  rw [all] at m
  obtain ⟨⟨a,b⟩,k,d⟩ := List.mem_map.mp m
  change a = v at d
  subst a
  exact ⟨b,List.all_eq_true.mp ok (v,b) k⟩

theorem inSlots {t os : List Nat} {a b : Nat}
    (x : a ∈ os) (y : b ∈ os) (lt : a < b) (co : compatible a b) (cap : capped (a::b::t)) :
    (a,b) ∈ slots t os := by
  refine List.mem_flatMap.mpr ⟨a,x,List.mem_map.mpr ⟨b,List.mem_filter.mpr ⟨y,?_⟩,rfl⟩⟩
  exact Bool.and_eq_true_iff.mpr ⟨Bool.and_eq_true_iff.mpr ⟨decide_eq_true lt,co⟩,cap⟩

theorem placeSlot {t os : List Nat} {a b : Nat} (e : options t = os) (h : Listed t a b) :
    (a,b) ∈ slots t os :=
  inSlots (e ▸ h.1) (e ▸ h.2.1) h.2.2.1 h.2.2.2.1 h.2.2.2.2

theorem coveredBy {t os : List Nat} {bank : List Ticket} (e : options t = os)
    (all : slots t os = bank.map Prod.fst) (ok : bank.all (ticket t)) : Covered t :=
  fun a b h => replay (fun (v : Nat × Nat) (w : Move) => w.check (v.1::v.2::t)) all ok (a,b) (placeSlot e h)

theorem bySeats (ok : ∀ t ∈ seeds, Covered t) : CoreNF := by
  apply coreReduction
  intro Q g t a b h listed modl
  obtain ⟨w,r⟩ := ok t h a b listed
  exact Move.transfer r modl (by simp)

end EFL13M33Three.Cross.Norm
