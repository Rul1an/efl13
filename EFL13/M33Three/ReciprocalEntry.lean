module
public import EFL13.M33Three.ReciprocalTransfer
@[expose] public section
namespace EFL13M33Three.QuadNine.Walk10
open Finset EFLOuter
open EFL13Geometry (Family)
open Outside (Rain60)
open Stripe3 (Listed lit allowed avoids marks marks_bit)
set_option maxHeartbeats 3200000
abbrev Card10 := ℕ × ℕ
def record (D : Stripe3.Board) (r : List ℕ) : Card10 := (marks r, possible D r)
def tickets (roots : Rep) (D : Stripe3.Board) (x : ℕ) :=
  ((allRows x).filter (fun r => r.all (allowed roots))).map (record D)
structure Matches (D : Stripe3.Board) (R : Family) (v : Card10) : Prop where
  mem : ∀ i, v.1.testBit i = true ↔ i ∈ R.image mask
  valid : ∀ (k : ℕ) (c : Line → Shade), v.2.testBit k = true →
    (∀ M ∈ R, lit D k M (c M)) → Rain60 c R
  live : ∀ k, v.2.testBit k = true → (Stripe3.full D).testBit k = true

variable {T R S : Family} {roots : List ℕ} {D : Stripe3.Board} {v u : Card10}
theorem match_ticket {x : ℕ} (D : Stripe3.Board) (ls : Listed T roots) (tr : ∀ M ∈ T, M.card = 3) (h : Row firstTen R)
    (size : R.card = x) (sub : R ⊆ net firstTen T) :
    ∃ v ∈ tickets roots D x, Matches D R v := by
  obtain ⟨r,m,eq,_⟩ := allRows_cover x R h size
  have allowedAll : r.all (allowed roots) = true := by
    apply List.all_eq_true.mpr
    intro e he
    have j := List.mem_toFinset.mpr he
    rw [← eq] at j
    obtain ⟨M,n,rfl⟩ := mem_image.mp j
    rcases mem_union.mp (sub n) with t|t
    · have h3 := tr _ t
      have := h.size M n
      omega
    · exact avoids ls (mem_filter.mp t).2
  refine ⟨record D r,List.mem_map.mpr ⟨r,List.mem_filter.mpr ⟨m,allowedAll⟩,rfl⟩,?_⟩
  constructor
  · intro i
    rw [record,eq,List.mem_toFinset]
    exact marks_bit r i
  · exact fun _ _ z valid => rowOK eq z valid
  · exact fun _ z => (good (D := D) (r := r) z).1

theorem Matches.apart (a : Matches D R v) (b : Matches D S u) (d : Disjoint R S) :
    v.1 &&& u.1 = 0 := by
  apply Nat.eq_of_testBit_eq
  intro i
  apply Bool.eq_iff_iff.mpr
  rw [Nat.testBit_and,Bool.and_eq_true,a.mem,b.mem]
  simp only [Nat.zero_testBit,Bool.false_eq_true,iff_false]
  rintro ⟨m,n⟩
  obtain ⟨M,h,rfl⟩ := mem_image.mp m
  obtain ⟨N,j,eq⟩ := mem_image.mp n
  exact disjoint_left.mp d h (mask_injective eq ▸ j)

def Cover (X Y Z : List Card10) := ∀ a ∈ X, ∀ b ∈ Y, ∀ c ∈ Z,
  a.1 &&& b.1 = 0 → a.1 &&& c.1 = 0 → b.1 &&& c.1 = 0 → a.2 &&& b.2 &&& c.2 ≠ 0

def simple (X Y Z : List Card10) := X.all fun a => Y.all fun b =>
  a.1 &&& b.1 != 0 || Z.all fun c => a.1 &&& c.1 != 0 || b.1 &&& c.1 != 0 || a.2 &&& b.2 &&& c.2 != 0

theorem simpleOK {X Y Z : List Card10} (h : simple X Y Z = true) : Cover X Y Z := by
  intro a ha b hb c hc ab ac bc
  have t := List.all_eq_true.mp (List.all_eq_true.mp h a ha) b hb
  simp only [ab,bne_self_eq_false,Bool.false_or] at t
  have v := List.all_eq_true.mp t c hc
  simpa [ac,bc] using v

theorem via {a b c : ℕ} (ok : check roots D = true)
    (test : Cover (tickets roots D a) (tickets roots D b) (tickets roots D c)) : Entry roots a b c := by
  intro T A B C ls tr ra rb rc sa sb sc ab ac bc x y z
  obtain ⟨i,m,h⟩ := match_ticket D ls tr ra x sa
  obtain ⟨j,n,d⟩ := match_ticket D ls tr rb y sb
  obtain ⟨l,p,e⟩ := match_ticket D ls tr rc z sc
  have hit := test i m j n l p (h.apart d ab) (h.apart e ac) (d.apart e bc)
  have ex : ∃ k, (i.2 &&& j.2 &&& l.2).testBit k = true := by
    by_contra! empty
    exact hit (Nat.eq_of_testBit_eq (fun k => by simp [empty k]))
  obtain ⟨k,hk⟩ := ex
  simp only [Nat.testBit_and,Bool.and_eq_true] at hk
  obtain ⟨g,w,f⟩ := colors ls ok (h.live k hk.1.1)
  exact ⟨g,w,h.valid k g hk.1.1 (fun _ q => f _ (sa q)),d.valid k g hk.1.2 (fun _ q => f _ (sb q)),
    e.valid k g hk.2 (fun _ q => f _ (sc q))⟩
end EFL13M33Three.QuadNine.Walk10
