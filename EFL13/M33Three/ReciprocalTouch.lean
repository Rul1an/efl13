module
public import EFL13.M33Three.ReciprocalEarly
public import EFL13.M33Three.ReciprocalBroadcast
@[expose] public section
namespace EFL13M33Three.QuadNine.Walk10.Few
open Finset EFLOuter
open EFL13Geometry (Family)
open Stripe3 (lit Listed)
set_option maxHeartbeats 3600000
variable {T A B C : Family} {D : Stripe3.Board} {roots r : Rep} {k : ℕ}

def layers (w : ℕ) (f : ℕ → ℕ) : ℕ → ℕ
  | 0 => 0
  | n+1 => Batch.combine w (f n) (layers w f n)

theorem shared {w n : ℕ} {f g : ℕ → ℕ} {i : ℕ}
    (a : (layers w f n).testBit i = true) (b : (layers w g n).testBit i = true) :
    ∃ j < n, ∃ k < w, (f j).testBit k = true ∧ (g j).testBit k = true := by
  induction n generalizing i with
  | zero => simp [layers] at a
  | succ n ih =>
    rw [layers] at a b
    by_cases h : i < w
    · rw [Batch.low _ _ h] at a b
      exact ⟨n,by omega,i,h,a,b⟩
    rw [show i = w+(i-w) by omega,Batch.high] at a b
    obtain ⟨j,l,x⟩ := ih a b
    exact ⟨j,by omega,x⟩

theorem unpack {i : ℕ} (h : (Stripe3.pack D r).testBit i = true) :
    ∃ m ∈ r, (D.ink m).testBit i = true := by
  induction r with
  | nil => simp [Stripe3.pack] at h
  | cons m ms ih =>
    rw [Stripe3.pack,Nat.testBit_or,Bool.or_eq_true] at h
    rcases h with a|b
    · exact ⟨m,by simp,a⟩
    obtain ⟨n,u,v⟩ := ih b
    exact ⟨n,List.mem_cons_of_mem _ u,v⟩

/-- Prefer shade i wherever it is lit, even if a board were to offer multiple shades. -/
theorem prefer (ls : Listed T roots) (ok : check roots D = true)
    (live : (Stripe3.full D).testBit k = true) (i : Shade) :
    ∃ g, Works firstTen T g ∧ (∀ M ∈ net firstTen T, lit D k M (g M)) ∧
      ∀ M, lit D k M i → g M = i := by
  classical
  obtain ⟨c,_,pick⟩ := colors ls ok live
  let g (M : Line) := if lit D k M i then i else c M
  have valid (M : Line) (m : M ∈ net firstTen T) : lit D k M (g M) := by
    unfold g
    split
    · assumption
    · exact pick _ m
  refine ⟨g,?_,valid,fun M h => by simp [g,h]⟩
  unfold check at ok
  simp only [List.all_eq_true,Bool.and_eq_true,beq_iff_eq,Bool.or_eq_true] at ok
  intro M m N n ne hit eq
  have h := (ok _ (listed_edges ls m)).2 _ (listed_edges ls n)
  rcases h with (same|zero)|sep
  · exact ne (mask_injective same)
  · obtain ⟨x,a,b⟩ := not_disjoint_iff.mp hit
    exact Stripe3.clash zero ((bit_mask _ x).mpr a) ((bit_mask _ x).mpr b)
  have p := valid M m
  rw [eq] at p
  exact Stripe3.clash sep p (valid N n)

def touch (D : Stripe3.Board) (r : Rep) (i : ℕ) :=
  possible D r &&& (Stripe3.pack D r >>> (D.w*i))

theorem seen {i : Shade} {g : Line → Shade} (ls : A.image mask = r.toFinset)
    (pref : ∀ M, lit D k M i → g M = i)
    (h : (touch D r i.val).testBit k = true) : i ∈ A.image g := by
  rw [touch,Nat.testBit_and,Bool.and_eq_true,Nat.testBit_shiftRight] at h
  obtain ⟨m,t,u⟩ := unpack h.2
  have q := List.mem_toFinset.mpr t
  rw [← ls] at q
  obtain ⟨M,p,rfl⟩ := mem_image.mp q
  exact mem_image.mpr ⟨M,p,pref _ u⟩

def mark (D : Stripe3.Board) (r : Rep) : Card10 :=
  (Stripe3.marks r,layers D.w (touch D r) 9)

def tickets (roots : Rep) (D : Stripe3.Board) (x : ℕ) :=
  (Pool.grow roots (10-x) x 1023).map (mark D)

theorem rowList {x : ℕ} (ls : Listed T roots) (tr : ∀ M ∈ T, M.card = 3)
    (h : Row firstTen A) (size : A.card = x) (sub : A ⊆ net firstTen T) :
    ∃ r ∈ Pool.grow roots (10-x) x 1023, A.image mask = r.toFinset := by
  have small : x ≤ 10 := by
    have le := card_le_card h.subset
    rw [h.card,size,firstTen,card_map,card_univ,Fintype.card_fin] at le
    omega
  rw [← firstMask]
  exact Pool.cover ls tr (10-x) x firstTen Subset.rfl
    (by rw [firstTen,card_map,card_univ,Fintype.card_fin];omega) A h size sub

theorem distinct {s : Rep} (x : A.image mask = r.toFinset) (y : B.image mask = s.toFinset)
    (ab : Disjoint A B) : Stripe3.marks r &&& Stripe3.marks s = 0 := by
  apply Nat.eq_of_testBit_eq
  intro i
  apply Bool.eq_iff_iff.mpr
  rw [Nat.testBit_and,Bool.and_eq_true,Stripe3.marks_bit,Stripe3.marks_bit,
    ← List.mem_toFinset,← List.mem_toFinset (l := s),← x,← y]
  simp only [Nat.zero_testBit,Bool.false_eq_true,iff_false]
  rintro ⟨m,n⟩
  obtain ⟨M,h,rfl⟩ := mem_image.mp m
  obtain ⟨N,j,eq⟩ := mem_image.mp n
  exact disjoint_left.mp ab h (mask_injective eq ▸ j)

end EFL13M33Three.QuadNine.Walk10.Few
