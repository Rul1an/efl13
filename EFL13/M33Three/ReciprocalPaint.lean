module
public import EFL13.M33Three.ReciprocalWalk
public import EFL13.M33Three.QuadNineIndex3
public import EFL13.M33Three.ReciprocalBank
@[expose] public section
namespace EFL13M33Three.QuadNine.Walk10
open Finset EFLOuter
open EFL13Geometry (Family)
open Outside (Rain60)
set_option maxHeartbeats 3200000
variable {e Y : Line}
theorem genTen {k : ℕ} (size : e.card = k) (sub : e ⊆ Y) (inside : Y ⊆ firstTen) :
    mask e ∈ gen [] 10 k (mask Y) := by
  have h := gen_complete [] 10 k (mask Y) (e.map Fin.valEmbedding) (by decide)
    (by
      intro x hx
      obtain ⟨z,hz,rfl⟩ := mem_map.mp hx
      obtain ⟨i,_,rfl⟩ := mem_map.mp (inside (sub hz))
      exact i.isLt)
    (by rw [card_map,size])
    (fun x hx => (testBit_mask _ x).mpr (map_subset_map.mpr sub hx))
    (by intros;simp [adj])
  simpa [mask,sum_map] using h

def pivot (m : ℕ) := ((List.range 10).find? m.testBit).getD 0

theorem firstVertex (sub : Y ⊆ firstTen) (pos : Y.Nonempty) :
    ∃ x ∈ Y, pivot (mask Y) = x.val := by
  unfold pivot
  cases h : (List.range 10).find? (mask Y).testBit with
  | none =>
    obtain ⟨x,hx⟩ := pos
    obtain ⟨i,_,rfl⟩ := mem_map.mp (sub hx)
    exact False.elim ((List.find?_eq_none.mp h) (tenEmb i).val
      (List.mem_range.mpr i.isLt) ((bit_mask _ _).mpr hx))
  | some j =>
    have hit := (testBit_mask Y j).mp (List.find?_some h)
    obtain ⟨x,hx,rfl⟩ := mem_map.mp hit
    exact ⟨x,hx,rfl⟩
def partitions : ℕ → ℕ → List (List ℕ)
  | 0,_ => [[]]
  | k+1,m =>
    ((gen [] 10 2 m).filter (fun t => t.testBit (pivot m))).flatMap fun t =>
      (partitions k (m ^^^ t)).map (fun r => t :: r)
def allRows (k : ℕ) := (gen [] 10 (2*k) 1023).flatMap (partitions k)

theorem partitions_cover (k : ℕ) (R : Family) (h : Row firstTen R) (size : R.card = k) :
    ∃ r ∈ partitions k (mask (support R)), R.image mask = r.toFinset ∧ r.length = k := by
  induction k generalizing R with
  | zero =>
    rw [card_eq_zero.mp size]
    exact ⟨[],by simp [partitions],by simp,rfl⟩
  | succ k ih =>
    have pos : (support R).Nonempty := card_pos.mp (by rw [h.card,size];omega)
    obtain ⟨x,hx,pv⟩ := firstVertex h.subset pos
    obtain ⟨e,he,i⟩ := mem_biUnion.mp hx
    have sub : e ⊆ support R := fun _ hz => mem_biUnion.mpr ⟨e,he,hz⟩
    have edge := genTen (h.size e he) sub h.subset
    obtain ⟨r,hr,eq,count⟩ := ih (R.erase e) (h.erase e) (by rw [card_erase_of_mem he,size];omega)
    refine ⟨mask e :: r,?_,?_,by simp [count]⟩
    · rw [partitions]
      apply List.mem_flatMap.mpr
      refine ⟨mask e,List.mem_filter.mpr ⟨edge,?_⟩,List.mem_map.mpr ⟨r,?_,rfl⟩⟩
      · rw [pv]
        exact (bit_mask _ _).mpr i
      · rw [h.peel he];exact hr
    · conv => lhs;rw [← insert_erase he]
      rw [image_insert,eq,List.toFinset_cons]

theorem allRows_cover (k : ℕ) (R : Family) (h : Row firstTen R) (size : R.card = k) :
    ∃ r ∈ allRows k, R.image mask = r.toFinset ∧ r.length = k := by
  obtain ⟨r,hr,d⟩ := partitions_cover k R h size
  have g := genTen (k := 2*k) (h.card.trans (by rw [size])) h.subset (Subset.rfl : firstTen ⊆ firstTen)
  rw [firstMask] at g
  exact ⟨r,List.mem_flatMap.mpr ⟨_,g,hr⟩,d⟩
variable {M : Line}
def edges (roots : List ℕ) := roots ++ (gen [] 10 2 1023).filter (Stripe3.allowed roots)
theorem listed_edges {T : Finset Line} {roots : List ℕ} (ls : Stripe3.Listed T roots)
    (h : M ∈ net firstTen T) : mask M ∈ edges roots := by
  rcases mem_union.mp h with k|k
  · apply List.mem_append_left
    apply List.mem_toFinset.mp
    rw [← ls]
    exact mem_image_of_mem _ k
  obtain ⟨i,j⟩ := mem_filter.mp k
  obtain ⟨a,b⟩ := mem_powersetCard.mp i
  have g := genTen b a (Subset.rfl : firstTen ⊆ firstTen)
  rw [firstMask] at g
  exact List.mem_append_right _ (List.mem_filter.mpr ⟨g,Stripe3.avoids ls j⟩)
def check (roots : List ℕ) (D : Stripe3.Board) :=
  let es := edges roots
  es.all fun m => ((Stripe3.spread D.w (D.ink m) 9 &&& Stripe3.full D) == Stripe3.full D) &&
    es.all fun n => m == n || (m &&& n) == 0 || (D.ink m &&& D.ink n) == 0

variable {T : Finset Line} {roots : List ℕ} {D : Stripe3.Board} {k : ℕ}
theorem colors (ls : Stripe3.Listed T roots) (ok : check roots D = true)
    (live : (Stripe3.full D).testBit k = true) :
    ∃ c : Line → Shade, Works firstTen T c ∧ ∀ M ∈ net firstTen T, Stripe3.lit D k M (c M) := by
  classical
  unfold check at ok
  simp only [List.all_eq_true,Bool.and_eq_true,beq_iff_eq,Bool.or_eq_true] at ok
  have avail (M : Line) (h : M ∈ net firstTen T) : ∃ v, Stripe3.lit D k M v := by
    have r := (ok _ (listed_edges ls h)).1
    have y := r
    have b := congrArg (fun z : ℕ => z.testBit k) y
    simp only [Nat.testBit_and,live,Bool.and_true] at b
    obtain ⟨j,hj,e⟩ := (Stripe3.spread_bit 9).mp b
    exact ⟨⟨j,hj⟩,e⟩
  let c (M : Line) := if h : M ∈ net firstTen T then Classical.choose (avail M h) else (0 : Shade)
  have pick (M : Line) (h : M ∈ net firstTen T) : Stripe3.lit D k M (c M) := by
    simp only [c,dite_eq_left h]
    exact Classical.choose_spec (avail M h)
  refine ⟨c,?_,pick⟩
  intro M m N n ne hit eq
  have g := (ok _ (listed_edges ls m)).2 _ (listed_edges ls n)
  rcases g with (same|zero)|sep
  · exact ne (mask_injective same)
  · obtain ⟨x,a,b⟩ := not_disjoint_iff.mp hit
    exact Stripe3.clash zero ((bit_mask _ x).mpr a) ((bit_mask _ x).mpr b)
  · have litM := pick M m
    rw [eq] at litM
    exact Stripe3.clash sep litM (pick N n)

def possible (D : Stripe3.Board) (r : List ℕ) := Stripe3.full D ^^^ (Stripe3.full D &&& Stripe3.spread D.w (Stripe3.clashes D r) 9)
variable {r : List ℕ}
theorem good (h : (possible D r).testBit k = true) :
    (Stripe3.full D).testBit k = true ∧ (Stripe3.spread D.w (Stripe3.clashes D r) 9).testBit k = false := by
  rw [possible,Nat.testBit_xor,Nat.testBit_and] at h
  cases a : (Stripe3.full D).testBit k <;> cases b : (Stripe3.spread D.w (Stripe3.clashes D r) 9).testBit k <;> simp_all

theorem rowOK {R : Finset Line} {c : Line → Shade}
    (ls : R.image mask = r.toFinset) (h : (possible D r).testBit k = true)
    (valid : ∀ M ∈ R, Stripe3.lit D k M (c M)) : Rain60 c R := by
  have both := (good h).2
  have inside (M : Line) (m : M ∈ R) : mask M ∈ r := by
    rw [← List.mem_toFinset,← ls]
    exact mem_image_of_mem _ m
  · intro M m N n eq
    by_contra ne
    have q := valid M m
    rw [eq] at q
    have clashBit := Stripe3.jam (inside M m) (inside N n) (fun e => ne (mask_injective e)) q (valid N n)
    have high := (Stripe3.spread_bit (w := D.w) 9).mpr ⟨(c N).val,(c N).isLt,clashBit⟩
    exact Bool.false_ne_true (both.symm.trans high)
end EFL13M33Three.QuadNine.Walk10
