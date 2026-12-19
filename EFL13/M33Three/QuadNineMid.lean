module
public import EFL13.M33Three.QuadNineRows
@[expose] public section
namespace EFL13M33Three.QuadNine
open Finset LL
open EFL13M33Three.Vacancy (outer)
set_option maxHeartbeats 2600000
abbrev Lab := Point → Shade
def middle (p : Lab) (e : Line) : Shade :=
  ⟨(5 * ∑ x ∈ e, (p x).val) % 9, Nat.mod_lt _ (by decide)⟩
def cyclic (L : Line) (p : Lab) (u : Shade) (M : Line) :=
  low (if M = L then u else middle p (M \ L))
structure Rainbow (p : Lab) (u : Shade) (R : Finset Line) : Prop where
  separate : Set.InjOn (middle p) (↑R : Set Line)
  spare : ∀ e ∈ R, middle p e ≠ u

variable {F : Finset Line} {L M N e f : Line} {p : Lab} {u : Shade} {x : Point}

theorem middle_pair (p : Lab) {x y : Point} (h : x ≠ y) :
    (middle p {x,y}).val = (5*((p x).val+(p y).val)) % 9 := by
  simp [middle,h]

theorem edge_at (size : e.card = 2) (m : x ∈ e) : ∃ y ∈ e, x ≠ y ∧ e = {x,y} := by
  obtain ⟨a,b,ab,rfl⟩ := card_eq_two.mp size
  rcases mem_insert.mp m with rfl|v
  · exact ⟨b,by simp,ab,rfl⟩
  · rw [mem_singleton.mp v]
    exact ⟨a,by simp,ab.symm,pair_comm _ _⟩

theorem cancel9 : ∀ i j k : Shade, (5*(i.val+j.val)) % 9 = (5*(i.val+k.val)) % 9 → j = k := by
  decide +kernel

theorem mid_off (lab : Set.InjOn p (↑(outside L) : Set Point))
    (sub : e ⊆ outside L) (size : e.card = 2) (m : x ∈ e) : middle p e ≠ p x := by
  obtain ⟨y,hy,ne,rfl⟩ := edge_at size m
  intro eq
  have v := congrArg Fin.val eq
  rw [middle_pair p ne] at v
  have id9 : ∀ i : Shade, (5*(i.val+i.val)) % 9 = i.val := by decide +kernel
  exact ne (lab (sub m) (sub hy) (cancel9 _ _ _ ((id9 (p x)).trans v.symm)))

theorem mid_separate (lab : Set.InjOn p (↑(outside L) : Set Point))
    (s : e ⊆ outside L) (t : f ⊆ outside L) (a : e.card = 2) (b : f.card = 2)
    (m : x ∈ e) (n : x ∈ f) (eq : middle p e = middle p f) : e = f := by
  obtain ⟨y,hy,xy,rfl⟩ := edge_at a m
  obtain ⟨z,hz,xz,rfl⟩ := edge_at b n
  have v := congrArg Fin.val eq
  rw [middle_pair p xy,middle_pair p xz] at v
  rw [lab (s hy) (t hz) (cancel9 _ _ _ v)]

theorem low_inj : Function.Injective low := by
  intro i j h
  exact Fin.ext (congrArg (fun z : Fin 13 => z.val) h)

theorem off_sub (M L : Line) : M \ L ⊆ outside L :=
  fun _ h => mem_sdiff.mpr ⟨mem_univ _,(mem_sdiff.mp h).2⟩

theorem Quad.painted (S : Quad F L) (zero : (outer F L).card = 0)
    (lab : Set.InjOn p (↑(outside L) : Set Point))
    (rb : ∀ a ∈ L, Rainbow p u (pairsAt F L a)) : Paint F L (cyclic L p u) := by
  constructor
  · intro M hm N hn ne touch eq
    obtain ⟨x,hx,kx⟩ := not_disjoint_iff.mp touch
    have same := low_inj eq
    by_cases xl : x ∈ L
    · have R := rb x xl
      split_ifs at same with ml nl nl
      · exact ne (ml.trans nl.symm)
      · exact R.spare _ (hitAnchor hn nl xl kx) same.symm
      · exact R.spare _ (hitAnchor hm ml xl hx) same
      · have d := R.separate (hitAnchor hm ml xl hx) (hitAnchor hn nl xl kx) same
        exact ne (S.uniquePair (mem_filter.mp hm).1 (mem_filter.mp hn).1 (S.project zero hm ml) d)
    · have ml : M ≠ L := fun e => xl (e ▸ hx)
      have nl : N ≠ L := fun e => xl (e ▸ kx)
      simp only [ml,nl,↓reduceIte] at same
      have pair := S.project zero hm ml
      have d := mid_separate lab (off_sub M L) (off_sub N L) pair (S.project zero hn nl)
        (mem_sdiff.mpr ⟨hx,xl⟩) (mem_sdiff.mpr ⟨kx,xl⟩) same
      exact ne (S.uniquePair (mem_filter.mp hm).1 (mem_filter.mp hn).1 pair d)
  · intro M _
    exact (if M = L then u else middle p (M \ L)).isLt
end EFL13M33Three.QuadNine
