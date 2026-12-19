module
public import EFL13.M33Three.QuadNineCycle
@[expose] public section
namespace EFL13M33Three.QuadNine
open Finset LL EFL13Completion
open EFL13M33Three.Vacancy (outer deg)
set_option maxHeartbeats 3600000
variable {F : Finset Line} {L M N : Line} {p : Lab} {u : Shade}
def wants (F : Finset Line) (L : Line) :=
  (hidden F L).filter (fun x => 0 < deg (outer F L) x)

theorem exteriorSub (m : M ∈ outer F L) : M ⊆ outside L :=
  fun _ h => mem_sdiff.mpr ⟨mem_univ _,disjoint_left.mp (mem_filter.mp (mem_filter.mp m).1).2 h⟩

theorem Quad.select (S : Quad F L)
    (lab : Set.InjOn p (↑(outside L) : Set Point))
    (protect : ∀ e : Line, e ⊆ hidden F L → e.card = 2 → middle p e ≠ u) :
    ∃ f : Point → Line, Set.InjOn f (↑(wants F L) : Set Point) ∧
      ∀ x ∈ wants F L, x ∈ hidden F L ∧ x ∈ f x ∧ f x ⊆ outside L ∧ (f x).card = 2 ∧
        middle p (f x) ≠ u ∧ ∃ M ∈ outer F L, f x ⊆ M := by
  classical
  have pick (x) (m : x ∈ wants F L) : ∃ M ∈ outer F L, x ∈ M := by
    obtain ⟨M,h⟩ := card_pos.mp (mem_filter.mp m).2
    exact ⟨M,mem_thru.mp h⟩
  choose! T mt xt using pick
  have wheels (M) (m : M ∈ outer F L) : ∃ f, Wheel (hidden F L) M p u f :=
    spin lab protect (exteriorSub m) (mem_filter.mp m).2
  choose! g hg using wheels
  let f (x : Point) := g (T x) x
  have edge (x) (m : x ∈ wants F L) :
      x ∈ f x ∧ f x ⊆ T x ∧ (f x).card = 2 :=
    (hg _ (mt x m)).edge x (xt x m)
  refine ⟨f,?_,?_⟩
  · intro x hx y hy eq
    have common : f x ⊆ T y := eq.symm ▸ (edge y hy).2.1
    obtain ⟨a,b,ab,e⟩ := card_eq_two.mp (edge x hx).2.2
    have i : a ∈ f x := by rw [e];simp
    have j : b ∈ f x := by rw [e];simp
    have same := S.g.eq (mem_filter.mp (mem_filter.mp (mt x hx)).1).1
      (mem_filter.mp (mem_filter.mp (mt y hy)).1).1 ab
      ((edge x hx).2.1 i) ((edge x hx).2.1 j) (common i) (common j)
    apply (hg _ (mt y hy)).inj (show x ∈ T y from same ▸ xt x hx) (xt y hy)
    unfold f at eq
    rw [same] at eq
    exact eq
  · intro x hx
    obtain ⟨i,j,k⟩ := edge x hx
    have h := (mem_filter.mp hx).1
    exact ⟨h,i,Subset.trans j (exteriorSub (mt x hx)),k,
      (hg _ (mt x hx)).safe _ (xt x hx) h,T x,mt x hx,j⟩

theorem Quad.missing (S : Quad F L) (lab : Set.InjOn p (↑(outside L) : Set Point))
    {H : Line → Fin 4} {x : Point} {e : Line} (xe : x ∈ e) (two : e.card = 2)
    (m : M ∈ outer F L) (sub : e ⊆ M) :
    low (middle p e) ∉ cols F L (combined F L p u H) x := by
  intro hit
  obtain ⟨N,n,eq⟩ := mem_image.mp hit
  obtain ⟨hn,xn⟩ := mem_thru.mp n
  have hx := (exteriorSub m) (sub xe)
  have ne : N ≠ L := fun i => (mem_sdiff.mp hx).2 (i ▸ xn)
  unfold combined at eq
  split at eq
  · exact (by decide +kernel : ∀ i j, high i ≠ low j) _ _ eq
  next outsideN =>
    have same := low_inj eq
    simp only [ne,↓reduceIte] at same
    have size := S.flat outsideN hn ne
    have edge := mid_separate lab (off_sub N L) (Subset.trans sub (exteriorSub m))
      size two (mem_sdiff.mpr ⟨xn,(mem_sdiff.mp hx).2⟩) xe same
    obtain ⟨a,b,ab,d⟩ := card_eq_two.mp two
    have i : a ∈ e := by rw [d];simp
    have j : b ∈ e := by rw [d];simp
    have incl : e ⊆ N := fun _ h => (mem_sdiff.mp (edge.symm ▸ h : _ ∈ N \ L)).1
    have id := S.g.eq (mem_filter.mp hn).1 (mem_filter.mp (mem_filter.mp m).1).1 ab
      (incl i) (incl j) (sub i) (sub j)
    exact outsideN (id.symm ▸ m)

end EFL13M33Three.QuadNine
