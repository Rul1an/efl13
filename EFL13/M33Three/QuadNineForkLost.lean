module
public import EFL13.M33Three.QuadNineForkGrid
@[expose] public section
namespace EFL13M33Three.QuadNine.Fork
open Finset LL EFL13Completion
open EFL13M33Three.Vacancy (outer deg)
set_option maxHeartbeats 4800000
set_option maxRecDepth 8192
variable {F : Finset Line} {L : Line} {x y : Point} {i j : Fin 4} {e f M : Line}
namespace Setup
variable (B : Setup F L)

def freeAt (x : Point) (z : Shade) :=
  ∃ c : Shade, B.scale x c = z ∧ low c ∉ cols F L B.base x

theorem pointFree (hx : x ∈ outside L) : low (B.p x) ∉ cols F L B.base x := by
  intro hit
  obtain ⟨N,n,eq⟩ := mem_image.mp hit
  obtain ⟨hn,xn⟩ := mem_thru.mp n
  have ne : N ≠ L := fun i => (mem_sdiff.mp hx).2 (i ▸ xn)
  unfold base combined at eq
  split at eq
  · exact (by decide +kernel : ∀ i j, high i ≠ low j) _ _ eq
  next v =>
    have same := low_inj eq
    simp only [ne,↓reduceIte] at same
    exact mid_off B.lab (off_sub N L) (B.S.flat v hn ne)
      (mem_sdiff.mpr ⟨xn,(mem_sdiff.mp hx).2⟩) same

theorem freeZero (hx : x ∈ outside L) : B.freeAt x 0 :=
  ⟨B.p x,by simp [scale],B.pointFree hx⟩

theorem freeTag (m : M ∈ outer F L) (hx : x ∈ M) (hy : y ∈ M) (ne : x ≠ y) :
    B.freeAt x (B.tag x y) :=
  ⟨_,B.scaleBoth x y ne,B.S.missing B.lab (by simp) (by simp [ne]) m
    (by intro a t; simp only [mem_insert,mem_singleton] at t; rcases t with rfl|rfl <;> assumption)⟩

theorem usable {z : Shade} (h : B.freeAt x z) (u : z ≠ B.scale x B.u)
    (miss : z ∉ inks (B.grid x i)) : ∃ c, low c ∈ B.opts x i := by
  obtain ⟨c,rfl,good⟩ := h
  refine ⟨c,mem_sdiff.mpr ⟨mem_univ _,?_⟩⟩
  intro v
  rcases mem_union.mp v with m|m
  · obtain ⟨M,n,eq⟩ := mem_image.mp m
    obtain ⟨hm,am⟩ := mem_thru.mp n
    unfold base combined at eq
    split at eq
    · exact (by decide +kernel : ∀ i j, high i ≠ low j) _ _ eq
    have same := low_inj eq
    by_cases q : M = L
    · simp only [q,↓reduceIte] at same
      exact u (congrArg (B.scale x) same.symm)
    simp only [q,↓reduceIte] at same
    have t : M \ L ∈ B.P.R i := hitAnchor hm q (B.P.anchor i).property am
    have r := B.P.edge B.S i
    exact miss (mem_image.mpr ⟨_,mem_image_of_mem (B.edge x) t,
      (B.edgeInk x (r.inside _ t) (r.size _ t)).trans (congrArg (B.scale x) same)⟩)
  exact good m

end Setup
end EFL13M33Three.QuadNine.Fork
