module
public import EFL13.M33Three.Cost127Frame
@[expose] public section
namespace EFL13M33Three.Outside.Regular.Cost127
open EFL13Geometry EFL13Completion EFLFan Finset Single Reserve
variable {Q : Family} {T A B : Line} {x y h : Fin 13}

namespace Frame
variable (f : Frame Q)
def core : List Line :=
  [{f.i,f.j,f.p},{f.i,f.k,f.q},{f.j,f.k,f.s},{f.x,f.a,f.b},{f.x,f.c,f.r},
    {f.y,f.a,f.c},{f.y,f.b,f.u},{f.i,f.f,f.v},{f.j,f.g,f.w}]

def base (extra : Bool) := f.core ++ if extra then [{f.k,f.h,f.l}] else []

theorem known (extra : Bool) (m : T ∈ f.base extra) : T ∈ tri Q := by
  have x1 := (mem_filter.mp (show ({f.x,f.a,f.b} : Line) ∈ atPt (tri Q) f.x by simp [f.first])).1
  have x2 := (mem_filter.mp (show ({f.x,f.c,f.r} : Line) ∈ atPt (tri Q) f.x by simp [f.first])).1
  have y1 := (mem_filter.mp (show ({f.y,f.a,f.c} : Line) ∈ atPt (tri Q) f.y by simp [f.second])).1
  have y2 := (mem_filter.mp (show ({f.y,f.b,f.u} : Line) ∈ atPt (tri Q) f.y by simp [f.second])).1
  rw [base,List.mem_append] at m
  rcases m with m|m
  · simp only [core,List.mem_cons,List.not_mem_nil,or_false] at m
    rcases m with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl
    · exact (mem_filter.mp f.ij).1
    · exact (mem_filter.mp f.ik).1
    · exact (mem_filter.mp f.jk).1
    · exact x1
    · exact x2
    · exact y1
    · exact y2
    · exact (mem_filter.mp f.iv).1
    exact (mem_filter.mp f.jw).1
  cases extra
  · simp at m
  simp at m
  rw [m]
  exact (mem_filter.mp f.kl).1

theorem regular_small (d : Data Q) (ht : T ∈ tri Q) (outside : T ∉ f.core) :
    (normal Q ∩ T).card ≤ 1 := by
  have one (A) (m : A ∈ f.core) := card_le_one.mp (d.lin _ (mem_filter.mp ht).1 A
    (mem_filter.mp (f.known false (by simp [base,m]))).1 (fun e => outside (e.symm ▸ m)))
  have a := one {f.i,f.j,f.p} (by simp [core])
  have b := one {f.i,f.k,f.q} (by simp [core])
  have c := one {f.j,f.k,f.s} (by simp [core])
  refine card_le_one.mpr ?_
  intro x hx y hy
  obtain ⟨nx,xt⟩ := mem_inter.mp hx
  obtain ⟨ny,yt⟩ := mem_inter.mp hy
  simp only [← f.ns,List.mem_toFinset,List.mem_cons,List.not_mem_nil,or_false] at nx ny
  rcases nx with rfl|rfl|rfl <;> rcases ny with e|e|e <;> subst y
  · rfl
  · exact a _ (mem_inter.mpr ⟨xt,by simp⟩) _ (mem_inter.mpr ⟨yt,by simp⟩)
  · exact b _ (mem_inter.mpr ⟨xt,by simp⟩) _ (mem_inter.mpr ⟨yt,by simp⟩)
  · exact a _ (mem_inter.mpr ⟨xt,by simp⟩) _ (mem_inter.mpr ⟨yt,by simp⟩)
  · rfl
  · exact c _ (mem_inter.mpr ⟨xt,by simp⟩) _ (mem_inter.mpr ⟨yt,by simp⟩)
  · exact b _ (mem_inter.mpr ⟨xt,by simp⟩) _ (mem_inter.mpr ⟨yt,by simp⟩)
  · exact c _ (mem_inter.mpr ⟨xt,by simp⟩) _ (mem_inter.mpr ⟨yt,by simp⟩)
  · rfl
end Frame
end EFL13M33Three.Outside.Regular.Cost127
