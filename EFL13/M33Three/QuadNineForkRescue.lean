module
public import EFL13.M33Three.QuadNineForkArms
@[expose] public section
namespace EFL13M33Three.QuadNine.Fork
open Finset LL EFL13Completion
open EFL13M33Three.Vacancy (outer deg)
set_option maxHeartbeats 4800000
set_option maxRecDepth 8192
variable {F : Finset Line} {L : Line} {x y : Point} {i j : Fin 4} {e f M : Line}
namespace Setup
variable (B : Setup F L)

theorem lowThree (h : ∀ j : Fin 3, x ∈ B.gap j.castSucc) (d : 2 ≤ deg (outer F L) x) :
    ∃ j : Fin 3, ∃ c, low c ∈ B.opts x j.castSucc := by
  obtain ⟨M,m,N,n,ne⟩ := one_lt_card.mp (show 1 < (thru (outer F L) x).card from d)
  obtain ⟨a,b,r⟩ := B.arm m
  obtain ⟨c,d,t⟩ := B.arm n
  have sep := B.disjointArm m n ne
  rw [← r.tags,← t.tags] at sep
  have diff : ∀ i ∈ ({a,b} : Edge), ∀ j ∈ ({c,d} : Edge), i ≠ j :=
    fun _ g _ f eq => disjoint_left.mp sep g (eq.symm ▸ f)
  obtain ⟨j,z,hz,u,v⟩ := (B.fullGrid x h).free r.a0 r.b0 t.a0 t.b0 r.ab
    (diff a (by simp) c (by simp)) (diff a (by simp) d (by simp))
    (diff b (by simp) c (by simp)) (diff b (by simp) d (by simp)) t.ab
    (fun i => r.absent i.castSucc) (fun i => t.absent i.castSucc) (B.scale x B.u)
  refine ⟨j,B.usable ?_ u v⟩
  simp only [mem_insert,mem_singleton] at hz
  rcases hz with rfl|rfl|rfl|rfl|rfl
  · exact r.freeA
  · exact r.freeB
  · exact t.freeA
  · exact t.freeB
  exact B.freeZero (mem_sdiff.mp (h 0)).1

theorem lowFour (h : ∀ i, x ∈ B.gap i) (d : 0 < deg (outer F L) x) :
    ∃ i, ∃ c, low c ∈ B.opts x i := by
  obtain ⟨M,m⟩ := card_pos.mp d
  obtain ⟨a,b,r⟩ := B.arm m
  obtain ⟨z,hz,u,v⟩ := (B.fullGrid x (fun j => h j.castSucc)).one (B.gridTwo x 3)
    (fun i => B.gridApart x ((by decide : ∀ i : Fin 3, (3 : Fin 4) ≠ i.castSucc) i))
    (B.gridOff (h 3)) r.a0 r.b0 r.ab (B.scale x B.u)
  have f : B.freeAt x z := by
    simp only [mem_insert,mem_singleton] at hz
    rcases hz with rfl|rfl
    · exact r.freeA
    exact r.freeB
  rcases v with v|⟨j,v⟩
  · exact ⟨3,B.usable f u v⟩
  exact ⟨j.castSucc,B.usable f u v⟩

end Setup
end EFL13M33Three.QuadNine.Fork
