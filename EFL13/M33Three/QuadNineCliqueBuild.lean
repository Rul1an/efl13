module
public import EFL13.M33Three.QuadNineCliqueCore
public import EFL13.M33Three.QuadNine4410
@[expose] public section
namespace EFL13M33Three.QuadNine
open Finset LL EFL13Completion
open EFL13M33Three.Vacancy (outer)
open EFL13Geometry (Family Linear count)
set_option maxHeartbeats 4800000
set_option maxRecDepth 8192
variable {F : Family} {L : Line}
namespace Clique
def prepared (t : PairState) (x : ℕ) : Fin 4 → Family :=
  ![base t.1,base t.2,base [x],∅]

theorem fromModel (T : Order4 F L) (S : Quad F L)
    (dis : ∀ M ∈ outer F L, ∀ N ∈ outer F L, M ≠ N → Disjoint M N)
    (σ : Point ↪ Point) (out : (outside L).map σ = firstNine)
    (ok : Paintable 12 (completion (model (fun i => send σ (T.R i))))) :
    Colorable F := by
  obtain ⟨τ,ext,lab,hl⟩ := cliqueJoin T σ out id Function.injective_id
  apply close T S dis τ (fun i => send σ (T.R i)) id Function.surjective_id hl lab _ ok
  intro i
  apply image_congr
  intro e he
  change e.map τ = e.map σ
  rw [map_eq_image,map_eq_image]
  exact image_congr (fun _ hx => ext _ ((T.edge S i).inside e he hx))

def Covered (t : PairState) :=
  ∀ x ∈ EFLOuter.gen (t.1 ++ t.2) 9 2 511, Paintable 12 (completion (model (prepared t x)))

theorem render (t : PairState) (x : ℕ) (s : List ℕ) (c : Fin 12 → List ℕ)
    (eq : model (prepared t x) = base s) (h : ValidK s c) :
    Paintable 12 (completion (model (prepared t x))) := by
  rw [eq]
  exact exactK c h

theorem form4410 (proof : ∀ t ∈ duo8, Covered t) (T : Order4 F L) (S : Quad F L)
    (dis : ∀ M ∈ outer F L, ∀ N ∈ outer F L, M ≠ N → Disjoint M N)
    (form : T.form = (4,4,1,0)) : Colorable F := by
  obtain ⟨t,m,σ,out,a,b,x,h,c,d⟩ := T.normal4410 S form
  apply fromModel T S dis σ out
  have eq : (fun i => send σ (T.R i)) = prepared t x := by
    funext i
    rcases (by decide : ∀ i : Fin 4, i = 0 ∨ i = 1 ∨ i = 2 ∨ i = 3) i with rfl|rfl|rfl|rfl
    · exact readRows a
    · exact readRows b
    · exact readRows c
    · change send σ (T.R 3) = ∅
      simp [d,send]
  rw [eq]
  exact proof t m x h
end Clique
end EFL13M33Three.QuadNine
