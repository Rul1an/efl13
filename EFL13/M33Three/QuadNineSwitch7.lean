module
public import EFL13.M33Three.QuadNinePool7
public import EFL13.M33Three.QuadNinePick
public import EFL13.M33Three.QuadNineWalk8
@[expose] public section
namespace EFL13M33Three.QuadNine
open Finset LL EFL13Completion
open EFL13M33Three.Vacancy (outer deg)
set_option maxHeartbeats 3600000
variable {F : Finset Line} {L M N : Line} {p : Lab} {u : Shade}
open EFL13Geometry (Family)
open EFLOuter (mask mask_injective)
namespace Fork7
abbrev Fork := ℕ × ℕ × ℕ
abbrev OptionSet := List (ℕ × ℕ)
def paths : List Fork → List OptionSet
  | [] => [[]]
  | (a,b,c)::gs =>
    (paths gs).map ((a,b) :: ·) ++ (paths gs).map ((a,c) :: ·)
def goodFork (g : Fork) := g.2.1 != g.2.2 && (g.2.1 &&& g.2.2) != 0
def sameRow (R : Fin 4 → Family) (v : ℕ × ℕ) :=
  ∃ i, v.1 ∈ (R i).image mask ∧ v.2 ∈ (R i).image mask

variable {R : Fin 4 → Family} {Y : Line}
theorem atMostOne (rows : ∀ i, Row Y (R i))
    (apart : ∀ i j, i ≠ j → Disjoint (R i) (R j))
    {a b c : ℕ} (ok : goodFork (a,b,c) = true) :
    ¬ (sameRow R (a,b) ∧ sameRow R (a,c)) := by
  simp only [goodFork,Bool.and_eq_true,bne_iff_ne] at ok
  rintro ⟨⟨i,ia,ib⟩,j,ja,jc⟩
  obtain ⟨x,hx,eq⟩ := mem_image.mp ia
  obtain ⟨y,hy,ey⟩ := mem_image.mp ja
  have ij : i = j := by
    by_contra ne
    have e : y = x := mask_injective (ey.trans eq.symm)
    exact disjoint_left.mp (apart i j ne) hx (e ▸ hy)
  subst j
  obtain ⟨u,hu,eu⟩ := mem_image.mp ib
  obtain ⟨v,hv,ev⟩ := mem_image.mp jc
  change mask u = b at eu
  change mask v = c at ev
  subst b
  subst c
  exact ok.2 (mask_disjoint ((rows i).apart u hu v hv (fun e => ok.1 (congrArg mask e))))

theorem pickPath (rows : ∀ i, Row Y (R i))
    (apart : ∀ i j, i ≠ j → Disjoint (R i) (R j))
    {gs : List Fork} (ok : gs.all goodFork = true) :
    ∃ B ∈ paths gs, ∀ e ∈ B, ¬ sameRow R e := by
  induction gs with
  | nil => exact ⟨[],by simp [paths],by simp⟩
  | cons g gs ih =>
    obtain ⟨a,b,c⟩ := g
    rw [List.all_cons,Bool.and_eq_true] at ok
    obtain ⟨B,h,none⟩ := ih ok.2
    rw [paths]
    by_cases y : sameRow R (a,b)
    · refine ⟨(a,c)::B,List.mem_append_right _ (List.mem_map.mpr ⟨_,h,rfl⟩),?_⟩
      intro e m
      rcases List.mem_cons.mp m with rfl|t
      · exact fun z => atMostOne rows apart ok.1 ⟨y,z⟩
      · exact none e t
    · refine ⟨(a,b)::B,List.mem_append_left _ (List.mem_map.mpr ⟨_,h,rfl⟩),?_⟩
      intro e m
      rcases List.mem_cons.mp m with rfl|t
      · exact y
      · exact none e t
end Fork7
end EFL13M33Three.QuadNine
