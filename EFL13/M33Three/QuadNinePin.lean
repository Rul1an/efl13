module
public import EFL13.M33Three.QuadNinePack
public import EFL13.M33Three.QuadNineColsK2
@[expose] public section
namespace EFL13M33Three.QuadNine
open Finset EFLOuter
open EFL13Geometry (Family)
set_option maxHeartbeats 3200000
def PinBank (t : PairState) :=
  ∀ A B C : Family, A.image mask = t.1.toFinset → B.image mask = t.2.toFinset →
    Row firstNine C → C.card = 2 → ∀ x ∈ firstNine,
    ∃ p : Lab, Set.InjOn p (↑firstNine : Set Point) ∧ Rainbow p (p x) A ∧
      Rainbow p (p x) B ∧ Rainbow p (p x) C

def unionsAt (x : Point) : List Job → ℕ
  | [] => 0
  | j :: js =>
    (if label j.1 x = jobShade j then jobMask j else 0) ||| unionsAt x js

theorem unionsAt_hit {x : Point} {i : ℕ} (a : List Job) (h : (unionsAt x a).testBit i = true) :
    ∃ j ∈ a, label j.1 x = jobShade j ∧ (jobMask j).testBit i = true := by
  induction a with
  | nil => simp [unionsAt] at h
  | cons j js ih =>
    rw [unionsAt,Nat.testBit_or,Bool.or_eq_true] at h
    rcases h with left|right
    · split at left
      · exact ⟨j,List.mem_cons_self,by assumption,left⟩
      · simp at left
    obtain ⟨k,m,u,w⟩ := ih right
    exact ⟨k,List.mem_cons_of_mem _ m,u,w⟩

theorem verifyPin {t : PairState} {a : List Job}
    (good : a.all (jobGood t colsK2) = true)
    (all : ∀ x ∈ firstNine, unionsAt x a = (2^378 : ℕ) - 1) : PinBank t := by
  intro A B C ha hb row count x hx
  obtain ⟨i,hi,atC⟩ := rowIndex 2 C row count
  rw [rowsTwo] at hi
  have hit : (unionsAt x a).testBit i = true := by
    rw [all x hx,Nat.testBit_two_pow_sub_one]
    exact decide_eq_true hi
  obtain ⟨j,m,e,u⟩ := unionsAt_hit a hit
  have h : paintOK t colsK2 j.1 (jobShade j).val (jobMask j) = true :=
    List.all_eq_true.mp good j m
  simp only [paintOK,Bool.and_eq_true] at h
  obtain ⟨⟨⟨lab,r⟩,s⟩,z⟩ := h
  refine ⟨label j.1,label_ok lab,?_⟩
  rw [e]
  exact ⟨rootRain ha r,rootRain hb s,scan_rain colsK2_ok z row atC u⟩
end EFL13M33Three.QuadNine
