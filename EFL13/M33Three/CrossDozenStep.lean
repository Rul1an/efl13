module
public import EFL13.M33Three.CrossDozen
@[expose] public section
namespace EFL13M33Three.Cross.Doz
open EFL13Geometry EFL13Completion Finset

abbrev Counts := Nat × Nat × Nat × Nat × Nat

def keep30 (r : Counts) : Bool := !(r == (54,42,12,0,0))

theorem drop54 {Q : Family} (lo : ∀ L ∈ Q, 2 ≤ L.card) (lin : Linear Q)
    (cap : ∀ L ∈ Q, L.card ≤ 5) {rs : List Counts}
    (mem : (Q.card,count Q 2,count Q 3,count Q 4,count Q 5) ∈ rs) :
    Colorable Q ∨ (Q.card,count Q 2,count Q 3,count Q 4,count Q 5) ∈ rs.filter keep30 := by
  by_cases eq : (Q.card,count Q 2,count Q 3,count Q 4,count Q 5) = (54,42,12,0,0)
  · simp only [Prod.mk.injEq] at eq
    left
    apply Norm.dozen lin lo _ eq.2.2.1
    intro L h
    have non (i) (z : count Q i = 0) : L.card ≠ i := fun e => (card_pos.mpr
      (show (Q.filter (fun T => T.card = i)).Nonempty from ⟨L,mem_filter.mpr ⟨h,e⟩⟩)).ne' z
    have n4 := non _ eq.2.2.2.1
    have n5 := non _ eq.2.2.2.2
    have := cap L h
    omega
  · right
    exact List.mem_filter.mpr ⟨mem,by simp [keep30,eq]⟩

def prior : List Counts := [(33, 14, 18, 0, 1), (35, 15, 19, 1, 0), (35, 17, 17, 0, 1), (37, 18, 18, 1, 0), (37, 20, 16, 0, 1), (38, 18, 20, 0, 0), (39, 21, 17, 1, 0), (39, 23, 15, 0, 1), (40, 21, 19, 0, 0), (41, 24, 16, 1, 0), (41, 26, 14, 0, 1), (42, 24, 18, 0, 0), (43, 27, 15, 1, 0), (43, 29, 13, 0, 1), (44, 27, 17, 0, 0), (45, 30, 14, 1, 0), (45, 32, 12, 0, 1), (46, 30, 16, 0, 0), (47, 33, 13, 1, 0), (47, 35, 11, 0, 1), (48, 33, 15, 0, 0), (49, 36, 12, 1, 0), (49, 38, 10, 0, 1), (50, 36, 14, 0, 0), (51, 39, 11, 1, 0), (51, 41, 9, 0, 1), (53, 42, 10, 1, 0), (53, 44, 8, 0, 1), (54, 42, 12, 0, 0), (55, 45, 9, 1, 0), (57, 48, 8, 1, 0)]
def residual : List Counts := [(33, 14, 18, 0, 1), (35, 15, 19, 1, 0), (35, 17, 17, 0, 1), (37, 18, 18, 1, 0), (37, 20, 16, 0, 1), (38, 18, 20, 0, 0), (39, 21, 17, 1, 0), (39, 23, 15, 0, 1), (40, 21, 19, 0, 0), (41, 24, 16, 1, 0), (41, 26, 14, 0, 1), (42, 24, 18, 0, 0), (43, 27, 15, 1, 0), (43, 29, 13, 0, 1), (44, 27, 17, 0, 0), (45, 30, 14, 1, 0), (45, 32, 12, 0, 1), (46, 30, 16, 0, 0), (47, 33, 13, 1, 0), (47, 35, 11, 0, 1), (48, 33, 15, 0, 0), (49, 36, 12, 1, 0), (49, 38, 10, 0, 1), (50, 36, 14, 0, 0), (51, 39, 11, 1, 0), (51, 41, 9, 0, 1), (53, 42, 10, 1, 0), (53, 44, 8, 0, 1), (55, 45, 9, 1, 0), (57, 48, 8, 1, 0)]

theorem exact30 : prior.filter keep30 = residual ∧ residual.length = 30 ∧ residual.Nodup := by
  refine ⟨?_,?_,?_⟩ <;> decide +kernel

end EFL13M33Three.Cross.Doz
