module
public import EFL13.M33Three.FiveMoreResult
public import EFL13.M33Three.FiveVacancyStep

@[expose] public section
namespace EFL13M33Three.Vacancy.Flex.Step19
open EFL13Geometry EFL13Completion Finset
abbrev Profile := Nat × Nat × Nat × Nat × Nat
set_option maxRecDepth 8192
set_option maxHeartbeats 1500000

def retain (r : Profile) : Bool := !decide (8 ≤ r.2.2.1 ∧ r.2.2.2.1 = 0 ∧ r.2.2.2.2 = 1)


theorem advance (base : Last11) {Q : Family} (lo : ∀ M ∈ Q, 2 ≤ M.card)
    (lin : Linear Q) (cap : ∀ M ∈ Q, M.card ≤ 5)
    {rs : List Profile} (mem : (Q.card,count Q 2,count Q 3,count Q 4,count Q 5) ∈ rs) :
    Colorable Q ∨ (Q.card,count Q 2,count Q 3,count Q 4,count Q 5) ∈ rs.filter retain := by
  by_cases h : 8 ≤ count Q 3 ∧ count Q 4 = 0 ∧ count Q 5 = 1
  · left
    obtain ⟨many,no,five⟩ := h
    obtain ⟨L,eq⟩ := card_eq_one.mp (show (Q.filter (fun M => M.card = 5)).card = 1 from five)
    have m : L ∈ Q.filter (fun M => M.card = 5) := by rw [eq]; exact mem_singleton_self _
    obtain ⟨l,sz⟩ := mem_filter.mp m
    apply More.eightLinear base lo lin l sz _ many
    intro M hm ne
    have low : M.card ≠ 4 := fun z => (card_pos.mpr
      (show (Q.filter (fun T => T.card = 4)).Nonempty from ⟨M,mem_filter.mpr ⟨hm,z⟩⟩)).ne' no
    have hi : M.card ≠ 5 := by
      intro z
      have u : M ∈ Q.filter (fun T => T.card = 5) := mem_filter.mpr ⟨hm,z⟩
      rw [eq] at u
      exact ne (mem_singleton.mp u)
    have := cap M hm
    omega
  · right
    exact List.mem_filter.mpr ⟨mem,by simp [retain,h]⟩

def residual : List Profile := [(35, 15, 19, 1, 0), (37, 18, 18, 1, 0), (38, 18, 20, 0, 0), (39, 21, 17, 1, 0), (40, 21, 19, 0, 0), (41, 24, 16, 1, 0), (42, 24, 18, 0, 0), (43, 27, 15, 1, 0), (44, 27, 17, 0, 0), (45, 30, 14, 1, 0), (46, 30, 16, 0, 0), (47, 33, 13, 1, 0), (48, 33, 15, 0, 0), (49, 36, 12, 1, 0), (50, 36, 14, 0, 0), (51, 39, 11, 1, 0), (53, 42, 10, 1, 0), (55, 45, 9, 1, 0), (57, 48, 8, 1, 0)]
def removed : List Profile := [(33, 14, 18, 0, 1), (35, 17, 17, 0, 1), (37, 20, 16, 0, 1), (39, 23, 15, 0, 1), (41, 26, 14, 0, 1), (43, 29, 13, 0, 1), (45, 32, 12, 0, 1), (47, 35, 11, 0, 1), (49, 38, 10, 0, 1), (51, 41, 9, 0, 1), (53, 44, 8, 0, 1)]

theorem counts : Step.prior.filter retain = residual ∧
    Step.prior.filter (fun x => !retain x) = removed ∧
    Step.residual.filter retain = residual ∧ residual.length = 19 ∧ residual.Nodup := by
  refine ⟨?_,?_,?_,?_,?_⟩ <;> decide +kernel

end EFL13M33Three.Vacancy.Flex.Step19
