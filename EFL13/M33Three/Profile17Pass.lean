module
public import EFL13.M33Three.QuadNineSixLift
@[expose] public section
namespace Erdos19.Profile17Pass
open EFL13Geometry EFL13Completion EFL13M33Three Finset
set_option maxHeartbeats 3200000
abbrev Profile := Nat × Nat × Nat × Nat × Nat
def prior : List Profile := [(37, 18, 18, 1, 0), (38, 18, 20, 0, 0), (39, 21, 17, 1, 0), (40, 21, 19, 0, 0), (41, 24, 16, 1, 0), (42, 24, 18, 0, 0), (43, 27, 15, 1, 0), (44, 27, 17, 0, 0), (45, 30, 14, 1, 0), (46, 30, 16, 0, 0), (47, 33, 13, 1, 0), (48, 33, 15, 0, 0), (49, 36, 12, 1, 0), (50, 36, 14, 0, 0), (51, 39, 11, 1, 0), (53, 42, 10, 1, 0), (55, 45, 9, 1, 0), (57, 48, 8, 1, 0)]
def pending := prior.tail
theorem exactRows : pending.length = 17 ∧ pending.Nodup ∧
    prior = (37,18,18,1,0) :: pending := by decide +kernel

theorem advance (five : QuadNine.CoversRemaining) (six : QuadNine.SixMass)
    (seven : QuadNine.AtSeven) {Q : Family}
    (sz : ∀ M ∈ Q, 2 ≤ M.card) (lin : Linear Q) (cov : Covers Q)
    (cap : ∀ M ∈ Q, M.card ≤ 5)
    (mem : (Q.card,count Q 2,count Q 3,count Q 4,count Q 5) ∈ prior) :
    Colorable Q ∨ (Q.card,count Q 2,count Q 3,count Q 4,count Q 5) ∈ pending := by
  rw [exactRows.2.2,List.mem_cons] at mem
  rcases mem with special | kept
  · simp only [Prod.mk.injEq] at special
    obtain ⟨_,_,n,q,zero⟩ := special
    have one : (Q.filter (fun L => L.card = 4)).card = 1 := q
    obtain ⟨L,u⟩ := card_pos.mp (show 0 < (Q.filter (fun L => L.card = 4)).card by omega)
    obtain ⟨l,h⟩ := mem_filter.mp u
    have rest : ∀ M ∈ Q, M ≠ L → M.card ≤ 3 := by
      intro M m ne
      have := cap M m
      by_contra! big
      by_cases four : M.card = 4
      · exact ne (card_le_one.mp one.le M (mem_filter.mpr ⟨m,four⟩) L u)
      have pos : 0 < count Q 5 := card_pos.mpr ⟨M,mem_filter.mpr ⟨m,by omega⟩⟩
      omega
    have S : QuadNine.Quad Q L := ⟨⟨sz,lin,cov⟩,l,h,rest,by omega⟩
    exact Or.inl (S.eighteenVia n five six seven)
  exact Or.inr kept
end Erdos19.Profile17Pass
