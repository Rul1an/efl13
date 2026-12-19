module
public import EFL13.M33Three.QuadNineRowTwelve
public import EFL13.M33Three.QuadNineLimits
public import EFL13.M33Three.QuadNineEmptyEnd
public import EFL13.M33Three.QuadNineThreeReady
public import EFL13.M33Three.QuadNineResult
@[expose] public section
namespace EFL13M33Three.QuadNine.Census
open Finset LL EFL13Completion
open EFL13M33Three.Vacancy (outer)
open EFL13Geometry (Family count)
set_option maxHeartbeats 8000000
set_option maxRecDepth 8192
variable {F : Family} {L : Line}

/-- Separate intersecting and disjoint exterior triples. -/
def bands (t : ℕ) : List (ℕ × Bool) :=
  ((List.range (t+1)).filter (fun s => decide (t ≤ 16+s ∧ t+2*s ≤ 36))).flatMap fun s =>
    if s ≤ 1 then [(s,true)] else if s ≤ 3 then [(s,true),(s,false)] else [(s,false)]

def closed (t : ℕ) (u : ℕ × Bool) : Bool :=
  decide (8 ≤ u.1 ∨ u.1 = 0 ∨ (u.2 = true ∧ 9+u.1 ≤ t) ∨ (14 ≤ t ∧ u.1 ≤ 2) ∨
    (17 ≤ t ∧ u.1 ≤ 3))

def rest (t : ℕ) := (bands t).filter fun u => !(closed t u)

theorem covered (S : Quad F L) (b : Bool) (sep : b = true ↔ Separated F L)
    (h : closed (count F 3) ((outer F L).card,b) = true) : Colorable F := by
  simp only [closed,decide_eq_true_eq] at h
  rcases h with tall|none|⟨dis,many⟩|⟨many,few⟩|⟨many,few⟩
  · exact S.tall tall
  · apply anchoredQuad S.g.size S.g.linear S.hl S.four S.cap S.many
    intro M hm c d
    have pos : 0 < (outer F L).card := card_pos.mpr
      ⟨M,mem_filter.mpr ⟨mem_filter.mpr ⟨hm,d⟩,c⟩⟩
    omega
  · exact NineRows.nineClosed S.g.size S.g.linear S.hl S.four S.cap many (sep.mp dis)
  · exact S.atMostTwo many few
  exact seventeenAtMostThree S.g.size S.g.linear S.hl S.four S.cap many few

theorem listed (S : Quad F L) (b : Bool) (sep : b = true ↔ Separated F L) :
    ((outer F L).card,b) ∈ bands (count F 3) := by
  have bound := S.triangleBound
  have lim := S.anchoredLimit
  have tally := S.tally
  refine List.mem_flatMap.mpr ⟨(outer F L).card,List.mem_filter.mpr
    ⟨List.mem_range.mpr (by omega),decide_eq_true ⟨lim,bound⟩⟩,?_⟩
  split_ifs with h k
  · have eq : b = true := by
      apply sep.mpr
      intro M m cm dm N n cn dn ne
      exact (ne (card_le_one.mp h M (mem_filter.mpr ⟨mem_filter.mpr ⟨m,dm⟩,cm⟩)
        N (mem_filter.mpr ⟨mem_filter.mpr ⟨n,dn⟩,cn⟩))).elim
    simp [eq]
  · cases b <;> simp
  have off : b ≠ true := fun e => k (NineRows.atMostThree
    (makeQuad S.g.size S.g.linear S.hl S.four S.cap S.many) (sep.mp e))
  cases b <;> simp at off ⊢

theorem remaining (S : Quad F L) (fail : ¬ Colorable F) :
    ∃ b, (b = true ↔ Separated F L) ∧ ((outer F L).card,b) ∈ rest (count F 3) := by
  classical
  have eq := decide_eq_true_iff (p := Separated F L)
  refine ⟨_,eq,List.mem_filter.mpr ⟨listed S _ eq,?_⟩⟩
  cases h : closed (count F 3) ((outer F L).card, decide (Separated F L)) with
  | false => rfl
  | true => exact (fail (covered S _ eq h)).elim

def totals (t : ℕ) := (73 - 2*t, ((bands t).filter (closed t)).length, (bands t).length)
theorem counts : [17,16,15,14,13,12,11,10,9,8].map totals =
    [(39,7,11),(41,8,13),(43,8,13),(45,9,14),(47,8,14),(49,9,15),
     (51,7,14),(53,5,13),(55,3,12),(57,2,11)] := by decide +kernel

end EFL13M33Three.QuadNine.Census
