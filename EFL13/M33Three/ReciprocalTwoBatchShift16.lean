module
public import EFL13.M33Three.ReciprocalTwoBatchSmallCommon
public import EFL13.M33Three.ReciprocalTwoBatchMixedSlim
public import EFL13.M33Three.ReciprocalTwoBatchThreeCover
@[expose] public section
namespace EFL13M33Three.QuadNine.Walk10
open EFL13Geometry EFL13Completion Finset Outside NineSplit
set_option maxHeartbeats 6000000
variable {Q : Family} {T : Line} {a b c : Fin 13}

theorem fullLowShared {n : ℕ} (lin : Linear Q) (sz : ∀ M ∈ Q, 2 ≤ M.card)
    (cap : ∀ M ∈ Q, M.card ≤ 3) (t : count Q 3 = n) :
    tri (completion Q) = tri Q ∧ count (completion Q) 3 = n ∧
    Linear (completion Q) ∧ (∀ M ∈ completion Q, 2 ≤ M.card) ∧
    ∀ M ∈ completion Q, M.card ≤ 3 := by
  have eq : tri (completion Q) = tri Q := by
    refine Subset.antisymm ?_ (filter_subset_filter _ (subset_completion Q))
    intro M h
    obtain ⟨m,c⟩ := mem_filter.mp h
    rcases mem_union.mp m with old|new
    · exact mem_filter.mpr ⟨old,c⟩
    have := (mem_missing.mp new).1
    omega
  refine ⟨eq,?_,linear_completion lin,length_completion sz,?_⟩
  · change (tri (completion Q)).card = n
    rw [eq]
    exact t
  intro M h
  rcases mem_union.mp h with orig|new
  · exact cap _ orig
  have := (mem_missing.mp new).1
  omega



def key16 (Q : Family) (T : Line) (a b c : Fin 13) : Shape60 :=
  (degree Q a, degree Q b, degree Q c, (Outside.away Q T).card)

def mixed16 : List Shape60 :=
  [(5,4,3,6),(6,4,3,5),(6,5,3,4),(6,6,3,3)]
def long16 : List Shape60 := [(5,5,4,4),(6,5,4,3),(6,6,4,2)]
def tab16 : List Shape60 := [(4,4,4,6),(5,4,4,5),(6,4,4,4)]

theorem rest16 (q : LL.Space Q) (cap : ∀ M ∈ Q, M.card ≤ 3) (t : count Q 3 = 16)
    (h : Centre60 Q T a b c) (bad : ¬ Colorable Q) :
    key16 Q T a b c ∈ tab16 ∨ key16 Q T a b c ∈ mixed16 ∨ key16 Q T a b c ∈ long16 := by
  have h1 := h.classified (by omega) (by omega)
  rw [t] at h1
  have no : degree Q c < 5 :=
    lt_of_not_ge (fun d => bad (sharedHigh q cap h (by omega) (by omega) (by omega) d))
  have no2 : ¬ (degree Q b = 5 ∧ degree Q c = 3 ∧ (Outside.away Q T).card = 5) :=
    fun d => bad (middle553 q cap h d.1 d.2.1 d.2.2)
  simp only [key16,allowed60,tab16,mixed16,long16,List.mem_cons,List.not_mem_nil,or_false,Prod.mk.injEq] at h1 ⊢
  rcases h1 with i|i|i|i|i|i|i|i|i|i|i|i|i|i|i
  · exact .inr (.inl (.inl i))
  · exact .inr (.inl (.inr (.inl i)))
  · exact (no2 ⟨i.2.1,i.2.2.1,i.2.2.2⟩).elim
  · exact .inr (.inl (.inr (.inr (.inl i))))
  · exact .inr (.inl (.inr (.inr (.inr i))))
  · exact .inl (.inl i)
  · exact .inl (.inr (.inl i))
  · exact .inl (.inr (.inr i))
  · exact .inr (.inr (.inl i))
  · exact .inr (.inr (.inr (.inl i)))
  · exact .inr (.inr (.inr (.inr i)))
  · exact (no.not_ge (by rw [i.2.2.1])).elim
  · exact (no.not_ge (by rw [i.2.2.1])).elim
  · exact (no.not_ge (by rw [i.2.2.1])).elim
  · exact (no.not_ge (by rw [i.2.2.1]; decide)).elim

theorem shared444 (q : LL.Space Q) (cap : ∀ M ∈ Q, M.card ≤ 3)
    (h : Centre60 Q T a b c) (db : degree Q b = 4) (dc : degree Q c = 4)
    (lo : 3 ≤ (Outside.away Q T).card) (hi : (Outside.away Q T).card ≤ 6)
    (p3 : Panel333 lev3) (p4 : Panel333 lev4) (p5 : Panel333 lev5) (p6 : Panel333 lev6) :
    Colorable Q := by
  rcases (show (Outside.away Q T).card = 3 ∨ (Outside.away Q T).card = 4 ∨
      (Outside.away Q T).card = 5 ∨ (Outside.away Q T).card = 6 by omega) with u|u|u|u
  · exact close333 stage3 p3 q cap h u db dc
  · exact close333 stage4 p4 q cap h u db dc
  · exact close333 stage5 p5 q cap h u db dc
  exact close333 stage6 p6 q cap h u db dc

def Covers16 (Q : Family) (shapes : List Shape60) :=
  ∀ T a b c, Centre60 Q T a b c → key16 Q T a b c ∈ shapes → Colorable Q

theorem sixteenFromShared (lin : Linear Q) (sz : ∀ M ∈ Q, 2 ≤ M.card)
    (cap : ∀ M ∈ Q, M.card ≤ 3) (t : count Q 3 = 16)
    (p4 : Panel333 lev4) (p5 : Panel333 lev5) (p6 : Panel333 lev6)
    (mixed : Covers16 (completion Q) mixed16)
    (long : Covers16 (completion Q) long16) : Colorable Q := by
  obtain ⟨_,u,li,sm,top⟩ := fullLowShared lin sz cap t
  have q : LL.Space (completion Q) := ⟨sm,li,covers_completion _⟩
  obtain ⟨D,x,y,z,h⟩ := choose60 li (by omega)
  apply of_completion
  by_contra bad
  apply bad
  rcases rest16 q top u h bad with m|m|m
  · simp only [key16,tab16,List.mem_cons,List.not_mem_nil,or_false,Prod.mk.injEq] at m
    rcases m with ⟨_,j,k,r⟩|⟨_,j,k,r⟩|⟨_,j,k,r⟩
    · exact close333 stage6 p6 q top h r j k
    · exact close333 stage5 p5 q top h r j k
    exact close333 stage4 p4 q top h r j k
  · exact mixed D x y z h m
  exact long D x y z h m

end EFL13M33Three.QuadNine.Walk10
