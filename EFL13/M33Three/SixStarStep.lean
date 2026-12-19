module
public import EFL13.M33Three.SixStarData
@[expose] public section
namespace SixTripleStar
open EFLOuter EFL13Geometry EFL13Completion
def lens : List Nat := List.replicate 10 3
theorem from_checks
    (c0 : t0.all (parentOK t1 3) = true) (c1 : t1.all (parentOK t2 3) = true)
    (c2 : t2.all (parentOK t3 3) = true) (c3 : t3.all (parentOK t4 3) = true)
    (c4 : t4.all finalOK = true) {Q : Family} (sz : ∀ L ∈ Q, 2 ≤ L.card) (lin : Linear Q)
    (cnt : ∀ k, 3 ≤ k → count Q k = lens.count k)
    (start : Placed Q lens 6 226717406910180155924487) : Colorable Q := by
  have good : ∀ k ∈ lens, 3 ≤ k := by decide +kernel
  have mem0 : Tab.Mem 226717406910180155924487 t0 := rfl
  obtain ⟨_,ok0⟩ := Tab.all_mem c0 mem0
  obtain ⟨a1,mem1,p1⟩ := step (i := 6) (by decide : 6 < lens.length) lin cnt good ok0 start
  obtain ⟨_,ok1⟩ := Tab.all_mem c1 mem1
  obtain ⟨a2,mem2,p2⟩ := step (i := 7) (by decide : 7 < lens.length) lin cnt good ok1 p1
  obtain ⟨_,ok2⟩ := Tab.all_mem c2 mem2
  obtain ⟨a3,mem3,p3⟩ := step (i := 8) (by decide : 8 < lens.length) lin cnt good ok2 p2
  obtain ⟨_,ok3⟩ := Tab.all_mem c3 mem3
  obtain ⟨a4,mem4,p4⟩ := step (i := 9) (by decide : 9 < lens.length) lin cnt good ok3 p3
  obtain ⟨τ,D,sub,img,all,long⟩ := placed_all cnt good p4
  obtain ⟨w,ok⟩ := Tab.all_mem c4 mem4
  unfold finalOK at ok
  split at ok
  · exact colour_reflection sz lin img all ok
  · exact colour_literal sz lin sub img all long ok
  · exact absurd ok (by simp)
end SixTripleStar
