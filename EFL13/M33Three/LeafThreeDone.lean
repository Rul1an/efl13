module
public import EFL13.M33Three.LeafThreeReady
@[expose] public section
namespace EFL13M33Three.Outside.Regular.Leaf
open EFL13Geometry EFL13Completion EFLFan Finset Walk
variable {Q H R : Family} {L A : Line} {c : Line → C} {i : C}

theorem withMissing (lin : Linear Q) (sz : ∀ T ∈ Q, 2 ≤ T.card)
    (cap : ∀ T ∈ Q, T.card ≤ 3) (three : L.card = 3)
    (leaves : ∀ x ∈ L, degree Q x = 1) (rest : ∀ x ∉ L, 3 ≤ degree Q x)
    (hi : count Q 3 ≤ 11) (six : Six (tri Q)) : Colorable Q := by
  have same : tri (completion Q) = tri Q := by
    ext L
    constructor
    · intro h
      obtain ⟨m,l⟩ := mem_filter.mp h
      refine mem_filter.mpr ⟨(mem_union.mp m).resolve_right ?_,l⟩
      intro bad
      have := (mem_missing.mp bad).1
      omega
    intro h
    exact mem_filter.mpr ⟨subset_completion Q (mem_filter.mp h).1,(mem_filter.mp h).2⟩
  have high (L) (l : L ∈ completion Q) : L.card ≤ 3 := by
    rcases mem_union.mp l with h|h
    · exact cap _ h
    rw [(mem_missing.mp h).1]
    decide
  have deg (p) : degree (completion Q) p = degree Q p := by unfold degree; rw [same]
  exact of_completion (covered (linear_completion lin) (covers_completion Q) (length_completion sz)
    high three (fun p hp => (deg p).trans (leaves _ hp))
    (fun p hp => (rest p hp).trans (deg p).ge)
    (by change (tri (completion Q)).card ≤ 11; rw [same]; exact hi) (by rw [same]; exact six))

open EFL13M33Three.Outside.ShortPure

theorem threeLeaves (lin : Linear Q) (sz : ∀ U ∈ Q, 2 ≤ U.card) (cap : ∀ U ∈ Q, U.card ≤ 3)
    (lo : 11 ≤ count Q 3) (top : ∀ p, degree Q p ≤ 3) (three : number Q 1 = 3) :
    Colorable Q := by
  by_contra no
  obtain ⟨t,six,low,m⟩ := leafCut lin lo sz cap top no
  have zero : number Q 2 = 0 := by
    simp only [shapes,List.mem_cons,Prod.mk.injEq,List.not_mem_nil,or_false] at m
    omega
  let B := univ.filter (fun p => degree Q p = 1)
  apply no
  refine withMissing lin sz cap (L:=B) three (fun _ h => (mem_filter.mp h).2) ?_ t.le six
  intro p hp
  have ne : degree Q p ≠ 1 := fun e => hp (mem_filter.mpr ⟨mem_univ _,e⟩)
  have nt : degree Q p ≠ 2 := by
    intro e
    have : 0 < number Q 2 := card_pos.mpr ⟨p,mem_filter.mpr ⟨mem_univ _,e⟩⟩
    omega
  have := low p
  omega

def pending : List (Nat × Nat × Nat) := [(1,4,8),(2,2,9)]
theorem twoShapes (lin : Linear Q) (sz : ∀ U ∈ Q, 2 ≤ U.card) (cap : ∀ U ∈ Q, U.card ≤ 3)
    (lo : 11 ≤ count Q 3) (top : ∀ p, degree Q p ≤ 3) (no : ¬ Colorable Q) :
    (number Q 1,number Q 2,number Q 3) ∈ pending := by
  have m := (leafCut lin lo sz cap top no).2.2.2
  have ne := fun h => no (threeLeaves lin sz cap lo top h)
  simp only [shapes,pending,List.mem_cons,Prod.mk.injEq,List.not_mem_nil,or_false] at m ⊢
  exact m.imp_right (fun k => k.resolve_right (fun e => ne e.1))

theorem reduce (lin : Linear Q) (sz : ∀ U ∈ Q, 2 ≤ U.card) (cap : ∀ U ∈ Q, U.card ≤ 3)
    (lo : 11 ≤ count Q 3) (top : ∀ p, degree Q p ≤ 3)
    (rest : Leaves Q → (number Q 1,number Q 2,number Q 3) ∈ pending → Colorable Q) :
    Colorable Q := by
  by_contra no
  exact no (rest (leafCut lin lo sz cap top no) (twoShapes lin sz cap lo top no))
end EFL13M33Three.Outside.Regular.Leaf
