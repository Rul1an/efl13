module
public import EFL13.M33Three.LeafFourReady
@[expose] public section
namespace EFL13M33Three.Outside.Regular.Leaf
open EFL13Geometry EFL13Completion EFLFan Finset Walk
variable {Q H R : Family} {L A : Line} {c : Line → C} {i : C}

open EFL13M33Three.Outside.ShortPure
theorem fourMissing {a b u v : P} (lin : Linear Q) (sz : ∀ T ∈ Q, 2 ≤ T.card)
    (cap : ∀ T ∈ Q, T.card ≤ 3) (g : TwoTwo Q a b u v)
    (rest : ∀ x ∉ four a b u v, 3 ≤ degree Q x)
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
  have g' : TwoTwo (completion Q) a b u v :=
    ⟨g.ab,g.au,g.av,g.bu,g.bv,g.uv,(deg _).trans g.da,(deg _).trans g.db,(deg _).trans g.du,(deg _).trans g.dv⟩
  exact of_completion (fourCovered (linear_completion lin) (covers_completion Q) (length_completion sz)
    high g' (fun p hp => (rest p hp).trans (deg p).ge)
    (by change (tri (completion Q)).card ≤ 11; rw [same]; exact hi) (by rw [same]; exact six))

theorem twoLeaves (lin : Linear Q) (sz : ∀ U ∈ Q, 2 ≤ U.card) (cap : ∀ U ∈ Q, U.card ≤ 3)
    (lo : 11 ≤ count Q 3) (top : ∀ p, degree Q p ≤ 3) (two : number Q 1 = 2) :
    Colorable Q := by
  by_contra no
  obtain ⟨t,six,low,_⟩ := leafCut lin lo sz cap top no
  have m := twoShapes lin sz cap lo top no
  have twice : number Q 2 = 2 := by
    simp only [pending,List.mem_cons,Prod.mk.injEq,List.not_mem_nil,or_false] at m
    omega
  obtain ⟨a,b,ab,one⟩ := card_eq_two.mp two
  obtain ⟨u,v,uv,second⟩ := card_eq_two.mp twice
  have h1 (p : P) : degree Q p = 1 ↔ p = a ∨ p = b := by
    have e := Finset.ext_iff.mp one p
    simpa using e
  have h2 (p : P) : degree Q p = 2 ↔ p = u ∨ p = v := by
    have e := Finset.ext_iff.mp second p
    simpa using e
  have da := (h1 a).mpr (.inl rfl)
  have db := (h1 b).mpr (.inr rfl)
  have du := (h2 u).mpr (.inl rfl)
  have dv := (h2 v).mpr (.inr rfl)
  have g : TwoTwo Q a b u v := ⟨ab,by rintro rfl; omega,by rintro rfl; omega,
    by rintro rfl; omega,by rintro rfl; omega,uv,da,db,du,dv⟩
  apply no
  refine fourMissing lin sz cap g ?_ t.le six
  intro p hp
  simp only [four,mem_insert,mem_singleton,not_or] at hp
  have n1 := mt (h1 p).mp (not_or.mpr ⟨hp.1,hp.2.1⟩)
  have n2 := mt (h2 p).mp (not_or.mpr hp.2.2)
  have := low p
  omega

theorem singleShape (lin : Linear Q) (sz : ∀ U ∈ Q, 2 ≤ U.card) (cap : ∀ U ∈ Q, U.card ≤ 3)
    (lo : 11 ≤ count Q 3) (top : ∀ p, degree Q p ≤ 3) (no : ¬ Colorable Q) :
    number Q 1 = 1 ∧ number Q 2 = 4 ∧ number Q 3 = 8 := by
  have m := twoShapes lin sz cap lo top no
  simp only [pending,List.mem_cons,Prod.mk.injEq,List.not_mem_nil,or_false] at m
  exact m.resolve_right (fun k => no (twoLeaves lin sz cap lo top k.1))

theorem reduceSingle (lin : Linear Q) (sz : ∀ U ∈ Q, 2 ≤ U.card) (cap : ∀ U ∈ Q, U.card ≤ 3)
    (lo : 11 ≤ count Q 3) (top : ∀ p, degree Q p ≤ 3)
    (rest : Leaves Q → number Q 1 = 1 → number Q 2 = 4 → number Q 3 = 8 → Colorable Q) :
    Colorable Q := by
  by_contra no
  obtain ⟨a,b,c⟩ := singleShape lin sz cap lo top no
  exact no (rest (leafCut lin lo sz cap top no) a b c)
end EFL13M33Three.Outside.Regular.Leaf
