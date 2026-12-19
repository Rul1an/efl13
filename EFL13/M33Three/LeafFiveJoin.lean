module
public import EFL13.M33Three.LeafFiveIsolated
@[expose] public section
namespace EFL13M33Three.Outside.Regular.Leaf
open EFL13Geometry EFL13Completion EFLFan Finset Walk
variable {Q H R : Family} {L A : Line} {c : Line → C} {i : C}
namespace Five
variable {M : Family} {f : P → P} {B : PairMap} {p : P}

theorem attach (ok : Valid H c) (dis : Disjoint H M) (W : Line → C → Prop)
    (has : ∀ U ∈ M, ∃ i, W U i)
    (free : ∀ U ∈ M, ∀ i, W U i → ∀ p ∈ U, i ∉ used H c p)
    (diff : ∀ U ∈ M, ∀ V ∈ M, ∀ i, W U i → W V i → ∀ p ∈ U, p ∈ V → U = V) :
    ∃ b : Line → C, Valid (H ∪ M) b ∧ ∀ T ∈ H, b T = c T := by
  choose! g hg using has
  let b := fun U => if U ∈ M then g U else c U
  have old (U) (h : U ∈ H) : b U = c U :=
    ite_eq_right (fun k => disjoint_left.mp dis h k)
  have pick (U) (h : U ∈ M) : W U (b U) := by simpa [b,h] using hg U h
  have neq (U V) (x) (u : U ∈ M) (v : V ∈ H) (i : x ∈ U) (j : x ∈ V) : b U ≠ b V :=
    fun e => free U u _ (pick U u) x i (mem_image.mpr
      ⟨V,mem_filter.mpr ⟨v,j⟩,((old V v).symm.trans e.symm)⟩)
  refine ⟨b,?_,old⟩
  intro x U hu V hv e
  obtain ⟨m,i⟩ := mem_filter.mp hu
  obtain ⟨n,j⟩ := mem_filter.mp hv
  rcases mem_union.mp m with u|u <;> rcases mem_union.mp n with v|v
  · rw [old U u,old V v] at e
    exact ok x (mem_filter.mpr ⟨u,i⟩) (mem_filter.mpr ⟨v,j⟩) e
  · exact (neq V U x v u j i e.symm).elim
  · exact (neq U V x u v i j e).elim
  exact diff U u V v _ (pick U u) (e.symm ▸ pick V v) x i j

theorem multiband (ok : Valid H c) (sub : A ⊆ L) (inj : Set.InjOn f ↑A)
    (out : ∀ x ∈ A, f x ∉ L)
    (fresh : ∀ x ∈ A, ∃ i, i ∉ used H c x ∧ i ∉ used H c (f x))
    (dis : Disjoint H (band A f)) :
    ∃ b : Line → C, Valid (H ∪ band A f) b ∧ ∀ T ∈ H, b T = c T := by
  apply attach ok dis (fun U i => ∀ x ∈ U, i ∉ used H c x)
  · intro U u
    obtain ⟨x,hx,rfl⟩ := mem_image.mp u
    obtain ⟨i,h,j⟩ := fresh x hx
    refine ⟨i,?_⟩
    intro y m
    rcases mem_insert.mp m with rfl|e
    · exact h
    exact (mem_singleton.mp e).symm ▸ j
  · exact fun _ _ _ a => a
  intro U u V v _ _ _ p pt pu
  obtain ⟨x,hx,rfl⟩ := mem_image.mp u
  obtain ⟨y,hy,rfl⟩ := mem_image.mp v
  suffices x = y by rw [this]
  rw [mem_insert,mem_singleton] at pt pu
  rcases pt with a|a <;> rcases pu with h|h
  · exact a.symm.trans h
  · exact (out y hy ((a.symm.trans h) ▸ sub hx)).elim
  · exact (out x hx ((h.symm.trans a) ▸ sub hy)).elim
  exact inj hx hy (a.symm.trans h)
end Five
end EFL13M33Three.Outside.Regular.Leaf
