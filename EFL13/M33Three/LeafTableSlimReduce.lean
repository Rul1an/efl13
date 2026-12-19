module
public import EFL13.M33Three.LeafTableJobSlim
@[expose] public section
namespace EFL13M33Three.Outside.Regular.Leaf
open EFL13Geometry EFL13Completion EFLFan Finset Walk
variable {Q H R : Family} {L A : Line} {c : Line → C} {i : C}
namespace Table
open EFLF3 EFL13M33Three.Outside.ShortPure Five
variable {ι : Type} [Fintype ι] {v : ι → P}
variable {B : ι → ι → Option C} {W F : ι → Finset C} {T : Finset C}
variable {G : ι → ι → Prop} {p q : P} {U V : Line} {a b : ι}

def Permits (D : ι → ℕ) :=
  ∀ (G : ι → ι → Prop) (F : ι → Finset C), Local G F → (∀ a, (F a).card = D a) → Fits G F pale

theorem reduceSlim (lin : Linear Q) (sz : ∀ U ∈ Q, 2 ≤ U.card) (cap : ∀ U ∈ Q, U.card ≤ 3)
    (t : count Q 3 ≤ 11) (six : Six (tri Q)) (inj : Function.Injective v)
    (outer : ∀ p ∉ lows v, 3 ≤ degree Q p) {D : ι → ℕ} (dv : ∀ a, degree Q (v a) = D a)
    (h : Permits D) : Colorable Q := by
  have same : tri (completion Q) = tri Q := by
    ext U
    constructor
    · intro u
      obtain ⟨m,l⟩ := mem_filter.mp u
      refine mem_filter.mpr ⟨(mem_union.mp m).resolve_right ?_,l⟩
      intro bad
      have := (mem_missing.mp bad).1
      omega
    intro u
    exact mem_filter.mpr ⟨subset_completion Q (mem_filter.mp u).1,(mem_filter.mp u).2⟩
  have limit (U) (l : U ∈ completion Q) : U.card ≤ 3 := by
    rcases mem_union.mp l with h|h
    · exact cap _ h
    rw [(mem_missing.mp h).1]
    decide
  have deg (p) : degree (completion Q) p = degree Q p := by unfold degree; rw [same]
  obtain ⟨c,ok,lt⟩ := standard (Q:=completion Q) (by change (tri (completion Q)).card ≤ 11; rw [same]; exact t) (by rwa [same])
  have g := linear_completion lin
  obtain ⟨B,W,s⟩ := h _ _ (model g (covers_completion Q) limit inj ok)
    (fun a => (banSize ok a).trans ((deg _).trans (dv a)))
  exact of_completion (s.solve g (length_completion sz) limit inj
    (fun p m => (outer p m).trans (deg _).ge) ok lt)

theorem byCountsSlim (lin : Linear Q) (sz : ∀ U ∈ Q, 2 ≤ U.card) (cap : ∀ U ∈ Q, U.card ≤ 3)
    (t : count Q 3 ≤ 11) (six : Six (tri Q)) {D : ι → ℕ} (h : Permits D)
    (low : ∀ a, D a ≤ 2) (m : ∀ d ≤ 2, amount D d = number Q d) : Colorable Q := by
  obtain ⟨_,inj,outer,dv⟩ := label low m
  exact reduceSlim lin sz cap t six inj outer dv h

end Table
end EFL13M33Three.Outside.Regular.Leaf
