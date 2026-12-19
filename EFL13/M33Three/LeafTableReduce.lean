module
public import EFL13.M33Three.LeafTableFinish
@[expose] public section
namespace EFL13M33Three.Outside.Regular.Leaf
open EFL13Geometry EFL13Completion EFLFan Finset Walk
variable {Q H R : Family} {L A : Line} {c : Line → C} {i : C}
namespace Table
open EFLF3 EFL13M33Three.Outside.ShortPure Five
variable {ι : Type} [Fintype ι] {v : ι → P}
variable {B : ι → ι → Option C} {W F : ι → Finset C} {T : Finset C}
variable {G : ι → ι → Prop} {p q : P} {U V : Line} {a b : ι}

def pale : Finset C := {0,1,2,3}

theorem palette (many : 4 ≤ T.card) :
    ∃ σ : Equiv.Perm C, ∀ i ∈ pale, σ i ∈ T := by
  obtain ⟨A,sub,size⟩ := exists_subset_card_eq many
  have eq : Fintype.card ↥pale = Fintype.card ↥A := by
    rw [Fintype.card_coe,Fintype.card_coe,size]
    decide
  let e := Fintype.equivOfCardEq eq
  refine ⟨e.extendSubtype,?_⟩
  intro i hi
  rw [Equiv.extendSubtype_apply_of_mem e i hi]
  exact sub (e ⟨i,hi⟩).property

theorem standard (t : count Q 3 ≤ 11) (six : Six (tri Q)) :
    ∃ c : Line → C, Paint (tri Q) c ∧ ∀ i ∈ pale, (zoneOf Q c i).card ≤ 6 := by
  obtain ⟨f,D,ok,large,small⟩ := light t six
  obtain ⟨σ,hσ⟩ := palette large
  refine ⟨fun U => σ.symm (f U),fun U u V r ne m => σ.symm.injective.ne (ok U u V r ne m),?_⟩
  intro i hi
  apply le_trans _ (small _ (hσ _ hi))
  apply card_le_card
  intro p h
  obtain ⟨U,u,x⟩ := mem_biUnion.mp h
  obtain ⟨l,e⟩ := mem_filter.mp u
  exact mem_biUnion.mpr ⟨U,mem_filter.mpr ⟨l,σ.symm_apply_eq.mp e⟩,x⟩

def Allows (D : ι → ℕ) :=
  ∀ (G : ι → ι → Prop) (F : ι → Finset C), Local G F → (∀ a, (F a).card = D a) → Works G F pale

theorem reduce (lin : Linear Q) (sz : ∀ U ∈ Q, 2 ≤ U.card) (cap : ∀ U ∈ Q, U.card ≤ 3)
    (t : count Q 3 ≤ 11) (six : Six (tri Q)) (inj : Function.Injective v)
    (outer : ∀ p ∉ lows v, 3 ≤ degree Q p) {D : ι → ℕ} (dv : ∀ a, degree Q (v a) = D a)
    (h : Allows D) : Colorable Q := by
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

end Table
end EFL13M33Three.Outside.Regular.Leaf
