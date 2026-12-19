module
public import EFL13.M33Three.FanoLabel
@[expose] public section
namespace EFL13M33Three.Outside.Regular.Wide
open EFL13Geometry EFL13Completion Finset
def rightTag : Line := {9,10}

structure TagSizes (F L M : Line) : Prop where
  size : F.card = 7
  l : (F ∩ L).card = 1
  r : (F ∩ M).card = 0
  lo : (Fᶜ ∩ L).card = 2
  ro : (Fᶜ ∩ M).card = 2
  dis : Disjoint L M

theorem fiber_size {F L M : Line} (stat : TagSizes F L M) (f l m : Bool) :
    Fintype.card {p // labels F L M p = (f,l,m)} =
      (if l then (if m then 0 else if f then 1 else 2)
       else if m then (if f then 0 else 2) else (if f then 6 else 2)) := by
  rw [Fintype.card_subtype]
  cases f
  · have eq : (univ.filter fun p => labels F L M p = (false,l,m)) =
        (Fᶜ.filter fun p => decide (p ∈ L) = l ∧ decide (p ∈ M) = m) := by ext; simp [labels]
    rw [eq,fibre_count _ _ _ stat.dis,stat.lo,stat.ro,card_compl,Fintype.card_fin,stat.size]
    cases l <;> cases m <;> rfl
  · have eq : (univ.filter fun p => labels F L M p = (true,l,m)) =
        (F.filter fun p => decide (p ∈ L) = l ∧ decide (p ∈ M) = m) := by ext; simp [labels]
    rw [eq,fibre_count _ _ _ stat.dis,stat.l,stat.r,stat.size]
    cases l <;> cases m <;> rfl

theorem match_labels {F L M : Line} (stat : TagSizes F L M) :
    ∃ σ : Equiv.Perm (Fin 13), F.map σ.toEmbedding = first ∧
        L.map σ.toEmbedding = leftTag ∧ M.map σ.toEmbedding = rightTag := by
  classical
  have fixed : TagSizes first leftTag rightTag := by constructor <;> decide +kernel
  let src := labels F L M
  let dst := labels first leftTag rightTag
  have same (t : Bool × Bool × Bool) : Fintype.card {p // src p = t} = Fintype.card {p // dst p = t} := by
    obtain ⟨f,l,m⟩ := t
    exact (fiber_size stat f l m).trans (fiber_size fixed f l m).symm
  let e (t) := Fintype.equivOfCardEq (same t)
  let σ := (Equiv.sigmaFiberEquiv src).symm.trans
    ((Equiv.sigmaCongrRight e).trans (Equiv.sigmaFiberEquiv dst))
  have eq (p) : dst (σ p) = src p := (e (src p) ⟨p,rfl⟩).property
  refine ⟨σ,?_,?_,?_⟩
  all_goals
    ext z
    obtain ⟨p,rfl⟩ := σ.surjective z
    have := eq p
    simp only [src,dst,labels,Prod.mk.injEq,decide_eq_decide] at this
    simp only [mem_map_equiv]
    grind
end EFL13M33Three.Outside.Regular.Wide
