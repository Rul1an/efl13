module
public import EFL13.M33Three.FanoLabel
@[expose] public section
namespace EFL13M33Three.Outside.Regular.Plane
open EFL13Geometry EFL13Completion Finset
variable {Q : Family} {F A B C : Line} {x y z : ℕ}

structure Frame (F A B C : Line) (x y z : ℕ) : Prop where
  sf : F.card = 7
  sa : A.card = 3
  sb : B.card = 3
  sc : C.card = 3
  fa : (F ∩ A).card = 1
  fb : (F ∩ B).card = 1
  fc : (F ∩ C).card = 1
  ab : (A ∩ B).card = x
  ac : (A ∩ C).card = y
  bc : (B ∩ C).card = z
  fab : (F ∩ A ∩ B).card = 0
  fac : (F ∩ A ∩ C).card = 0
  fbc : (F ∩ B ∩ C).card = 0
  abc : (A ∩ B ∩ C).card = 0

def tag (F A B C : Line) (p : Fin 13) :=
  (decide (p ∈ F),decide (p ∈ A),decide (p ∈ B),decide (p ∈ C))
def cut (S T : Line) (b : Bool) := S.filter fun p => decide (p ∈ T) = b

theorem cut_inter (S T U : Line) (b : Bool) : cut S T b ∩ U = cut (S ∩ U) T b := by
  ext p
  simp only [cut,mem_filter,mem_inter]
  tauto

theorem cut_size {S T S' T' : Line} {b : Bool}
    (size : S.card = S'.card) (same : (S ∩ T).card = (S' ∩ T').card) :
    (cut S T b).card = (cut S' T' b).card := by
  cases b
  · have eq (U V : Line) : cut U V false = U \ (U ∩ V) := by ext; simp [cut]
    rw [eq,eq,card_sdiff_of_subset inter_subset_left,card_sdiff_of_subset inter_subset_left,size,same]
  have eq (U V : Line) : cut U V true = U ∩ V := by ext; simp [cut]
  rwa [eq,eq]

theorem tags (F A B C : Line) (f a b c : Bool) :
    Fintype.card {p // tag F A B C p = (f,a,b,c)} =
      (cut (cut (cut (cut univ C c) B b) A a) F f).card := by
  rw [Fintype.card_subtype]
  congr 1
  ext p
  simp only [cut,mem_filter,mem_univ,tag,Prod.mk.injEq]
  tauto

theorem Frame.zero (g : Frame F A B C x y z) : (F ∩ A ∩ B ∩ C).card = 0 := by
  have le := card_le_card (show F ∩ A ∩ B ∩ C ⊆ F ∩ A ∩ B from inter_subset_left)
  rw [g.fab] at le
  omega

set_option maxHeartbeats 600000 in
theorem relabel {G D E H : Line} (g : Frame F A B C x y z) (r : Frame G D E H x y z) :
    ∃ σ : Equiv.Perm (Fin 13), F.map σ.toEmbedding = G ∧ A.map σ.toEmbedding = D ∧
        B.map σ.toEmbedding = E ∧ C.map σ.toEmbedding = H := by
  classical
  let src := tag F A B C
  let dst := tag G D E H
  have same (t : Bool × Bool × Bool × Bool) :
      Fintype.card {p // src p = t} = Fintype.card {p // dst p = t} := by
    obtain ⟨f,a,b,c⟩ := t
    unfold src dst
    rw [tags,tags]
    apply cut_size <;> simp -failIfUnchanged only [cut_inter] <;> apply cut_size <;>
      simp -failIfUnchanged only [cut_inter] <;> apply cut_size <;> simp -failIfUnchanged only [cut_inter] <;>
      apply cut_size <;> simp -failIfUnchanged only [univ_inter,g.sf,g.sa,g.sb,g.sc,g.fa,g.fb,g.fc,g.ab,g.ac,g.bc,
        g.fab,g.fac,g.fbc,g.abc,g.zero,r.sf,r.sa,r.sb,r.sc,r.fa,r.fb,r.fc,r.ab,r.ac,r.bc,
        r.fab,r.fac,r.fbc,r.abc,r.zero]
  let e (t) := Fintype.equivOfCardEq (same t)
  let σ := (Equiv.sigmaFiberEquiv src).symm.trans
    ((Equiv.sigmaCongrRight e).trans (Equiv.sigmaFiberEquiv dst))
  have eq (p) : dst (σ p) = src p := (e (src p) ⟨p,rfl⟩).property
  refine ⟨σ,?_,?_,?_,?_⟩
  all_goals
    ext z
    obtain ⟨p,rfl⟩ := σ.surjective z
    have := eq p
    simp only [src,dst,tag,Prod.mk.injEq,decide_eq_decide] at this
    simp only [mem_map_equiv]
    grind
end EFL13M33Three.Outside.Regular.Plane
