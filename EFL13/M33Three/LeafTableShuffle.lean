module
public import EFL13.M33Three.LeafTableVirtual
@[expose] public section
namespace EFL13M33Three.Outside.Regular.Leaf
open EFL13Geometry EFL13Completion EFLFan Finset Walk
variable {Q H R : Family} {L A : Line} {c : Line → C} {i : C}
namespace Table
open EFLF3 EFL13M33Three.Outside.ShortPure Five
variable {ι : Type} [Fintype ι] {v : ι → P}
variable {B : ι → ι → Option C} {W F : ι → Finset C} {T : Finset C}
variable {G : ι → ι → Prop} {p q : P} {U V : Line} {a b : ι}

omit [Fintype ι] in
theorem LocalMove (h : Local G F) (e : ι ≃ ι) :
    Local (fun a b => G (e a) (e b)) (fun a => F (e a)) := by
  classical
  refine ⟨fun _ _ => h.rev _ _,fun _ => h.irr _,fun _ _ n => h.share _ _ (e.injective.ne n),
      ?_,fun _ _ _ l m n => h.close _ _ _ l (e.injective.ne m) (e.injective.ne n),
      fun _ _ _ l k m n => h.equal _ _ _ l k (e.injective.ne m) (e.injective.ne n)⟩
  intro a one J out all
  have bound := h.few (e a) one (J.image e) (by simpa using out) (by
    intro b m
    obtain ⟨u,i,rfl⟩ := mem_image.mp m
    exact all u i)
  rwa [card_image_of_injective _ e.injective] at bound

theorem move (e : ι ≃ ι) (h : Works (fun a b => G (e a) (e b)) (fun a => F (e a)) T) :
    Works G F T := by
  classical
  obtain ⟨f,w,s⟩ := h
  let B := fun a b => f (e.symm a) (e.symm b)
  let W := fun a => w (e.symm a)
  have old (a b) : G (e (e.symm a)) (e (e.symm b)) ↔ G a b := by simp
  refine ⟨B,W,fun _ _ => s.symm _ _,fun a b h => (old a b).mp (s.edge _ _ h),?_,
    fun _ _ _ _ h k => e.symm.injective (s.proper _ _ _ _ h k),?_,?_,?_,?_,?_⟩
  · intro a b i m
    simpa only [Equiv.apply_symm_apply,W] using s.free (e.symm a) (e.symm b) i m
  · intro a
    have le : (assigned f (e.symm a)).image e ⊆ assigned B a := by
      intro b r
      obtain ⟨u,i,rfl⟩ := mem_image.mp r
      simpa [B,assigned] using i
    have g := card_le_card le
    rw [card_image_of_injective _ e.injective] at g
    have m := s.pay (e.symm a)
    rw [Equiv.apply_symm_apply] at m
    unfold W
    omega
  · exact fun a b d g j k l => e.symm.injective
      (s.gap _ _ _ ((old a b).mpr g) ((old a d).mpr j) k l)
  · exact fun a b g k => s.cross _ _ ((old a b).mpr g) k
  · intro a i m
    simpa only [Equiv.apply_symm_apply] using s.openC (e.symm a) i m
  intro i
  have le : (univ.filter fun a => i ∈ W a).image e.symm ⊆ univ.filter fun b => i ∈ w b := by
    intro b m
    obtain ⟨a,u,rfl⟩ := mem_image.mp m
    exact mem_filter.mpr ⟨mem_univ _,(mem_filter.mp u).2⟩
  have n := (card_le_card le).trans (s.twice i)
  rwa [card_image_of_injective _ e.symm.injective] at n

end Table
end EFL13M33Three.Outside.Regular.Leaf
