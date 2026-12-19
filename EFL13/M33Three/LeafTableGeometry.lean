module
public import EFL13.M33Three.LeafTableModel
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
theorem banSize (ok : Paint (tri Q) c) (a : ι) :
    (bans Q c v a).card = degree Q (v a) := by
  apply card_image_of_injOn
  intro U u V r h
  obtain ⟨m,x⟩ := mem_filter.mp u
  obtain ⟨n,y⟩ := mem_filter.mp r
  exact by_contra (fun ne => ok U m V n ne ⟨v a,mem_inter.mpr ⟨x,y⟩⟩ h)

omit [Fintype ι] in
theorem model (lin : Linear Q) (cov : Covers Q) (cap : ∀ U ∈ Q, U.card ≤ 3)
    (inj : Function.Injective v) (ok : Paint (tri Q) c) :
    Local (links Q v) (bans Q c v) := by
  have line (x y : P) (ne : x ≠ y) (m : ¬ link Q x y) :=
    Five.missing lin cov cap ne m
  have common (a b : ι) (U) (e : U ∈ atPt (tri Q) (v a)) (r : v b ∈ U) :
      c U ∈ bans Q c v a ∧ c U ∈ bans Q c v b :=
    ⟨mem_image_of_mem _ e,mem_image_of_mem _ (mem_filter.mpr ⟨(mem_filter.mp e).1,r⟩)⟩
  have no (a b : ι) (U) (m : U ∈ tri Q) (x : v a ∈ U) (y : v b ∈ U) : ¬ links Q v a b := by
    intro g
    have ne : v a ≠ v b := fun h => Five.loop _ (show link Q (v a) (v a) by
      unfold links at g; rwa [← h] at g)
    have h := Five.same lin (mem_filter.mp g).1 (mem_filter.mp m).1 ne
      (by simp) (by simp) x y
    have eq := (mem_filter.mp g).2
    rw [h,(mem_filter.mp m).2] at eq
    omega
  refine ⟨fun _ _ => Five.flip,fun _ => Five.loop _,?_,?_,?_,?_⟩
  · intro a b ne m
    obtain ⟨U,u,r⟩ := line _ _ (inj.ne ne) m
    exact ⟨c U,common _ _ U u r⟩
  · intro a one J out all
    rw [banSize ok] at one
    obtain ⟨U,e⟩ := card_eq_one.mp one
    change atPt (tri Q) (v a) = {U} at e
    have u : U ∈ atPt (tri Q) (v a) := e.symm ▸ mem_singleton_self _
    obtain ⟨t,x⟩ := mem_filter.mp u
    have sub : J.image v ⊆ U.erase (v a) := by
      intro p h
      obtain ⟨b,hb,rfl⟩ := mem_image.mp h
      have ne : v b ≠ v a := inj.ne (fun eq => out (eq ▸ hb))
      obtain ⟨V,r,w⟩ := line _ _ ne.symm (all b hb)
      rw [e,mem_singleton] at r
      exact mem_erase.mpr ⟨ne,r ▸ w⟩
    have le := card_le_card sub
    rw [card_image_of_injective _ inj,card_erase_of_mem x,(mem_filter.mp t).2] at le
    exact le
  · intro a b d one ab ad m n
    obtain ⟨U,u,r⟩ := line _ _ (inj.ne ab) m
    obtain ⟨V,s,t⟩ := line _ _ (inj.ne ad) n
    rw [banSize ok] at one
    obtain ⟨M,e⟩ := card_eq_one.mp one
    change atPt (tri Q) (v a) = {M} at e
    have eq : V = U := by rw [e,mem_singleton] at u s; exact s.trans u.symm
    exact no _ _ U (mem_filter.mp u).1 r (eq ▸ t)
  · intro a b d one eq ad bd m n
    obtain ⟨U,u,r⟩ := line _ _ (inj.ne ad) m
    obtain ⟨V,s,t⟩ := line _ _ (inj.ne bd) n
    have ce : c U = c V := by
      obtain ⟨j,e⟩ := card_eq_one.mp one
      have g := (common a d U u r).1
      have h := (common b d V s t).1
      rw [e,mem_singleton] at g
      rw [← eq,e,mem_singleton] at h
      exact g.trans h.symm
    obtain ⟨um,x⟩ := mem_filter.mp u
    obtain ⟨vm,y⟩ := mem_filter.mp s
    have same : U = V := by_contra fun ne => ok U um V vm ne ⟨v d,mem_inter.mpr ⟨r,t⟩⟩ ce
    exact no _ _ U um x (same.symm ▸ y)

end Table
end EFL13M33Three.Outside.Regular.Leaf
