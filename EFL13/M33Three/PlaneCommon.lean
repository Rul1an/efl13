module
public import EFL13.M33Three.PlaneSplit
@[expose] public section
namespace EFL13M33Three.Outside.Regular.Plane
open EFL13Geometry EFL13Completion Finset
variable {Q : Family} {F A B C : Line} {x y z : ℕ}

theorem cover_six (lin : Linear Q) (seven : F.card = 7)
    (out : (withinSet Q Fᶜ).card = 3) (p : Fin 13) (hp : p ∈ Fᶜ) :
    ∃ T ∈ withinSet Q Fᶜ, p ∈ T := by
  obtain ⟨X,Y,Z,xy,xz,yz,eq⟩ := card_eq_three.mp out
  have x : X ∈ withinSet Q Fᶜ := by rw [eq]; simp
  have y : Y ∈ withinSet Q Fᶜ := by rw [eq]; simp
  have z : Z ∈ withinSet Q Fᶜ := by rw [eq]; simp
  obtain ⟨tx,sx⟩ := mem_filter.mp x
  obtain ⟨ty,sy⟩ := mem_filter.mp y
  obtain ⟨tz,sz⟩ := mem_filter.mp z
  obtain ⟨qx,cx⟩ := mem_filter.mp tx
  obtain ⟨qy,cy⟩ := mem_filter.mp ty
  obtain ⟨qz,cz⟩ := mem_filter.mp tz
  have ab := lin X qx Y qy xy
  have ac := lin X qx Z qz xz
  have bc := lin Y qy Z qz yz
  have i := card_union_add_card_inter X Y
  have j := card_union_add_card_inter (X ∪ Y) Z
  have l : ((X ∪ Y) ∩ Z).card ≤ (X ∩ Z).card + (Y ∩ Z).card := by
    rw [union_inter_distrib_right]
    exact card_union_le _ _
  have sub : X ∪ Y ∪ Z ⊆ Fᶜ := union_subset (union_subset sx sy) sz
  have all := eq_of_subset_of_card_le sub (by rw [card_compl,Fintype.card_fin,seven]; omega)
  rw [← all,mem_union,mem_union] at hp
  rcases hp with (u|u)|u
  · exact ⟨X,x,u⟩
  · exact ⟨Y,y,u⟩
  · exact ⟨Z,z,u⟩

theorem separate (b : Single.Balanced Q) (inner : ∀ p ∈ F, degree (withinSet Q F) p = 3)
    (a : A ∈ crosses Q F) (e : B ∈ crosses Q F) (ne : A ≠ B) :
    (F ∩ A ∩ B).card = 0 := by
  by_contra bad
  obtain ⟨p,hp⟩ := card_pos.mp (Nat.pos_of_ne_zero bad)
  obtain ⟨h,py⟩ := mem_inter.mp hp
  obtain ⟨pf,px⟩ := mem_inter.mp h
  let U := (withinSet Q F).filter (p ∈ ·)
  have size := inner p pf
  rw [degree,tri_within] at size
  have sub : insert A (insert B U) ⊆ (tri Q).filter (p ∈ ·) := by
    intro T ht
    rcases mem_insert.mp ht with rfl|ht
    · exact mem_filter.mpr ⟨(crossing a).1,px⟩
    rcases mem_insert.mp ht with rfl|ht
    · exact mem_filter.mpr ⟨(crossing e).1,py⟩
    exact mem_filter.mpr ⟨(mem_filter.mp (mem_filter.mp ht).1).1,(mem_filter.mp ht).2⟩
  have au : A ∉ U := fun h => (crossing a).2.1 (mem_filter.mp h).1
  have bu : B ∉ U := fun h => (crossing e).2.1 (mem_filter.mp h).1
  have le := (card_le_card sub).trans (b.upper p)
  rw [card_insert_of_notMem (by simp [ne,au]),card_insert_of_notMem bu] at le
  change U.card = 3 at size
  omega

theorem no_common (lin : Linear Q) (b : Single.Balanced Q) (seven : F.card = 7)
    (inner : ∀ p ∈ F, degree (withinSet Q F) p = 3)
    (out : (withinSet Q Fᶜ).card = 3) (num : (crosses Q F).card = 3)
    (outer : ∀ p ∈ Fᶜ, degree Q p ≤ 3)
    (a : A ∈ crosses Q F) (e : B ∈ crosses Q F) (ne : A ≠ B)
    (eq : crosses Q F = {A,B,C}) : (A ∩ B ∩ C).card = 0 := by
  by_contra bad
  obtain ⟨p,hp⟩ := card_pos.mp (Nat.pos_of_ne_zero bad)
  obtain ⟨h,pz⟩ := mem_inter.mp hp
  obtain ⟨px,py⟩ := mem_inter.mp h
  have pf : p ∈ Fᶜ := mem_compl.mpr fun f => (Nat.ne_of_gt
    (card_pos.mpr (show (F ∩ A ∩ B).Nonempty from
      ⟨p,mem_inter.mpr ⟨mem_inter.mpr ⟨f,px⟩,py⟩⟩))) (separate b inner a e ne)
  obtain ⟨T,ht,pt⟩ := cover_six lin seven out p pf
  have sub : insert T (crosses Q F) ⊆ (tri Q).filter (p ∈ ·) := by
    intro L hl
    rcases mem_insert.mp hl with rfl|hl
    · exact mem_filter.mpr ⟨(mem_filter.mp ht).1,pt⟩
    refine mem_filter.mpr ⟨(crossing hl).1,?_⟩
    rw [eq,mem_insert,mem_insert,mem_singleton] at hl
    grind
  have le := (card_le_card sub).trans (outer p pf)
  rw [card_insert_of_notMem (fun h => (crossing h).2.2 ht),num] at le
  omega
end EFL13M33Three.Outside.Regular.Plane
