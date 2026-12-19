module
public import EFL13.M33Three.QuadNineDuoRank
@[expose] public section
namespace EFL13M33Three.QuadNine.Duo
open Finset LL EFL13Completion
open EFL13M33Three.Vacancy (outer deg)
set_option maxHeartbeats 4200000
set_option maxRecDepth 8192

theorem extendSlots (S T : Line) (sub : T ⊆ S) (size : S.card = 3)
    (f : Point → Fin 3) (inj : Set.InjOn f (↑T : Set Point)) :
    ∃ g : Point → Fin 3, Set.InjOn g (↑S : Set Point) ∧ ∀ x ∈ T, g x = f x := by
  let V := univ \ T.image f
  let b : ↥(S \ T) ≃ ↥V := Fintype.equivOfCardEq (by
    simp only [Fintype.card_coe,V,card_sdiff_of_subset sub,
      card_sdiff_of_subset (subset_univ _),card_image_of_injOn inj,card_univ,Fintype.card_fin,size])
  let g (x) := if h : x ∈ S \ T then (b ⟨x,h⟩).val else f x
  have same (x) (m : x ∈ T) : g x = f x := by
    have d : x ∉ S \ T := fun h => (mem_sdiff.mp h).2 m
    simp only [g,dite_eq_right d]
  have sep (x) (m : x ∈ S \ T) (y) (n : y ∈ T) : g x ≠ g y := by
    rw [same y n]
    have eq : g x = (b ⟨x,m⟩).val := by simp only [g,dite_eq_left m]
    rw [eq]
    exact fun h => (mem_sdiff.mp (b ⟨x,m⟩).property).2 (h.symm ▸ mem_image_of_mem f n)
  refine ⟨g,?_,same⟩
  intro x hx y hy eq
  by_cases a : x ∈ T
  · by_cases d : y ∈ T
    · exact inj a d ((same x a).symm.trans (eq.trans (same y d)))
    exact (sep y (mem_sdiff.mpr ⟨hy,d⟩) x a eq.symm).elim
  have v := mem_sdiff.mpr (show x ∈ S ∧ x ∉ T from ⟨hx,a⟩)
  by_cases d : y ∈ T
  · exact (sep x v y d eq).elim
  have w := mem_sdiff.mpr (show y ∈ S ∧ y ∉ T from ⟨hy,d⟩)
  simp only [g,dite_eq_left v,dite_eq_left w] at eq
  exact congrArg Subtype.val (b.injective (Subtype.ext eq))

theorem slots (A B : Line) (a : A.card = 3) (b : B.card = 3)
    (x y : Point) (ne : x ≠ y) :
    ∃ g : Point → Fin 3, Set.InjOn g (↑A : Set Point) ∧ Set.InjOn g (↑B : Set Point) ∧
      (x ∈ A → g x = 0) ∧ (y ∈ A → g y = 1) := by
  let U := A ∩ ({x,y} : Line)
  let f (z : Point) : Fin 3 := if z = x then 0 else 1
  have fx : f x = 0 := by simp [f]
  have fy : f y = 1 := by simp [f,ne.symm]
  have inj : Set.InjOn f (↑U : Set Point) := by
    intro i m j n eq
    have v := (mem_inter.mp m).2
    have w := (mem_inter.mp n).2
    simp only [mem_insert,mem_singleton] at v w
    rcases v with rfl|rfl <;> rcases w with rfl|rfl <;> simp_all
  obtain ⟨p,hp,sp⟩ := extendSlots A U inter_subset_left a f inj
  obtain ⟨q,hq,sq⟩ := extendSlots B (A ∩ B) inter_subset_right b p
    (fun _ m _ n => hp (mem_inter.mp m).1 (mem_inter.mp n).1)
  let g (i) := if i ∈ A then p i else q i
  have sa (i) (m : i ∈ A) : g i = p i := by simp [g,m]
  have sb (i) (m : i ∈ B) : g i = q i := by
    by_cases v : i ∈ A
    · exact (sa i v).trans (sq i (mem_inter.mpr ⟨v,m⟩)).symm
    simp [g,v]
  exact ⟨g,fun i m j n e => hp m n ((sa i m).symm.trans (e.trans (sa j n))),
    fun i m j n e => hq m n ((sb i m).symm.trans (e.trans (sb j n))),
    fun m => (sa x m).trans ((sp x (mem_inter.mpr ⟨m,by simp⟩)).trans fx),
    fun m => (sa y m).trans ((sp y (mem_inter.mpr ⟨m,by simp⟩)).trans fy)⟩

end EFL13M33Three.QuadNine.Duo
