module
public import EFL13.M33Three.NineJoin
@[expose] public section
namespace EFL13M33Three.NineSplit
open EFL13Geometry EFL13Completion Finset BKW
open Outside Outside.Regular
private theorem by_pair {Q : Family} (lin : Linear Q) {x y : Fin 13} (ne : x ≠ y)
    {A B : Line} (a : A ∈ Q) (b : B ∈ Q) (xa : x ∈ A) (ya : y ∈ A)
    (xb : x ∈ B) (yb : y ∈ B) : A = B := by
  by_contra diff
  exact disjoint_left.mp (punctured_disjoint lin x a b xa xb diff)
    (mem_erase.mpr ⟨ne.symm,ya⟩) (mem_erase.mpr ⟨ne.symm,yb⟩)

def core (Q : Family) (T : Line) :=
  (Q.erase T).filter (fun L => L.card = 3 ∨ Disjoint L T)

def cells (Q : Family) (T : Line) :=
  (T ×ˢ Tᶜ).filter (fun e => pair e ∈ Q)

theorem row_bound {Q : Family} (lin : Linear Q) (T : Line) (x : Fin 13)
    (pos : 0 < degree Q x) : degL (cells Q T) x ≤ 13 - (2 * degree Q x + 1) := by
  let R := (cells Q T).filter (fun e => e.1 = x)
  have incl : R ⊆ (Outside.Regular.support Q x)ᶜ.image (fun y => (x,y)) := by
    rintro ⟨i,y⟩ h
    obtain ⟨cell,e⟩ := mem_filter.mp h
    change i=x at e
    subst i
    obtain ⟨e,hl⟩ := mem_filter.mp cell
    obtain ⟨xt,yt⟩ := mem_product.mp e
    have ne : x ≠ y := fun v => mem_compl.mp yt (v ▸ xt)
    refine mem_image.mpr ⟨y,mem_compl.mpr ?_,rfl⟩
    intro hit
    obtain ⟨L,hL,yl⟩ := mem_biUnion.mp hit
    obtain ⟨q,xl⟩ := mem_filter.mp hL
    have eq : pair (x,y) = L := by_pair lin ne hl (mem_filter.mp q).1
      (by simp [pair]) (by simp [pair]) xl yl
    have size : (pair (x,y)).card = 2 := by simp [pair,ne]
    rw [eq,(mem_filter.mp q).2] at size
    contradiction
  have le : R.card ≤ (Outside.Regular.support Q x)ᶜ.card :=
    (card_le_card incl).trans card_image_le
  rwa [card_compl,Fintype.card_fin,support_size lin x pos] at le

theorem physical_frame {Q : Family} (lin : Linear Q)
    (sz : ∀ L ∈ Q, 2 ≤ L.card) (cap : ∀ L ∈ Q, L.card ≤ 3)
    {a b c : Fin 13} (ab : a ≠ b) (ac : a ≠ c) (bc : b ≠ c)
    {T : Line} (eq : T = {a,b,c}) (ht : T ∈ tri Q)
    (da : degree Q a = 5) (db : degree Q b = 4) (dc : degree Q c = 4) :
    Frame Q (core Q T) (cells Q T) a b c := by
  have through_le (x : Fin 13) (xt : x ∈ T) (dx : degree Q x = 4) :
      (through (core Q T) x).card ≤ 3 := by
    have sub : through (core Q T) x ⊆ (fan Q x).erase T := by
      intro L h
      obtain ⟨l,xl⟩ := mem_filter.mp h
      obtain ⟨mem,how⟩ := mem_filter.mp l
      obtain ⟨ne,lq⟩ := mem_erase.mp mem
      exact mem_erase.mpr ⟨ne,mem_filter.mpr ⟨mem_filter.mpr
        ⟨lq,how.resolve_right (fun dis => disjoint_left.mp dis xl xt)⟩,xl⟩⟩
    have bound := card_le_card sub
    rw [card_erase_of_mem (mem_filter.mpr ⟨ht,xt⟩)] at bound
    change (fan Q x).card = 4 at dx
    rwa [dx] at bound
  have side (e) (he : e ∈ cells Q T) : e.1 ∈ T ∧ e.2 ∉ T := by
    obtain ⟨l,r⟩ := mem_product.mp (mem_filter.mp he).1
    exact ⟨l,mem_compl.mp r⟩
  have whereL (i) (pos : 0 < degL (cells Q T) i) : i = a ∨ i = b ∨ i = c := by
    obtain ⟨e,he⟩ := card_pos.mp pos
    obtain ⟨mem,id⟩ := mem_filter.mp he
    simpa [eq,id] using (side _ mem).1
  have lA := row_bound lin T a (by omega)
  have lB := row_bound lin T b (by omega)
  have lC := row_bound lin T c (by omega)
  refine ⟨ab,ac,bc,?_,fun L hl => cap L (mem_erase.mp (mem_filter.mp hl).1).2,
    through_le b (by simp [eq]) db,through_le c (by simp [eq]) dc,?_,?_,?_,?_,?_⟩
  · rw [← eq]; simp [core]
  · intro i
    by_contra! h
    rcases whereL i (by omega) with rfl|rfl|rfl <;> omega
  · intro i hi
    rcases whereL i (by omega) with rfl|rfl|rfl <;> omega
  · intro x
    have sub : ((cells Q T).filter (fun e => e.2 = x)) ⊆ T.image (fun y => (y,x)) := by
      intro e he
      obtain ⟨h,ex⟩ := mem_filter.mp he
      exact mem_image.mpr ⟨e.1,(side _ h).1,by rw [← ex]⟩
    exact (card_le_card sub).trans (card_image_le.trans (mem_filter.mp ht).2.le)
  · rw [← eq]; exact side
  intro L hl no
  rw [← eq] at no
  have ne := (not_or.mp (mt mem_insert.mpr no)).1
  have missing : ¬ (L.card = 3 ∨ Disjoint L T) :=
    fun h => no (mem_insert_of_mem (mem_filter.mpr ⟨mem_erase.mpr ⟨ne,hl⟩,h⟩))
  obtain ⟨x,xl,xt⟩ := not_disjoint_iff.mp (not_or.mp missing).2
  have two : L.card = 2 := by have := sz _ hl; have := cap _ hl; have := (not_or.mp missing).1; omega
  obtain ⟨y,hy⟩ := card_eq_one.mp (show (L.erase x).card = 1 by rw [card_erase_of_mem xl,two])
  have yx := (mem_erase.mp (show y ∈ L.erase x by rw [hy];simp)).1
  have id : pair (x,y) = L := by simp only [pair]; rw [← hy,insert_erase xl]
  have yt : y ∉ T := by
    intro h
    exact ne (by_pair lin yx.symm hl (mem_filter.mp ht).1 xl (by rw [← id];simp [pair]) xt h)
  exact ⟨(x,y),mem_filter.mpr ⟨mem_product.mpr ⟨xt,mem_compl.mpr yt⟩,id.symm ▸ hl⟩,id⟩
end EFL13M33Three.NineSplit
