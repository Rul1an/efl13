module
public import EFL13.M33Three.FourRepairRed
public import EFL13.M33Three.FourRepairTransfer
@[expose] public section
namespace EFL13M33Three.FourRepair
open EFL13Geometry EFL13Completion Finset BKW NineSplit
open Outside Outside.Regular
variable {Q : Family} {T : Line} {a b c x y : Fin 13}

set_option maxHeartbeats 600000 in
theorem close444 (lin : Linear Q) (t : count Q 3 = 13) (cov : Covers Q)
    (sz : ∀ L ∈ Q, 2 ≤ L.card) (cap : ∀ L ∈ Q, L.card ≤ 3)
    (ab : a ≠ b) (ac : a ≠ c) (bc : b ≠ c)
    (eq : T = {a,b,c}) (ht : T ∈ tri Q)
    (da : degree Q a = 4) (db : degree Q b = 4) (dc : degree Q c = 4)
    (base : Nine (core Q T)) : Colorable Q := by
  obtain ⟨g,lo,pg⟩ := base
  have atT : a ∈ T := by simp [eq]
  have bt : b ∈ T := by simp [eq]
  have ct : c ∈ T := by simp [eq]
  have dg : ∀ i ∈ T, degree Q i = 4 := by
    intro i hi
    simp only [eq,mem_insert,mem_singleton] at hi
    rcases hi with rfl|rfl|rfl <;> assumption
  have away3 : (away Q T).card = 3 := by
    have e := hits_exact lin ht
    have sum : ∑ p ∈ T, degree Q p = 12 := by simp [eq,ab,ac,bc,da,db,dc]
    omega
  obtain ⟨L,l,x,xa,y,hy,u,ub,v,vc,ux,vx,yu,yv,uv,yl,ul,vl⟩ :=
    pick_four lin cov cap eq ht da db dc pg away3
  have xt := excluded lin xa ht atT
  have ut := excluded lin ub ht bt
  have vt := excluded lin vc ht ct
  have yt := (mem_sdiff.mp (mem_filter.mp hy).1).2
  obtain ⟨k,low,good⟩ := blank eq g l (row_size ht atT da) (row_size ht bt db) (row_size ht ct dc)
  have touch (D : Family) (d1 : ({a,x} : Line) ∈ D)
      (d2 : ({b,u} : Line) ∈ D) (d3 : ({c,v} : Line) ∈ D) :
      ∀ i ∈ T, ∃ y ∈ adj Q i, ({i,y} : Line) ∈ D := by
    intro i hi
    simp only [eq,mem_insert,mem_singleton] at hi
    rcases hi with rfl|rfl|rfl
    · exact ⟨_,xa,d1⟩
    · exact ⟨_,ub,d2⟩
    exact ⟨_,vc,d3⟩
  by_cases same : g {x,y} = k
  · have free (M) (m : M ∈ core Q T) (hit : (M ∩ T).Nonempty) : g M ≠ k := by
      by_cases e : M = L
      · intro col
        exact (mem_filter.mp hy).2 (mem_image.mpr ⟨L,l,by rw [← e,col,same]⟩)
      exact good M m e hit
    have easy : Nine (insert T (core Q T)) := ⟨_,extend lo pg low free⟩
    apply finish lin sz cap ht dg easy (safe_three ab ac bc eq xt ut vt ux vx uv)
    · exact subset_union_left
    exact touch _ (by simp) (by simp) (by simp)
  have new := transfer lo pg xt hy low good same
  have red := safe_four lin ht ab ac bc eq xa yt ut vt ux vx yu yv uv l yl ul vl
  apply finish lin sz cap ht dg new red
  · intro M m
    simp only [mem_insert,mem_union,mem_sdiff,mem_singleton] at m ⊢
    tauto
  exact touch _ (by simp) (by simp) (by simp)
end EFL13M33Three.FourRepair
