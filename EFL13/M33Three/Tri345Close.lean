module
public import EFL13.M33Three.Tri345Red
public import EFL13.M33Three.Tri345Transfer
public import EFL13.M33Three.Tri345Finish
public import EFL13.M33Three.Tri345Core
@[expose] public section
namespace EFL13M33Three.Tri345
open EFL13Geometry EFL13Completion Finset BKW NineSplit
open FourRepair Outside
set_option maxHeartbeats 900000 in
theorem colour345 {Q : Family} (lin : Linear Q) (t : count Q 3 = 13) (cov : Covers Q)
    (sz : ∀ L ∈ Q, 2 ≤ L.card) (cap : ∀ L ∈ Q, L.card ≤ 3)
    {a b c : Fin 13} (ab : a ≠ b) (ac : a ≠ c) (bc : b ≠ c)
    {T : Line} (eq : T = {a,b,c}) (ht : T ∈ tri Q)
    (da : degree Q a = 5) (db : degree Q b = 4) (dc : degree Q c = 3) :
    Colorable Q := by
  obtain ⟨g,k,low,ok,lk,freeK⟩ := core345 lin t sz cap ab ac bc eq ht da db dc
  have nA : (adj Q a).card = 2 := by have := adj_size lin cov cap a;omega
  have nB : (adj Q b).card = 4 := by have := adj_size lin cov cap b;omega
  have nC : (adj Q c).card = 6 := by have := adj_size lin cov cap c;omega
  have away3 : (away Q T).card = 3 := by
    have := hits_exact lin ht
    have sum : ∑ p ∈ T, degree Q p = 12 := by simp [eq,ab,ac,bc,da,db,dc]
    omega
  have bt : b ∈ T := by simp [eq]
  have ct : c ∈ T := by simp [eq]
  let A := avail Q T c g k
  let m := partner Q T g
  obtain ⟨x,hx,z,hz,xz,out,bz,bx,tight⟩ :=
    choose_start lin away3 nC nB A m (fun _ => supply lin eq ht dc g k)
  obtain ⟨i,hi,j,hj,ij,d⟩ := choose_pair A m g (partner_spec Q T g) xz bz bx tight
  let X := donorLine Q T g x i
  let Z := donorLine Q T g z j
  have xx : x ∈ X := mem_insert_self _ _
  have zz : z ∈ Z := mem_insert_self _ _
  have small (r s : Fin 13) : (donorLine Q T g r s).card ≤ 2 :=
    (card_insert_le _ _).trans (by simp)
  obtain ⟨u,hu,nu,v,hv,nv,vu⟩ := reserve_pair nC nB xx zz (small _ _) (small _ _) out
  have dx : Disjoint X T := avoids Q T g i (excluded lin hx ht ct)
  have dz : Disjoint Z T := avoids Q T g j (excluded lin hz ht ct)
  have safe := red bc bt ct (excluded lin hu ht bt) (excluded lin hv ht ct) vu nu nv dx dz d
  have nine := transfer345 ok sz cap low lk freeK hi hj ij
  apply finish345 lin sz cap ht nine safe
  · intro L hl
    rcases mem_insert.mp hl with e|l
    · exact mem_union_left _ (mem_insert_of_mem (mem_insert_of_mem (mem_insert.mpr (.inl e))))
    by_cases h : L ∈ ({X,Z} : Family)
    · apply mem_union_right
      simp only [mem_insert,mem_singleton] at h ⊢
      tauto
    exact mem_union_left _ (mem_insert_of_mem (mem_insert_of_mem
      (mem_insert_of_mem (mem_sdiff.mpr ⟨l,h⟩))))
  intro r hr
  simp only [eq,mem_insert,mem_singleton] at hr
  rcases hr with h|h|h
  · subst r
    exact ⟨∅,empty_subset _,by omega,by simp⟩
  · subst r
    refine ⟨{u},singleton_subset_iff.mpr hu,by simp [nB],?_⟩
    intro w hw
    rw [mem_singleton.mp hw]
    exact mem_union_right _ (mem_insert_of_mem (mem_insert_of_mem (mem_insert_self _ _)))
  subst r
  have vx : v ≠ x := fun e => nv (mem_union_left _ (e.symm ▸ xx))
  have vz : v ≠ z := fun e => nv (mem_union_right _ (e.symm ▸ zz))
  refine ⟨{x,z,v},insert_subset hx (insert_subset hz (singleton_subset_iff.mpr hv)),
    by simp [xz,vx.symm,vz.symm,nC],?_⟩
  intro w hw
  simp only [mem_insert,mem_singleton] at hw
  rcases hw with e|e|e
  · rw [e];exact mem_union_left _ (mem_insert_of_mem (mem_insert_self _ _))
  · rw [e];exact mem_union_left _ (mem_insert_self _ _)
  rw [e]
  exact mem_union_right _ (mem_insert_of_mem (mem_insert_of_mem
    (mem_insert_of_mem (mem_singleton_self _))))
end EFL13M33Three.Tri345
