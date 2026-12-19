module
public import EFL13.M33Three.FourRepairCount
@[expose] public section
namespace EFL13M33Three.FourRepair
open EFL13Geometry EFL13Completion Finset BKW NineSplit
open Outside Outside.Regular
variable {Q : Family} {T : Line} {a b c x y : Fin 13}

theorem row_mem {i : Fin 13} (it : i ∈ T) {L : Line}
    (l : L ∈ through (core Q T) i) : L ∈ tri Q ∧ i ∈ L ∧ L ≠ T := by
  obtain ⟨hl,il⟩ := mem_filter.mp l
  obtain ⟨m,k⟩ := mem_filter.mp hl
  obtain ⟨ne,lq⟩ := mem_erase.mp m
  exact ⟨mem_filter.mpr ⟨lq,k.resolve_right (fun d => disjoint_left.mp d il it)⟩,il,ne⟩

theorem row_size (ht : T ∈ tri Q) {i : Fin 13} (it : i ∈ T) (d : degree Q i = 4) :
    (through (core Q T) i).card = 3 := by
  have eq : through (core Q T) i = (through (tri Q) i).erase T := by
    ext L
    constructor
    · intro l
      obtain ⟨t,p,n⟩ := row_mem it l
      exact mem_erase.mpr ⟨n,mem_filter.mpr ⟨t,p⟩⟩
    intro l
    obtain ⟨n,p⟩ := mem_erase.mp l
    obtain ⟨t,il⟩ := mem_filter.mp p
    exact mem_filter.mpr ⟨mem_filter.mpr ⟨mem_erase.mpr ⟨n,(mem_filter.mp t).1⟩,
      Or.inl (mem_filter.mp t).2⟩,il⟩
  change (through (tri Q) i).card = 4 at d
  rw [eq,card_erase_of_mem (show T ∈ through (tri Q) i from mem_filter.mpr ⟨ht,it⟩),d]

theorem pick_four (lin : Linear Q) (cov : Covers Q) (cap : ∀ L ∈ Q, L.card ≤ 3)
    (eq : T = {a,b,c}) (ht : T ∈ tri Q)
    (da : degree Q a = 4) (db : degree Q b = 4) (dc : degree Q c = 4)
    {g : Line → Fin 13} (ok : Proper (core Q T) g) (away3 : (away Q T).card = 3) :
    ∃ L ∈ through (core Q T) a, ∃ x ∈ adj Q a, ∃ y ∈ options Q T a x g,
      ∃ u ∈ adj Q b, ∃ v ∈ adj Q c, u ≠ x ∧ v ≠ x ∧ y ≠ u ∧ y ≠ v ∧ u ≠ v ∧
        y ∉ L.erase a ∧ u ∉ L.erase a ∧ v ∉ L.erase a := by
  have atT : a ∈ T := by simp [eq]
  let H := through (core Q T) a
  let F := H.image (fun L => L.erase a)
  have size : H.card = 3 := row_size ht atT da
  have inj : Set.InjOn (fun L : Line => L.erase a) H := by
    intro L l M m e
    simpa only [insert_erase (row_mem atT l).2.1,insert_erase (row_mem atT m).2.1]
      using congrArg (insert a) e
  have fs : F.card = 3 := (card_image_of_injOn inj).trans size
  have pair (e) (h : e ∈ F) : e.card = 2 := by
    obtain ⟨L,l,rfl⟩ := mem_image.mp h
    obtain ⟨t,p,_⟩ := row_mem atT l
    rw [card_erase_of_mem p,(mem_filter.mp t).2]
  have apart (e) (h : e ∈ F) (f) (j : f ∈ F) (ne : e ≠ f) : Disjoint e f := by
    obtain ⟨L,l,rfl⟩ := mem_image.mp h
    obtain ⟨M,m,rfl⟩ := mem_image.mp j
    obtain ⟨t,p,_⟩ := row_mem atT l
    obtain ⟨s,r,_⟩ := row_mem atT m
    exact punctured_disjoint lin a (mem_filter.mp t).1 (mem_filter.mp s).1 p r
      (fun z => ne (by rw [z]))
  have row (i) (d : degree Q i = 4) : (adj Q i).card = 4 := by
    have := adj_size lin cov cap i
    omega
  obtain ⟨x,xa,few⟩ := sparse_x lin away3 (row a da)
  obtain ⟨e,he,y,hy,u,hu,v,hv,yu,yv,uv⟩ := choose fs pair apart x (options Q T a x g)
    (adj Q b) (adj Q c) (row b db) (row c dc) (options_bound lin cov cap eq ht xa few size.le ok)
  obtain ⟨L,hl,rfl⟩ := mem_image.mp he
  obtain ⟨oy,ny⟩ := mem_sdiff.mp hy
  obtain ⟨bu,nu⟩ := mem_sdiff.mp hu
  obtain ⟨cv,nv⟩ := mem_sdiff.mp hv
  obtain ⟨ux,ub⟩ := mem_erase.mp bu
  obtain ⟨vx,vc⟩ := mem_erase.mp cv
  exact ⟨L,hl,x,xa,y,oy,u,ub,v,vc,ux,vx,yu,yv,uv,ny,nu,nv⟩
end EFL13M33Three.FourRepair
