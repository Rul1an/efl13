module
public import EFL13.M33Three.ReciprocalBank
public import EFL13.M33Three.ReciprocalGreedy
@[expose] public section
namespace EFL13M33Three.NineSplit
open EFL13Geometry EFL13Completion Finset Outside
open QuadNine (net Row Works Shade)
set_option maxHeartbeats 4800000
variable {Q R : Family} {T M N : Line} {a b c x y : Fin 13}

def freshRow (Q : Family) (T : Line) (x : Fin 13) (R : Family) :=
  ((through Q x).erase T) \ R

theorem fanThrough (Q : Family) (T : Line) (x : Fin 13) :
    fan60 Q T x ⊆ (through Q x).erase T := by
  intro L l
  obtain ⟨ne,m⟩ := mem_erase.mp l
  obtain ⟨u,v⟩ := mem_filter.mp m
  exact mem_erase.mpr ⟨ne,mem_filter.mpr ⟨(mem_filter.mp u).1,v⟩⟩

theorem reserveBound (q : LL.Space Q) (t : T ∈ tri Q)
    (cap : ∀ L ∈ Q, L.card ≤ 3) (xt : x ∈ T) (sub : R ⊆ fan60 Q T x)
    (limit : 7 ≤ degree Q x + R.card) : (freshRow Q T x R).card ≤ 4 := by
  have h := incidence60 (Q:=Q) q.linear q.complete q.size cap x
  have m : T ∈ through Q x := mem_filter.mpr ⟨(mem_filter.mp t).1,xt⟩
  rw [freshRow,card_sdiff_of_subset (sub.trans (fanThrough Q T x)),card_erase_of_mem m]
  omega

theorem reservePair (q : LL.Space Q) (cap : ∀ L ∈ Q, L.card ≤ 3)
    (m : M ∈ freshRow Q T x (fan60 Q T x)) : M.card = 2 := by
  obtain ⟨h,n⟩ := mem_sdiff.mp m
  obtain ⟨ne,mq⟩ := mem_erase.mp h
  obtain ⟨mq,xm⟩ := mem_filter.mp mq
  have : M.card ≠ 3 := fun e => n (mem_erase.mpr ⟨ne,mem_filter.mpr ⟨mem_filter.mpr ⟨mq,e⟩,xm⟩⟩)
  have := q.size _ mq
  have := cap _ mq
  omega

theorem reserveInfo (q : LL.Space Q) (t : T ∈ tri Q) (xt : x ∈ T) (yt : y ∈ T)
    (xy : x ≠ y) (m : M ∈ freshRow Q T x R) : M ∈ Q ∧ x ∈ M ∧ y ∉ M := by
  obtain ⟨ne,h⟩ := mem_erase.mp (mem_sdiff.mp m).1
  obtain ⟨mq,xm⟩ := mem_filter.mp h
  exact ⟨mq,xm,fun ym => ne (q.eq mq (mem_filter.mp t).1 xy xm ym xt yt)⟩

theorem fullReserveBound (q : LL.Space Q) (t : T ∈ tri Q)
    (cap : ∀ L ∈ Q, L.card ≤ 3) (xt : x ∈ T) (d : 4 ≤ degree Q x) :
    (freshRow Q T x (fan60 Q T x)).card ≤ 4 := by
  apply reserveBound q t cap xt (Subset.refl _)
  have h := (rowLaw60 q t xt).2
  have u : (row60 Q T x).card ≤ (fan60 Q T x).card := card_image_le
  omega

end EFL13M33Three.NineSplit
