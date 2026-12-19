module
public import EFL13.M33Three.ReciprocalSeparate
@[expose] public section
namespace EFL13M33Three.NineSplit
open EFL13Geometry EFL13Completion Finset Outside
open QuadNine (net Row Works Shade)
set_option maxHeartbeats 4800000
variable {Q A B C R S : Family} {T M N : Line} {a b c x y : Fin 13}

theorem leftCount (q : LL.Space Q) (t : T ∈ tri Q)
    (cap : ∀ L ∈ Q, L.card ≤ 3) (xt : x ∈ T) (sub : R ⊆ fan60 Q T x)
    {k : ℕ} (limit : 11 ≤ degree Q x + R.card + k) : (freshRow Q T x R).card ≤ k := by
  have h := incidence60 (Q:=Q) q.linear q.complete q.size cap x
  have m : T ∈ through Q x := mem_filter.mpr ⟨(mem_filter.mp t).1,xt⟩
  rw [freshRow,card_sdiff_of_subset (sub.trans (fanThrough Q T x)),card_erase_of_mem m]
  omega

theorem singleDrop (q : LL.Space Q) (cap : ∀ L ∈ Q, L.card ≤ 3)
    (h : M ∈ freshRow Q T x ((fan60 Q T x).erase N)) (ne : M.card ≠ 2) : M = N := by
  by_contra v
  obtain ⟨l,r⟩ := mem_sdiff.mp h
  exact ne (reservePair (T:=T) (x:=x) q cap
    (mem_sdiff.mpr ⟨l,fun m => r (mem_erase.mpr ⟨v,m⟩)⟩))

theorem projInj (q : LL.Space Q) (t : T ∈ tri Q) (xt : x ∈ T)
    (sub : S ⊆ fan60 Q T x) :
    Set.InjOn (fun L => L \ T) (↑S : Set Line) := by
  have mq {L : Line} (l : L ∈ S) : L ∈ Q :=
    (mem_filter.mp (mem_filter.mp (mem_erase.mp (sub l)).2).1).1
  intro L l K k e
  exact same60 q (mq l) (mq k) (le_of_eq (fanPair60 q.linear t xt (sub l)).symm) e

theorem projectedRain (q : LL.Space Q) (t : T ∈ tri Q) (xt : x ∈ T)
    (sub : S ⊆ fan60 Q T x) (g : Line → Shade)
    (rain : Rain60 g (S.image fun L => L \ T)) :
    Set.InjOn (fun L => g (L \ T)) (↑S : Set Line) := by
  intro L l K k e
  exact projInj q t xt sub l k (rain (mem_image_of_mem _ l) (mem_image_of_mem _ k) e)

end EFL13M33Three.NineSplit
