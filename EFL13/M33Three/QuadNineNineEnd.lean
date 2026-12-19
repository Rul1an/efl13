module
public import EFL13.M33Three.QuadNineNineHall
public import EFL13.M33Three.QuadNineWideEnd
@[expose] public section
namespace EFL13M33Three.QuadNine
open Finset LL EFL13Completion
open EFL13M33Three.Vacancy (outer)
open EFL13Geometry (Family Linear count)
set_option maxHeartbeats 4800000
set_option maxRecDepth 8192
variable {F : Family} {L : Line}
namespace NineRows
def SpaceFor (Y : Line) (R : Fin 4 → Family) :=
  ∃ (p : Lab) (u : Shade), Set.InjOn p (↑Y : Set Point) ∧ (∀ i, Rainbow p u (R i)) ∧
  Enough R (fun i => free Y p u (R i)) ∧
  (∀ x ∈ Y, (∀ i, x ∉ support (R i)) → ∃ i, x ∈ free Y p u (R i))

theorem useSpace (T : Order4 F L) (S : Quad F L)
    (dis : ∀ M ∈ outer F L, ∀ N ∈ outer F L, M ≠ N → Disjoint M N)
    (space : SpaceFor (outside L) T.R) : Colorable F := by
  obtain ⟨p,u,lab,rain,hall,avail⟩ := space
  let A (i) := free (outside L) p u (T.R i)
  have pick : hidden F L ⊆ univ.biUnion A := by
    intro x h
    obtain ⟨i,m⟩ := avail x (mem_filter.mp h).1 (fun _ => hidden_off h)
    exact mem_biUnion.mpr ⟨i,mem_univ _,m⟩
  obtain ⟨D,sub,enough,apart,total⟩ := allocate T.R A hall _ pick
  let H : Line → Fin 4 := fun _ => 0
  let B (a : Point) := cells p (D (T.index a))
  have valid (x) (hx : x ∈ L) :
      D (T.index x) ⊆ free (outside L) p u (pairsAt F L x) := by
    have q := sub (T.index x)
    unfold A Order4.R at q
    rwa [T.back x hx] at q
  have q : PartialRows F L (combined F L p u H) B := by
    constructor
    · intro a ha z m
      exact S.spareCell H lab ha (image_mono (fun x => (x,p x)) (valid a ha) m)
    · exact fun _ _ => cells_points _ _
    · intro a ha
      exact cells_shades lab (fun _ h => (mem_sdiff.mp (mem_filter.mp (valid a ha h)).1).1)
    · intro a ha b hb z m n
      apply T.unique ha hb
      by_contra diff
      obtain ⟨x,h,rfl⟩ := mem_image.mp m
      obtain ⟨y,k,eq⟩ := mem_image.mp n
      exact disjoint_left.mp (apart _ _ diff) h ((Prod.mk.inj eq).1 ▸ k)
  have quotaB (a) (ha : a ∈ L) : 6 ≤ 2*r F L a + (B a).card := by
    have w := enough (T.index a)
    rw [Requests,T.size S,T.back a ha] at w
    rw [show B a = cells p (D (T.index a)) from rfl,cells_card]
    omega
  have cut : ∀ x ∈ wants F L, ∃ a, (a,x) ∈ E F L ∧ marked B (a,x) := by
    intro x hx
    obtain ⟨i,_,m⟩ := mem_biUnion.mp (total (mem_filter.mp hx).1)
    have back : T.index (T.anchor i).val = i := T.anchor.injective (Subtype.ext
      (T.back _ (T.anchor i).property))
    have z : (x,p x) ∈ B (T.anchor i).val := by
      unfold B
      rw [back]
      exact mem_image_of_mem (fun y => (y,p y)) m
    exact ⟨_,(q.valid _ (T.anchor i).property _ z).1,p x,z⟩
  have rb (i : Point) (hi : i ∈ L) : Rainbow p u (pairsAt F L i) := by
    have v := rain (T.index i)
    unfold Order4.R at v
    rwa [T.back i hi] at v
  have proper : OutsideProper F L H := fun M m N n ne hit => (hit (dis M m N n ne)).elim
  refine q.complete S.g S.hl (fun _ m _ n ne touch => S.combine lab rb proper m n ne touch)
    (filter_subset _ _) ?_ (S.tight q dis quotaB cut)
  intro M _ i eq
  by_contra no
  change M ∉ outer F L at no
  rw [combined,ite_eq_right no] at eq
  exact away i _ _ _ _ eq.symm
end NineRows
end EFL13M33Three.QuadNine
