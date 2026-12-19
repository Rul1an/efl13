module
public import EFL13.M33Three.ReciprocalReserveFree
public import EFL13.M33Three.ReciprocalPick
@[expose] public section
namespace EFL13M33Three.NineSplit
open EFL13Geometry EFL13Completion Finset Outside
open QuadNine (net Row Works Shade)
set_option maxHeartbeats 4800000
variable {Q A B C R G : Family} {T M N : Line} {a b c x y : Fin 13}

theorem fanShort {Q : Family} {T : Line} {a : Fin 13} (q : LL.Space Q)
    (t : T ∈ Outside.tri Q) (at' : a ∈ T) (d : Outside.degree Q a ≥ 5) :
    ∃ S : Family, S ⊆ Outside.fan60 Q T a ∧ S.card = Outside.degree Q a - 2 ∧
      QuadNine.Row Tᶜ (S.image (fun L => L \ T)) ∧ (S.image (fun L => L \ T)).card = Outside.degree Q a - 2 := by
  obtain ⟨row,count⟩ := Outside.rowLaw60 q t at'
  have large : Outside.degree Q a - 2 ≤ (Outside.fan60 Q T a).card := by
    have le : (Outside.row60 Q T a).card ≤ (Outside.fan60 Q T a).card := card_image_le
    omega
  obtain ⟨S,sub,three⟩ := exists_subset_card_eq large
  have proj : S.image (fun L => L \ T) ⊆ Outside.row60 Q T a := image_subset_image sub
  refine ⟨S,sub,three,⟨fun _ h => row.inside _ (proj h),fun _ h => row.size _ (proj h),
    fun _ h _ j => row.apart _ (proj h) _ (proj j)⟩,?_⟩
  have mq {M} (m : M ∈ S) : M ∈ Q :=
    (mem_filter.mp (mem_filter.mp (mem_erase.mp (sub m)).2).1).1
  have inj : Set.InjOn (fun L => L \ T) (↑S : Set Line) :=
    fun _ m _ n eq => Outside.same60 q (mq m) (mq n)
      (Outside.fanPair60 q.linear t at' (sub m)).ge eq
  exact (card_image_of_injOn inj).trans three


theorem shorten (q : LL.Space Q) (cap : ∀ L ∈ Q, L.card ≤ 3) (h : Centre60 Q T a b c)
    (da : 5 ≤ degree Q a) (dc : 4 ≤ degree Q c) (bound : degree Q b + degree Q c ≤ 10)
    (S : Family) (sub : S ⊆ fan60 Q T a) (sz : 3 ≤ S.card)
    (g : Line → Shade) (good : Works Tᶜ (away Q T) g)
    (ra : Rain60 g (S.image (fun L => L \ T)))
    (rb : Rain60 g (row60 Q T b)) (rc : Rain60 g (row60 Q T c)) : Colorable Q := by
  let F (L : Line) : Fin 13 := ⟨(g (L \ T)).val,by have := (g (L \ T)).isLt; omega⟩
  have mq {M} (m : M ∈ S) : M ∈ Q :=
    (mem_filter.mp (mem_filter.mp (mem_erase.mp (sub m)).2).1).1
  have inj : Set.InjOn F (↑S : Set Line) := by
    intro M m N n e
    have same : g (M \ T) = g (N \ T) := Fin.ext (congrArg (fun z : Fin 13 => z.val) e)
    exact same60 q (mq m) (mq n) (fanPair60 q.linear h.mem (by simp [h.shape]) (sub m)).ge
      (ra (mem_image_of_mem _ m) (mem_image_of_mem _ n) same)
  obtain ⟨k,small,clear⟩ := avoid8 (fan60 Q T b) (fan60 Q T c) F (by
    have := fanCount h.mem (show b ∈ T by simp [h.shape])
    have := fanCount h.mem (show c ∈ T by simp [h.shape])
    omega)
  obtain ⟨R,rs,card,ok⟩ := keepTwo sz F inj k
  apply reserveFree q h.mem h.shape h.ab h.ac h.bc cap (rs.trans sub)
    (by omega) (dc.trans h.sorted.1) dc g good _ _ rb rc
  · refine ⟨k,small,?_⟩
    intro L l e
    have v : F L = k := Fin.ext e
    rcases mem_union.mp l with u|u
    · rcases mem_union.mp u with m|m
      · exact ok L m v
      exact clear L (mem_union_left _ m) v
    exact clear L (mem_union_right _ u) v
  intro L l M m e
  exact inj (rs l) (rs m) (Fin.ext (congrArg (fun z : Shade => z.val) e))

end EFL13M33Three.NineSplit
