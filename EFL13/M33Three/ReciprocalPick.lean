module
public import EFL13.M33Three.ReciprocalBank
@[expose] public section

namespace EFL13M33Three.NineSplit
open EFL13Geometry EFL13Completion Finset

theorem keepTwo {S : Family} (size : 3 ≤ S.card) (g : Line → Fin 13)
    (inj : Set.InjOn g (↑S : Set Line)) (k : Fin 13) :
    ∃ R : Family, R ⊆ S ∧ R.card = 2 ∧ ∀ L ∈ R, g L ≠ k := by
  have one : (S.filter (fun L => g L = k)).card ≤ 1 := by
    apply card_le_one.mpr
    intro L hL M hM
    obtain ⟨l,u⟩ := mem_filter.mp hL
    obtain ⟨m,v⟩ := mem_filter.mp hM
    exact inj l m (u.trans v.symm)
  have size' : 2 ≤ (S.filter (fun L => ¬g L = k)).card := by
    have := card_filter_add_card_filter_not (s := S) (fun L => g L = k)
    omega
  obtain ⟨R,sub,two⟩ := exists_subset_card_eq size'
  exact ⟨R, fun _ h => (mem_filter.mp (sub h)).1, two, fun _ h => (mem_filter.mp (sub h)).2⟩

theorem fanThree {Q : Family} {T : Line} {a : Fin 13} (q : LL.Space Q)
    (t : T ∈ Outside.tri Q) (at' : a ∈ T) (d : Outside.degree Q a = 5) :
    ∃ S : Family, S ⊆ Outside.fan60 Q T a ∧ S.card = 3 ∧
      QuadNine.Row Tᶜ (S.image (fun L => L \ T)) ∧ (S.image (fun L => L \ T)).card = 3 := by
  obtain ⟨row,count⟩ := Outside.rowLaw60 q t at'
  have large : 3 ≤ (Outside.fan60 Q T a).card := by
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

end EFL13M33Three.NineSplit
