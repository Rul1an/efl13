module
public import EFL13.M33Three.QuadEightWord
public import EFL13.M33Three.QuadEightEmpty
public import EFL13.M33Three.CycleFourTransport
public import EFL13.M33Three.CycleSixTransport
public import EFL13.M33Three.SixABReserve.Conclusion
@[expose] public section

namespace EFL13M33Three.Outside
open EFL13Geometry EFL13Completion EFL13RankSixCatalogue EFL13M33Stars
open SixCycles SixCycles.WordOrder SixCycles.GraphBook Finset

abbrev CyclePalette (four : Bool) := ∀ w, Admissible four w → ordered w → legal four w = true →
      EFLCritical.Colorable (decoded (whole (spec four w))) 12

theorem eight_cycles {Q : Family} (lin : Linear Q) (sz : ∀ L ∈ Q, 2 ≤ L.card)
    (cap : ∀ L ∈ Q, L.card ≤ 4) (two : count Q 4 = 2)
    {A B : Line} (ha : A ∈ Q) (hb : B ∈ Q) (a : A.card = 4) (b : B.card = 4)
    (meet : (A ∩ B).card = 1) (many : 8 ≤ count Q 3)
    (low : ∀ p ∈ (A ∪ B)ᶜ, 3 * (degree Q p + hits (layer Q (A ∪ B)ᶜ 1) p) ≤
      8 + hits (layer Q (A ∪ B)ᶜ 3) p)
    (four : CyclePalette true) (six : CyclePalette false) : Colorable Q := by
  let O := (A ∪ B)ᶜ
  let F := Q \ layer Q O 3
  obtain ⟨fa,fb,lf,num,score,_,_⟩ := eight_to_six lin ha hb a b meet many low
  have sm (p) (hp : p ∈ O) : degree F p + hits (layer F O 1) p ≤ 2 := (score p hp).1.le
  obtain ⟨t,typ,f,out,edges⟩ := eight_exterior_forms lin ha hb a b meet many low
  simp only [List.mem_cons,List.mem_nil_iff,or_false] at typ
  rcases typ with rfl | rfl | rfl
  · have empty : graph 0 = ∅ := by decide +kernel
    rw [empty,image_empty] at edges
    obtain ⟨_,_,_,point⟩ := six_cycle_geometry lf fa fb a b meet num.ge sm
    apply eight_empty_of_palette _ lin sz cap two ha hb a b meet many low
    · intro p hp
      have zero : hits (outsideEdges F O) p = 0 := by
        rw [show outsideEdges F O = ∅ from edges.symm]
        simp [hits]
      obtain left | right := point p hp
      · have d : degree F p + 1 = degree Q p := (score p hp).2
        have v := sm p hp
        have one : hits (layer F O 1) p = 1 := left.1
        omega
      · have bad : hits (outsideEdges F O) p = 2 := right.2
        omega
    · intro j hj
      obtain ⟨ok,paint⟩ := SixAB.Reserve.complete hj
      obtain ⟨cover,eq⟩ := SixAB.Reserve.model ok
      exact ⟨cover,eq,paint⟩
  · exact eight_from_word lin sz cap two ha hb a b meet many low four
      (four_word lf fa fb a b meet num sm f out edges)
  · exact eight_from_word lin sz cap two ha hb a b meet many low six
      (six_word lf a b meet num f out edges)

end EFL13M33Three.Outside
