module
public import EFL13.M33Three.FlatCutRing
public import EFL13.M33Three.FlatCutSquare
@[expose] public section
namespace EFL13M33Three.Outside.Regular.FlatCut
open EFL13Geometry EFL13Completion EFLFan Finset Single Reserve
variable {Q : Family} {T A B : Line} {x y h : Fin 13}
theorem surround (d : Data Q) (f : FourLow Q) (cov : Covers Q)
    (sizes : ∀ L ∈ Q, L.card = 2 ∨ L.card = 3) (few : ¬ TwoMissing Q) :
    Colorable Q := by
  obtain ⟨n,m,lo⟩ := low_four d f
  obtain ⟨T,ht,ok,tar⟩ := door d
  have cut : 2 ≤ (high Q ∩ T).card := by unfold Target at tar; omega
  obtain ⟨a,atT,da,rest⟩ := shape d f ht cut
  obtain ⟨b,u,v,ab,au,av,bu,bv,uv,all,p1,p2,p3,p4⟩ :=
    ring_of_few n (mem_filter.mpr ⟨mem_univ _,da⟩) few
  have db := (mem_filter.mp (show b ∈ low Q 2 by rw [all]; simp)).2
  have du := (mem_filter.mp (show u ∈ low Q 2 by rw [all]; simp)).2
  have dv := (mem_filter.mp (show v ∈ low Q 2 by rw [all]; simp)).2
  obtain ⟨e,de,pe⟩ := extra_point d cov (fun L h => by have := sizes L h; omega) f ht atT da
  have six := square_six d ht ok atT da db du dv de ab au av bu bv uv
  obtain ⟨sa,sb,su,sv⟩ := square_saved ab au av bu bv uv (by grind : b ≠ e)
    (by grind : v ≠ e) p1 p2 p3 p4 pe ((tri Q).erase T)
  dsimp only at sa sb su sv
  apply finish_pairs (T:=T) d sizes six
  · intro L hl
    simp [square,hl]
  intro p
  by_cases pa : p = a
  · subst p
    rw [ite_eq_left atT]
    omega
  by_cases pt : p ∈ T
  · rw [rest p pt pa,ite_eq_left pt]
    omega
  rw [ite_eq_right pt]
  by_cases dp : degree Q p = 2
  · have pm : p ∈ low Q 2 := mem_filter.mpr ⟨mem_univ _,dp⟩
    rw [all] at pm
    simp only [mem_insert,mem_singleton] at pm
    rcases pm with rfl|rfl|rfl|rfl <;> omega
  have := lo p
  omega

theorem obstruction (d : Data Q) (f : FourLow Q) (cov : Covers Q)
    (sizes : ∀ L ∈ Q, L.card = 2 ∨ L.card = 3) (bad : ¬ Colorable Q) :
    TwoMissing Q := by
  by_contra few
  exact bad (surround d f cov sizes few)
end EFL13M33Three.Outside.Regular.FlatCut
