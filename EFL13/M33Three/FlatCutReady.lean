module
public import EFL13.M33Three.FlatCutPatterns
@[expose] public section
namespace EFL13M33Three.Outside.Regular.FlatCut
open EFL13Geometry EFL13Completion EFLFan Finset Single Reserve
variable {Q : Family} {T A B : Line} {x y h : Fin 13}
variable {S : Family} {z a u v w : Fin 13}

theorem Setup.one (s : Setup Q x y z a T) :
    (atPt ((tri Q).erase T) a).card = 1 := by
  have eq : atPt ((tri Q).erase T) a = (atPt (tri Q) a).erase T := by ext; simp [atPt]; tauto
  rw [eq,card_erase_of_mem (show T ∈ atPt (tri Q) a from mem_filter.mpr ⟨s.ht,s.atT⟩)]
  change degree Q a - 1 = 1
  rw [s.da]

theorem smaller (T : Line) (Q : Family) (p) :
    (atPt ((tri Q).erase T) p).card ≤ degree Q p := card_le_card (filter_subset_filter _ (erase_subset _ _))

theorem Setup.finish (s : Setup Q x y z a T) (d : Data Q) (f : FourLow Q)
    (sizes : ∀ L ∈ Q, L.card = 2 ∨ L.card = 3)
    (ok : Six S) (sub : (tri Q).erase T ⊆ S)
    (ax : ({a,x} : Line) ∈ S) (ay : ({a,y} : Line) ∈ S) (az : ({a,z} : Line) ∈ S)
    (xu : x ≠ u) (yv : y ≠ v) (zw : z ≠ w)
    (au : a ≠ u) (av : a ≠ v) (aw : a ≠ w)
    (pu : ({x,u} : Line) ∈ pairs Q) (pv : ({y,v} : Line) ∈ pairs Q)
    (pw : ({z,w} : Line) ∈ pairs Q) (su : ({x,u} : Line) ∈ S)
    (sv : ({y,v} : Line) ∈ S) (sw : ({z,w} : Line) ∈ S) : Colorable Q := by
  have sa := three_saved a x y z s.ax s.ay s.xy s.xz s.yz s.axp s.ayp s.azp ax ay az
  have sx := two_saved x u a xu au.symm pu (by rw [pair_comm]; exact s.axp) su (by rwa [pair_comm])
  have sy := two_saved y v a yv av.symm pv (by rw [pair_comm]; exact s.ayp) sv (by rwa [pair_comm])
  have sz := two_saved z w a zw aw.symm pw (by rw [pair_comm]; exact s.azp) sw (by rwa [pair_comm])
  apply finish_pairs (T:=T) d sizes ok sub
  intro p
  by_cases pa : p = a
  · subst p
    rw [s.da,ite_eq_left s.atT]
    omega
  by_cases pt : p ∈ T
  · rw [s.rest p pt pa,ite_eq_left pt]
    omega
  rw [ite_eq_right pt]
  by_cases dp : degree Q p = 2
  · have pm : p ∈ low Q 2 := mem_filter.mpr ⟨mem_univ _,dp⟩
    rw [s.all] at pm
    simp only [mem_insert,mem_singleton] at pm
    rcases pm with rfl|rfl|rfl|rfl <;> omega
  have := (low_four d f).2.2 p
  omega
end EFL13M33Three.Outside.Regular.FlatCut
