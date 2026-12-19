module
public import EFL13.M33Three.QuadNineForkRegular
@[expose] public section
namespace EFL13M33Three.QuadNine.Fork
open Finset LL EFL13Completion
open EFL13M33Three.Vacancy (outer deg)
set_option maxHeartbeats 4800000
set_option maxRecDepth 8192
variable {F : Finset Line} {L : Line} {x y : Point} {i j : Fin 4} {e f M : Line}
namespace Setup
variable (B : Setup F L)

open scoped Classical
theorem allHigh {T : Finset Point} (l : 4 ≤ T.card) :
    T.biUnion (fun x => univ \ B.bad x) = univ := by
  apply eq_univ_of_forall
  intro i
  by_contra no
  have every (x) (m : x ∈ T) : i ∈ B.bad x := by
    by_contra v
    exact no (mem_biUnion.mpr ⟨x,m,mem_sdiff.mpr ⟨mem_univ _,v⟩⟩)
  obtain ⟨x,m⟩ := card_pos.mp (show 0 < T.card by omega)
  obtain ⟨M,h,_,w⟩ := B.badLine (every x m)
  have bd := (card_le_card (show T ⊆ M from fun y n => w y (every y n))).trans (mem_filter.mp h).2.le
  omega
theorem someLow {U : Finset Point} (s : U ⊆ B.gap 3) (l : 4 ≤ U.card) :
    ∃ c ∈ U.biUnion B.allow, c ∉ palette := by
  have out (x) (m : x ∈ U) : x ∈ outside L := (mem_sdiff.mp (s m)).1
  by_cases q : ∀ x ∈ U, low (B.p x) ∈ cols F L B.base (B.anchor 3)
  · have bd : U.card ≤ (cols F L B.base (B.anchor 3)).card :=
      card_le_card_of_injOn (fun x => low (B.p x)) (fun _ m => q _ m)
        (fun _ m _ n eq => B.lab (out _ m) (out _ n) (low_inj eq))
    have cap := B.anchorBound 3
    simp only [↓reduceIte] at cap
    omega
  push Not at q
  obtain ⟨x,m,off⟩ := q
  obtain ⟨c,n,v⟩ := B.canLow (s m) off
  exact ⟨c,mem_biUnion.mpr ⟨x,m,n⟩,v⟩

theorem shortHall (U : Finset Point) (s : U ⊆ B.gap 3) :
    U.card ≤ (U.biUnion B.allow).card := by
  rcases U.eq_empty_or_nonempty with rfl|⟨x,m⟩
  · simp
  by_cases one : U.card ≤ 1
  · obtain ⟨f,h⟩ := B.feasible (mem_sdiff.mp (s m)).1
    exact one.trans (card_pos.mpr ⟨f 3,mem_biUnion.mpr
      ⟨x,m,mem_filter.mpr ⟨mem_univ _,f,h,rfl⟩⟩⟩)
  let T := U.filter B.regular
  have enough : U.card ≤ T.card + 1 := B.enough U
  have full (y) (n : y ∈ T) : B.opts y 3 ⊆ U.biUnion B.allow := by
    obtain ⟨a,r⟩ := mem_filter.mp n
    exact fun _ h => mem_biUnion.mpr ⟨y,a,B.allOpts (mem_filter.mpr ⟨mem_univ _,s a⟩) r h⟩
  by_cases two : U.card ≤ 2
  · obtain ⟨y,n⟩ := card_pos.mp (show 0 < T.card by omega)
    have bd := B.listSize (mem_sdiff.mp (s (mem_filter.mp n).1)).1 3
    simp only [↓reduceIte] at bd
    exact le_trans (by omega) (card_le_card (full y n))
  let V := T.biUnion (fun x => univ \ B.bad x)
  have incl : V.image high ⊆ U.biUnion B.allow := by
    intro c h
    obtain ⟨i,n,rfl⟩ := mem_image.mp h
    obtain ⟨y,w,g⟩ := mem_biUnion.mp n
    exact full y w (B.highList y 3 (mem_image_of_mem _ g))
  have sz : (V.image high).card = V.card := card_image_of_injective _ high_inj
  have lo : 3 ≤ V.card := many B.bad B.badInter T (by omega)
  by_cases three : U.card ≤ 3
  · exact le_trans (by omega) (card_le_card incl)
  obtain ⟨c,n,z⟩ := B.someLow s (by omega)
  have plus := grow incl (image_subset_image (subset_univ _)) n z
  have cap := (card_le_card s).trans (B.gapCard 3).le
  simp only [↓reduceIte] at cap
  by_cases big : 4 ≤ T.card
  · have all : V = univ := B.allHigh big
    have four : V.card = 4 := by rw [all,card_univ,Fintype.card_fin]
    omega
  omega

end Setup
end EFL13M33Three.QuadNine.Fork
