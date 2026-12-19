module
public import EFL13.M33Three.FanoClique
@[expose] public section
namespace EFL13M33Three.Outside.Regular
open EFL13Geometry EFL13Completion Finset
variable {Q S : Family}

def Critical (S : Family) := ¬ Six S ∧ ∀ T ∈ S, Six (S.erase T)

theorem critical_exists (no : ¬ Six S) : ∃ U ⊆ S, Critical U := by
  induction S using Finset.strongInductionOn with
  | _ S ih =>
    by_cases ok : ∀ T ∈ S, Six (S.erase T)
    · exact ⟨S,Subset.rfl,no,ok⟩
    push Not at ok
    obtain ⟨T,st,bad⟩ := ok
    obtain ⟨U,sub,crit⟩ := ih _ (erase_ssubset st) bad
    exact ⟨U,sub.trans (erase_subset _ _),crit⟩

theorem Critical.large (crit : Critical S) (T) (st : T ∈ S) : 6 ≤ (touch S T).card := by
  by_contra! can
  apply crit.1
  obtain ⟨c,ok⟩ := crit.2 T st
  obtain ⟨z,_,fresh⟩ := exists_mem_notMem_of_card_lt_card
    (show ((touch S T).image c).card < (univ : Finset (Fin 6)).card from by
      rw [card_univ,Fintype.card_fin]; exact card_image_le.trans_lt can)
  have free (A) (sa : A ∈ S) (at' : A ≠ T) (hit : (T ∩ A).Nonempty) : z ≠ c A :=
    fun e => fresh (mem_image.mpr ⟨A,mem_filter.mpr ⟨mem_erase.mpr ⟨at',sa⟩,hit⟩,e.symm⟩)
  refine ⟨fun A => if A = T then z else c A,?_⟩
  intro A sa B sb ab hit
  by_cases a : A = T
  · subst A
    simpa [ab.symm] using free B sb ab.symm hit
  by_cases b : B = T
  · subst B
    rw [inter_comm] at hit
    simpa [ab] using (free A sa ab hit).symm
  simpa [a,b] using ok A (mem_erase.mpr ⟨a,sa⟩) B (mem_erase.mpr ⟨b,sb⟩) ab hit

theorem Critical.separate (crit : Critical S) {X Y} (sx : X ∈ S) (sy : Y ∈ S)
    (diff : X ≠ Y) : ¬ touch S X ⊆ touch S Y := by
  intro incl
  obtain ⟨c,ok⟩ := crit.2 X sx
  have free (A) (sa : A ∈ S) (ax : A ≠ X) (hit : (X ∩ A).Nonempty) : c Y ≠ c A := by
    obtain ⟨h,ha⟩ := mem_filter.mp (incl (mem_filter.mpr ⟨mem_erase.mpr ⟨ax,sa⟩,hit⟩))
    exact ok Y (mem_erase.mpr ⟨diff.symm,sy⟩) A (mem_erase.mpr ⟨ax,sa⟩) (mem_erase.mp h).1.symm ha
  apply crit.1
  refine ⟨fun A => if A = X then c Y else c A,?_⟩
  intro A sa B sb ab hit
  by_cases a : A = X
  · subst A
    simpa [ab.symm] using free B sb ab.symm hit
  by_cases b : B = X
  · subst B
    rw [inter_comm] at hit
    simpa [ab] using (free A sa ab hit).symm
  simpa [a,b] using ok A (mem_erase.mpr ⟨a,sa⟩) B (mem_erase.mpr ⟨b,sb⟩) ab hit

theorem small_clique (sub : S ⊆ tri Q) (crit : Critical S) (bound : S.card ≤ 8) :
    ∃ U ⊆ S, U.card = 7 ∧ AllMeet U := by
  have non : S.Nonempty := by
    by_contra h
    exact crit.1 ⟨fun _ => 0,fun A ha => (h ⟨A,ha⟩).elim⟩
  obtain ⟨T,st⟩ := non
  have min := crit.large T st
  have le : (touch S T).card ≤ (S.erase T).card := card_le_card (filter_subset _ _)
  rw [card_erase_of_mem st] at le
  have pick : ∃ U ⊆ S, U.card = 7 := by
    by_cases eq : S.card = 7
    · exact ⟨S,Subset.rfl,eq⟩
    exact ⟨S.erase T,erase_subset _ _,by rw [card_erase_of_mem st]; omega⟩
  obtain ⟨U,us,n⟩ := pick
  refine ⟨U,us,n,?_⟩
  intro X ux Y uy
  have sx := us ux
  have sy := us uy
  by_cases eq : X = Y
  · subst Y
    apply card_pos.mp
    rw [inter_self,(mem_filter.mp (sub sx)).2]
    decide
  by_contra dis
  apply crit.separate sx sy eq
  have yx : X ∈ S.erase Y := mem_erase.mpr ⟨eq,sx⟩
  have equal : touch S Y = (S.erase Y).erase X := by
    apply eq_of_subset_of_card_le
    · intro A ha
      obtain ⟨a,h⟩ := mem_filter.mp ha
      exact mem_erase.mpr ⟨fun e => by subst A; rw [inter_comm] at h; exact dis h,a⟩
    rw [card_erase_of_mem yx,card_erase_of_mem sy]
    have := crit.large Y sy
    omega
  rw [equal]
  intro A ha
  obtain ⟨a,h⟩ := mem_filter.mp ha
  obtain ⟨ne,sa⟩ := mem_erase.mp a
  exact mem_erase.mpr ⟨ne,mem_erase.mpr ⟨fun e => by subst A; exact dis h,sa⟩⟩

theorem critical_nine (lin : Linear Q) (t : count Q 3 = 13) (hi : energy Q ≤ 122)
    (needs : Needs52 Q) : ∃ S ⊆ tri Q, 9 ≤ S.card ∧ S.card ≤ 13 ∧ Critical S := by
  obtain ⟨S,sub,crit⟩ := critical_exists (needs.1.2.2 hi).1
  refine ⟨S,sub,?_,(card_le_card sub).trans (show (tri Q).card ≤ 13 from t.le),crit⟩
  by_contra! h
  obtain ⟨U,us,seven,clique⟩ := small_clique sub crit (by omega)
  obtain ⟨F,sz,plane⟩ := clique_support lin (us.trans sub) seven clique
  exact needs.2 hi F sz plane

end EFL13M33Three.Outside.Regular
