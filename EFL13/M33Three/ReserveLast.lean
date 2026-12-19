module
public import EFL13.M33Three.ReserveTwo
@[expose] public section
namespace EFL13M33Three.Outside.Regular.Reserve
open EFL13Geometry EFL13Completion EFLFan Finset Single
variable {Q A S R M : Family} {T L : Line} {x y z : Fin 13}
variable {N : Line}
set_option maxHeartbeats 1300000 in
theorem colour_two (lin : Linear Q) (sz : ∀ L ∈ Q, 2 ≤ L.card)
    (cov : Covers Q) (cap : ∀ L ∈ Q, L.card ≤ 3) (t : count Q 3 = 13)
    (r : Plane.Remaining Q)
    (dx : degree Q x = 2) (dy : degree Q y = 2) (dz : degree Q z = 2)
    (lows : low Q 2 = {x,y,z}) (xy : x ≠ y) (xz : x ≠ z) (yz : y ≠ z)
    (m : L ∈ tri Q) (xl : x ∈ L) (yl : y ∈ L)
    (n : N ∈ tri Q) (xn : x ∈ N) (zn : z ∈ N) (py : ({y,z} : Line) ∈ pairs Q) : Colorable Q := by
  obtain ⟨b,_,absent,S,sub,crit,_,_,same⟩ := r
  obtain ⟨T,ht,h,hh,th,alone,clean,u,ut,hu⟩ :=
    find lin b sub crit same dx dy dz lows xy m xl yl
  have dh := (mem_filter.mp hh).2
  have du := (mem_filter.mp (mem_sdiff.mp hu).1).2
  have uh : u ≠ h := by grind
  have szT := (mem_filter.mp ht).2
  obtain ⟨v,vt,out⟩ := exists_mem_notMem_of_card_lt_card
    (show ({u,h} : Line).card < T.card by rw [card_pair uh,szT]; decide)
  simp only [mem_insert,mem_singleton,not_or] at out
  have dv : degree Q v = 3 := le_antisymm (by
    by_contra! ge
    exact out.2 (alone.2.2 _ vt (mem_filter.mpr ⟨mem_univ _,ge⟩))) (clean v vt)
  have shape : T = {u,v,h} := by
    refine (eq_of_subset_of_card_le (insert_subset ut (insert_subset vt (singleton_subset_iff.mpr th))) ?_).symm
    rw [card_insert_of_notMem (by simp [Ne.symm out.1,uh]),card_pair out.2,szT]
  have sy := (omitted lin b sub crit m xl yl xy dx dy).2.2
  have sm := (omitted lin b sub crit n xn zn xz dx dz).2.2
  have pu := (give lin cov cap m xl hu).2.2
  have ok := Plane.remove lin t b absent ht h hh th
  rcases alternative lin cov cap b sub crit same hh alone vt dv dy dz sy sm yz py with pv|pv
  · exact orient lin sz cov cap b dx dy dz lows xy xz yz n xn zn ht clean ok shape dh
      ut vt du dv (Ne.symm out.1) pu py pv
  · have swapped : low Q 2 = {x,z,y} := by rw [lows]; ext; simp; tauto
    exact orient lin sz cov cap b dx dz dy swapped xz xy yz.symm m xl yl ht clean ok shape dh
      ut vt du dv (Ne.symm out.1) pu (by rwa [pair_comm]) pv

def Tight (Q : Family) : Prop :=
  Hard Q ∧ ∀ p ∈ low Q 2, ∀ q ∈ low Q 2, p ≠ q → ({p,q} : Line) ∉ pairs Q

theorem reduce_tight (lin : Linear Q) (sz : ∀ L ∈ Q, 2 ≤ L.card)
    (cov : Covers Q) (cap : ∀ L ∈ Q, L.card ≤ 3) (t : count Q 3 = 13)
    (solve : Pivot Q → (125 ≤ energy Q ∨ Tight Q) → Colorable Q) :
    Colorable Q := by
  apply reduce_hard lin sz cov cap t
  intro piv why
  rcases why with big|hard
  · exact solve piv (.inl big)
  by_cases tight : ∀ p ∈ low Q 2, ∀ q ∈ low Q 2, p ≠ q → ({p,q} : Line) ∉ pairs Q
  · exact solve piv (.inr ⟨hard,tight⟩)
  push Not at tight
  obtain ⟨y,hy,z,hz,yz,pair⟩ := tight
  obtain ⟨x,hx,out⟩ := exists_mem_notMem_of_card_lt_card
    (show ({y,z} : Line).card < (low Q 2).card by rw [card_pair yz,hard.1.1.twos]; decide)
  simp only [mem_insert,mem_singleton,not_or] at out
  have lows : low Q 2 = {x,y,z} := by
    refine (eq_of_subset_of_card_le (insert_subset hx (insert_subset hy (singleton_subset_iff.mpr hz))) ?_).symm
    rw [hard.1.1.twos,card_insert_of_notMem (by simp [out]),card_pair yz]
  have no := (forced_pair lin cov yz).mp (mem_filter.mp pair).1
  obtain ⟨L,lt,yl,p,ph,yp,pl⟩ := hard.2 y hy
  obtain ⟨N,nt,zn,q,qh,zq,qn⟩ := hard.2 z hz
  rw [lows,mem_insert,mem_insert,mem_singleton] at ph qh
  have xl : x ∈ L := by
    have ne : p ≠ z := by
      rintro rfl
      exact no ⟨L,(mem_filter.mp lt).1,yl,pl,(mem_filter.mp lt).2.ge⟩
    grind
  have xn : x ∈ N := by
    have ne : q ≠ y := by
      rintro rfl
      exact no ⟨N,(mem_filter.mp nt).1,qn,zn,(mem_filter.mp nt).2.ge⟩
    grind
  exact colour_two lin sz cov cap t hard.1 (mem_filter.mp hx).2 (mem_filter.mp hy).2 (mem_filter.mp hz).2
    lows out.1 out.2 yz lt xl yl nt xn zn pair
end EFL13M33Three.Outside.Regular.Reserve
