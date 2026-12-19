module
public import EFL13.M33Three.QuadNineEmptyJoin
public import EFL13.M33Three.QuadNineEmptyArms
public import EFL13.M33Three.QuadNineEmptyWide
public import EFL13.M33Three.QuadNineEmptyDoubles
public import EFL13.M33Three.QuadNineEmptySingle
@[expose] public section
namespace EFL13M33Three.QuadNine
open Finset LL EFL13Completion
open EFL13M33Three.Vacancy (outer deg)
open EFL13Geometry (Family count)
set_option maxHeartbeats 4200000
variable {F : Family} {L : Line}

namespace Empty
variable {p : Lab} {u : Shade} {H : Line → Fin 4} {z : Point}
abbrev avail (F : Family) (L : Line) (p : Lab) (u : Shade) (H : Line → Fin 4) (z a : Point) :=
  freeLow F L (combined F L p u H) a z

theorem limit (S : Quad F L) (hz : z ∈ hidden F L) (two : deg (outer F L) z = 2)
    {a : Point} (ha : a ∈ L) :
    4 ≤ (avail F L p u H z a).card + r F L a :=
  S.lowAtDouble p u H (S.spoke ha (mem_filter.mp hz).1 (hidden_off hz)) two

theorem chooseLarge (S : Quad F L) (hz : z ∈ hidden F L) (two : deg (outer F L) z = 2)
    (few : (saturated F L).card ≤ 2) (lab : Set.InjOn p (↑(outside L) : Set Point))
    (large : ∀ t ∈ L, 3 ≤ r F L t) :
    Ready L (r F L) (avail F L p u H z) (diag F L p u) z := by
  let I := avail F L p u H z
  have good (t) (ht : t ∈ L) (le : r F L t ≤ 3) : (I t).Nonempty := by
    have h : 4 ≤ (I t).card + r F L t := limit S hz two ht
    exact card_pos.mp (by omega)
  obtain ⟨c,hc,d,hd,cd,h,k⟩ := S.nonfullPair few
  obtain ⟨a,ma,b,mb,ne,i,hi,j,hj,dif⟩ := wideChoice L I (S.threeArms hz two lab u H)
    ⟨c,hc,d,hd,cd,good c hc h,good d hd k⟩
  have := large _ ma
  have := large _ mb
  exact ⟨a,ma,b,mb,ne,fun t m _ _ => large t m,i,hi,j,hj,dif,
    ∅,empty_subset _,∅,empty_subset _,by simp,by simp,by simp,by omega,by omega⟩

theorem chooseOne (S : Quad F L) (hz : z ∈ hidden F L) (two : deg (outer F L) z = 2)
    (few : (saturated F L).card ≤ 2) (lab : Set.InjOn p (↑(outside L) : Set Point))
    {a : Point} (ha : a ∈ L) (short : r F L a = 1 ∨ r F L a = 2)
    (rest : ∀ t ∈ L, t ≠ a → 3 ≤ r F L t) :
    Ready L (r F L) (avail F L p u H z) (diag F L p u) z := by
  let I := avail F L p u H z
  let J := (L.erase a).biUnion I
  have someJ : J.Nonempty := by
    obtain ⟨c,hc,d,hd,cd,h,k⟩ := S.nonfullPair few
    have step (t) (m : t ∈ L) (ne : t ≠ a) (le : r F L t ≤ 3) : J.Nonempty := by
      have v : 4 ≤ (I t).card + r F L t := limit S hz two m
      obtain ⟨j,hj⟩ := card_pos.mp (show 0 < (I t).card by omega)
      exact ⟨j,mem_biUnion.mpr ⟨t,mem_erase.mpr ⟨ne,m⟩,hj⟩⟩
    by_cases ca : c = a
    · exact step d hd (ca ▸ cd.symm) k
    exact step c hc ca h
  have both : 3 ≤ (I a ∪ J).card := by
    have m : L.biUnion I ⊆ I a ∪ J := by
      intro b hb
      obtain ⟨t,h,v⟩ := mem_biUnion.mp hb
      by_cases ta : t = a
      · exact mem_union_left _ (ta ▸ v)
      exact mem_union_right _ (mem_biUnion.mpr ⟨t,mem_erase.mpr ⟨ta,h⟩,v⟩)
    exact (S.threeArms hz two lab u H).trans (card_le_card m)
  obtain ⟨i,hi,j,hj,ne,D,sd,off,qd⟩ := singleChoice (diag F L p u a) (I a) J z (r F L a)
    (cells_points _ _) (inject lab a) (slots S lab ha) (limit S hz two ha) someJ both short
  obtain ⟨b,hb,hj⟩ := mem_biUnion.mp hj
  obtain ⟨ba,mb⟩ := mem_erase.mp hb
  have len := rest b mb ba
  exact ⟨a,ha,b,mb,ba.symm,fun t ht h _ => rest t ht h,i,hi,j,hj,ne,
    D,sd,∅,empty_subset _,by simp,off,by simp,qd,by omega⟩

theorem chooseBoth (S : Quad F L) (hz : z ∈ hidden F L) (two : deg (outer F L) z = 2)
    (lab : Set.InjOn p (↑(outside L) : Set Point))
    {a b : Point} (ha : a ∈ L) (hb : b ∈ L) (ab : a ≠ b)
    (ra : r F L a = 2) (rb : r F L b = 2)
    (wide : ∀ t ∈ L, t ≠ a → t ≠ b → 3 ≤ r F L t)
    (na : 3 ≤ (diag F L p u a).card) (nb : 3 ≤ (diag F L p u b).card) :
    Ready L (r F L) (avail F L p u H z) (diag F L p u) z := by
  let I := avail F L p u H z
  let X := diag F L p u
  have lim (t) (m : t ∈ L) (eq : r F L t = 2) : 2 ≤ (I t).card := by
    have v : 4 ≤ (I t).card + r F L t := limit S hz two m
    omega
  have useZ (t) (m : t ∈ L) (w : Cell) (v : w ∈ X t) (eq : w.1 = z) : w.2 ∈ I t := by
    have g := (S.spareCell H lab m v).2
    rw [eq] at g
    exact mem_filter.mpr ⟨mem_univ _,g⟩
  obtain ⟨i,hi,j,hj,dif,x,hx,y,hy,ne,xa,xi,yb,yj⟩ := doubleChoice (X a) (X b) (I a) (I b) z p
    (fun _ m => fixed m) (fun _ m => fixed m) (inject lab a) (inject lab b) na nb
    (lim a ha ra) (lim b hb rb) (useZ a ha) (useZ b hb)
  exact ⟨a,ha,b,hb,ab,wide,i,hi,j,hj,dif,{x},singleton_subset_iff.mpr hx,
    {y},singleton_subset_iff.mpr hy,by simp [ne],by simpa using And.intro xa xi,
    by simpa using And.intro yb yj,by simp [ra],by simp [rb]⟩
end Empty
end EFL13M33Three.QuadNine
