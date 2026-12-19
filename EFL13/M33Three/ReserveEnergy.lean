module
public import EFL13.M33Three.ReservePaint
@[expose] public section
namespace EFL13M33Three.Outside.Regular.Reserve
open EFL13Geometry EFL13Completion EFLFan Finset Single
variable {Q A S R M : Family} {T L : Line} {x y z : Fin 13}

variable {u v a : Fin 13}

theorem flex_on (lin : Linear Q) (hard : Hard Q) (s : Seat Q T u v)
    (dx : degree Q x = 2) (dz : degree Q z = 2) (xz : x ≠ z)
    (lt : L ∈ tri Q) (xl : x ∈ L) (zl : z ∈ L) (ha : a ∈ helpers Q x) :
    Flex ((tri Q).erase T) x a ∨ Flex ((tri Q).erase T) z a := by
  obtain ⟨b,_,_,S,sub,crit,_,_,same⟩ := hard.1
  have no := (omitted lin b sub crit lt xl zl xz dx dz).1
  have szL := (mem_filter.mp lt).2
  obtain ⟨p,pl,out⟩ := exists_mem_notMem_of_card_lt_card
    (show ({x,z} : Line).card < L.card by rw [card_pair xz,szL]; decide)
  have dp : degree Q p ≤ 3 := by
    by_contra! hi
    exact no (Plane.retained b sub same lt p (mem_filter.mpr ⟨mem_univ _,hi⟩) pl)
  have ne : L ≠ T := by
    rintro rfl
    have := s.clean x xl
    omega
  have shape : L = {x,z,p} := by
    simp only [mem_insert,mem_singleton,not_or] at out
    refine (eq_of_subset_of_card_le (insert_subset xl (insert_subset zl (singleton_subset_iff.mpr pl))) ?_).symm
    rw [card_insert_of_notMem (by simp [xz,Ne.symm out.1]),card_pair (Ne.symm out.2),szL]
  have da := (mem_filter.mp (mem_sdiff.mp ha).1).2
  have bd (q) : (atPt ((tri Q).erase T) q).card ≤ degree Q q :=
    card_le_card (filter_subset_filter _ (erase_subset _ _))
  exact flexible s.ok ((bd _).trans dx.le) ((bd _).trans dz.le) ((bd _).trans da.le)
    ((bd _).trans dp) (mem_erase.mpr ⟨ne,lt⟩) shape
    (fun al => (mem_sdiff.mp ha).2 (in_support lt xl al))

theorem tight_colour (lin : Linear Q) (sz : ∀ L ∈ Q, 2 ≤ L.card)
    (cov : Covers Q) (cap : ∀ L ∈ Q, L.card ≤ 3) (t : count Q 3 = 13)
    (tight : Tight Q) : Colorable Q := by
  have b := tight.1.1.1
  obtain ⟨T,u,v,s⟩ := seat lin t tight.1
  obtain ⟨y,hy,hv⟩ := s.someLow
  have eq : ((low Q 2).erase y).card = 2 := by rw [card_erase_of_mem hy,b.twos]
  obtain ⟨x,z,xz,shape⟩ := card_eq_two.mp eq
  obtain ⟨xy,hx⟩ := mem_erase.mp (show x ∈ (low Q 2).erase y by rw [shape]; simp)
  obtain ⟨zy,hz⟩ := mem_erase.mp (show z ∈ (low Q 2).erase y by rw [shape]; simp)
  have lows : low Q 2 = {x,y,z} := by
    refine (eq_of_subset_of_card_le (insert_subset hx (insert_subset hy (singleton_subset_iff.mpr hz))) ?_).symm
    rw [b.twos,card_insert_of_notMem (by simp [xy,xz]),card_pair zy.symm]
  have dx := (mem_filter.mp hx).2
  have dy := (mem_filter.mp hy).2
  have dz := (mem_filter.mp hz).2
  obtain ⟨L,lt,xl,zl⟩ := bad_pair lin cov cap xz (tight.2 x hx z hz xz)
  have sub (p) (hp : p ∈ low Q 2) := full_support lin cov cap tight hp
  have five (p) (hp : p ∈ low Q 2) := five_each lin b hp (sub p hp)
  have six := union_six b (common_bound lin dx dz xz lt xl zl)
    (subset_inter (sub x hx) (sub z hz))
  obtain ⟨a,ma,d,hd,e,he,f,hf,de,df,ef⟩ :=
    distinct_four b s.du s.dv s.uv (five x hx) (five y hy) (five z hz) six
  obtain ⟨ax,az⟩ := mem_inter.mp ma
  rcases flex_on lin tight.1 s dx dz xz lt xl zl (mem_sdiff.mp ax).1 with fx|fz
  · exact paint_six lin sz cov cap b s dx dy dz lows xy xz zy.symm hv ax hd he hf de df ef fx
  have swap : low Q 2 = {z,y,x} := by rw [lows]; ext; simp; tauto
  exact paint_six lin sz cov cap b s dz dy dx swap zy xz.symm xy.symm hv az hf he hd
    ef.symm df.symm de.symm fz

theorem reduce125 (lin : Linear Q) (sz : ∀ L ∈ Q, 2 ≤ L.card)
    (cov : Covers Q) (cap : ∀ L ∈ Q, L.card ≤ 3) (t : count Q 3 = 13)
    (solve : Pivot Q → 125 ≤ energy Q → Colorable Q) : Colorable Q := by
  apply reduce_tight lin sz cov cap t
  intro piv why
  exact why.elim (solve piv) (tight_colour lin sz cov cap t)

theorem through124 (lin : Linear Q) (sz : ∀ L ∈ Q, 2 ≤ L.card)
    (cov : Covers Q) (cap : ∀ L ∈ Q, L.card ≤ 3) (t : count Q 3 = 13)
    (bound : energy Q ≤ 124) : Colorable Q :=
  reduce125 lin sz cov cap t (fun _ _ => by omega)
end EFL13M33Three.Outside.Regular.Reserve
