module
public import EFL13.M33Three.FlatCutSpend
@[expose] public section
namespace EFL13M33Three.Outside.Regular.FlatCut
open EFL13Geometry EFL13Completion EFLFan Finset Single Reserve
variable {Q : Family} {T A B : Line} {x y h : Fin 13}
variable {z a : Fin 13}

structure Setup (Q : Family) (x y z a : Fin 13) (T : Line) : Prop where
  dx : degree Q x = 2
  dy : degree Q y = 2
  dz : degree Q z = 2
  da : degree Q a = 2
  xy : x ≠ y
  xz : x ≠ z
  yz : y ≠ z
  ax : a ≠ x
  ay : a ≠ y
  az : a ≠ z
  all : low Q 2 = {a,x,y,z}
  axp : ({a,x} : Line) ∈ pairs Q
  ayp : ({a,y} : Line) ∈ pairs Q
  azp : ({a,z} : Line) ∈ pairs Q
  ht : T ∈ tri Q
  atT : a ∈ T
  rest : ∀ p ∈ T, p ≠ a → degree Q p = 4
  ok : Six ((tri Q).erase T)
  edge : ∃ U ∈ tri Q, x ∈ U ∧ y ∈ U
  alt : ({y,z} : Line) ∈ pairs Q ∨ ({x,y,z} : Line) ∈ tri Q

theorem setup (d : Data Q) (f : FourLow Q) (cov : Covers Q)
    (cap : ∀ L ∈ Q, L.card ≤ 3) {G : Family} (s : Spent Q G)
    (hx : x ∈ low Q 2) (hy : y ∈ low Q 2) (hz : z ∈ low Q 2)
    (xy : x ≠ y) (xz : x ≠ z) (yz : y ≠ z)
    (inside : ∀ U ∈ G, ∀ p ∈ U, p ∈ low Q 2 → p ∈ ({x,y,z} : Line))
    (edge : ∃ U ∈ tri Q, x ∈ U ∧ y ∈ U)
    (alt : ({y,z} : Line) ∈ pairs Q ∨ ({x,y,z} : Line) ∈ tri Q) :
    ∃ a T, Setup Q x y z a T := by
  have n := (low_four d f).1
  have m : ({x,y,z} : Line).card = 3 := card_eq_three.mpr ⟨x,y,z,xy,xz,yz,rfl⟩
  obtain ⟨a,ha,out⟩ := exists_mem_notMem_of_card_lt_card
    (show ({x,y,z} : Line).card < (low Q 2).card by omega)
  have free : ∀ U ∈ G, a ∉ U := fun U hu au => out (inside U hu a au ha)
  obtain ⟨T,ht,atT,six,rest⟩ := s.pick d f ha free
  have all : low Q 2 = {a,x,y,z} := by
    symm
    apply eq_of_subset_of_card_le (insert_subset ha (insert_subset hx
      (insert_subset hy (singleton_subset_iff.mpr hz))))
    rw [card_insert_of_notMem out,m,n]
  simp only [mem_insert,mem_singleton,not_or] at out
  have pair {p} (hp : p ∈ low Q 2) (ap : a ≠ p) :=
    s.real d f cov cap ha hp ap (fun U hu au => (free U hu au).elim)
  exact ⟨a,T,(mem_filter.mp hx).2,(mem_filter.mp hy).2,(mem_filter.mp hz).2,
    (mem_filter.mp ha).2,xy,xz,yz,out.1,out.2.1,out.2.2,all,
    pair hx out.1,pair hy out.2.1,pair hz out.2.2,ht,atT,rest,six,edge,alt⟩

theorem patterns (d : Data Q) (f : FourLow Q) (cov : Covers Q)
    (cap : ∀ L ∈ Q, L.card ≤ 3) (miss : TwoMissing Q) :
    ∃ x y z a T, Setup Q x y z a T := by
  by_cases three : ∃ L ∈ tri Q, L ⊆ low Q 2
  · obtain ⟨L,hl,sub⟩ := three
    obtain ⟨x,y,z,xy,xz,yz,e⟩ := card_eq_three.mp (mem_filter.mp hl).2
    subst L
    exact ⟨x,y,z,setup d f cov cap (single_spent d f hl sub) (sub (by simp))
      (sub (by simp)) (sub (by simp)) xy xz yz (by simp)
      ⟨_,hl,by simp,by simp⟩ (.inr hl)⟩
  obtain ⟨x,hx,y,hy,z,hz,xy,xz,yz,mx,my⟩ := miss
  obtain ⟨U,hu,xu,yu⟩ := bad_pair d.lin cov cap xy mx
  obtain ⟨V,hv,xv,zv⟩ := bad_pair d.lin cov cap xz my
  have only {L p q} (hl : L ∈ tri Q) (hp : p ∈ low Q 2) (hq : q ∈ low Q 2)
      (pq : p ≠ q) (pl : p ∈ L) (ql : q ∈ L) (r) (rl : r ∈ L) (hr : r ∈ low Q 2) :
      r = p ∨ r = q := by
    by_contra! h
    have e : ({r,p,q} : Line) = L := eq_of_subset_of_card_le
      (insert_subset rl (insert_subset pl (singleton_subset_iff.mpr ql)))
      (by rw [(mem_filter.mp hl).2,card_eq_three.mpr ⟨r,p,q,h.1,h.2,pq,rfl⟩])
    exact three ⟨L,hl,e ▸ insert_subset hr (insert_subset hp (singleton_subset_iff.mpr hq))⟩
  have ou := only hu hx hy xy xu yu
  have ov := only hv hx hz xz xv zv
  have zu : z ∉ U := fun m => by have := ou z m hz; grind
  have yv : y ∉ V := fun m => by have := ov y m hy; grind
  have uv : U ≠ V := by grind
  have s : Spent Q {U,V} := by
    refine ⟨insert_subset hu (singleton_subset_iff.mpr hv),?_⟩
    rw [sum_insert (by simp [uv]),sum_singleton]
    have := joint d f hu hx hy xy xu yu
    have := joint d f hv hx hz xz xv zv
    omega
  have real := s.real d f cov cap hy hz yz (by simp; grind)
  refine ⟨x,y,z,setup d f cov cap s hx hy hz xy xz yz ?_ ⟨U,hu,xu,yu⟩ (.inl real)⟩
  intro L l p pl hp
  simp only [mem_insert,mem_singleton] at l ⊢
  rcases l with rfl|rfl
  · exact (ou p pl hp).imp_right Or.inl
  exact (ov p pl hp).imp_right Or.inr
end EFL13M33Three.Outside.Regular.FlatCut
