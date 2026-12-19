module
public import EFL13.M33Three.ReserveOne
@[expose] public section
namespace EFL13M33Three.Outside.Regular.Reserve
open EFL13Geometry EFL13Completion EFLFan Finset Single
variable {Q A S R M : Family} {T L : Line} {x y z : Fin 13}

def Blocked (Q : Family) (x : Fin 13) : Prop :=
  ∃ L ∈ tri Q, x ∈ L ∧ ∃ y ∈ low Q 2, x ≠ y ∧ y ∈ L

def Hard (Q : Family) : Prop :=
  Plane.Remaining Q ∧ ∀ x ∈ low Q 2, Blocked Q x

theorem bad_pair (lin : Linear Q) (cov : Covers Q) (cap : ∀ L ∈ Q, L.card ≤ 3) (xy : x ≠ y)
    (miss : ({x,y} : Line) ∉ pairs Q) : ∃ L ∈ tri Q, x ∈ L ∧ y ∈ L := by
  by_contra no
  apply miss
  refine mem_filter.mpr ⟨(forced_pair lin cov xy).mpr ?_,by simp [xy]⟩
  rintro ⟨U,hu,xu,yu,ge⟩
  exact no ⟨U,mem_filter.mpr ⟨hu,le_antisymm (cap _ hu) ge⟩,xu,yu⟩

theorem reduce_hard (lin : Linear Q) (sz : ∀ L ∈ Q, 2 ≤ L.card)
    (cov : Covers Q) (cap : ∀ L ∈ Q, L.card ≤ 3) (t : count Q 3 = 13)
    (solve : Pivot Q → (125 ≤ energy Q ∨ Hard Q) → Colorable Q) :
    Colorable Q := by
  apply reduce lin sz cov cap t
  intro piv why
  rcases why with big|⟨r,no⟩
  · exact solve piv (.inl big)
  unfold Linked at no
  push Not at no
  obtain ⟨x,hx,y,hy,xy,fail⟩ := no
  obtain ⟨L,lt,xl,yl⟩ := bad_pair lin cov cap xy fail
  by_cases all : ∀ p ∈ low Q 2, Blocked Q p
  · exact solve piv (.inr ⟨r,all⟩)
  push Not at all
  obtain ⟨z,hz,nz⟩ := all
  have xz : x ≠ z := by rintro rfl; exact nz ⟨L,lt,xl,y,hy,xy,yl⟩
  have yz : y ≠ z := by rintro rfl; exact nz ⟨L,lt,yl,x,hx,xy.symm,xl⟩
  have lows : low Q 2 = {x,y,z} := by
    refine (eq_of_subset_of_card_le (insert_subset hx (insert_subset hy (singleton_subset_iff.mpr hz))) ?_).symm
    rw [r.1.twos,card_insert_of_notMem (by simp [xy,xz]),card_pair yz]
  have yes (p) (hp : p ∈ low Q 2) (ne : p ≠ z) : ({p,z} : Line) ∈ pairs Q := by
    by_contra miss
    obtain ⟨U,ut,pu,zu⟩ := bad_pair lin cov cap ne miss
    exact nz ⟨U,ut,zu,p,hp,ne.symm,pu⟩
  exact colour_one lin sz cov cap t r (mem_filter.mp hx).2 (mem_filter.mp hy).2 (mem_filter.mp hz).2
    lows xy xz yz lt xl yl (yes x hx xz) (yes y hy yz)
end EFL13M33Three.Outside.Regular.Reserve
