module
public import EFL13.M33Three.LeafTableSeparate
@[expose] public section
namespace EFL13M33Three.Outside.Regular.Leaf
open EFL13Geometry EFL13Completion EFLFan Finset Walk
variable {Q H R : Family} {L A : Line} {c : Line → C} {i : C}
namespace Pent
open EFLF3 EFL13M33Three.Outside.ShortPure Sharp DoubleStar
variable {x y z p : P} {U V W T D F : Line} {B S : Family} {f : Line → Line}

theorem saturate (lin : Linear Q) (sub : H ⊆ tri Q) (size : 7 ≤ H.card)
    (seven : F.card = 7) (inside : ∀ T ∈ H, T ⊆ F) : Plane Q F := by
  have thin : Linear H := fun U u V v => lin U (mem_filter.mp (sub u)).1 V (mem_filter.mp (sub v)).1
  have eq : tri H = H := filter_true_of_mem (fun T t => (mem_filter.mp (sub t)).2)
  have ss (x) : support H x ⊆ F := by
    intro z h
    obtain ⟨U,u,m⟩ := mem_biUnion.mp h
    have hu := (mem_filter.mp u).1
    change U ∈ tri H at hu
    rw [eq] at hu
    exact inside U hu m
  have lim (x) (_ : x ∈ F) : degree H x ≤ 3 := by
    by_contra! h
    have n := card_le_card (ss x)
    rw [support_size thin x (by omega),seven] at n
    omega
  have each (T) (t : T ∈ H) : (F ∩ T).card = 3 := by
    rw [inter_eq_right.mpr (inside T t),(mem_filter.mp (sub t)).2]
  have sum := incidence H F
  rw [eq,sum_congr rfl each,sum_const,smul_eq_mul] at sum
  have lower (x) (hx : x ∈ F) : 3 ≤ degree H x := by
    by_contra! e
    have l := sum_lt_sum lim ⟨x,hx,e⟩
    rw [sum,sum_const,smul_eq_mul,seven] at l
    omega
  refine ⟨seven,?_⟩
  intro x hx y hy _
  have full : support H x = F := by
    have := lower x hx
    apply eq_of_subset_of_card_le (ss x)
    rw [support_size thin x (by omega),seven]
    omega
  obtain ⟨U,u,m⟩ := mem_biUnion.mp (show y ∈ support H x by rwa [full])
  obtain ⟨t,h⟩ := mem_filter.mp u
  change U ∈ tri H at t
  rw [eq] at t
  exact ⟨U,sub t,inside _ t,h,m⟩

def narrow (Q : Family) (x : P) :=
  ∀ T ∈ atPt (tri Q) x, ∀ y ∈ T, y ≠ x → degree Q y ≤ 3

theorem done (lin : Linear Q) (sz : ∀ T ∈ Q, 2 ≤ T.card) (cap : ∀ T ∈ Q, T.card ≤ 3)
    (dx : degree Q x = 5) (g : narrow Q x) (pl : Plane Q F) (m : x ∈ F) : Colorable Q := by
  apply Pad.planeWide lin sz cap pl
  rw [← add_sum_erase _ _ m]
  have eq : (∑ y ∈ F.erase x, (degree Q y - 3)) = 0 := by
    apply sum_eq_zero
    intro y h
    obtain ⟨ne,v⟩ := mem_erase.mp h
    obtain ⟨T,t,_,p,q⟩ := pl.2 x m y v ne.symm
    exact Nat.sub_eq_zero_of_le (g T (mem_filter.mpr ⟨t,p⟩) y q ne)
  rw [eq,dx]

end Pent
end EFL13M33Three.Outside.Regular.Leaf
