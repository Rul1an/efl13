module
public import EFL13.M33Three.LeafMatchStars
@[expose] public section
namespace EFL13M33Three.Outside.Regular.Leaf
open EFL13Geometry EFL13Completion EFLFan Finset Walk
variable {Q H R : Family} {L A : Line} {c : Line → C} {i : C}
namespace DoubleStar
open EFLF3 EFL13M33Three.Outside.ShortPure Sharp
variable {x y z p : P} {U V W T D : Line} {B S : Family} {f : Line → Line}

open Pad
theorem cubic (g : Dense Q S) (bad : ¬ Six (tri Q)) (t : count Q 3 = 11)
    (ht : T ∈ S) (pt : p ∈ T) : d S p = 3 := by
  let F := univ.filter (fun x => d S x = 4)
  have size : F.card ≤ 2 := by
    refine le_trans (card_le_card ?_) (twoMax g.sep t)
    exact fun x h => mem_filter.mpr ⟨mem_univ _,g.four (mem_filter.mp h).2⟩
  have n : (twos S).card = 0 := by
    by_contra! h
    obtain ⟨i,m⟩ := card_pos.mp (Nat.pos_of_ne_zero h)
    obtain ⟨x,y,ne,dx,dy,_⟩ := Pad.double g (mem_filter.mp m).2
    exact bad (six g.lin t g.sep ne (g.four dx) (g.four dy))
  have bal := sumCore g
  change 3 * S.card = 2 * (twos S).card + 3 * (univ.filter fun u => d S u = 3).card + 4 * F.card at bal
  have lo : 3 ≤ d S p := by
    by_contra! h
    have := (g.lowLink ht pt (by omega)).1
    have : 0 < (twos S).card := card_pos.mpr ⟨p,mem_filter.mpr ⟨mem_univ _,this⟩⟩
    omega
  by_contra nh
  have := g.top p
  have := g.le p
  have : 0 < F.card := card_pos.mpr ⟨p,mem_filter.mpr ⟨mem_univ _,by omega⟩⟩
  omega

theorem plane (lin : Linear Q) (t : count Q 3 = 11)
    (top : ∀ p, degree Q p ≤ 4) (sep : apart Q) (bad : ¬ Six (tri Q)) :
    ∃ F, Plane Q F := by
  obtain ⟨K,g,non,no⟩ := critical lin top sep (Subset.refl _) bad
  have linK : Linear K := fun T ht V hv =>
    lin T (mem_filter.mp (g.sub ht)).1 V (mem_filter.mp (g.sub hv)).1
  have eq : tri K = K := filter_true_of_mem (fun T h => (mem_filter.mp (g.sub h)).2)
  have full (T) (ht : T ∈ tri K) (x) (hx : x ∈ T) : degree K x = 3 := by
    unfold degree
    rw [eq]
    exact cubic g bad t (eq ▸ ht) hx
  have short : K.card ≤ 7 := by
    by_contra! big
    have hi := card_le_card g.sub
    change (tri Q).card = 11 at t
    obtain ⟨c,ok⟩ := Support.six linK (by
      change 8 ≤ (tri K).card ∧ (tri K).card ≤ 13
      rw [eq]
      omega) full
    rw [eq] at ok
    exact no ⟨c,ok⟩
  have enough (x) (hx : x ∈ K.biUnion id) : 3 ≤ d K x := by
    obtain ⟨U,u,m⟩ := mem_biUnion.mp hx
    exact (cubic g bad t u m).ge
  let F : Line := K.biUnion id
  have inner (T) (ht : T ∈ K) : T ⊆ F := fun _ hz => mem_biUnion.mpr ⟨T,ht,hz⟩
  have deg (x) (hx : x ∈ F) : degree K x = 3 := by
    obtain ⟨U,u,m⟩ := mem_biUnion.mp hx
    exact full U (eq.symm ▸ u) x m
  have h := incidence K F
  have val (T) (ht : T ∈ K) : (F ∩ T).card = 3 := by
    rw [inter_eq_right.mpr (inner T ht),(mem_filter.mp (g.sub ht)).2]
  rw [sum_congr rfl deg,eq,sum_congr rfl val,sum_const,sum_const,smul_eq_mul,smul_eq_mul] at h
  have same : K.card = F.card := by omega
  have incl : F ⊆ high Q ∪ centres Q := by
    intro x hx
    have := (enough x hx).trans (g.le x)
    have := top x
    simp only [high,centres,mem_union,mem_filter,mem_univ,true_and]
    omega
  have size : 7 ≤ F.card := by
    obtain ⟨T,m⟩ := non
    have := (mem_filter.mp (g.sub m)).2
    obtain ⟨x,hx⟩ := card_pos.mp (by omega : 0 < T.card)
    have u : support K x ⊆ F := by
      intro i hi
      obtain ⟨U,a,b⟩ := mem_biUnion.mp hi
      exact inner U (eq ▸ (mem_filter.mp a).1) b
    have d := deg x (inner T m hx)
    have le := card_le_card u
    rw [support_size linK x (by omega),d] at le
    exact le
  have r : Region Q K F := ⟨g,inner,incl,fun x hx => by
    have l := deg x hx
    unfold degree at l
    rw [eq] at l
    exact l,⟨size,by omega⟩,same⟩
  exact ⟨F,r.seven no⟩

end DoubleStar
end EFL13M33Three.Outside.Regular.Leaf
