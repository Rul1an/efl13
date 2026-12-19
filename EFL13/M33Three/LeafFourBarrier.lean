module
public import EFL13.M33Three.LeafFourPaint
@[expose] public section
namespace EFL13M33Three.Outside.Regular.Leaf
open EFL13Geometry EFL13Completion EFLFan Finset Walk
variable {Q H R : Family} {L A : Line} {c : Line → C} {i : C}

variable {a b u v : P}

def blocked (Q : Family) (a b p : P) := ({a,p} : Line) ∉ pairs Q ∧ ({b,p} : Line) ∉ pairs Q

theorem uniqueBlock (g : TwoTwo Q a b u v) (lin : Linear Q) (cov : Covers Q)
    (cap : ∀ T ∈ Q, T.card ≤ 3) {p q : P}
    (ap : a ≠ p) (bp : b ≠ p) (aq : a ≠ q) (bq : b ≠ q)
    (h : blocked Q a b p) (k : blocked Q a b q) : p = q := by
  by_contra pq
  have within (x : P) (dx : degree Q x = 1) (xp : x ≠ p) (xq : x ≠ q)
      (n : ({x,p} : Line) ∉ pairs Q) (m : ({x,q} : Line) ∉ pairs Q) :
      ∃ U ∈ Q, x ∈ U ∧ p ∈ U ∧ q ∈ U := by
    obtain ⟨U,eq⟩ := card_eq_one.mp dx
    have find (y : P) (xy : x ≠ y) (miss : ({x,y} : Line) ∉ pairs Q) :
        U ∈ Q ∧ x ∈ U ∧ y ∈ U := by
      have off : ({x,y} : Line) ∉ Q := fun t => miss (mem_filter.mpr ⟨t,by simp [xy]⟩)
      obtain ⟨V,hV,xv,yv,size⟩ := not_not.mp (mt (forced_pair lin cov xy).mpr off)
      have mm : V ∈ (tri Q).filter (x ∈ ·) :=
        mem_filter.mpr ⟨mem_filter.mpr ⟨hV,le_antisymm (cap _ hV) size⟩,xv⟩
      rw [eq,mem_singleton] at mm
      subst V
      exact ⟨hV,xv,yv⟩
    obtain ⟨r,s,t⟩ := find p xp n
    exact ⟨U,r,s,t,(find q xq m).2.2⟩
  obtain ⟨X,hx,ax,px,qx⟩ := within a g.da ap aq h.1 k.1
  obtain ⟨Y,hy,by',py,qy⟩ := within b g.db bp bq h.2 k.2
  have eq : X = Y := by
    by_contra ne
    exact disjoint_left.mp (punctured_disjoint lin p hx hy px py ne)
      (mem_erase.mpr ⟨Ne.symm pq,qx⟩) (mem_erase.mpr ⟨Ne.symm pq,qy⟩)
  subst Y
  have sub : ({a,b,p,q} : Line) ⊆ X := insert_subset ax
    (insert_subset by' (insert_subset px (singleton_subset_iff.mpr qx)))
  have le := (card_le_card sub).trans (cap _ hx)
  simp [g.ab,ap,aq,bp,bq,pq] at le

theorem noInside (lin : Linear Q) {p x : P} (d2 : degree Q p = 2)
    (hp : p ∈ L) (hx : x ∈ L) (active : 8 ≤ d (tailPairs Q L) p) :
    ({x,p} : Line) ∉ pairs Q := by
  intro m
  have lt : d (tailPairs Q L) p < (atPt (pairs Q) p).card := by
    apply card_lt_card
    refine ⟨filter_subset_filter _ sdiff_subset,fun rev => ?_⟩
    have t := rev (mem_filter.mpr ⟨m,by simp⟩)
    exact (mem_sdiff.mp (mem_filter.mp t).1).2
      (mem_filter.mpr ⟨m,insert_subset hx (singleton_subset_iff.mpr hp)⟩)
  have := pairs_bound lin p (by omega)
  omega

theorem blockActive (lin : Linear Q) {p : P}
    (hp : p ∈ four a b u v) (d2 : degree Q p = 2)
    (big : 8 ≤ d (tailPairs Q (four a b u v)) p) : blocked Q a b p :=
  ⟨noInside lin d2 hp (by simp [four]) big,noInside lin d2 hp (by simp [four]) big⟩

end EFL13M33Three.Outside.Regular.Leaf
