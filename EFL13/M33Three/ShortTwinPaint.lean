module
public import EFL13.M33Three.ShortTwinHall
@[expose] public section
namespace EFL13M33Three.Outside.Regular.Walk
open EFL13Geometry EFL13Completion EFLFan Finset
variable {Q : Family} {c : Line → C} {x y : P}

theorem twinPaint (ok : Paint (tri Q) c) (xy : x ≠ y)
    (dx : degree Q x = 0) (dy : degree Q y = 0)
    {f g : C → P} (a : ∀ i, f i ∈ slots Q c y (fun _ => y) i)
    (b : ∀ i, g i ∈ slots Q c x f i) :
    ∃ h : Line → C, Valid (tri Q ∪ (moved Q x f ∪ moved Q y g)) h := by
  let M := moved Q x f ∪ moved Q y g
  have wit (T) (h : T ∈ M) : ∃ i, T = ({x,f i} : Line) ∨ T = ({y,g i} : Line) := by
    rcases mem_union.mp h with l|r
    · obtain ⟨i,e⟩ := (mem_filter.mp l).2
      exact ⟨i,.inl e⟩
    obtain ⟨i,e⟩ := (mem_filter.mp r).2
    exact ⟨i,.inr e⟩
  choose i hi using wit
  have pair (T) (h : T ∈ M) : T ∈ pairs Q := by
    rcases mem_union.mp h with l|r
    · exact (mem_filter.mp l).1
    exact (mem_filter.mp r).1
  let u := fun T => if h : T ∈ M then i T h else c T
  have old (T) (t : T ∈ tri Q) : u T = c T := by
    have ne : T ∉ M := by
      intro h
      have := (mem_filter.mp (pair T h)).2
      have := (mem_filter.mp t).2
      omega
    exact dite_eq_right ne
  have off (T) (h : T ∈ M) (p : P) (pt : p ∈ T) : p ∉ zoneOf Q c (i T h) := by
    have zero (r : P) (dr : degree Q r = 0) : r ∉ zoneOf Q c (i T h) := by
      intro m
      obtain ⟨U,hu,ru⟩ := mem_biUnion.mp m
      have : 0 < degree Q r := card_pos.mpr ⟨U,mem_filter.mpr ⟨(mem_filter.mp hu).1,ru⟩⟩
      omega
    rcases hi T h with l|r
    · rw [l,mem_insert,mem_singleton] at pt
      rcases pt with rfl|rfl
      · exact zero _ dx
      exact mem_compl.mp (mem_erase.mp (mem_erase.mp (a _)).2).2
    rw [r,mem_insert,mem_singleton] at pt
    rcases pt with rfl|rfl
    · exact zero _ dy
    exact mem_compl.mp (mem_erase.mp (mem_erase.mp (b _)).2).2
  have free (T) (h : T ∈ M) (p : P) (pt : p ∈ T) (U) (t : U ∈ tri Q) (pu : p ∈ U) :
      u T ≠ u U := by
    rw [old U t,show u T = i T h from dite_eq_left h]
    intro e
    exact off T h p pt (mem_biUnion.mpr ⟨U,mem_filter.mpr ⟨t,e.symm⟩,pu⟩)
  have no (j) (p : P) (l : p ∈ ({x,f j} : Line)) (r : p ∈ ({y,g j} : Line)) : False := by
    have fy := (mem_erase.mp (a j)).1
    have gx := (mem_erase.mp (mem_erase.mp (b j)).2).1
    have gf := (mem_erase.mp (b j)).1
    simp only [mem_insert,mem_singleton] at l r
    grind
  refine ⟨u,?_⟩
  intro p T ht U hu eq
  obtain ⟨mt,pt⟩ := mem_filter.mp ht
  obtain ⟨mu,pu⟩ := mem_filter.mp hu
  rcases mem_union.mp mt with t|t <;> rcases mem_union.mp mu with v|v
  · rw [old T t,old U v] at eq
    by_contra ne
    exact ok T t U v ne ⟨p,mem_inter.mpr ⟨pt,pu⟩⟩ eq
  · exact (free U v p pu T t pt eq.symm).elim
  · exact (free T t p pt U v pu eq).elim
  have e : i T t = i U v := (show u T = i T t from dite_eq_left t).symm.trans
    (eq.trans (show u U = i U v from dite_eq_left v))
  have pat := hi T t
  rw [e] at pat
  rcases pat with l|r <;> rcases hi U v with j|k
  · exact l.trans j.symm
  · exact (no _ p (l ▸ pt) (k ▸ pu)).elim
  · exact (no _ p (j ▸ pu) (r ▸ pt)).elim
  exact r.trans k.symm
end EFL13M33Three.Outside.Regular.Walk
