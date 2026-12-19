module
public import EFL13.M33Three.FifteenPhysicalFrame
public import Mathlib.Algebra.Group.Fin.Basic
public import EFL13.LLGreedy
public import EFL13.PairCompletion
@[expose] public section
namespace EFL13M33Three.Outside
open EFL13Geometry EFL13Completion Finset

def outsideColour (H : Line) (f : Fin 13 → Fin 13) (L : Line) : Fin 13 :=
  ∑ x ∈ L \ H, f x

private theorem shared_low {H L M : Line} (f : Fin 13 → Fin 13)
    (inj : Set.InjOn f (↑(Hᶜ) : Set (Fin 13))) (two : (L \ H).card = 2)
    (two' : (M \ H).card = 2) (lin : (L ∩ M).card ≤ 1) {x : Fin 13}
    (xl : x ∈ L) (xm : x ∈ M) (out : x ∉ H) : outsideColour H f L ≠ outsideColour H f M := by
  have rest (A : Line) (xa : x ∈ A) (sz : A.card = 2) :
      ∃ y ≠ x, A = {x,y} := by
    obtain ⟨y,e⟩ := card_eq_one.mp (show (A.erase x).card = 1 by rw [card_erase_of_mem xa,sz])
    have ym : y ∈ A.erase x := e ▸ mem_singleton_self _
    exact ⟨y,(mem_erase.mp ym).1,by rw [← e,insert_erase xa]⟩
  obtain ⟨y,yx,Y⟩ := rest _ (mem_sdiff.mpr ⟨xl,out⟩) two
  obtain ⟨z,zx,Z⟩ := rest _ (mem_sdiff.mpr ⟨xm,out⟩) two'
  have yl : y ∈ L \ H := Y ▸ mem_insert_of_mem (mem_singleton_self _)
  have zm : z ∈ M \ H := Z ▸ mem_insert_of_mem (mem_singleton_self _)
  intro eq
  simp [outsideColour,Y,Z,Ne.symm yx,Ne.symm zx] at eq
  have yz : y=z := inj (mem_compl.mpr (mem_sdiff.mp yl).2) (mem_compl.mpr (mem_sdiff.mp zm).2) eq
  subst z
  have sub : ({x,y} : Line) ⊆ L ∩ M := insert_subset (mem_inter.mpr ⟨xl,xm⟩)
    (singleton_subset_iff.mpr (mem_inter.mpr ⟨(mem_sdiff.mp yl).1,(mem_sdiff.mp zm).1⟩))
  have le := card_le_card sub
  simp [Ne.symm yx] at le
  omega

/-- Only the rainbow condition at each of the three high points remains for the palette. -/
theorem fifteen_colour_of_rainbow {Q : Family} (lin : Linear Q) (cov : Covers Q)
    (sz : ∀ L ∈ Q, 2 ≤ L.card) (cap : ∀ L ∈ Q, L.card ≤ 3) (t : count Q 3 = 15)
    (absent : ¬ Linked Q 3) (f : Fin 13 → Fin 13)
    (inj : Set.InjOn f (↑((highPoints Q 3)ᶜ) : Set (Fin 13)))
    (rain : ∀ p ∈ highPoints Q 3, Set.InjOn (outsideColour (highPoints Q 3) f)
      (↑(fan Q p) : Set Line)) : Colorable Q := by
  classical
  let H := highPoints Q 3
  let fixed := Q.filter (fun L => ¬ L ⊆ H)
  have ⟨hc,deg,_,every⟩ := fifteen_structure lin t absent
  have pairAt (L : Line) (l : L ∈ Q) (pl : L.card=2) {p : Fin 13} (hp : p ∈ H) (pL : p ∈ L) :
      L ⊆ H := by
    intro x xl
    by_cases ne : p=x
    · exact ne ▸ hp
    have sub : ({p,x} : Line) ⊆ L := insert_subset pL (singleton_subset_iff.mpr xl)
    have eq := eq_of_subset_of_card_le sub (by simp [pl,ne])
    exact (fifteen_hub_pair lin cov cap t absent hp ne).mp (eq ▸ l)
  have two (L : Line) (l : L ∈ fixed) : (L \ H).card = 2 := by
    obtain ⟨ql,notSub⟩ := mem_filter.mp l
    have a := sz L ql
    have b := cap L ql
    by_cases n : L.card=2
    · have dis : Disjoint L H := disjoint_left.mpr (fun x xl xh => notSub (pairAt L ql n xh xl))
      rwa [sdiff_eq_left.mpr dis]
    · have three : L.card = 3 := by omega
      have one := every L (mem_filter.mpr ⟨ql,three⟩)
      change (H ∩ L).card = 1 at one
      rw [inter_comm] at one
      have := card_sdiff_add_card_inter L H
      omega
  have degh (p) (hp : p ∈ H) : (Q.filter (p ∈ ·)).card ≤ 7 := by
    let others := (H.erase p).image (fun x => ({p,x} : Line))
    have incl : Q.filter (p ∈ ·) ⊆ fan Q p ∪ others := by
      intro L hl
      obtain ⟨ql,pl⟩ := mem_filter.mp hl
      by_cases n : L.card=3
      · exact mem_union_left _ (mem_filter.mpr ⟨mem_filter.mpr ⟨ql,n⟩,pl⟩)
      have a := sz L ql
      have b := cap L ql
      have n2 : L.card=2 := by omega
      obtain ⟨x,e⟩ := card_eq_one.mp (show (L.erase p).card=1 by rw [card_erase_of_mem pl,n2])
      have xm : x ∈ L.erase p := e ▸ mem_singleton_self _
      have eq : L = {p,x} := by rw [← e,insert_erase pl]
      exact mem_union_right _ (mem_image.mpr ⟨x,mem_erase.mpr ⟨(mem_erase.mp xm).1,
        pairAt L ql n2 hp pl (mem_erase.mp xm).2⟩,eq.symm⟩)
    have le := (card_le_card incl).trans (card_union_le _ _)
    have nd : (fan Q p).card = 5 := deg p hp
    have extc : (H.erase p).card = 2 := by rw [card_erase_of_mem hp]; change (highPoints Q 3).card - 1 = 2; omega
    have no : others.card ≤ 2 := (card_image_le).trans extc.le
    omega
  have bound (M : Line) (m : M ∈ Q) (nf : M ∉ fixed) : (Q.filter (LL.Conf M)).card < (univ : Line).card := by
    have sub : M ⊆ H := by by_contra v; exact nf (mem_filter.mpr ⟨m,v⟩)
    have a := sz M m
    have b := cap M m
    have notthree : M.card ≠ 3 := by
      intro three
      have one := every M (mem_filter.mpr ⟨m,three⟩)
      change (H ∩ M).card = 1 at one
      rw [inter_eq_right.mpr sub,three] at one
      contradiction
    obtain ⟨x,y,ne,eq⟩ := card_eq_two.mp (show M.card=2 by omega)
    have xm : x ∈ M := eq ▸ mem_insert_self _ _
    have ym : y ∈ M := eq ▸ mem_insert_of_mem (mem_singleton_self _)
    let pencil := fun a : Fin 13 => (Q.filter (a ∈ ·)).erase M
    have pencilBound (a) (aM : a ∈ M) : (pencil a).card ≤ 6 := by
      have := degh a (sub aM)
      change ((Q.filter (a ∈ ·)).erase M).card ≤ 6
      rw [card_erase_of_mem (mem_filter.mpr ⟨m,aM⟩)]
      omega
    have incl : Q.filter (LL.Conf M) ⊆ pencil x ∪ pencil y := by
      intro L hl
      obtain ⟨ql,diff,meet⟩ := mem_filter.mp hl
      obtain ⟨z,zm,zl⟩ := not_disjoint_iff.mp meet
      rw [eq] at zm
      rcases mem_insert.mp zm with rfl|s
      · exact mem_union_left _ (mem_erase.mpr ⟨diff.symm,mem_filter.mpr ⟨ql,zl⟩⟩)
      · have := mem_singleton.mp s
        subst z
        exact mem_union_right _ (mem_erase.mpr ⟨diff.symm,mem_filter.mpr ⟨ql,zl⟩⟩)
    have le := (card_le_card incl).trans (card_union_le _ _)
    have := pencilBound x xm
    have := pencilBound y ym
    change _ < 13
    omega
  obtain ⟨c,_,_,proper⟩ := LL.greedy Q fixed (outsideColour H f) univ bound (by
    intro L l M m fl fm conf
    obtain ⟨diff,meet⟩ := conf
    obtain ⟨x,xl,xm⟩ := not_disjoint_iff.mp meet
    by_cases hp : x ∈ H
    · have hit (A : Line) (q : A ∈ Q) (fa : A ∈ fixed) (xa : x ∈ A) : A ∈ fan Q x := by
        have a := sz A q
        have b := cap A q
        have two' : A.card ≠ 2 := fun n => (mem_filter.mp fa).2 (pairAt A q n hp xa)
        exact mem_filter.mpr ⟨mem_filter.mpr ⟨q,by omega⟩,xa⟩
      exact fun eq => diff (rain x hp (hit L l fl xl) (hit M m fm xm) eq)
    · exact shared_low f inj (two L fl) (two M fm) (lin L l M m diff) xl xm hp)
  exact ⟨fun L => c L.val,fun L M diff ⟨x,xl,xm⟩ => proper _ L.property _ M.property
    ⟨fun e => diff (Subtype.ext e),not_disjoint_iff.mpr ⟨x,xl,xm⟩⟩⟩
end EFL13M33Three.Outside
