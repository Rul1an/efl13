module
public import EFL13.M33Three.FiveFreePalette
public import EFL13.M33Three.FiveFreeSplit

@[expose] public section
namespace EFL13M33Three.FiveFree
open Finset EFLOuter8 EFLRainbow8 EFLK8Light
variable {k : Nat → Fin 6} {f : Nat → Shade} {miss : Fin 8 → Shade}

/-- The row of an empty anchor can take four different absent colours.
A second anchor either needs four, two, or no such assignments. -/
theorem seats (j : Fin 5) (fib : ∀ s, (univ.filter fun x => miss x = s).card ≤ 2) :
    ∃ S T : Finset (Fin 8), S.card = 4 ∧ Disjoint S T ∧
      Set.InjOn miss S ∧ Set.InjOn miss T ∧
      (∀ x ∈ T, j ∉ blockedAnchors k f (miss x)) ∧
      (∀ x ∈ T, ∀ e ∈ assigned k j, x ∉ vertices e) ∧
      (2 ≤ (assigned k j).card ∨ T.card = 4 ∨
        ∃ e, assigned k j = {e} ∧ ∃ x ∈ T, ∃ y ∈ T, x ≠ y) := by
  obtain ⟨A,B,a,b,d,all,ia,ib⟩ := halves miss fib
  by_cases big : 2 ≤ (assigned k j).card
  · exact ⟨A,∅,a,by simp,ia,by simp,by simp,by simp,.inl big⟩
  by_cases empty : (assigned k j).card = 0
  · have eq := card_eq_zero.mp empty
    refine ⟨A,B,a,d,ia,ib,?_,by simp [eq],.inr (.inl b)⟩
    intro x _ h
    obtain ⟨e,m,q⟩ := mem_image.mp (mem_filter.mp h).2
    have ee : e ∈ assigned k j := mem_filter.mpr ⟨(mem_filter.mp m).1,q⟩
    simp [eq] at ee
  obtain ⟨p,hp⟩ := card_eq_one.mp (show (assigned k j).card = 1 by omega)
  have pe : p ∈ edges :=
    List.mem_toFinset.mp (mem_filter.mp (show p ∈ assigned k j by rw [hp];simp)).1
  let C := cand miss f p
  have large : 4 ≤ C.card := cand_big pe fib
  have le : C ⊆ (B ∩ C) ∪ (A ∩ C) := by
    intro x hx
    have m : x ∈ A ∪ B := by rw [all];simp
    exact (mem_union.mp m).elim (fun i => mem_union_right _ (mem_inter.mpr ⟨i,hx⟩))
      (fun i => mem_union_left _ (mem_inter.mpr ⟨i,hx⟩))
  have bound := (card_le_card le).trans (card_union_le _ _)
  have take : ∃ S T : Finset (Fin 8), S.card = 4 ∧ Disjoint S T ∧
      Set.InjOn miss S ∧ Set.InjOn miss T ∧ T ⊆ C ∧ 1 < T.card := by
    by_cases enough : 1 < (B ∩ C).card
    · exact ⟨A,B ∩ C,a,d.mono_right inter_subset_left,ia,
        ib.mono (fun _ m => (mem_inter.mp m).1),inter_subset_right,enough⟩
    exact ⟨B,A ∩ C,b,d.symm.mono_right inter_subset_left,ib,
        ia.mono (fun _ m => (mem_inter.mp m).1),inter_subset_right,by omega⟩
  obtain ⟨S,T,sz,apart,u,v,sub,many⟩ := take
  refine ⟨S,T,sz,apart,u,v,?_,?_,.inr (.inr ⟨p,hp,one_lt_card.mp many⟩)⟩
  · exact fun _ m => single_unblocked hp (mem_filter.mp (sub m)).2.2
  · intro x m e h
    rw [hp,mem_singleton] at h
    exact h.symm ▸ (mem_filter.mp (sub m)).2.1

theorem unused (legal : ∀ m ∈ edges, ∀ n ∈ edges, m ≠ n → k m ≠ 0 → k m = k n → m &&& n = 0)
    (i j : Fin 5) (ne : i ≠ j) (empty : assigned k i = ∅)
    (heavy : ∀ u, u ≠ i → u ≠ j → 2 ≤ (assigned k u).card) :
    Spare (keyFamily edges k) EFLOuter8.base := by
  classical
  have good (u) (a) (ha : a ∈ assigned k u) (b) (hb : b ∈ assigned k u) :
      EFLRainbow8.compatible a b = true := by
    obtain ⟨aa,ka⟩ := mem_filter.mp ha
    obtain ⟨bb,kb⟩ := mem_filter.mp hb
    by_cases eq : a=b
    · simp [eq,EFLRainbow8.compatible]
    have nz : k a ≠ 0 := ka ▸ (by decide +kernel : ∀ j, digit j ≠ 0) u
    simp [EFLRainbow8.compatible,incident,legal a (List.mem_toFinset.mp aa)
      b (List.mem_toFinset.mp bb) eq nz (ka.trans kb.symm)]
  obtain ⟨c,bal,proper,rain4⟩ := four_balanced (fun u => assigned k (i.succAbove u))
    (fun _ _ h => List.mem_toFinset.mp (mem_filter.mp h).1) (fun u => good _)
  have rain : ∀ u, ∀ a ∈ assigned k u, ∀ b ∈ assigned k u, a ≠ b → c a ≠ c b := by
    intro u
    by_cases e : u = i
    · simp [e,empty]
    obtain ⟨v,rfl⟩ := Fin.exists_succAbove_eq e
    exact rain4 v
  choose m absent using miss_exists c
  obtain ⟨S,T,sz,dis,si,ti,free,off,szT⟩ := seats (k:=k) (f:=c) j (fibre_le c proper bal m absent)
  let P := (S.image (fun x => (i,x))) ∪ (T.image (fun y => (j,y)))
  have l (x) (h : x ∈ S) : (i,x) ∈ P := mem_union_left _ (mem_image.mpr ⟨x,h,rfl⟩)
  have r (x) (h : x ∈ T) : (j,x) ∈ P := mem_union_right _ (mem_image.mpr ⟨x,h,rfl⟩)
  have casesP (e) (h : e ∈ P) : (∃ x ∈ S, (i,x) = e) ∨ ∃ x ∈ T, (j,x) = e :=
    (mem_union.mp h).imp mem_image.mp mem_image.mp
  apply completeFree k legal c proper rain bal m absent P
  · intro e he
    rcases casesP e he with ⟨x,_,rfl⟩|⟨y,h,rfl⟩
    · intro bad
      obtain ⟨u,v,q⟩ := mem_image.mp (mem_filter.mp bad).2
      have hh : u ∈ assigned k i := mem_filter.mpr ⟨(mem_filter.mp v).1,q⟩
      simp [empty] at hh
    · exact free y h
  · intro e he
    rcases casesP e he with ⟨x,_,rfl⟩|⟨y,h,rfl⟩
    · change ∀ a ∈ assigned k i, x ∉ vertices a
      simp [empty]
    · exact off y h
  · intro e he d hd diff touch eq
    rcases casesP e he with ⟨x,hx,rfl⟩|⟨x,hx,rfl⟩ <;>
      rcases casesP d hd with ⟨y,hy,rfl⟩|⟨y,hy,rfl⟩
    · exact diff (Prod.ext rfl (si hx hy eq))
    · exact touch.elim ne (fun q => disjoint_left.mp dis hx ((show y = x from q.symm) ▸ hy))
    · exact touch.elim ne.symm (fun q => disjoint_left.mp dis hy ((show x = y from q) ▸ hx))
    · exact diff (Prod.ext rfl (ti hx hy eq))
  · intro u
    by_cases h : u = i
    · subst u;exact .inr ⟨S,sz,l⟩
    by_cases v : u = j
    · subst u
      rcases szT with z|z|⟨p,hp,x,hx,y,hy,d⟩
      · exact .inl (.inl z)
      · exact .inr ⟨T,z,r⟩
      · exact .inl (.inr ⟨p,hp,x,y,d,r x hx,r y hy⟩)
    exact .inl (.inl (heavy u h v))

end EFL13M33Three.FiveFree
