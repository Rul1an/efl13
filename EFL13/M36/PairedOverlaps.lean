module
public import EFL13.M34.TwoOverlaps
@[expose] public section

namespace EFLM36Star
open Finset EFL13Geometry LL EFLM34Overlap TutteLean EFL13TriplePalette

def PairFib (T : Family) (c : EFL13Geometry.Line → Nat) :=
  ∀ L ∈ T, ∀ M ∈ T, ∀ N ∈ T, c L = c M → c L = c N → L = M ∨ L = N ∨ M = N

private theorem two_members {U V L M N : EFL13Geometry.Line}
    (l : L ∈ ({U,V} : Family)) (m : M ∈ ({U,V} : Family)) (n : N ∈ ({U,V} : Family)) :
    L = M ∨ L = N ∨ M = N := by
  simp only [mem_insert,mem_singleton] at l m n
  rcases l with rfl | rfl <;> rcases m with rfl | rfl <;> rcases n with rfl | rfl <;> simp_all

/-- Two preassigned colour classes can be chosen before the remaining triples are coloured. -/
theorem reserve_paired {T A B : Family} (lin : Linear T) (tri : ∀ M ∈ T, M.card = 3)
    (separate : Disjoint A B)
    (aOK : ∀ L ∈ A, ∀ M ∈ A, L ≠ M → Disjoint L M)
    (bOK : ∀ L ∈ B, ∀ M ∈ B, L ≠ M → Disjoint L M)
    (aa : ∃ U V, A = ({U,V} : Family)) (bb : ∃ U V, B = ({U,V} : Family))
    (few : (T \ (A ∪ B)).card ≤ 21) :
    ∃ c, Valid T c ∧ PairFib T c ∧ (∀ L ∈ A, c L = 11) ∧ (∀ L ∈ B, c L = 12) := by
  classical
  let R := T \ (A ∪ B)
  have incl : R ⊆ T := sdiff_subset
  obtain ⟨raw,rp,rf⟩ := triples_paired 11 (by decide) R
    (fun L hl M hm => lin L (incl hl) M (incl hm)) (fun L hl => tri L (incl hl)) (show R.card ≤ 22 from few.trans (by decide))
  let col (L : EFL13Geometry.Line) := if h : L ∈ R then (raw ⟨L,h⟩).val else 0
  have ec (L) (h : L ∈ R) : col L = (raw ⟨L,h⟩).val := dite_eq_left h
  have bound (L) (l : L ∈ R) : col L < 11 := (ec L l) ▸ (raw ⟨L,l⟩).isLt
  have proper (L) (l : L ∈ R) (M) (m : M ∈ R) (ne : L ≠ M) (hit : (L ∩ M).Nonempty)
      (eq : col L = col M) : False := by
    have d := (rp ⟨L,l⟩ ⟨M,m⟩ (fun e => ne (congrArg Subtype.val e))
      (Fin.ext ((ec L l).symm.trans (eq.trans (ec M m))))).2
    exact hit.ne_empty (disjoint_iff_inter_eq_empty.mp d)
  let c (L : EFL13Geometry.Line) := if L ∈ A then 11 else if L ∈ B then 12 else col L
  have ha (L) (h : L ∈ A) : c L = 11 := by simp [c,h]
  have hb (L) (h : L ∈ B) : c L = 12 := by
    have na : L ∉ A := fun m => disjoint_left.mp separate m h
    simp [c,h,na]
  have hr (L) (h : L ∈ T) (xa : L ∉ A) (xb : L ∉ B) : L ∈ R :=
    mem_sdiff.mpr ⟨h,by simpa only [mem_union,not_or] using And.intro xa xb⟩
  have residual (L) (l : L ∈ T) (a : L ∉ A) (b : L ∉ B) : c L < 11 := by
    simpa [c,a,b] using bound L (hr L l a b)
  have byA (L) (l : L ∈ T) (eq : c L = 11) : L ∈ A := by
    by_contra a
    by_cases b : L ∈ B
    · have := hb L b; omega
    · have := residual L l a b; omega
  have byB (L) (l : L ∈ T) (eq : c L = 12) : L ∈ B := by
    by_contra b
    by_cases a : L ∈ A
    · have := ha L a; omega
    · have := residual L l a b; omega
  have fib : PairFib T c := by
    intro L l M m N n lm ln
    by_cases a : L ∈ A
    · obtain ⟨U,V,hh⟩ := aa
      exact two_members (hh ▸ a) (hh ▸ byA M m (lm.symm.trans (ha L a))) (hh ▸ byA N n (ln.symm.trans (ha L a)))
    by_cases b : L ∈ B
    · obtain ⟨U,V,hh⟩ := bb
      exact two_members (hh ▸ b) (hh ▸ byB M m (lm.symm.trans (hb L b))) (hh ▸ byB N n (ln.symm.trans (hb L b)))
    have small := residual L l a b
    have reg (U) (u : U ∈ T) (eq : c U = c L) : ∃ r : U ∈ R, c U = (raw ⟨U,r⟩).val := by
      have ua : U ∉ A := by intro h; have := ha U h; omega
      have ub : U ∉ B := by intro h; have := hb U h; omega
      exact ⟨hr U u ua ub,by simpa [c,ua,ub] using ec U (hr U u ua ub)⟩
    obtain ⟨lr,cl⟩ := reg L l rfl
    obtain ⟨mr,cm⟩ := reg M m lm.symm
    obtain ⟨nr,cn⟩ := reg N n ln.symm
    rcases rf ⟨L,lr⟩ ⟨M,mr⟩ ⟨N,nr⟩ (Fin.ext (cl.symm.trans (lm.trans cm))) (Fin.ext (cl.symm.trans (ln.trans cn))) with e | e | e <;>
      first | exact Or.inl (congrArg Subtype.val e) | exact Or.inr (Or.inl (congrArg Subtype.val e)) | exact Or.inr (Or.inr (congrArg Subtype.val e))
  refine ⟨c,⟨?_,?_⟩,fib,ha,hb⟩
  · intro L h
    by_cases a : L ∈ A
    · rw [ha L a]; decide
    by_cases b : L ∈ B
    · rw [hb L b]; decide
    simp only [c,ite_eq_right a,ite_eq_right b]
    exact (bound _ (hr L h a b)).trans (by decide)
  · intro L l M m ne hit
    have aa (lA : L ∈ A) (mA : M ∈ A) : False :=
      hit.ne_empty (disjoint_iff_inter_eq_empty.mp (aOK L lA M mA ne))
    have bb (lB : L ∈ B) (mB : M ∈ B) : False :=
      hit.ne_empty (disjoint_iff_inter_eq_empty.mp (bOK L lB M mB ne))
    by_cases la : L ∈ A <;> by_cases lb : L ∈ B <;> by_cases ma : M ∈ A <;> by_cases mb : M ∈ B <;>
      simp [c,la,lb,ma,mb] <;> first
      | exact False.elim (aa la ma)
      | exact False.elim (bb lb mb)
      | exact proper _ (hr L l la lb) _ (hr M m ma mb) ne hit
      | have := bound M (hr M m ma mb); omega
      | have := bound L (hr L l la lb); omega

private theorem monochrome_pair {M N : EFL13Geometry.Line} (d : Disjoint M N) :
    ∀ A ∈ ({M,N} : Family), ∀ B ∈ ({M,N} : Family), A ≠ B → Disjoint A B := by
  intro A a B b ne
  simp only [mem_insert,mem_singleton] at a b
  rcases a with rfl | rfl <;> rcases b with rfl | rfl <;> first | exact d | exact d.symm | contradiction

/-- Two specified pair lines acquire a shared triple colour each, even if they share an endpoint. -/
theorem paired_overlaps {F T : Family} (g : Space F) (sub : T ⊆ F)
    (tri : ∀ M ∈ T, M.card = 3) (few : T.card ≤ 22)
    {a b x y : Fin 13} (ab : a ≠ b) (xy : x ≠ y)
    (p : ({a,b} : EFL13Geometry.Line) ∈ F) (q : ({x,y} : EFL13Geometry.Line) ∈ F)
    (a1 : 0 < (thru T a).card) (b4 : 4 ≤ (thru T b).card)
    (x2 : 2 ≤ (thru T x).card) (y5 : 5 ≤ (thru T y).card) :
    ∃ c, Valid T c ∧ PairFib T c ∧ Shared T c a b ∧ Shared T c x y := by
  obtain ⟨M,m,N,n,am,bn,d⟩ := choose_overlap g sub tri ab p a1 b4
  let A : Family := {M,N}
  let R := T \ A
  have incl : R ⊆ T := sdiff_subset
  have xh := erase_disjoint (T := T) d x
  have yh := erase_disjoint (T := T) d y
  have xx : 0 < (thru R x).card := by change 0 < (thru (T \ {M,N}) x).card; omega
  have yy : 4 ≤ (thru R y).card := by change 4 ≤ (thru (T \ {M,N}) y).card; omega
  obtain ⟨U,u,V,v,xu,yv,e⟩ := choose_overlap g (incl.trans sub) (fun L l => tri L (incl l)) xy q xx yy
  let B : Family := {U,V}
  have absep : Disjoint A B := by
    apply disjoint_left.mpr
    intro L la lb
    rcases (mem_insert.mp lb) with rfl | h
    · exact (mem_sdiff.mp u).2 la
    · obtain rfl := mem_singleton.mp h
      exact (mem_sdiff.mp v).2 la
  have fr : (T \ (A ∪ B)).card ≤ 21 := by
    have incl' : T \ (A ∪ B) ⊆ T.erase M := by
      intro L hl
      obtain ⟨l,out⟩ := mem_sdiff.mp hl
      exact mem_erase.mpr ⟨fun eq => out (eq ▸ mem_union_left _ (mem_insert_self _ _)),l⟩
    have le := card_le_card incl'
    rw [card_erase_of_mem m] at le
    omega
  obtain ⟨c,valid,fib,ca,cb⟩ := reserve_paired
    (fun L l K k => g.linear L (sub l) K (sub k)) tri absep (monochrome_pair d) (monochrome_pair e) ⟨M,N,rfl⟩ ⟨U,V,rfl⟩ fr
  exact ⟨c,valid,fib,⟨M,m,N,n,am,bn,(ca M (mem_insert_self _ _)).trans (ca N (mem_insert_of_mem (mem_singleton_self _))).symm⟩,
    ⟨U,incl u,V,incl v,xu,yv,(cb U (mem_insert_self _ _)).trans (cb V (mem_insert_of_mem (mem_singleton_self _))).symm⟩⟩

end EFLM36Star
