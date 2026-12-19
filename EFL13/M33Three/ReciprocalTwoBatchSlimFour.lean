module
import all EFL13.M33Three.ReciprocalTwoBatchSlimSolve
public import EFL13.M33Three.ReciprocalTwoBatchSlimSolve
public import Batteries.Tactic.OpenPrivate
@[expose] public section

namespace EFL13M33Three.QuadNine.Walk10
open EFL13Geometry EFL13Completion Finset Outside NineSplit
open private slimPair slimTwo lowSlim from EFL13.M33Three.ReciprocalTwoBatchSlimSolve
set_option maxHeartbeats 6000000

variable {Q R : Family} {T : Line} {a b c : Fin 13}

def SlimExcept (Y : Line) (D C : Family) (g : Line → Shade) (m : ℕ) : Prop :=
  ∃ E : Finset Shade, E.card ≤ m ∧
  ∀ t : Shade, t ∉ C.image g → t ∉ E → ∃ x y i j, x ≠ y ∧ i ≠ j ∧
    SlimAt Y D C g t x i ∧ SlimAt Y D C g t y j

private theorem slimFixed (q : LL.Space Q) (t : T ∈ tri Q) (eq : T = {a,b,c})
    (cap : ∀ L ∈ Q, L.card ≤ 3) (sub : R ⊆ fan60 Q T a)
    (g : Line → Shade) (good : Works Tᶜ (Outside.away Q T) g)
    (ra : Set.InjOn (fun L : Line => g (L \ T)) (↑R : Set Line))
    (rb : Rain60 g (row60 Q T b)) (rc : Rain60 g (row60 Q T c))
    (z : Shade) (avoid : ∀ L ∈ R ∪ fan60 Q T b ∪ fan60 Q T c, g (L \ T) ≠ z) :
    ∃ f : Line → Fin 13,
      (∀ x i, SlimAt Tᶜ (Outside.away Q T) (row60 Q T c) g z x i →
        ¬ Blocks (retained Q T a b c R) f {c,x} (lowSlim i)) ∧
      Proper (retained Q T a b c R) f ∧
      ∀ L ∈ retained Q T a b c R, (f L).val < 9 := by
  let G := retained Q T a b c R
  let f (L : Line) := lowSlim (if L = T then z else g (L \ T))
  have stay {x : Fin 13} {U : Family} {L : Line} (l : L ∈ G) (ne : L ≠ T)
      (hx : x ∈ L) (keep : freshRow Q T x U ⊆
        freshRow Q T a R ∪ freshRow Q T b (fan60 Q T b) ∪ freshRow Q T c (fan60 Q T c)) :
      L ∈ U := by
    obtain ⟨m,r⟩ := mem_sdiff.mp l
    by_contra v
    exact r (keep (mem_sdiff.mpr ⟨mem_erase.mpr ⟨ne,mem_filter.mpr ⟨m,hx⟩⟩,v⟩))
  have inc (L) (m : L ∈ G) (ne : L ≠ T) :
      (a ∈ L → L ∈ R) ∧ (b ∈ L → L ∈ fan60 Q T b) ∧ (c ∈ L → L ∈ fan60 Q T c) :=
    ⟨fun i => stay m ne i (fun _ u => mem_union_left _ (mem_union_left _ u)),
     fun i => stay m ne i (fun _ u => mem_union_left _ (mem_union_right _ u)),
     fun i => stay m ne i (fun _ u => mem_union_right _ u)⟩
  have touches (L) (m : L ∈ G) (ne : L ≠ T) (hit : (L ∩ T).Nonempty) :
      L ∈ R ∪ fan60 Q T b ∪ fan60 Q T c := by
    obtain ⟨i,hi⟩ := hit
    obtain ⟨il,it⟩ := mem_inter.mp hi
    simp only [eq,mem_insert,mem_singleton] at it
    obtain ⟨u,v,w⟩ := inc L m ne
    simp only [mem_union]
    rcases it with rfl|rfl|rfl
    · exact Or.inl (Or.inl (u il))
    · exact Or.inl (Or.inr (v il))
    · exact Or.inr (w il)
  have old (L) (m : L ∈ G) (ne : L ≠ T) : L ∈ core Q T := by
    refine mem_filter.mpr ⟨mem_erase.mpr ⟨ne,(mem_sdiff.mp m).1⟩,?_⟩
    by_cases h : Disjoint L T
    · exact Or.inr h
    left
    have sz (z) (l : L ∈ fan60 Q T z) := (mem_filter.mp (mem_filter.mp (mem_erase.mp l).2).1).2
    rcases mem_union.mp (touches L m ne (not_disjoint_iff_nonempty_inter.mp h)) with l|l
    · rcases mem_union.mp l with l|l
      · exact sz a (sub l)
      · exact sz b l
    exact sz c l
  have inj : Function.Injective lowSlim :=
    fun _ _ e => Fin.ext (congrArg (fun u : Fin 13 => u.val) e)
  have clear (L) (m : L ∈ G) (ne : L ≠ T) (hit : (L ∩ T).Nonempty) : f L ≠ f T := by
    intro e
    exact avoid _ (touches L m ne hit) (by simpa [ne] using inj e)
  refine ⟨f,?_,?_,?_⟩
  · intro x i hx
    obtain ⟨xin,_,diff,miss,free⟩ := hx
    rintro ⟨N,n,hit,clash⟩
    by_cases ne : N = T
    · subst N
      exact diff (by simpa using inj clash.symm)
    have col : g (N \ T) = i := by simpa [ne] using inj clash
    obtain ⟨p,hp⟩ := hit
    obtain ⟨pn,px⟩ := mem_inter.mp hp
    simp only [mem_insert,mem_singleton] at px
    rcases px with rfl|rfl
    · exact miss (mem_image.mpr ⟨_,mem_image_of_mem _ ((inc N n ne).2.2 pn),col⟩)
    exact free _ (projected60 q cap t (old N n ne)).1
      (mem_sdiff.mpr ⟨pn,mem_compl.mp xin⟩) col
  · intro L m P n diff hit
    by_cases l : L = T
    · subst L
      exact (clear P n diff.symm (by rwa [inter_comm])).symm
    by_cases p : P = T
    · subst P
      exact clear L m diff hit
    intro clash
    have u : g (L \ T) = g (P \ T) := by simpa [l,p] using inj clash
    obtain ⟨w,h⟩ := projected60 q cap t (old L m l)
    have v := (projected60 q cap t (old P n p)).1
    have d : L \ T ≠ P \ T := fun e => diff (same60 q (mem_sdiff.mp m).1 (mem_sdiff.mp n).1 h e)
    obtain ⟨i,hi⟩ := hit
    obtain ⟨il,ip⟩ := mem_inter.mp hi
    by_cases it : i ∈ T
    · simp only [eq,mem_insert,mem_singleton] at it
      obtain ⟨la,lb,lc⟩ := inc _ m l
      obtain ⟨pa,pb,pc⟩ := inc _ n p
      rcases it with rfl|rfl|rfl
      · exact diff (ra (la il) (pa ip) u)
      · exact d (rb (mem_image_of_mem _ (lb il)) (mem_image_of_mem _ (pb ip)) u)
      exact d (rc (mem_image_of_mem _ (lc il)) (mem_image_of_mem _ (pc ip)) u)
    exact good _ w _ v d (not_disjoint_iff.mpr ⟨i,mem_sdiff.mpr ⟨il,it⟩,mem_sdiff.mpr ⟨ip,it⟩⟩) u
  intro L _
  exact (if L = T then z else g (L \ T)).isLt

theorem slimFourWeak (q : LL.Space Q) (cap : ∀ M ∈ Q, M.card ≤ 3) (h : Centre60 Q T a b c)
    (da : degree Q a = 5 ∨ degree Q a = 6) (db : degree Q b = 4)
    (dc : degree Q c = 3) (g : Line → Shade) (good : Works Tᶜ (Outside.away Q T) g)
    (ra : varied44 g (row60 Q T a)) (rb : Rain60 g (row60 Q T b))
    (rc : Rain60 g (row60 Q T c)) (extra : SlimExcept Tᶜ (Outside.away Q T) (row60 Q T c) g (degree Q a - 4)) :
    Colorable Q := by
  have at' : a ∈ T := by simp [h.shape]
  have bt : b ∈ T := by simp [h.shape]
  have ct : c ∈ T := by simp [h.shape]
  obtain ⟨U,subU,u2,inj⟩ := retainPair44 ra
  obtain ⟨R,subR,sz⟩ := exists_subset_card_eq (show 7 - degree Q a ≤ U.card by omega)
  have sub := subR.trans subU
  obtain ⟨E,small,extra⟩ := extra
  let W := R ∪ fan60 Q T b ∪ fan60 Q T c
  let colors := W.image (fun M => g (M \ T))
  have few : (colors ∪ E).card ≤ 8 := by
    have := fanCount h.mem bt
    have := fanCount h.mem ct
    have := card_union_le R (fan60 Q T b)
    have lim : colors.card ≤ (R ∪ fan60 Q T b).card + (fan60 Q T c).card :=
      card_image_le.trans (card_union_le _ _)
    exact (card_union_le _ _).trans (by omega)
  obtain ⟨t,_,outside⟩ := exists_mem_notMem_of_card_lt_card
    (show (colors ∪ E).card < (univ : Finset Shade).card by rw [card_univ,Fintype.card_fin]; omega)
  have avoid (M) (m : M ∈ W) : g (M \ T) ≠ t := fun e =>
    outside (mem_union_left _ (mem_image.mpr ⟨M,m,e⟩))
  have miss : t ∉ (row60 Q T c).image g := by
    intro m
    obtain ⟨N,n,e⟩ := mem_image.mp m
    obtain ⟨M,r,rfl⟩ := mem_image.mp n
    exact avoid M (mem_union_right _ r) e
  obtain ⟨f,free,pf,lo⟩ := slimFixed q h.mem h.shape cap sub g good
    (fun _ l _ m => inj (subR l) (subR m)) rb rc t avoid
  obtain ⟨x,y,i,j,xy,ij,hx,hy⟩ := extra t miss (fun m => outside (mem_union_right _ m))
  have left := slimPair q cap ct hx
  have right := slimPair q cap ct hy
  have diff : ({c,x} : Line) ≠ {c,y} := by
    intro e
    have mem : x ∈ ({c,y} : Line) := by rw [← e]; simp
    have xc : x ≠ c := fun z => mem_compl.mp hx.1 (z.symm ▸ ct)
    simp [xc,xy] at mem
  obtain ⟨u,pu,low⟩ := slimTwo pf lo diff ij (free x i hx) (free y j hy)
  let V : Family := {{c,x},{c,y}}
  let W := freshRow Q T c (fan60 Q T c)
  have incl : V ⊆ W := insert_subset left (singleton_subset_iff.mpr right)
  have sa := reserveBound q h.mem cap at' sub (by omega)
  have sb := fullReserveBound q h.mem cap bt (by omega)
  have sc : (W \ V).card ≤ 4 := by
    have wc : W.card ≤ 6 := leftCount q h.mem cap ct (Subset.refl _) (by
      have := fanCount h.mem ct
      omega)
    have vc : V.card = 2 := card_pair diff
    rw [card_sdiff_of_subset incl,vc]
    omega
  obtain ⟨z,pz,hi⟩ := joinThree q.linear h.ab h.ac h.bc
    (fun _ m => (reserveInfo q h.mem at' bt h.ab m).1)
    (fun _ m => (reserveInfo q h.mem bt at' h.ab.symm m).1)
    (fun _ m => (reserveInfo q h.mem ct at' h.ac.symm (mem_sdiff.mp m).1).1)
    (fun L l => ⟨(reserveInfo q h.mem at' bt h.ab l).2.1,(reserveInfo q h.mem at' bt h.ab l).2.2,
      (reserveInfo q h.mem at' ct h.ac l).2.2,cap L (reserveInfo q h.mem at' bt h.ab l).1⟩)
    (fun _ l => ⟨(reserveInfo q h.mem bt at' h.ab.symm l).2.1,(reserveInfo q h.mem bt at' h.ab.symm l).2.2,
      (reserveInfo q h.mem bt ct h.bc l).2.2,reservePair q cap l⟩)
    (fun _ l => ⟨(reserveInfo q h.mem ct at' h.ac.symm (mem_sdiff.mp l).1).2.1,
      (reserveInfo q h.mem ct at' h.ac.symm (mem_sdiff.mp l).1).2.2,
      (reserveInfo q h.mem ct bt h.bc.symm (mem_sdiff.mp l).1).2.2,
      reservePair q cap (mem_sdiff.mp l).1⟩) sa sb sc
  apply layLowHigh pu low pz hi
  intro L l
  apply mem_union.mpr
  by_cases v : L ∈ V
  · exact Or.inl (mem_union_right _ v)
  apply or_iff_not_imp_right.mpr
  intro ne
  refine mem_union_left _ (mem_sdiff.mpr ⟨l,?_⟩)
  intro m
  rcases mem_union.mp m with r | r
  · exact ne (mem_union_left _ r)
  exact ne (mem_union_right _ (mem_sdiff.mpr ⟨r,v⟩))

theorem slimFour (q : LL.Space Q) (cap : ∀ M ∈ Q, M.card ≤ 3) (h : Centre60 Q T a b c)
    (da : degree Q a = 5 ∨ degree Q a = 6) (db : degree Q b = 4)
    (dc : degree Q c = 3) (g : Line → Shade) (good : Works Tᶜ (Outside.away Q T) g)
    (ra : varied44 g (row60 Q T a)) (rb : Rain60 g (row60 Q T b))
    (rc : Rain60 g (row60 Q T c)) (extra : SlimFree Tᶜ (Outside.away Q T) (row60 Q T c) g) :
    Colorable Q := by
  apply slimFourWeak q cap h da db dc g good ra rb rc
  exact ⟨∅,by simp,fun t m _ => extra t m⟩

theorem slimExceptTwo {Y : Line} {D C : Family} {g : Line → Shade}
    {x y : Fin 13} {i j k : Shade} (xy : x ≠ y) (ij : i ≠ j)
    (hx : SlimAt Y D C g k x i) (hy : SlimAt Y D C g k y j) :
    SlimExcept Y D C g 2 := by
  refine ⟨{i,j},by simp [ij],?_⟩
  intro t _ nt
  simp only [mem_insert,mem_singleton,not_or] at nt
  exact ⟨x,y,i,j,xy,ij,⟨hx.1,hx.2.1,Ne.symm nt.1,hx.2.2.2⟩,
    ⟨hy.1,hy.2.1,Ne.symm nt.2,hy.2.2.2⟩⟩

end EFL13M33Three.QuadNine.Walk10
