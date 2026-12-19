module
public import EFL13.M33Three.ReciprocalTwoBatchMono39
@[expose] public section

namespace EFL13M33Three.QuadNine
open Finset LL EFL13Completion Walk8 Fork7
open EFL13M33Three.Vacancy (outer deg)
open EFL13Geometry (Family count)
set_option maxHeartbeats 4200000
namespace Mono39

variable {T : Family} {R U : Rows4} {Y : Line} {c : Line → Shade} {W : Fin 4 → Board}

/-- Disjoint free matchings, one per row. They need no uniform lower size bound. -/
structure Trays (Y : Line) (T : Family) (c : Line → Shade) (W : Fin 4 → Board) : Prop where
  free : ∀ i, ∀ z ∈ W i, z.1 ∈ Y ∧ z.2 ≠ 8 ∧ ∀ M ∈ net Y T, z.1 ∈ M → c M ≠ z.2
  points : ∀ i, Set.InjOn Prod.fst (↑(W i) : Set Cell)
  shades : ∀ i, Set.InjOn Prod.snd (↑(W i) : Set Cell)
  unique : ∀ i j, ∀ z ∈ W i, z ∈ W j → i = j

def Meets (c : Line → Shade) (W : Fin 4 → Board) (R : Rows4) : Prop :=
  ∀ i, 5 ≤ 2*(R i).card + (keep7 c (R i) (W i)).card

/-- Only rows shorter than three require a reserve. -/
def clipped (R : Rows4) := ∑ i, min 3 (R i).card

def Certificate (T : Family) (R : Rows4) : Prop :=
  ∃ c : Line → Shade, Works firstNine T c ∧ (∀ i, Fits c 8 (R i)) ∧
    ((11 ≤ clipped R ∧ ∃ p : Lab, Vacant firstNine T c p 8) ∨
      ∃ W, Trays firstNine T c W ∧ Meets c W R)

def Shadow (R U : Rows4) : Prop :=
  ∀ i, R i ⊆ U i ∧ ((R i).card ≤ 2 ∨ R i = U i)

def CoversShadow (s : ℕ) (T : Family) (U : Rows4) : Prop :=
  ∀ R, Shadow R U → 8 ≤ mass R + s → clipped R + s ≤ 17 → Certificate T R

/-- One fixed assignment with only the tests on its own row suffices. -/
theorem fixed {s : ℕ} (good : Works firstNine T c)
    (fits : ∀ i, Fits c 8 (U i)) (G : Trays firstNine T c W)
    (localOK : ∀ i, ∀ D ⊆ U i, D.card ≤ 2 → 5 ≤ 2*D.card + (keep7 c D (W i)).card) :
    CoversShadow s T U := by
  intro R sh _ _
  refine ⟨c,good,fun i => (fits i).restrictRows (sh i).1,.inr ⟨W,G,?_⟩⟩
  intro i
  by_cases le : (R i).card ≤ 2
  · exact localOK i _ (sh i).1 le
  omega

theorem ofShort {s : ℕ} (good : Works firstNine T c)
    (fits : ∀ i, Fits c 8 (U i)) (G : Flex firstNine T c W)
    (ready : ∀ i, ShortReady c W (U i)) : CoversShadow s T U :=
  fixed good fits (W:=W) ⟨G.free,G.points,G.shades,G.unique⟩
    (fun i _ sub _ => G.enoughShort i ((ready i).restrictRows sub))

theorem maximal (h : ValidRows T R) :
    ∃ U, ValidRows T U ∧ (∀ i, R i ⊆ U i) ∧ MaximalRows T U := by
  have aux (n : ℕ) : ∀ V, ValidRows T V → 16 ≤ mass V + n →
      ∃ U, ValidRows T U ∧ (∀ i, V i ⊆ U i) ∧ MaximalRows T U := by
    induction n with
    | zero =>
      intro V v size
      rcases extendOrMaximal v with ⟨U,u,_,m⟩|done
      · have row (i : Fin 4) (_ : i ∈ univ) : (U i).card ≤ 4 := by
          have sub : support (U i) ⊆ firstNine := by
            intro x mem
            obtain ⟨e,me,hx⟩ := mem_biUnion.mp mem
            exact (u.rows i).inside e me hx
          have := card_le_card sub
          rw [(u.rows i).card,firstNine,card_map,card_univ,Fintype.card_fin] at this
          omega
        have lim : mass U ≤ 16 := by
          simpa only [mass,sum_const,smul_eq_mul,card_univ,Fintype.card_fin] using sum_le_sum row
        omega
      exact ⟨V,v,fun _ => Subset.rfl,done⟩
    | succ n ih =>
      intro V v size
      rcases extendOrMaximal v with ⟨U,u,sub,m⟩|done
      · obtain ⟨A,a,z,b⟩ := ih U u (by omega)
        exact ⟨A,a,fun i => (sub i).trans (z i),b⟩
      exact ⟨V,v,fun _ => Subset.rfl,done⟩
  exact aux 16 R h (by omega)

theorem restore {s : ℕ} (sub : ∀ i, R i ⊆ U i) (lo : 8 ≤ mass R + s)
    (hi : mass R + s ≤ 17) (ready : CoversShadow s T U) : Certificate T R := by
  let V : Rows4 := fun i => if (R i).card ≤ 2 then R i else U i
  have rv (i) : R i ⊆ V i := by
    unfold V
    split
    · exact Subset.rfl
    exact sub i
  have sh : Shadow V U := by
    intro i
    unfold V
    split
    · next q => exact ⟨sub i,.inl q⟩
    exact ⟨Subset.rfl,.inr rfl⟩
  have cc : clipped V = clipped R := by
    apply sum_congr rfl
    intro i _
    have := card_le_card (sub i)
    unfold V
    split <;> omega
  have le : mass R ≤ mass V := sum_le_sum fun i _ => card_le_card (rv i)
  have cut : clipped R ≤ mass R := sum_le_sum fun _ _ => min_le_right _ _
  obtain ⟨g,w,f,k|⟨B,h,b⟩⟩ := ready V sh (by omega) (by omega)
  · exact ⟨g,w,fun i => (f i).restrictRows (rv i),.inl ⟨by omega,k.2⟩⟩
  refine ⟨g,w,fun i => (f i).restrictRows (rv i),.inr ⟨B,h,?_⟩⟩
  intro i
  by_cases l : (R i).card ≤ 2
  · simpa only [V,ite_eq_left l] using b i
  omega


theorem permute (π : Equiv.Perm (Fin 4))
    (h : Certificate T (fun i => R (π i))) : Certificate T R := by
  obtain ⟨g,w,f,k⟩ := h
  refine ⟨g,w,fun i => by simpa only [Equiv.apply_symm_apply] using f (π.symm i),?_⟩
  rcases k with ⟨n,l⟩|⟨B,h,b⟩
  · have eq : clipped (fun i => R (π i)) = clipped R :=
      Equiv.sum_comp π (fun i => min 3 (R i).card)
    exact .inl ⟨by omega,l⟩
  refine .inr ⟨fun i => B (π.symm i),⟨fun i => h.free _,fun i => h.points _,
    fun i => h.shades _,fun i j z m n => π.symm.injective (h.unique _ _ z m n)⟩,?_⟩
  intro i
  simpa only [Equiv.apply_symm_apply] using b (π.symm i)

def MaxBank (s : ℕ) (source : Layer) : Prop :=
  ∀ t ∈ source, ∀ T, Stripe3.Listed T t → (∀ M ∈ T, M.card = 3) →
  ∀ U, ValidRows T U → Antitone (fun i => (U i).card) → MaximalRows T U →
    8 ≤ mass U + s → CoversShadow s T U

theorem certify {s : ℕ} {source : Layer} {t : Rep} (bank : MaxBank s source)
    (g : t ∈ source) (ls : Stripe3.Listed T t) (tr : ∀ M ∈ T, M.card = 3)
    (h : ValidRows T R) (lo : 8 ≤ mass R + s) (hi : mass R + s ≤ 17) :
    Certificate T R := by
  obtain ⟨U,u,sub,done⟩ := maximal h
  let size (i : Fin 4) := OrderDual.toDual (U i).card
  let π := Tuple.sort size
  let V : Rows4 := fun i => U (π i)
  have ord : Antitone (fun i => (V i).card) := fun _ _ ij => Tuple.monotone_sort size ij
  have v : ValidRows T V := ⟨fun i => u.rows _,fun i => u.sub _,
    fun i j ne => u.apart _ _ (π.injective.ne ne)⟩
  have full : MaximalRows T V := by
    intro e mem a b free i
    exact done e mem a b (fun j => by
      simpa only [V,Equiv.apply_symm_apply] using free (π.symm j)) (π i)
  have req : mass R ≤ mass U := sum_le_sum fun i _ => card_le_card (sub i)
  have sum : mass V = mass U := Equiv.sum_comp π (fun i => (U i).card)
  have old : mass (fun i => R (π i)) = mass R := Equiv.sum_comp π (fun i => (R i).card)
  exact permute π (restore (U:=V) (fun i => sub (π i)) (by omega) (by omega)
    (bank t g T ls tr V v ord full (by omega)))

theorem pullTrays {σ : Point ↪ Point} (G : Trays (Y.map σ) (send σ T) c W) :
    ∃ V, Trays Y T (fun e => c (e.map σ)) V ∧
      ∀ R i, (keep7 c (send σ R) (W i)).card ≤
        (keep7 (fun e => c (e.map σ)) R (V i)).card := by
  classical
  let f := Equiv.ofBijective σ ⟨σ.injective,Finite.surjective_of_injective σ.injective⟩
  let g (z : Cell) : Cell := (f.symm z.1,z.2)
  have ginj : Function.Injective g := fun _ _ e =>
    Prod.ext (f.symm.injective (Prod.mk.inj e).1) (Prod.mk.inj e).2
  have inv (x : Point) : f.symm (σ x) = x := f.symm_apply_apply x
  refine ⟨fun i => (W i).image g,?_,?_⟩
  swap
  · intro R i
    apply card_le_card_of_injOn g
    · intro z hz
      obtain ⟨a,b⟩ := mem_filter.mp hz
      obtain ⟨k,s⟩ := mem_filter.mp a
      refine mem_filter.mpr ⟨mem_filter.mpr ⟨mem_image_of_mem _ k,?_⟩,?_⟩
      · intro m
        obtain ⟨M,u,e⟩ := mem_biUnion.mp m
        have eq : σ (g z).1 = z.1 := f.apply_symm_apply _
        exact s (mem_biUnion.mpr ⟨M.map σ,mem_image_of_mem _ u,mem_map.mpr ⟨_,e,eq⟩⟩)
      intro m
      obtain ⟨M,u,e⟩ := mem_image.mp m
      exact b (mem_image.mpr ⟨M.map σ,mem_image_of_mem _ u,e⟩)
    exact ginj.injOn
  constructor
  · intro i z m
    obtain ⟨v,h,rfl⟩ := mem_image.mp m
    obtain ⟨e,b,u⟩ := G.free i v h
    obtain ⟨x,hx,eq⟩ := mem_map.mp e
    have fst : (g v).1 = x := by change f.symm v.1 = x; rw [← eq,inv]
    rw [fst]
    refine ⟨hx,b,?_⟩
    intro M n i
    exact u _ (inNet_send σ n) (mem_map.mpr ⟨_,i,eq⟩)
  · intro i z m w n eq
    obtain ⟨v,h,rfl⟩ := mem_image.mp m
    obtain ⟨b,t,rfl⟩ := mem_image.mp n
    exact congrArg g (G.points i h t (f.symm.injective eq))
  · intro i z m w n eq
    obtain ⟨v,h,rfl⟩ := mem_image.mp m
    obtain ⟨b,t,rfl⟩ := mem_image.mp n
    exact congrArg g (G.shades i h t eq)
  · intro i j z m n
    obtain ⟨v,h,rfl⟩ := mem_image.mp m
    obtain ⟨b,t,eq⟩ := mem_image.mp n
    exact G.unique i j v h (ginj eq ▸ t)

variable {F : Family} {L : Line}
theorem trayCell (S : Quad F L) (G : Trays (outside L) (outer F L) c W)
    (i : Fin 4) {a : Point} (ha : a ∈ L) {z : Cell}
    (mem : z ∈ keep7 c (pairsAt F L a) (W i)) :
    (a,z.1) ∈ E F L ∧ low z.2 ∉ cols F L (baseInk L c 8) a ∪ cols F L (baseInk L c 8) z.1 := by
  obtain ⟨k,off⟩ := mem_filter.mp mem
  obtain ⟨u0,sp⟩ := mem_filter.mp k
  obtain ⟨hx,res,free⟩ := G.free i z u0
  have xl := (mem_sdiff.mp hx).2
  refine ⟨S.spoke ha hx sp,?_⟩
  intro conflict
  rcases mem_union.mp conflict with left|right
  · obtain ⟨M,h,eq⟩ := mem_image.mp left
    obtain ⟨hm,am⟩ := mem_thru.mp h
    have e := low_inj eq
    by_cases ml : M = L
    · simp only [ml,↓reduceIte] at e
      exact res e.symm
    · simp only [ml,↓reduceIte] at e
      exact off (mem_image.mpr ⟨_,hitAnchor hm ml ha am,e⟩)
  · obtain ⟨M,h,eq⟩ := mem_image.mp right
    obtain ⟨hm,xm⟩ := mem_thru.mp h
    have ne : M ≠ L := fun e => xl (e ▸ xm)
    have e := low_inj eq
    simp only [ne,↓reduceIte] at e
    exact free _ (S.onNet hm ne) (mem_sdiff.mpr ⟨xm,xl⟩) e

theorem finish (S : Quad F L) (P : Order4 F L)
    (works : Works (outside L) (outer F L) c)
    (fits : ∀ a ∈ L, Fits c 8 (pairsAt F L a))
    (G : Trays (outside L) (outer F L) c W)
    (ok : Meets c W P.R) : Colorable F := by
  let A (a : Point) := keep7 c (pairsAt F L a) (W (P.index a))
  have sub (a : Point) : A a ⊆ W (P.index a) := fun _ h => (mem_filter.mp (mem_filter.mp h).1).1
  have patch : Patch F L (baseInk L c 8) A := by
    refine ⟨fun a ha _ mem => trayCell S G (P.index a) ha mem,?_,?_,?_,?_⟩
    · exact fun a _ => (G.points _).mono (show (↑(A a) : Set Cell) ⊆ ↑(W (P.index a)) from sub a)
    · exact fun a _ => (G.shades _).mono (show (↑(A a) : Set Cell) ⊆ ↑(W (P.index a)) from sub a)
    · exact fun a ha b hb z za zb => P.unique ha hb (G.unique _ _ z (sub a za) (sub b zb))
    intro a ha
    have h := ok (P.index a)
    simp only [Order4.R,P.back a ha] at h
    rw [S.pairCount] at h
    exact h
  exact patch.complete S.g S.hl S.four (S.shelfPaint c 8 works fits)

end Mono39

open Mono39
theorem Quad.viaOddMax {F : Family} {L : Line}
    (S : Quad F L) {s : ℕ} {source : Layer}
    (total : count F 3 ≤ 17) (n : (outer F L).card = s)
    (stage : Stage F L s source) (bank : MaxBank s source) : Colorable F := by
  obtain ⟨t,g,σ,y,lab⟩ := stage _ (Subset.rfl : outer F L ⊆ outer F L) n
  have ls : Stripe3.Listed (send σ (outer F L)) t := by
    simpa only [Stripe3.Listed,reprOf,send,image_image,Function.comp_def] using lab
  obtain ⟨P⟩ := S.order
  let R (i : Fin 4) := send σ (P.R i)
  have rows (i : Fin 4) : Row firstNine (R i) := y ▸ (P.edge S i).sendTo σ
  have sub (i : Fin 4) : R i ⊆ net firstNine (send σ (outer F L)) := by
    intro e h
    obtain ⟨M,m,rfl⟩ := mem_image.mp h
    rw [← y]
    exact inNet_send σ (S.onRows P i m)
  have dis (i j : Fin 4) (ne : i ≠ j) := send_apart σ (P.apart S ne)
  have size (i : Fin 4) : (R i).card = r F L (P.anchor i).val := by
    unfold R
    rw [send_size,P.size S]
  have cnt : mass R = (Anc F L).card := by
    have eq : (∑ i, (R i).card) = ∑ x ∈ L, r F L x := by
      refine sum_bij (fun i _ => (P.anchor i).val) (fun i _ => (P.anchor i).property)
        (fun i _ j _ e => P.anchor.injective (Subtype.ext e)) ?_ (fun i _ => size i)
      exact fun x hx => ⟨P.index x,mem_univ _,P.back x hx⟩
    have tally : (∑ x ∈ L, r F L x) = (Anc F L).card := by
      simpa only [one_mul,deg,r] using Vacancy.doubleCount (Anc F L) L 1
        (fun _ hm => (S.anc hm).2.1)
    exact eq.trans tally
  have tr : ∀ M ∈ send σ (outer F L), M.card = 3 := by
    intro M m
    obtain ⟨N,h,rfl⟩ := mem_image.mp m
    rw [card_map]
    exact (mem_filter.mp h).2
  have tally := S.tally
  have many := S.many
  obtain ⟨c,w,k,v⟩ := certify bank g ls tr (R:=R) ⟨rows,sub,dis⟩ (by omega) (by omega)
  have fits : ∀ a ∈ L, Fits (fun e => c (e.map σ)) 8 (pairsAt F L a) := by
    intro a ha
    have f := pullFits (k (P.index a))
    simpa only [R,Order4.R,P.back a ha] using f
  rw [← y] at w v
  rcases v with ⟨cut,p,vac⟩|⟨W,flex,rdy⟩
  · have le : clipped R ≤ mass R := sum_le_sum fun _ _ => min_le_right _ _
    exact S.withEight (by omega) (pullWorks w) fits (pullVacant vac)
  obtain ⟨V,vac,back⟩ := pullTrays flex
  refine finish S P (pullWorks w) fits vac ?_
  intro i
  have card : (R i).card = (P.R i).card := send_size σ (P.R i)
  have f := rdy i
  have e : (keep7 c (R i) (W i)).card ≤
      (keep7 (fun e => c (e.map σ)) (P.R i) (V i)).card := back _ i
  omega

theorem Quad.odd456 {F : Family} {L : Line}
    (S : Quad F L) (total : count F 3 ≤ 17)
    (n : 4 ≤ (outer F L).card) (m : (outer F L).card ≤ 6)
    (b4 : MaxBank 4 lev4) (b5 : MaxBank 5 lev5) (b6 : MaxBank 6 lev6) : Colorable F := by
  rcases (show (outer F L).card=4 ∨ (outer F L).card=5 ∨ (outer F L).card=6 by omega)
    with t|t|t
  · exact S.viaOddMax total t (stage4 S) b4
  · exact S.viaOddMax total t (stage5 S) b5
  exact S.viaOddMax total t (stage6 S) b6

end EFL13M33Three.QuadNine
