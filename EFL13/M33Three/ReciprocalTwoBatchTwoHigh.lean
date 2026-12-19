module
public import EFL13.M33Three.ReciprocalReserveJoin
@[expose] public section
namespace EFL13M33Three.NineSplit
open EFL13Geometry EFL13Completion Finset Outside
set_option maxHeartbeats 4800000
variable {Q A B C : Family} {a b c : Fin 13}

private theorem twoAvoid (S : Family) (sz : S.card ≤ 4) (f : Line → Fin 13 → Prop)
    (cnt : ∀ M ∈ S, ∀ D : Line, (∀ u ∈ D, f M u) → D.card ≤ 2)
    (col : 3 ≤ S.card → ∀ u, ∀ V : Family, V ⊆ S → (∀ M ∈ V, f M u) → V.card ≤ 2) :
    ∃ v : Line → Fin 13, Set.InjOn v (↑S : Set Line) ∧
      ∀ M ∈ S, 9 ≤ (v M).val ∧ ¬ f M (v M) := by
  classical
  let L : Line := univ.filter (fun u => 9 ≤ u.val)
  have size : L.card = 4 := by decide +kernel
  let R (i : ↥S) := L.filter (fun u => ¬ f i.val u)
  have hall (V : Finset ↥S) : V.card ≤ (V.biUnion R).card := by
    by_contra! h
    let D := L \ V.biUnion R
    have d : 4 ≤ D.card + (V.biUnion R).card := by
      have := card_sdiff_add_card_inter L (V.biUnion R)
      have := card_le_card (inter_subset_right : L ∩ V.biUnion R ⊆ V.biUnion R)
      unfold D
      omega
    have le : V.card ≤ S.card := by simpa using card_le_univ V
    have blocked (i) (hi : i ∈ V) (u) (hu : u ∈ D) : f i.val u := by
      obtain ⟨hl,miss⟩ := mem_sdiff.mp hu
      by_contra no
      exact miss (mem_biUnion.mpr ⟨i,hi,mem_filter.mpr ⟨hl,no⟩⟩)
    obtain ⟨i,hi⟩ := card_pos.mp (show 0 < V.card by omega)
    have two := cnt _ i.property D (blocked i hi)
    obtain ⟨u,hu⟩ := card_pos.mp (show 0 < D.card by omega)
    have bound := col (by omega) u (V.image Subtype.val) (by
      intro M m
      obtain ⟨j,_,rfl⟩ := mem_image.mp m
      exact j.property) (by
      intro M m
      obtain ⟨j,hj,rfl⟩ := mem_image.mp m
      exact blocked j hj u hu)
    rw [card_image_of_injective _ Subtype.val_injective] at bound
    omega
  obtain ⟨g,inj,hg⟩ := (all_card_le_biUnion_card_iff_existsInjective' R).mp hall
  refine ⟨fun i => if h : i ∈ S then g ⟨i,h⟩ else 0,?_,?_⟩
  · intro i hi j hj e
    simp only [dite_eq_left (show i ∈ S from hi),dite_eq_left (show j ∈ S from hj)] at e
    exact congrArg Subtype.val (inj e)
  intro i hi
  simp only [dite_eq_left hi]
  obtain ⟨hl,ok⟩ := mem_filter.mp (hg ⟨i,hi⟩)
  exact ⟨(mem_filter.mp hl).2,ok⟩

private theorem hitsBound (lin : Linear Q) (aq : A ⊆ Q)
    (ha : ∀ L ∈ A, a ∈ L ∧ b ∉ L)
    (M : Line) (m : b ∈ M) (na : a ∉ M) :
    (A.filter (fun L => (L ∩ M).Nonempty)).card ≤ M.card - 1 := by
  let F := A.filter (fun L => (L ∩ M).Nonempty)
  have pos (L) (l : L ∈ F) : 1 ≤ (L ∩ M).card := card_pos.mpr (mem_filter.mp l).2
  have dis (L) (l : L ∈ F) (K) (k : K ∈ F) (ne : L ≠ K) :
      Disjoint (L ∩ M) (K ∩ M) := by
    have sl := (mem_filter.mp l).1
    have sk := (mem_filter.mp k).1
    have h := punctured_disjoint lin a (aq sl) (aq sk) (ha _ sl).1 (ha _ sk).1 ne
    apply h.mono
    · intro p hp
      exact mem_erase.mpr ⟨fun e => na (e ▸ (mem_inter.mp hp).2),(mem_inter.mp hp).1⟩
    · intro p hp
      exact mem_erase.mpr ⟨fun e => na (e ▸ (mem_inter.mp hp).2),(mem_inter.mp hp).1⟩
  have incl : F.biUnion (fun L => L ∩ M) ⊆ M.erase b := by
    intro p hp
    obtain ⟨L,l,h⟩ := mem_biUnion.mp hp
    exact mem_erase.mpr ⟨fun e => (ha _ (mem_filter.mp l).1).2 (e ▸ (mem_inter.mp h).1),
      (mem_inter.mp h).2⟩
  have total := card_le_card incl
  rw [card_biUnion dis,card_erase_of_mem m] at total
  have fin : F.card ≤ M.card - 1 := by
    simpa only [sum_const,smul_eq_mul,mul_one] using (sum_le_sum pos).trans total
  exact fin

theorem joinTwoHigh (lin : Linear Q)
    (ab : a ≠ b) (ac : a ≠ c) (bc : b ≠ c)
    (aq : A ⊆ Q) (bq : B ⊆ Q) (cq : C ⊆ Q)
    (ha : ∀ L ∈ A, a ∈ L ∧ b ∉ L ∧ c ∉ L ∧ L.card ≤ 3)
    (hb : ∀ L ∈ B, b ∈ L ∧ a ∉ L ∧ c ∉ L ∧ L.card ≤ 3)
    (hc : ∀ L ∈ C, c ∈ L ∧ a ∉ L ∧ b ∉ L ∧ L.card = 2)
    (sa : A.card ≤ 4) (sb : B.card ≤ 4) (sc : C.card ≤ 2) :
    ∃ f : Line → Fin 13, Proper (A ∪ B ∪ C) f ∧ ∀ L ∈ A ∪ B ∪ C, 9 ≤ (f L).val := by
  obtain ⟨u,iu,hu⟩ := fourSpokes A sa (fun _ _ => False) (fun _ _ => False)
    (by simp) (by simp) (by simp) (by simp)
  have _ := ab
  obtain ⟨v,iv,hv⟩ := twoAvoid B sb (Blocks A u) (by
    intro M m D h
    have sub : D ⊆ (A.filter (fun L => (L ∩ M).Nonempty)).image u := by
      intro d hd
      obtain ⟨L,l,h,e⟩ := h d hd
      exact mem_image.mpr ⟨L,mem_filter.mpr ⟨l,h⟩,e⟩
    have bd := hitsBound lin aq (fun L l => ⟨(ha L l).1,(ha L l).2.1⟩)
      M (hb M m).1 (hb M m).2.1
    have := (hb M m).2.2.2
    exact (card_le_card sub).trans (card_image_le.trans (bd.trans (by omega)))) (by
    intro _ d V vs all
    by_cases h : V.Nonempty
    · obtain ⟨M,m⟩ := h
      obtain ⟨L,l,_,rfl⟩ := all M m
      have sub : V ⊆ B.filter (fun N => (N ∩ L).Nonempty) := by
        intro N n
        obtain ⟨K,k,hit,e⟩ := all N n
        have eq : K = L := iu k l e
        subst K
        exact mem_filter.mpr ⟨vs n,by rwa [inter_comm]⟩
      have bd := hitsBound lin bq (fun M m => ⟨(hb M m).1,(hb M m).2.1⟩)
        L (ha L l).1 (ha L l).2.1
      have := (ha L l).2.2.2
      exact (card_le_card sub).trans (bd.trans (by omega))
    simp [not_nonempty_iff_eq_empty.mp h])
  have ac' := rowObstruction lin ac aq cq
    (fun L l => ⟨(ha L l).1,(ha L l).2.2⟩)
    (fun L l => ⟨(hc L l).1,(hc L l).2.1,(hc L l).2.2.2⟩) u iu
  have bc' := rowObstruction lin bc bq cq
    (fun L l => ⟨(hb L l).1,(hb L l).2.2.1,(hb L l).2.2.2⟩)
    (fun L l => ⟨(hc L l).1,(hc L l).2.2⟩) v iv
  obtain ⟨w,iw,hw⟩ := twoAvoid C (by omega) (fun M d => Blocks A u M d ∨ Blocks B v M d)
    (by
      classical
      intro M m D hp
      have sub : D ⊆ D.filter (Blocks A u M) ∪ D.filter (Blocks B v M) := by
        intro d hd
        rcases hp d hd with t|t
        · exact mem_union_left _ (mem_filter.mpr ⟨hd,t⟩)
        exact mem_union_right _ (mem_filter.mpr ⟨hd,t⟩)
      have h1 : (D.filter (Blocks A u M)).card ≤ 1 := card_le_one.mpr fun x e y f =>
        ac'.1 M m x y (mem_filter.mp e).2 (mem_filter.mp f).2
      have h2 : (D.filter (Blocks B v M)).card ≤ 1 := card_le_one.mpr fun x e y f =>
        bc'.1 M m x y (mem_filter.mp e).2 (mem_filter.mp f).2
      exact (card_le_card sub).trans ((card_union_le _ _).trans (Nat.add_le_add h1 h2)))
    (by intro h; omega)
  have p := layOK (injOK iu) (injOK iv) (fun M m => (hv M m).2)
  refine ⟨_,layOK p (injOK iw) ?_,?_⟩
  · rintro M m ⟨L,l,h,e⟩
    unfold lay at e
    split at e
    · next x => exact (not_or.mp (hw M m).2).1 ⟨L,x,h,e⟩
    next x => exact (not_or.mp (hw M m).2).2 ⟨L,(mem_union.mp l).resolve_left x,h,e⟩
  intro L l
  simp only [lay]
  split
  · next h =>
    split
    · next x => exact (hu L x).1
    next x => exact (hv L ((mem_union.mp h).resolve_left x)).1
  next h => exact (hw L ((mem_union.mp l).resolve_left h)).1

end EFL13M33Three.NineSplit
