module
public import EFL13.M33Three.QuadNineThreePaint
@[expose] public section
namespace EFL13M33Three.QuadNine.ThreeShort
open Finset LL EFL13Completion
open EFL13M33Three.Vacancy (outer deg)
set_option maxHeartbeats 4200000
set_option maxRecDepth 8192
variable {F : Finset Line} {L : Line} {x y : Point} {i j : Fin 4} {e f M : Line}
namespace Lists
variable (B : Lists)
theorem fixed {z} (h : z ∈ B.G 0) {c : Fin 13} (ok : c ∈ B.C 0 z)
    (room : ∀ i, 1 ≤ i → z ∈ B.G i → 3 ≤ ((B.C i z).erase c).card) : B.solved := by
  let T := B.edges.filter (fun e => 1 ≤ e.1)
  have mem {i x} : (i,x) ∈ T ↔ x ∈ B.G i ∧ 1 ≤ i := by simp [T,B.onEdge]
  let D (e : Fin 4 × Point) := if e.2 = z then (B.C e.1 e.2).erase c else B.C e.1 e.2
  have cap (e) (m : e ∈ T) :
      max (BKW.degL T e.1) (BKW.degR T e.2) ≤ (D e).card := by
    obtain ⟨i,x⟩ := e
    have le : 3 ≤ (D (i,x)).card := by
      obtain ⟨n,b⟩ := mem.mp m
      dsimp only [D]
      split
      next eq => subst x; exact room _ b n
      simpa only [budget,ite_eq_right (not_lt.mpr b)] using B.room i x n
    apply le_trans _ le
    apply max_le
    · exact le_trans (card_le_card (filter_subset_filter _ (filter_subset _ B.edges))) (B.leftBd i)
    have bd : BKW.degR T x ≤ ({1,2,3} : Finset (Fin 4)).card := by
      apply card_le_card_of_injOn Prod.fst
      · intro f n
        have g : 1 ≤ f.1 := (mem_filter.mp (mem_filter.mp n).1).2
        change f.1 ∈ ({1,2,3} : Finset (Fin 4))
        simp only [mem_insert,mem_singleton];omega
      intro u n v l eq
      exact Prod.ext eq ((mem_filter.mp n).2.trans (mem_filter.mp l).2.symm)
    exact bd.trans (by decide)
  obtain ⟨f,valid,diff⟩ := BKW.list_edge_colouring T D cap
  let g (i : Fin 4) (x) := if i = 0 then c else f (i,x)
  have off (i) (m : z ∈ B.G i) (ne : i ≠ 0) : g i z ≠ c := by
    have v := valid (i,z) (mem.mpr ⟨m,by omega⟩)
    simpa only [D,g,↓reduceIte,mem_erase,ite_eq_right ne] using
      (show f (i,z) ≠ c from (mem_erase.mp (show f (i,z) ∈ (B.C i z).erase c by simpa [D] using v)).1)
  refine ⟨g,?_,?_,?_⟩
  · intro i x m
    by_cases v : i = 0
    · subst i
      rw [B.single (by decide) m h]
      exact ok
    have p := valid (i,x) (mem.mpr ⟨m,by omega⟩)
    simp only [g,ite_eq_right v]
    dsimp only [D] at p
    split at p
    · exact (mem_erase.mp p).2
    exact p
  · intro i x m y n eq
    by_cases v : i = 0
    · subst i; exact B.single (by decide) m n
    simp only [g,ite_eq_right v] at eq
    by_contra ne
    exact diff (i,x) (mem.mpr ⟨m,by omega⟩) (i,y) (mem.mpr ⟨n,by omega⟩)
      (fun e => ne (congrArg Prod.snd e)) (.inl rfl) eq
  intro x i j m n eq
  by_contra ne
  by_cases u : i = 0
  · subst i
    have same := B.single (by decide) m h
    subst x
    exact off j n (Ne.symm ne) eq.symm
  by_cases v : j = 0
  · subst j
    have same := B.single (by decide) n h
    subst x
    exact off i m ne eq
  simp only [g,ite_eq_right u,ite_eq_right v] at eq
  exact diff (i,x) (mem.mpr ⟨m,by omega⟩) (j,x) (mem.mpr ⟨n,by omega⟩)
    (fun e => ne (congrArg Prod.fst e)) (.inr rfl) eq
end Lists
namespace Setup
variable (B : Setup F L)
theorem pointFree (hx : x ∈ outside L) : low (B.p x) ∉ cols F L B.base x := by
  intro hit
  obtain ⟨N,n,eq⟩ := mem_image.mp hit
  obtain ⟨hn,xn⟩ := mem_thru.mp n
  have ne : N ≠ L := fun i => (mem_sdiff.mp hx).2 (i ▸ xn)
  unfold base combined at eq
  split at eq
  · exact (by decide +kernel : ∀ i j, high i ≠ low j) _ _ eq
  next v =>
    have same := low_inj eq
    simp only [ne,↓reduceIte] at same
    exact mid_off B.lab (off_sub N L) (B.S.flat v hn ne)
      (mem_sdiff.mpr ⟨xn,(mem_sdiff.mp hx).2⟩) same


theorem overlap (hx : x ∈ outside L) (i : Fin 4) (short : 1 ≤ i)
    (join : (cols F L B.base (B.anchor i) ∩ cols F L B.base x).Nonempty) :
    deg (outer F L) x + 2 ≤ (B.opts x i).card := by
  have n := B.S.degree x hx
  have cap := B.anchorBound i
  have right : (cols F L B.base x).card ≤ deg (Vacancy.core F L) x := by
    apply card_image_le.trans
    apply card_le_card
    intro N m
    obtain ⟨v,t⟩ := mem_thru.mp m
    apply mem_thru.mpr
    refine ⟨?_,t⟩
    rcases hp_cases v with eq|a|o
    · exact ((mem_sdiff.mp hx).2 (eq ▸ t)).elim
    · exact mem_union_left _ a
    · exact mem_union_right _ o
  have both := card_union_add_card_inter (cols F L B.base (B.anchor i)) (cols F L B.base x)
  have pos := card_pos.mpr join
  rw [opts,card_sdiff_of_subset (subset_univ _),card_univ,Fintype.card_fin]
  rw [ite_eq_left short] at cap
  omega

theorem reserved (hx : x ∈ B.gap 0)
    (free : low (B.p x) ∉ cols F L B.base (B.anchor 0))
    (join : deg (outer F L) x = 2 →
      ∀ i : Fin 4, 1 ≤ i → (cols F L B.base (B.anchor i) ∩ cols F L B.base x).Nonempty) :
    B.lists.solved := by
  have m := (mem_sdiff.mp hx).1
  have h : low (B.p x) ∈ B.opts x 0 :=
    mem_sdiff.mpr ⟨mem_univ _,fun h => (mem_union.mp h).elim free (B.pointFree m)⟩
  refine B.lists.fixed hx h ?_
  intro i s _
  change 3 ≤ ((B.opts x i).erase (low (B.p x))).card
  by_cases small : deg (outer F L) x ≤ 1
  · have sub : B.highs x ⊆ (B.opts x i).erase (low (B.p x)) := by
      intro c v
      refine mem_erase.mpr ⟨?_,B.highList x i v⟩
      obtain ⟨b,_,rfl⟩ := mem_image.mp v
      exact (by decide +kernel : ∀ a b, high a ≠ low b) _ _
    have := B.highsSize x
    exact le_trans (by omega) (card_le_card sub)
  have lo := B.listSize m i
  rw [ite_eq_left s] at lo
  have extra := pred_card_le_card_erase (s := B.opts x i) (a := low (B.p x))
  by_cases two : deg (outer F L) x = 2
  · have := B.overlap m i s (join two i s)
    omega
  omega
include B in
theorem fromSolved (done : B.lists.solved) : Colorable F := by
  obtain ⟨f,ok,left,right⟩ := done
  have rb (a) (ha : a ∈ L) : Rainbow B.p B.u (pairsAt F L a) := by
    simpa only [Order4.R,B.P.back a ha] using B.rain (B.P.index a)
  refine Vacancy.finish B.S.g B.S.hl B.base
    (fun _ m _ n ne hit => B.S.combine B.lab rb B.proper m n ne hit)
    (fun e => f (B.P.index e.1) e.2) ?_ ?_
  · rintro ⟨a,x⟩ m
    have v : f (B.P.index a) x ∈ B.opts x (B.P.index a) := ok _ _ (B.cross m)
    simpa only [opts,anchor,B.P.back a (mem_E.mp m).1] using v
  rintro ⟨a,x⟩ m ⟨b,y⟩ n ne hit eq
  have g := B.cross m
  have h := B.cross n
  change f (B.P.index a) x = f (B.P.index b) y at eq
  change a = b ∨ x = y at hit
  apply ne
  rcases hit with rfl|rfl
  · exact Prod.ext rfl (left _ g h eq)
  exact Prod.ext (B.P.unique (mem_E.mp m).1 (mem_E.mp n).1 (right x _ _ g h eq)) rfl

theorem paint (hx : x ∈ B.gap 0)
    (free : low (B.p x) ∉ cols F L B.base (B.anchor 0))
    (join : deg (outer F L) x = 2 →
      ∀ i : Fin 4, 1 ≤ i → (cols F L B.base (B.anchor i) ∩ cols F L B.base x).Nonempty) :
    Colorable F := B.fromSolved (B.reserved hx free join)
end Setup
end EFL13M33Three.QuadNine.ThreeShort
