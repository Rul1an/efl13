module
public import EFL13.M33Three.QuadNinePartial
@[expose] public section
namespace EFL13M33Three.QuadNine
open Finset LL EFL13Completion
open EFL13M33Three.Vacancy (outer deg)
set_option maxHeartbeats 3600000
variable {F : Finset Line} {L M N : Line} {p : Lab} {u : Shade}
def hidden (F : Finset Line) (L : Line) :=
  (outside L).filter (fun x => deg (Anc F L) x = 0)

theorem hidden_off {x a : Point} (hx : x ∈ hidden F L) :
    x ∉ support (pairsAt F L a) := by
  intro h
  obtain ⟨e,he,m⟩ := mem_biUnion.mp h
  obtain ⟨N,n,rfl⟩ := mem_image.mp he
  have pos : 0 < deg (Anc F L) x := card_pos.mpr
    ⟨N,mem_thru.mpr ⟨(mem_thru.mp n).1,(mem_sdiff.mp m).1⟩⟩
  exact (ne_of_gt pos) (mem_filter.mp hx).2

theorem Quad.fewHidden (S : Quad F L) (many : ∀ a ∈ L, 3 ≤ r F L a) :
    (hidden F L).card ≤ 3 := by
  obtain ⟨a,ha⟩ := card_pos.mp (show 0 < L.card by rw [S.four];decide)
  have row := S.matching ha
  have sub : hidden F L ∪ support (pairsAt F L a) ⊆ outside L := by
    intro x h
    rcases mem_union.mp h with k|k
    · exact (mem_filter.mp k).1
    obtain ⟨e,m,q⟩ := mem_biUnion.mp k
    exact row.inside e m q
  have le := card_le_card sub
  rw [card_union_of_disjoint (disjoint_left.mpr fun _ h => hidden_off h),
    row.card,S.pairCount,S.nine] at le
  have := many a ha
  omega

theorem Row.attach {A : Finset Line} {U e : Line} (row : Row U A)
    (sub : e ⊆ U) (two : e.card = 2) (free : ∀ x ∈ e, x ∉ support A) :
    Row U (insert e A) := by
  have fresh (f) (m : f ∈ A) : Disjoint e f := disjoint_left.mpr
    (fun x h k => free x h (mem_biUnion.mpr ⟨f,m,k⟩))
  constructor
  · intro f m
    rcases mem_insert.mp m with rfl|a
    · exact sub
    · exact row.inside f a
  · intro f m
    rcases mem_insert.mp m with rfl|a
    · exact two
    · exact row.size f a
  · intro f h g k ne
    rcases mem_insert.mp h with rfl|a <;> rcases mem_insert.mp k with rfl|b
    · contradiction
    · exact fresh _ b
    · exact (fresh _ a).symm
    · exact row.apart _ a _ b ne

theorem Quad.reserve (S : Quad F L) (many : ∀ a ∈ L, 3 ≤ r F L a) :
    ∃ p u, Set.InjOn p (↑(outside L) : Set Point) ∧
      (∀ a ∈ L, Rainbow p u (pairsAt F L a)) ∧
      (∀ e : Line, e ⊆ hidden F L → e.card = 2 → middle p e ≠ u) := by
  classical
  obtain ⟨T⟩ := S.order
  let D := (hidden F L).powersetCard 2
  have bound : D.card ≤ 3 := by
    rw [card_powersetCard]
    exact (Nat.choose_le_choose 2 (S.fewHidden many)).trans (by decide)
  let f : ↥D → Fin 4 := fun e => Fin.castLE (show D.card ≤ 4 by omega)
    ((Fintype.equivFinOfCardEq (Fintype.card_coe D)) e)
  have inj : Function.Injective f := by
    intro e d eq
    exact (Fintype.equivFinOfCardEq (Fintype.card_coe D)).injective
      (Fin.ext (congrArg (fun i : Fin 4 => i.val) eq))
  let B (i : Fin 4) := D.attach.filter (fun e => f e = i)
  let A (i : Fin 4) := T.R i ∪ (B i).image Subtype.val
  have get {i : Fin 4} {e : Line} (h : e ∈ (B i).image Subtype.val) :
      ∃ m : e ∈ D, f ⟨e,m⟩ = i := by
    obtain ⟨⟨d,m⟩,k,rfl⟩ := mem_image.mp h
    exact ⟨m,(mem_filter.mp k).2⟩
  have free {i : Fin 4} {e : Line} (m : e ∈ D) : e ∉ T.R i := by
    obtain ⟨sub,two⟩ := mem_powersetCard.mp m
    obtain ⟨x,hx⟩ := card_pos.mp (show 0 < e.card by omega)
    exact fun k => hidden_off (a := (T.anchor i).val) (sub hx) (mem_biUnion.mpr ⟨e,k,hx⟩)
  have row (i : Fin 4) : Row (outside L) (A i) := by
    unfold A
    rcases ((B i).image Subtype.val).eq_empty_or_nonempty with z|⟨e,h⟩
    · rw [z,union_empty];exact T.edge S i
    obtain ⟨m,eq⟩ := get h
    obtain ⟨sub,two⟩ := mem_powersetCard.mp m
    have one : (B i).image Subtype.val = {e} := by
      apply eq_singleton_iff_unique_mem.mpr
      refine ⟨h,?_⟩
      intro d k
      obtain ⟨n,t⟩ := get k
      exact congrArg Subtype.val (inj (t.trans eq.symm))
    rw [one,union_comm,singleton_union]
    exact (T.edge S i).attach (fun _ x => (mem_filter.mp (sub x)).1) two
      (fun _ x => hidden_off (sub x))
  have apart (i j : Fin 4) (ne : i ≠ j) : Disjoint (A i) (A j) := by
    apply disjoint_left.mpr
    intro e h k
    rcases mem_union.mp h with a|a <;> rcases mem_union.mp k with b|b
    · exact disjoint_left.mp (T.apart S ne) a b
    · exact free (get b).choose a
    · exact free (get a).choose b
    · exact ne ((get a).choose_spec.symm.trans (get b).choose_spec)
  obtain ⟨p,u,ok⟩ := (nineBank S.nine).reduce S.nine A row
    (apart 0 1 (by decide)) (apart 2 3 (by decide))
  refine ⟨p,u,ok.lab,?_,?_⟩
  · intro a ha
    have h : Rainbow p u (T.R (T.index a)) := (ok.rain (T.index a)).shrink (subset_union_left)
    unfold Order4.R at h
    rw [T.back a ha] at h
    exact h
  · intro e sub two
    let d : ↥D := ⟨e,mem_powersetCard.mpr ⟨sub,two⟩⟩
    exact (ok.rain (f d)).spare e (mem_union_right _ (mem_image.mpr
      ⟨d,mem_filter.mpr ⟨mem_attach _ _,rfl⟩,rfl⟩))

end EFL13M33Three.QuadNine
