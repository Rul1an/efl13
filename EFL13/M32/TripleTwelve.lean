module
public import EFL13.M26One.M28
@[expose] public section

namespace EFL13M32Pairs
open Finset SimpleGraph TutteLean EFL13Geometry

private theorem component_bound {V β : Type*} [DecidableEq V] [Fintype β]
    (H : SimpleGraph β) (label : β → Finset V) (st : Stelsel H label 3 6)
    (small : Fintype.card β ≤ 23) :
    H.oddComponents.ncard + Fintype.card β ≤ 25 := by
  classical
  by_cases con : ∀ v w, v ∉ geisoleerd H → w ∉ geisoleerd H → H.Reachable v w
  · have st' : Stelsel H label 3 12 := { st with graad := fun x => (st.graad x).trans (by omega) }
    exact st'.een_component (by omega) (by omega) con (fun tight => (by omega : False).elim)
  push Not at con
  obtain ⟨v,w,hv,hw,notReach⟩ := con
  have diff : H.connectedComponentMk v ≠ H.connectedComponentMk w :=
    fun e => notReach (ConnectedComponent.eq.1 e)
  have one := ncard_singletons_le H
  have three := three_mul_ncard_oddComponents_le H
  rw [Nat.card_eq_fintype_card] at three
  have hsize (x : β) (hx : x ∉ geisoleerd H) : 2 ≤ (H.connectedComponentMk x).supp.ncard := by
    obtain ⟨y,edge⟩ := exists_adj_of_not_los hx
    have inc : ({x,y} : Finset β) ⊆ univ.filter (fun z => H.connectedComponentMk z = H.connectedComponentMk x) := by
      intro u hu
      rcases mem_insert.mp hu with rfl | hu
      · exact mem_filter.mpr ⟨mem_univ _,rfl⟩
      · obtain rfl := mem_singleton.mp hu
        exact mem_filter.mpr ⟨mem_univ _,(ConnectedComponent.connectedComponentMk_eq_of_adj edge).symm⟩
    have lb := card_le_card inc
    rw [card_pair edge.ne,card_filter_mk] at lb
    exact lb
  have vtwo := hsize v hv
  have wtwo := hsize w hw
  have haveSpace := singletons_add_pair_le H diff (by omega) (by omega)
  rw [Nat.card_eq_fintype_card] at haveSpace
  by_cases two : 2 ≤ (geisoleerd H).ncard
  · rcases st.card_le_of_twee_los two with h | h <;> omega
  by_cases few : Fintype.card β ≤ 15
  · omega
  have part (x : β) (hx : x ∉ geisoleerd H) :
      Fintype.card β ≤ (H.connectedComponentMk x).supp.ncard + 9 := by
    obtain ⟨y,edge⟩ := exists_adj_of_not_los hx
    have low := st.buiten_le_kwadraat edge
    have card := card_filter_mk H (H.connectedComponentMk x)
    have split := Finset.card_filter_add_card_filter_not (s := (univ : Finset β))
      (fun z => H.connectedComponentMk z = H.connectedComponentMk x)
    rw [card_univ,card] at split
    omega
  have vb := part v hv
  have wb := part w hw
  omega

/-- Pair-coloring for small triple families on thirteen points. -/
theorem triples_paired_twelve (T : Family) (lin : Linear T)
    (tri : ∀ L ∈ T, L.card = 3) (few : T.card ≤ 23) :
    ∃ c : T → Fin 12, (∀ a b, a ≠ b → c a = c b → (disj T).Adj a b) ∧
      ∀ a b e, c a = c b → c a = c e → a = b ∨ a = e ∨ b = e := by
  classical
  have lon := linearOn_of_card_inter_le T lin
  have degree (x : Fin 13) : EFLResearch.deg T x ≤ 6 := by
    let A := T.filter (x ∈ ·)
    have dis : (A : Set Line).PairwiseDisjoint (fun L => L.erase x) := by
      intro L hL M hM ne
      apply Finset.disjoint_left.mpr
      intro z hzL hzM
      obtain ⟨lt,xl⟩ := mem_filter.mp hL
      obtain ⟨mt,xm⟩ := mem_filter.mp hM
      exact (mem_erase.mp hzL).1
        (lon L lt M mt ne (mem_of_mem_erase hzL) (mem_of_mem_erase hzM) xl xm)
    have contained : A.biUnion (fun L => L.erase x) ⊆ univ.erase x := by
      intro z hz
      obtain ⟨L,_,h⟩ := mem_biUnion.mp hz
      exact mem_erase.mpr ⟨(mem_erase.mp h).1,mem_univ _⟩
    have bound := card_le_card contained
    rw [card_biUnion dis,card_erase_of_mem (mem_univ x),card_univ,Fintype.card_fin] at bound
    have each (L : Line) (hl : L ∈ A) : (L.erase x).card = 2 := by
      obtain ⟨ls,xl⟩ := mem_filter.mp hl
      rw [card_erase_of_mem xl,tri L ls]
    rw [sum_congr rfl each,sum_const,nsmul_eq_mul,Nat.cast_id] at bound
    change A.card ≤ 6
    omega
  have few' : Fintype.card ↥T ≤ 23 := by simpa only [Fintype.card_coe] using few
  have criteria (S : Set T) : oneven (disj T) S + Fintype.card T ≤ S.ncard + 24 := by
    apply tb_of_add_le (disj T) S 12
    let _ : Fintype ((⊤ : (disj T).Subgraph).deleteVerts S).verts := Fintype.ofFinite _
    have st := stelsel_rest T 3 6 lon (fun L hL => (tri L hL).le) degree S
    have rest_le := rest_add_ncard (disj T) S
    have rest_eq : rest (disj T) S = Fintype.card ((⊤ : (disj T).Subgraph).deleteVerts S).verts :=
      Nat.card_eq_fintype_card
    have bound : Fintype.card ((⊤ : (disj T).Subgraph).deleteVerts S).verts ≤ Fintype.card ↥T := by
      rw [← rest_eq]
      exact Nat.le.intro rest_le
    have r := component_bound _ _ st (bound.trans few')
    unfold oneven
    rw [rest_eq]
    exact r
  exact exists_paarkleuring (disj T) 12 (by exact few'.trans (by decide)) criteria

end EFL13M32Pairs
