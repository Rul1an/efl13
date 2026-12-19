module
public import EFL13.M34Low.Relabel
public import Mathlib.Data.Fin.VecNotation
@[expose] public section

namespace EFLM34Low
open Finset

theorem high4_spec (x : Fin 8) : x ∈ high4 ↔ x.val < 4 :=
  (by decide : ∀ i : Fin 8, i ∈ high4 ↔ i.val < 4) x

theorem low4_spec : low4 = otherSide high4 := by decide

private def lowPerms : List (Fin 8 → Fin 8) :=
  [![0,1,2,3,4,5,6,7],
    ![0,1,2,3,4,5,7,6],
    ![0,1,2,3,4,6,5,7],
    ![0,1,2,3,4,6,7,5],
    ![0,1,2,3,4,7,5,6],
    ![0,1,2,3,4,7,6,5],
    ![0,1,2,3,5,4,6,7],
    ![0,1,2,3,5,4,7,6],
    ![0,1,2,3,5,6,4,7],
    ![0,1,2,3,5,6,7,4],
    ![0,1,2,3,5,7,4,6],
    ![0,1,2,3,5,7,6,4],
    ![0,1,2,3,6,4,5,7],
    ![0,1,2,3,6,4,7,5],
    ![0,1,2,3,6,5,4,7],
    ![0,1,2,3,6,5,7,4],
    ![0,1,2,3,6,7,4,5],
    ![0,1,2,3,6,7,5,4],
    ![0,1,2,3,7,4,5,6],
    ![0,1,2,3,7,4,6,5],
    ![0,1,2,3,7,5,4,6],
    ![0,1,2,3,7,5,6,4],
    ![0,1,2,3,7,6,4,5],
    ![0,1,2,3,7,6,5,4]]
private def highPerms : List (Fin 8 → Fin 8) :=
  [![0,1,2,3,4,5,6,7],
    ![0,1,3,2,4,5,6,7],
    ![0,2,1,3,4,5,6,7],
    ![0,2,3,1,4,5,6,7],
    ![0,3,1,2,4,5,6,7],
    ![0,3,2,1,4,5,6,7],
    ![1,0,2,3,4,5,6,7],
    ![1,0,3,2,4,5,6,7],
    ![1,2,0,3,4,5,6,7],
    ![1,2,3,0,4,5,6,7],
    ![1,3,0,2,4,5,6,7],
    ![1,3,2,0,4,5,6,7],
    ![2,0,1,3,4,5,6,7],
    ![2,0,3,1,4,5,6,7],
    ![2,1,0,3,4,5,6,7],
    ![2,1,3,0,4,5,6,7],
    ![2,3,0,1,4,5,6,7],
    ![2,3,1,0,4,5,6,7],
    ![3,0,1,2,4,5,6,7],
    ![3,0,2,1,4,5,6,7],
    ![3,1,0,2,4,5,6,7],
    ![3,1,2,0,4,5,6,7],
    ![3,2,0,1,4,5,6,7],
    ![3,2,1,0,4,5,6,7]]

private def labelsOK (f : Fin 8 → Fin 8) : Prop :=
  Function.Injective f ∧ ∀ x, f x ∈ high4 ↔ x ∈ high4

private instance (f : Fin 8 → Fin 8) : Decidable (labelsOK f) := by
  unfold labelsOK Function.Injective
  infer_instance

private def lowChoice (L : Graph4) : Prop :=
  L.card ≤ 2 → ∃ f ∈ lowPerms, labelsOK f ∧ L.image (fun M => M.image f) ∈ lowTypes4
private instance (L : Graph4) : Decidable (lowChoice L) := by unfold lowChoice; infer_instance

def first4 (k : ℕ) : Finset (Fin 8) := (univ : Finset (Fin 8)).filter (fun x => x.val < k)

private def highChoice (A : Finset (Fin 8)) : Prop :=
  A.card ≤ 2 → ∃ f ∈ highPerms, labelsOK f ∧ (∀ x ∈ low4, f x = x) ∧ A.image f = first4 A.card
private instance (A : Finset (Fin 8)) : Decidable (highChoice A) := by unfold highChoice; infer_instance

set_option maxHeartbeats 1500000 in
set_option maxRecDepth 8192 in
private theorem choose_low :
    ∀ L : ↥((low4.powersetCard 2).powerset), lowChoice L.val := by decide +kernel

set_option maxHeartbeats 1500000 in
set_option maxRecDepth 8192 in
private theorem choose_high :
    ∀ A : ↥high4.powerset, highChoice A.val := by decide +kernel

theorem selected_low_perm (L : Graph4) (sub : L ⊆ low4.powersetCard 2) (small : L.card ≤ 2) :
    ∃ e : Equiv.Perm (Fin 8), (∀ x, e x ∈ high4 ↔ x ∈ high4) ∧ relabel e L ∈ lowTypes4 := by
  obtain ⟨f,_,⟨inj,high⟩,map⟩ := choose_low ⟨L,mem_powerset.mpr sub⟩ small
  let e := Equiv.ofBijective f ⟨inj,(Finite.injective_iff_surjective.mp inj)⟩
  refine ⟨e,high,?_⟩
  have q : (fun L : Finset (Fin 8) => L.map e.toEmbedding) = fun M => M.image f := by
    funext M
    rw [map_eq_image]
    rfl
  change L.image (fun M => M.map e.toEmbedding) ∈ lowTypes4
  rwa [q]

theorem selected_high_perm (A : Finset (Fin 8)) (sub : A ⊆ high4) (small : A.card ≤ 2) :
    ∃ e : Equiv.Perm (Fin 8), (∀ x, e x ∈ high4 ↔ x ∈ high4) ∧
      (∀ x ∈ low4, e x = x) ∧ A.map e.toEmbedding = first4 A.card := by
  obtain ⟨f,_,⟨inj,h⟩,low,map⟩ := choose_high ⟨A,mem_powerset.mpr sub⟩ small
  let e := Equiv.ofBijective f ⟨inj,(Finite.injective_iff_surjective.mp inj)⟩
  refine ⟨e,h,low,?_⟩
  rw [map_eq_image]
  change A.image f = _
  exact map

private theorem fixed_side (e : Equiv.Perm (Fin 8)) (h : ∀ x, e x ∈ high4 ↔ x ∈ high4) :
    high4.map e.toEmbedding = high4 ∧ low4.map e.toEmbedding = low4 := by
  constructor
  · ext x
    obtain ⟨y,rfl⟩ := e.surjective x
    simpa using (h y).symm
  · ext x
    obtain ⟨y,rfl⟩ := e.surjective x
    simp [low4_spec,otherSide,h]

private theorem preserve_degrees (e : Equiv.Perm (Fin 8)) (h : ∀ x, e x ∈ high4 ↔ x ∈ high4)
    {G : Graph4} (d : degrees4 G) : degrees4 (relabel e G) := by
  intro x
  obtain ⟨y,rfl⟩ := e.surjective x
  rw [relabel_degree,d y]
  have hh := h y
  rw [high4_spec,high4_spec] at hh
  simp [hh]

/-- Normalize the low edges and the neighbors of the first low vertex, then
transfer any normalized reserve certificate back. -/
theorem normalized_via (G : Graph4) (sub : G ⊆ allEdges 8) (card : G.card = 12)
    (d : degrees4 G)
    (classify : ∀ J : Graph4, J ⊆ allEdges 8 → J.card = 12 → degrees4 J →
      inside J low4 ∈ lowTypes4 → links J high4 4 = first4 (links J high4 4).card →
        ∃ R S X, valid4 J R S X) :
    ∃ R S X, valid4 G R S X := by
  have count := internal_count sub high4 (by
    intro x hx
    have low : ¬ x.val < 4 := fun e => (mem_sdiff.mp hx).2 ((high4_spec x).mpr e)
    simpa [low] using d x)
  rw [← low4_spec,card] at count
  have lowC : low4.card = 4 := by decide
  rw [lowC] at count
  have highU := (card_le_card (inside_sub sub high4)).trans (by decide : (high4.powersetCard 2).card ≤ 6)
  have lowU : (inside G low4).card ≤ 2 := by omega
  obtain ⟨e,he,low⟩ := selected_low_perm _ (inside_sub sub low4) lowU
  have sides := fixed_side e he
  let H := relabel e G
  have hs : H ⊆ allEdges 8 := relabel_support e sub
  have hd : degrees4 H := preserve_degrees e he d
  have hL : inside H low4 ∈ lowTypes4 := by
    change inside (relabel e G) low4 ∈ lowTypes4
    rwa [← sides.2,relabel_inside]
  let A := links H high4 4
  have atMost : A.card ≤ 2 := by
    have hel := low_degree hs high4 (x := 4) (by decide)
    have de : (incidentOn H (4 : Fin 8)).card = 2 := hd 4
    change _ = A.card + _ at hel
    omega
  obtain ⟨f,hf,fixA,mapA⟩ := selected_high_perm A (filter_subset _ _) atMost
  have sidesF := fixed_side f hf
  let J := relabel f H
  have jsub : J ⊆ allEdges 8 := relabel_support f hs
  have jc : J.card = 12 := by rw [relabel_card,relabel_card,card]
  have jd := preserve_degrees f hf hd
  have jL : inside J low4 ∈ lowTypes4 := by
    have identity (P : Graph4) (p : P ⊆ low4.powersetCard 2) : relabel f P = P := by
      have fixSet (L : Finset (Fin 8)) (l : L ∈ P) : L.map f.toEmbedding = L := by
        have subL := (mem_powersetCard.mp (p l)).1
        ext x
        constructor
        · intro hx
          obtain ⟨z,zl,e⟩ := mem_map.mp hx
          have eq : f z = x := e
          rw [fixA z (subL zl)] at eq
          exact eq ▸ zl
        · intro hx
          exact mem_map.mpr ⟨x,hx,fixA x (subL hx)⟩
      change P.image (fun L => L.map f.toEmbedding) = P
      calc
        _ = P.image id := image_congr (fun L l => fixSet L l)
        _ = _ := image_id
    change inside (relabel f H) low4 ∈ lowTypes4
    rw [← sidesF.2,relabel_inside,identity _ (inside_sub hs low4)]
    exact hL
  have jA : links J high4 4 = first4 (links J high4 4).card := by
    have f4 : f (4 : Fin 8) = 4 := fixA 4 (by decide)
    have lig := relabel_links f H high4 4
    rw [sidesF.1,f4] at lig
    change links J high4 4 = A.map f.toEmbedding at lig
    rw [lig,card_map,mapA]
  obtain ⟨R,S,X,v⟩ := classify J jsub jc jd jL jA
  have vh := valid4_backward f sidesF.2 v
  have vg := valid4_backward e sides.2 vh
  exact ⟨_,_,_,vg⟩

end EFLM34Low
