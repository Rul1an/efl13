module
public import EFL13.M32.HubGeometry
@[expose] public section

namespace EFL13M34Double
open Finset EFL13Geometry EFLThreeFivesM25 EFL13M32Pairs

def leaves (G : Family) (a b : Fin 13) : Line := (around G a).erase b
def detached (G : Family) (a b : Fin 13) : Family := G.filter (fun L => a ∉ L ∧ b ∉ L)

theorem mem_leaves {G : Family} {a b x : Fin 13} :
    x ∈ leaves G a b ↔ x ≠ a ∧ x ≠ b ∧ ({a,x} : Line) ∈ G := by
  simp [leaves,around,and_left_comm]

theorem pair_places {L : Line} (two : L.card = 2) {x : Fin 13} (hx : x ∈ L) :
    ∃ y, y ≠ x ∧ L = {x,y} := by
  obtain ⟨y,hy⟩ := card_eq_one.mp (show (L.erase x).card = 1 by rw [card_erase_of_mem hx,two])
  have hy' : y ∈ L.erase x := hy ▸ mem_singleton_self y
  exact ⟨y,ne_of_mem_erase hy',by rw [← insert_erase hx,hy]⟩

private theorem intersection_incident {G : Family} (gp : PairGraph G) {a b : Fin 13} (ab : a ≠ b) :
    incident G a ∩ incident G b = G.filter (· = ({a,b} : Line)) := by
  ext L
  simp only [incident,mem_inter,mem_filter]
  constructor
  · rintro ⟨⟨lg,al⟩,_,bl⟩
    exact ⟨lg,EFLLeeg15.eq_pair_of_card (gp L lg) ab al bl⟩
  · rintro ⟨lg,rfl⟩
    simp [lg]

theorem hub_counts {G : Family} (gp : PairGraph G) (twelve : G.card = 12)
    {a b : Fin 13} (ab : a ≠ b) (da : deg G a = 6) (db : deg G b = 6) :
    let k := if ({a,b} : Line) ∈ G then 1 else 0
    (leaves G a b).card = 6-k ∧ (leaves G b a).card = 6-k ∧ (detached G a b).card = k := by
  classical
  have part : detached G a b = G \ (incident G a ∪ incident G b) := by
    ext L
    simp only [detached,incident,mem_filter,mem_sdiff,mem_union,not_or]
    tauto
  have cup := card_union_add_card_inter (incident G a) (incident G b)
  rw [intersection_incident gp ab] at cup
  have hsub : incident G a ∪ incident G b ⊆ G :=
    union_subset (filter_subset _ _) (filter_subset _ _)
  have cut := card_sdiff_of_subset hsub
  change _ = _ at cut
  rw [← part,twelve] at cut
  change (incident G a).card = 6 at da
  change (incident G b).card = 6 at db
  rw [da,db] at cup
  have ca := card_around gp a
  have cb := card_around gp b
  rw [show deg G a = 6 from da] at ca
  rw [show deg G b = 6 from db] at cb
  have cnt (S : Line) (z : Fin 13) :
      (S.erase z).card = S.card - (if z ∈ S then 1 else 0) := by
    by_cases hz : z ∈ S
    · simp [hz,card_erase_of_mem]
    · simp [hz,erase_eq_of_notMem]
  have fa : b ∈ around G a ↔ ({a,b} : Line) ∈ G := by simp [around,ab.symm]
  have fb : a ∈ around G b ↔ ({a,b} : Line) ∈ G := by simp [around,ab,pair_comm]
  change ((around G a).erase b).card = _ ∧ ((around G b).erase a).card = _ ∧ _
  simp only [cnt,ca,cb,fa,fb]
  refine ⟨trivial,trivial,?_⟩
  by_cases h : ({a,b} : Line) ∈ G
  · have eq : G.filter (· = ({a,b} : Line)) = {{a,b}} := by
      ext L
      simp only [mem_filter,mem_singleton]
      exact ⟨And.right,fun e => ⟨e.symm ▸ h,e⟩⟩
    rw [eq,card_singleton] at cup
    simp only [h,ite_true]
    omega
  · have eq : G.filter (· = ({a,b} : Line)) = ∅ := by
      ext L
      simp only [mem_filter,notMem_empty,iff_false]
      rintro ⟨lg,rfl⟩
      exact h lg
    rw [eq,card_empty] at cup
    simp only [h,ite_false]
    omega

theorem leaf_degree_formula {G : Family} (gp : PairGraph G) {a b z : Fin 13}
    (ab : a ≠ b) (za : z ≠ a) (zb : z ≠ b) :
    deg G z = (if z ∈ leaves G a b then 1 else 0) + (if z ∈ leaves G b a then 1 else 0) +
      deg (detached G a b) z := by
  classical
  let S := around G z
  have eq : around (detached G a b) z = (S.erase a).erase b := by
    ext x
    simp only [around,detached,mem_filter,mem_univ,true_and,mem_erase,mem_insert,mem_singleton,
      not_or,S]
    tauto
  have pg : PairGraph (detached G a b) := fun L h => gp L (mem_filter.mp h).1
  have cs := card_around gp z
  have cd := card_around pg z
  rw [eq] at cd
  have ia : a ∈ S ↔ z ∈ leaves G a b := by simp [S,around,mem_leaves,za,za.symm,zb,pair_comm]
  have ib : b ∈ S.erase a ↔ z ∈ leaves G b a := by
    simp [S,around,mem_leaves,za,zb,zb.symm,ab.symm,pair_comm]
  have cnt (A : Line) (w : Fin 13) :
      (A.erase w).card = A.card - (if w ∈ A then 1 else 0) := by
    by_cases h : w ∈ A
    · simp [h,card_erase_of_mem]
    · simp [h,erase_eq_of_notMem]
  have belowA : (if a ∈ S then 1 else 0) ≤ S.card := by
    split_ifs with h
    · exact card_pos.mpr ⟨a,h⟩
    · omega
  have belowB : (if b ∈ S.erase a then 1 else 0) ≤ (S.erase a).card := by
    split_ifs with h
    · exact card_pos.mpr ⟨b,h⟩
    · omega
  change S.card = _ at cs
  simp only [cnt,ia,ib] at cd
  simp only [ia] at belowA
  simp only [cnt,ib,ia] at belowB
  omega

theorem two_geometry {G : Family} (gp : PairGraph G) (twelve : G.card = 12)
    (even : ∀ z, deg G z % 2 = 0)
    {a b : Fin 13} (ab : a ≠ b) (da : deg G a = 6) (db : deg G b = 6) :
    (∀ z, z ≠ a → z ≠ b → deg G z ≤ 2) ∧
    (({a,b} : Line) ∈ G → (leaves G a b ∩ leaves G b a).card ≤ 4) := by
  classical
  obtain ⟨ca,cb,cr⟩ := hub_counts gp twelve ab da db
  have r1 : (detached G a b).card ≤ 1 := by split_ifs at cr <;> omega
  refine ⟨?_,?_⟩
  · intro z za zb
    have d := leaf_degree_formula gp ab za zb
    have h : deg (detached G a b) z ≤ 1 := (card_le_card (filter_subset _ _)).trans r1
    have p := even z
    split_ifs at d <;> omega
  · intro edge
    simp only [edge,ite_true] at ca cb cr
    by_contra! h
    have leA : (leaves G a b ∩ leaves G b a).card ≤ (leaves G a b).card :=
      card_le_card inter_subset_left
    have leB : (leaves G a b ∩ leaves G b a).card ≤ (leaves G b a).card :=
      card_le_card inter_subset_right
    have eA := eq_of_subset_of_card_le inter_subset_left (show (leaves G a b).card ≤
      (leaves G a b ∩ leaves G b a).card by omega)
    have eB := eq_of_subset_of_card_le inter_subset_right (show (leaves G b a).card ≤
      (leaves G a b ∩ leaves G b a).card by omega)
    have e := eA.symm.trans eB
    obtain ⟨R,rr⟩ := card_eq_one.mp cr
    have rg : R ∈ detached G a b := rr ▸ mem_singleton_self R
    obtain ⟨rG,ra,rb⟩ := mem_filter.mp rg
    obtain ⟨z,zr⟩ := card_pos.mp (show 0 < R.card by rw [gp R rG]; decide)
    have d := leaf_degree_formula gp ab (fun eq => ra (eq ▸ zr)) (fun eq => rb (eq ▸ zr))
    have r : deg (detached G a b) z = 1 := by
      have inc : incident (detached G a b) z = {R} := by rw [rr]; exact filter_true_of_mem (by simpa)
      rw [deg,inc,card_singleton]
    rw [e,r] at d
    have p := even z
    split_ifs at d <;> omega

end EFL13M34Double
