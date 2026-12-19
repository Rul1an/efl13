module
public import EFL13.FisherGraph
public import EFL13.FisherColor
public import EFL13.Critical
@[expose] public section

namespace EFLFisherExtra
open Finset EFLFisher
variable {n : ℕ}

private theorem colorable_iff_critical (F : Family n) :
    Colorable F ↔ EFLCritical.Colorable F n := by
  constructor
  · rintro ⟨col,proper⟩
    let c (L : Line n) : ℕ := if h : L ∈ F then (col ⟨L,h⟩).val else 0
    refine ⟨c,fun L hL => ?_,?_⟩
    · simpa only [c,dite_eq_left hL] using (col ⟨L,hL⟩).isLt
    · rintro L hL M hM ne ⟨x,hx⟩ eq
      apply proper ⟨L,hL⟩ ⟨M,hM⟩ (fun e => ne (congrArg Subtype.val e))
        ⟨x,(mem_inter.mp hx).1,(mem_inter.mp hx).2⟩
      exact Fin.ext (by simpa only [c,dite_eq_left hL,dite_eq_left hM] using eq)
  · rintro ⟨c,bound,proper⟩
    refine ⟨fun L => ⟨c L.val,bound L.val L.property⟩,?_⟩
    rintro L M ne ⟨x,hxL,hxM⟩ eq
    exact proper _ L.property _ M.property (fun e => ne (Subtype.ext e))
      ⟨x,mem_inter.mpr ⟨hxL,hxM⟩⟩ (congrArg Fin.val eq)

private theorem three_savings {F : Family n} {a b c x y z : Line n}
    (ha : a ∈ F) (hb : b ∈ F) (hc : c ∈ F)
    (ab : a ≠ b) (ac : a ≠ c) (bc : b ≠ c)
    (retained : ({x,y,z} : Family n) ⊆ F \ {a,b,c})
    (ax : Disjoint a x) (by' : Disjoint b y) (cz : Disjoint c z)
    (xy : x = y → Disjoint a b) (xz : x = z → Disjoint a c) (yz : y = z → Disjoint b c)
    (budget : F.card ≤ n+3) : Colorable F := by
  let D : Family n := {a,b,c}
  let rep (L : Line n) := if L = a then x else if L = b then y else z
  have ra : rep a = x := by simp [rep]
  have rb : rep b = y := by simp [rep,ab.symm]
  have rc : rep c = z := by simp [rep,ac.symm,bc.symm]
  have names {L : Line n} (h : L ∈ D) : L = a ∨ L = b ∨ L = c := by simpa [D] using h
  apply color_of_groups F D rep (insert_subset ha (insert_subset hb (singleton_subset_iff.mpr hc)))
  · intro L hl
    rcases names hl with rfl | rfl | rfl
    · exact ra.symm ▸ (retained (by simp))
    · exact rb.symm ▸ (retained (by simp))
    · exact rc.symm ▸ (retained (by simp))
  · intro L hl M hm ne same
    rcases names hl with rfl | rfl | rfl <;> rcases names hm with rfl | rfl | rfl
    · exact (ne rfl).elim
    · exact xy (ra.symm.trans (same.trans rb))
    · exact xz (ra.symm.trans (same.trans rc))
    · exact (xy (ra.symm.trans (same.symm.trans rb))).symm
    · exact (ne rfl).elim
    · exact yz (rb.symm.trans (same.trans rc))
    · exact (xz (ra.symm.trans (same.symm.trans rc))).symm
    · exact (yz (rb.symm.trans (same.symm.trans rc))).symm
    · exact (ne rfl).elim
  · intro L hl
    rcases names hl with rfl | rfl | rfl
    · exact ra.symm ▸ ax
    · exact rb.symm ▸ by'
    · exact rc.symm ▸ cz
  · simpa [D,ab,ac,bc] using budget

private theorem matching_saves {F : Family n} (many : ThreeEdges F DisjEdge)
    (budget : F.card ≤ n+3) : Colorable F := by
  obtain ⟨a,x,b,y,c,z,nd,hs,ax,by',cz⟩ := many
  have ⟨ax',ab,ay,ac,az,xb,xy,xc,xz,by'',bc,bz,yc,yz,cz'⟩ :
      a ≠ x ∧ a ≠ b ∧ a ≠ y ∧ a ≠ c ∧ a ≠ z ∧ x ≠ b ∧ x ≠ y ∧ x ≠ c ∧ x ≠ z ∧
        b ≠ y ∧ b ≠ c ∧ b ≠ z ∧ y ≠ c ∧ y ≠ z ∧ c ≠ z := by
    simpa [List.nodup_cons,List.mem_cons,not_or,and_assoc] using nd
  have hA := hs (show a ∈ ({a,x,b,y,c,z} : Family n) by simp)
  have hB := hs (show b ∈ ({a,x,b,y,c,z} : Family n) by simp)
  have hC := hs (show c ∈ ({a,x,b,y,c,z} : Family n) by simp)
  have hX := hs (show x ∈ ({a,x,b,y,c,z} : Family n) by simp)
  have hY := hs (show y ∈ ({a,x,b,y,c,z} : Family n) by simp)
  have hZ := hs (show z ∈ ({a,x,b,y,c,z} : Family n) by simp)
  apply three_savings hA hB hC ab ac bc _ ax.2 by'.2 cz.2
    (fun h => (xy h).elim) (fun h => (xz h).elim) (fun h => (yz h).elim) budget
  intro L hL
  have h : L = x ∨ L = y ∨ L = z := by simpa using hL
  rcases h with rfl | rfl | rfl
  · exact mem_sdiff.mpr ⟨hX,by simp [ax'.symm,xb,xc]⟩
  · exact mem_sdiff.mpr ⟨hY,by simp [ay.symm,by''.symm,yc]⟩
  · exact mem_sdiff.mpr ⟨hZ,by simp [az.symm,bz.symm,cz'.symm]⟩

private theorem triangle_saves {F : Family n} (tri : TriangleEdge F DisjEdge)
    (budget : F.card ≤ n+3) : Colorable F := by
  obtain ⟨a,b,x,c,z,nd,hs,abEdge,ax,bx,cz⟩ := tri
  have ⟨ab,ax',ac,az,bx',bc,bz,xc,xz,cz'⟩ :
      a ≠ b ∧ a ≠ x ∧ a ≠ c ∧ a ≠ z ∧ b ≠ x ∧ b ≠ c ∧ b ≠ z ∧ x ≠ c ∧ x ≠ z ∧ c ≠ z := by
    simpa [List.nodup_cons,List.mem_cons,not_or,and_assoc] using nd
  have hA := hs (show a ∈ ({a,b,x,c,z} : Family n) by simp)
  have hB := hs (show b ∈ ({a,b,x,c,z} : Family n) by simp)
  have hC := hs (show c ∈ ({a,b,x,c,z} : Family n) by simp)
  have hX := hs (show x ∈ ({a,b,x,c,z} : Family n) by simp)
  have hZ := hs (show z ∈ ({a,b,x,c,z} : Family n) by simp)
  apply three_savings hA hB hC ab ac bc _ ax.2 bx.2 cz.2
    (fun _ => abEdge.2) (fun h => (xz h).elim) (fun h => (xz h).elim) budget
  intro L hL
  have h : L = x ∨ L = z := by simpa using hL
  rcases h with rfl | rfl
  · exact mem_sdiff.mpr ⟨hX,by simp [ax'.symm,bx'.symm,xc]⟩
  · exact mem_sdiff.mpr ⟨hZ,by simp [az.symm,bz.symm,cz'.symm]⟩

private theorem degree_two {H : Family n} (m : H.card = n+3)
    (critical : ∀ a ∈ H, n ≤ (EFLCritical.neighbors H a).card) : DegreeTwo H DisjEdge := by
  intro a ha b hb c hc d hd eab eac ead
  by_contra! h
  let D : Family n := {b,c,d}
  let N := EFLCritical.neighbors H a
  have dcard : D.card = 3 := by simp [D,h.1,h.2.1,h.2.2]
  have adj {L : Line n} (hL : L ∈ D) : L ∈ H ∧ DisjEdge a L := by
    have eq : L = b ∨ L = c ∨ L = d := by simpa [D] using hL
    rcases eq with rfl | rfl | rfl
    · exact ⟨hb,eab⟩
    · exact ⟨hc,eac⟩
    · exact ⟨hd,ead⟩
  have subD : D ⊆ H.erase a := fun L hL => mem_erase.mpr ⟨(adj hL).2.1.symm,(adj hL).1⟩
  have subN : N ⊆ H.erase a := filter_subset _ _
  have separate : Disjoint D N := by
    refine disjoint_left.mpr ?_
    intro L hL hN
    exact (not_disjoint_iff_nonempty_inter.mpr (mem_filter.mp hN).2) (adj hL).2.2
  have unionSub : D ∪ N ⊆ H.erase a := union_subset subD subN
  have le := card_le_card unionSub
  have nc : n ≤ N.card := critical a ha
  rw [card_union_of_disjoint separate,card_erase_of_mem ha] at le
  omega

/-- All orders, including zero, and no completion assumption. -/
theorem color_add_three (F : Family n) (size : ∀ L ∈ F, 2 ≤ L.card)
    (lin : Linear F) (bound : F.card ≤ n+3) : Colorable F := by
  classical
  by_contra bad
  obtain ⟨H,sub,badH,_,critical⟩ := EFLCritical.critical_core F
    (fun good => bad ((colorable_iff_critical F).mpr good))
  have noColor : ¬ Colorable H := fun good => badH ((colorable_iff_critical H).mp good)
  have sizeH : ∀ L ∈ H, 2 ≤ L.card := fun L hL => size L (sub hL)
  have linH : Linear H := fun L hL M hM ne => lin L (sub hL) M (sub hM) ne
  have upper := (card_le_card sub).trans bound
  have exactCard : H.card = n+3 := by
    by_contra h
    exact noColor (color_add_two H sizeH linH (by omega))
  have degree := degree_two exactCard critical
  have sym : ∀ ⦃a b : Line n⦄, DisjEdge a b → DisjEdge b a := by
    intro a b e
    exact ⟨e.1.symm,e.2.symm⟩
  have irr : ∀ a : Line n, ¬ DisjEdge a a := fun _ e => e.1 rfl
  obtain ⟨D,dsub,small,few⟩ := small_core sym irr degree
    (fun e => noColor (matching_saves e upper)) (fun e => noColor (triangle_saves e upper))
  have linGram : EFLResearch.LinearOn (H \ D) := by
    intro L hL M hM ne x y xL xM yL yM
    exact card_le_one.mp (linH L (mem_sdiff.mp hL).1 M (mem_sdiff.mp hM).1 ne) x
      (mem_inter.mpr ⟨xL,xM⟩) y (mem_inter.mpr ⟨yL,yM⟩)
  have gramBound := (gram_at_most_one (H \ D) linGram
    (fun L hL => sizeH L (mem_sdiff.mp hL).1) few).2
  have cardRest : (H \ D).card ≤ n := by simpa using gramBound
  have split := card_sdiff_add_card_eq_card dsub
  omega

end EFLFisherExtra
