module
public import EFL13.M33Three.LeafPentObstruction
@[expose] public section
namespace EFL13M33Three.Outside.Regular.Leaf
open EFL13Geometry EFL13Completion EFLFan Finset Walk
variable {Q H R : Family} {L A : Line} {c : Line → C} {i : C}
namespace Pent
open EFLF3 EFL13M33Three.Outside.ShortPure Sharp DoubleStar
variable {x y z p : P} {U V W T D F : Line} {B S : Family} {f : Line → Line}

def matched (H R : Family) (f : Line → Line) :=
  Set.InjOn f ↑H ∧ ∀ T ∈ H, f T ∈ R ∧ Disjoint T (f T)

theorem hallFive (lin : Linear Q) (g : narrow Q x)
    (dx : degree Q x = 5) (b : (remStar Q x).card = 6)
    (no : ¬ ∃ F, Plane Q F ∧ x ∈ F) :
    ∃ f, matched (atPt (tri Q) x) (remStar Q x) f := by
  let L := atPt (tri Q) x
  let G := fun t : ↥L => options (remStar Q x) t.val
  have all (s : Finset ↥L) : s.card ≤ (s.biUnion G).card := by
    let S := s.map (Function.Embedding.subtype (· ∈ L))
    have sub : S ⊆ L := by
      intro U u
      obtain ⟨T,_,rfl⟩ := mem_map.mp u
      exact T.property
    have size : S.card = s.card := card_map _
    have eq : S.biUnion (options (remStar Q x)) = s.biUnion G := by ext U; simp [S,G]
    rw [← size,← eq]
    exact le_of_not_gt (fun h => no (obstruction lin g dx b sub h))
  obtain ⟨j,inj,hit⟩ := (Finset.all_card_le_biUnion_card_iff_exists_injective G).mp all
  let f := fun T => if u : T ∈ L then j ⟨T,u⟩ else ∅
  refine ⟨f,?_,?_⟩
  · intro U u V v e
    rw [show f U = j ⟨U,u⟩ from dite_eq_left u,show f V = j ⟨V,v⟩ from dite_eq_left v] at e
    exact congrArg Subtype.val (inj e)
  intro U u
  rw [show f U = j ⟨U,u⟩ from dite_eq_left u]
  exact mem_filter.mp (hit ⟨U,u⟩)

theorem paint (m : matched H R f) (b : R.card = 6) (cover : H ∪ R = tri Q) :
    ∃ c : Line → C, Paint (tri Q) c ∧ ∀ i, (zoneOf Q c i).card ≤ 6 := by
  obtain ⟨j⟩ := Function.Embedding.nonempty_of_card_le
    (show Fintype.card ↥R ≤ Fintype.card C by rw [Fintype.card_coe,Fintype.card_fin,b])
  let g := fun T => if T ∈ H then f T else T
  have range (T) (t : T ∈ tri Q) : g T ∈ R := by
    by_cases h : T ∈ H
    · simpa only [g,ite_eq_left h] using (m.2 T h).1
    rw [← cover] at t
    simpa only [g,ite_eq_right h] using (mem_union.mp t).resolve_left h
  let c : Line → C := fun T => if w : g T ∈ R then j ⟨g T,w⟩ else 0
  have same (U) (u : U ∈ tri Q) (V) (v : V ∈ tri Q) (e : c U = c V) : g U = g V := by
    rw [show c U = j ⟨g U,range U u⟩ from dite_eq_left (range U u),
        show c V = j ⟨g V,range V v⟩ from dite_eq_left (range V v)] at e
    exact congrArg Subtype.val (j.injective e)
  have both (U) (u : U ∈ H) (V) (v : V ∈ H) (e : g U = g V) : U = V :=
    m.1 u v (by simpa [g,u,v] using e)
  refine ⟨c,?_,?_⟩
  · intro U u V v ne hit e
    have eq := same _ u _ v e
    obtain ⟨p,hp⟩ := hit
    obtain ⟨a,d⟩ := mem_inter.mp hp
    by_cases l : U ∈ H <;> by_cases r : V ∈ H
    · exact ne (both _ l _ r eq)
    · have h : f U = V := by simpa [g,l,r] using eq
      exact disjoint_left.mp (m.2 U l).2 a (h.symm ▸ d)
    · have h : f V = U := by simpa [g,l,r] using eq.symm
      exact disjoint_left.mp (m.2 V r).2 d (h.symm ▸ a)
    exact ne (by simpa [g,l,r] using eq)
  intro i
  let D := (tri Q).filter fun U => c U = i
  have eq (U) (u : U ∈ D) (V) (v : V ∈ D) :=
    same _ (mem_filter.mp u).1 _ (mem_filter.mp v).1 ((mem_filter.mp u).2.trans (mem_filter.mp v).2.symm)
  have inside : (D ∩ H).card ≤ 1 := card_le_one.mpr (fun U u V v =>
    both _ (mem_inter.mp u).2 _ (mem_inter.mp v).2 (eq _ (mem_inter.mp u).1 _ (mem_inter.mp v).1))
  have outside : (D \ H).card ≤ 1 := by
    apply card_le_one.mpr
    intro U u V v
    simpa [g,(mem_sdiff.mp u).2,(mem_sdiff.mp v).2] using eq _ (mem_sdiff.mp u).1 _ (mem_sdiff.mp v).1
  have d2 : D.card ≤ 2 := by have := card_inter_add_card_sdiff D H; omega
  change (D.biUnion id).card ≤ 6
  apply (card_biUnion_le).trans
  have size (U) (u : U ∈ D) : (id U).card = 3 := (mem_filter.mp (mem_filter.mp u).1).2
  rw [sum_congr rfl size,sum_const,smul_eq_mul]
  omega

end Pent
end EFL13M33Three.Outside.Regular.Leaf
