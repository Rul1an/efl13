module
public import EFL13.M33Three.ReciprocalTwoBatchEdges39
@[expose] public section
namespace EFL13M33Three.QuadNine.Mono39
open Finset LL Stripe3 EFLOuter
open EFL13Geometry (Family)

abbrev TipPair := Fin 9 × Fin 9
def tipPair (p : TipPair) : LL.Line := {nineEmb p.1,nineEmb p.2}
def tipCode (p : TipPair) : ℕ := 2 ^ p.1.val + 2 ^ p.2.val

theorem fastEdges {T : Family} {t : Rep} {E : List ℕ}
    (ls : Listed T t) (tr : ∀ M ∈ T, M.card = 3)
    (computed : edges t = t ++ E)
    (P : List TipPair) (eq : P.map tipCode = E)
    (diff : P.all (fun z => z.1 != z.2 && allowed t (tipCode z)) = true) :
    (Pairs39 T).image mask = E.toFinset := by
  have ok (p) (hp : p ∈ P) : (p.1 != p.2) = true ∧ allowed t (tipCode p) = true := by
    have r := List.all_eq_true.mp diff p hp
    rw [Bool.and_eq_true] at r
    exact r
  have ne (p) (hp : p ∈ P) : nineEmb p.1 ≠ nineEmb p.2 :=
    fun h => bne_iff_ne.mp (ok p hp).1 (nineEmb.injective h)
  have code (p) (hp : p ∈ P) : mask (tipPair p) = tipCode p := by
    rw [tipPair,mask,sum_insert (by simpa only [mem_singleton] using ne p hp),sum_singleton]
    rfl
  apply certifiedEdges ls tr (by rw [computed]; simp) (P.map tipPair)
  · rw [List.map_map,← eq]
    exact List.map_congr_left (fun p hp => code p hp)
  intro e he
  obtain ⟨p,hp,rfl⟩ := List.mem_map.mp he
  refine ⟨card_pair (ne p hp),?_,?_⟩
  · exact insert_subset (mem_map_of_mem _ (mem_univ _))
      (singleton_subset_iff.mpr (mem_map_of_mem _ (mem_univ _)))
  intro N n sub
  have mem : mask N ∈ t := by
    apply List.mem_toFinset.mp
    rw [← ls]
    exact mem_image_of_mem mask n
  apply bne_iff_ne.mp (List.all_eq_true.mp (ok p hp).2 _ mem)
  rw [← code p hp]
  apply Nat.eq_of_testBit_eq
  intro i
  rw [Nat.testBit_and]
  by_cases X : (mask (tipPair p)).testBit i = true
  · obtain ⟨x,hx,rfl⟩ := mem_map.mp ((testBit_mask _ _).mp X)
    have hh := (testBit_mask N (Fin.valEmbedding x)).mpr (mem_map_of_mem _ (sub hx))
    rw [hh,Bool.and_true]
  simp [Bool.eq_false_iff.mpr X]

theorem checkJoin (X X' Y : List Tag39) (a : check39 X Y = true)
    (b : check39 X' Y = true) : check39 (X ++ X') Y = true := by
  rw [check39,List.all_append,Bool.and_eq_true]
  exact ⟨a,b⟩

theorem rejectJoin (X X' Y : List Tag39) (a : reject39 X Y = true)
    (b : reject39 X' Y = true) : reject39 (X ++ X') Y = true := by
  rw [reject39,List.all_append,Bool.and_eq_true]
  exact ⟨a,b⟩

end EFL13M33Three.QuadNine.Mono39
