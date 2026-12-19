module
public import EFL13.M33Three.TriFiveNorm
public import EFL13.M33Three.Tri345Sides
@[expose] public section
namespace EFL13M33Three.TriFive
open Tri345
open NineSplit
open EFL13Geometry EFL13Completion Finset BKW
open EFL13RankSixCatalogue EFL13M33Stars Outside Seven

variable {Q : Family} {T : Line} {a b c : Fin 13} {σ : Equiv.Perm (Fin 13)}
    {s : List Nat} {d : Deck}


theorem rep8 (lin : Linear Q) (sz : ∀ L ∈ Q, 2 ≤ L.card)
    (cap : ∀ L ∈ Q, L.card ≤ 3) (ab : a ≠ b) (ac : a ≠ c)
    (eq : T = {a,b,c}) (ht : T ∈ tri Q)
    (fix : Fix σ a b c) (move : permFamily σ (fixed9 Q T a) = decoded s)
    (first : (d.take 8).map Prod.fst = s) (fill : fillOK s (d.drop 1) = true) :
    ∀ L ∈ core Q T, Rep d (project σ b c L) := by
  intro L hl
  by_cases h : L ∈ fixed9 Q T a
  · have avoid := (fixed_info lin eq ht h).2
    have same : cutPair b c L = L := by
      apply Subset.antisymm sdiff_subset
      intro x hx
      refine mem_sdiff.mpr ⟨hx,?_⟩
      simp only [mem_insert,mem_singleton]
      rintro (rfl|rfl)
      · exact avoid _ (by simp [eq]) ab.symm hx
      exact avoid _ (by simp [eq]) ac.symm hx
    have present : L.map σ.toEmbedding ∈ decoded s := by
      rw [← move]; exact mem_image_of_mem _ h
    obtain ⟨m,hm,ex⟩ := mem_image.mp present
    have hs := List.mem_toFinset.mp hm
    rw [← first] at hs
    obtain ⟨r,hr,rfl⟩ := List.mem_map.mp hs
    exact ⟨r,List.mem_of_mem_take hr,by rw [project,same]; exact ex⟩
  obtain ⟨r,hr,ex,_⟩ := tail7 lin sz cap eq ht fix move fill hl h
  exact ⟨r,List.mem_of_mem_drop hr,ex⟩



def InTail (H : Family) (X : Line → Line) (d : Deck) :=
  ∀ L ∈ H, pickCol d (X L) ∈ d.drop 8

theorem pack8 (lin : Linear Q) (sz : ∀ L ∈ Q, 2 ≤ L.card)
    (cap : ∀ L ∈ Q, L.card ≤ 3) (ab : a ≠ b) (ac : a ≠ c)
    (eq : T = {a,b,c}) (ht : T ∈ tri Q)
    (fix : Fix σ a b c) (move : permFamily σ (fixed9 Q T a) = decoded s)
    (fill : fillOK s (d.drop 1) = true)
    (pin : ((d.drop 6).take 2).all (fun r => r.1.testBit 10) = true)
    (x : Fin 13) (side : x ∈ ({b,c} : Line)) :
    (through (core Q T) x).card + 1 = degree Q x ∧
    Pack (through (core Q T) x) (project σ b c) d ∧
    InTail (through (core Q T) x) (project σ b c) d := by
  have one : ((d.drop 6).take 1).all (fun r => r.1.testBit 10) = true := by
    have e : ((d.drop 6).take 2).take 1 = (d.drop 6).take 1 := by rw [List.take_take]; rfl
    rw [← e]
    exact List.all_eq_true.mpr (fun _ h => List.all_eq_true.mp pin _ (List.mem_of_mem_take h))
  obtain ⟨size,p⟩ := pack7 lin sz cap ab ac eq ht fix move fill one x side
  refine ⟨size,p,?_⟩
  intro L hl
  obtain ⟨l,xl⟩ := mem_filter.mp hl
  have xt : x ∈ T := by rw [eq]; exact mem_insert_of_mem side
  have xa : x ≠ a := by
    simp only [mem_insert,mem_singleton] at side
    grind
  have no : L ∉ fixed9 Q T a := fun h => (fixed_info lin eq ht h).2 x xt xa xl
  have e := tail_spec (tail7 lin sz cap eq ht fix move fill l no)
  have h := e.1
  rw [← List.take_append_drop 2 (d.drop 6)] at h
  rcases List.mem_append.mp h with bad|ok
  · have bit := List.all_eq_true.mp pin _ bad
    have ha : σ a ∈ line (pickCol d (project σ b c L)).1 := mem_line.mpr (by rw [fix.1];exact bit)
    rw [e.2.1] at ha
    exact False.elim (disjoint_left.mp (remainder_pair lin sz cap eq ht l no).2
      ((mem_map' σ.toEmbedding).mp ha) (by simp [eq]))
  rw [List.drop_drop] at ok
  exact ok
end EFL13M33Three.TriFive
