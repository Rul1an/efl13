module
public import EFL13.M32Low.Result
public import EFL13.M32.HubGeometry
public import EFL13.EvenPairDegrees
public import EFL13.TriplePalette
@[expose] public section

namespace EFLMixedPairs
open Finset EFL13Geometry EFLThreeFivesM25 EFLM32Low
open EFLM26OneQuad (to_completion)
def pairs (Q : Family) : Family := Q.filter (·.card = 2)
def bulk (Q : Family) : Family := Q.filter (3 ≤ ·.card)

theorem local_budget {Q : Family} (g : EFLLeeg15.Lineair Q) (x : Fin 13) :
    deg (pairs Q) x + 2 * deg (bulk Q) x ≤ 12 := by
  let row := incident Q x
  have raw := EFLLeeg15.graadL g x
  change (∑ L ∈ row, (L.card - 1)) = 12 at raw
  have bound (L) (l : L ∈ row) : (if L.card = 2 then 1 else 0) +
      (if 3 ≤ L.card then 2 else 0) ≤ L.card - 1 := by
    have low := g.size L (mem_filter.mp l).1
    split <;> split <;> omega
  have b := sum_le_sum bound
  rw [sum_add_distrib,← sum_filter,← sum_filter,raw] at b
  have one : row.filter (·.card = 2) = incident (pairs Q) x := by simp [row,incident,pairs,filter_filter,and_comm]
  have two : row.filter (3 ≤ ·.card) = incident (bulk Q) x := by simp [row,incident,bulk,filter_filter,and_comm]
  simpa only [one,two,sum_const,nsmul_eq_mul,Nat.cast_id,mul_one,Nat.mul_comm 2,deg] using b

private theorem degrees_split_upper {Q H : Family} (g : EFLLeeg15.Lineair Q)
    (sub : H ⊆ Q) (x : Fin 13) :
    deg H x ≤ deg (pairs Q) x + deg (bulk Q) x := by
  have inc : incident H x ⊆ incident (pairs Q) x ∪ incident (bulk Q) x := by
    intro L l
    obtain ⟨hl,xl⟩ := mem_filter.mp l
    have q := sub hl
    have lo := g.size L q
    by_cases h : L.card = 2
    · exact mem_union_left _ (mem_filter.mpr ⟨mem_filter.mpr ⟨q,h⟩,xl⟩)
    · exact mem_union_right _ (mem_filter.mpr ⟨mem_filter.mpr ⟨q,by omega⟩,xl⟩)
  exact (card_le_card inc).trans (card_union_le _ _)


theorem from_bulk (Q : Family) (g : EFLLeeg15.Lineair Q)
    (colored : EFLCritical.Colorable (bulk Q) 13)
    (degree : ∀ x : Fin 13, deg (pairs Q) x ≤ 4)
    (outside : ∀ x ∉ hubs (pairs Q), deg (pairs Q) x ≤ 2)
    (fewHubs : (hubs (pairs Q)).card ≤ 3) :
    EFL13Completion.Colorable Q := by
  classical
  let P := pairs Q
  let T := bulk Q
  let B := hubs P
  have local_eq (x : Fin 13) : deg P x + 2 * deg T x ≤ 12 := local_budget g x
  have lowerHub (x : Fin 13) (hx : x ∈ B) : deg T x ≤ 4 := by
    have p4 := mem_hubs.mp hx
    have := local_eq x
    omega
  have notHub (x : Fin 13) (hx : x ∉ B) : deg P x ≤ 2 := outside x hx
  have b3 : B.card ≤ 3 := fewHubs
  obtain ⟨raw,bounded,triangle_proper⟩ := colored
  let c (L : Line) : Fin 13 := if h : L ∈ T then ⟨raw L,bounded L h⟩ else 0
  have tc {L : Line} (l : L ∈ T) : (c L).val = raw L := by simp [c,l]
  have tripProper (L : Line) (l : L ∈ T) (M : Line) (m : M ∈ T)
      (ne : L ≠ M) (hit : (L ∩ M).Nonempty) : c L ≠ c M := by
    intro e
    have ev := congrArg Fin.val e
    rw [tc l,tc m] at ev
    exact triangle_proper L l M m ne hit ev
  apply to_completion
  by_contra bad
  obtain ⟨H,sub,badH,_,crit⟩ := EFLCritical.critical_core Q bad
  let G := pairs H
  have gp : PairGraph G := fun _ l => (mem_filter.mp l).2
  have gpSub : G ⊆ P := filter_subset_filter _ sub
  have mono_deg (x : Fin 13) : deg G x ≤ deg P x :=
    card_le_card (filter_subset_filter _ gpSub)
  have every (L : Line) (l : L ∈ G) : (L ∩ B).Nonempty := by
    obtain ⟨x,y,ne,rfl⟩ := card_eq_two.mp (gp L l)
    by_contra none
    have nx : x ∉ B := fun hx => none ⟨x,mem_inter.mpr ⟨by simp,hx⟩⟩
    have ny : y ∉ B := fun hy => none ⟨y,mem_inter.mpr ⟨by simp,hy⟩⟩
    have vx := notHub x nx
    have vy := notHub y ny
    have ex := local_eq x
    have ey := local_eq y
    have bx := degrees_split_upper g sub x
    have byy := degrees_split_upper g sub y
    change deg H x ≤ deg P x + deg T x at bx
    change deg H y ≤ deg P y + deg T y at byy
    have hm := (mem_filter.mp l).1
    have bd := EFL13M32Pairs.pair_neighbors (H := H) hm
    have hi := crit _ hm
    omega
  let used (L : Line) := (L.biUnion (incident T)).image c
  let Λ (L : Line) : Finset (Fin 13) := univ \ used L
  have avail {x y : Fin 13} (ne : x ≠ y) :
      13 ≤ (Λ {x,y}).card + deg T x + deg T y := by
    have usedCap : (used {x,y}).card ≤ deg T x + deg T y := by
      have count := card_biUnion_le (s := ({x,y} : Line)) (t := incident T)
      rw [sum_insert (by simpa using ne),sum_singleton] at count
      exact card_image_le.trans count
    have gap := le_card_sdiff (used {x,y}) (univ : Finset (Fin 13))
    rw [card_univ,Fintype.card_fin] at gap
    change 13 - (used {x,y}).card ≤ (Λ {x,y}).card at gap
    omega
  have aList (L : Line) (l : L ∈ internal G B) : 3 ≤ (Λ L).card := by
    obtain ⟨Gmem,within⟩ := mem_filter.mp l
    obtain ⟨x,y,ne,rfl⟩ := card_eq_two.mp (gp L Gmem)
    have hx := lowerHub x (within (by simp))
    have hy := lowerHub y (within (by simp))
    have a := avail ne
    omega
  have cList (x y : Fin 13) (hx : x ∈ B) (hy : y ∉ B) (hg : ({x,y} : Line) ∈ G) :
      4 ≤ (Λ {x,y}).card := by
    have ne : x ≠ y := fun eq => hy (eq ▸ hx)
    have a := avail ne
    have tx := lowerHub x hx
    have ty := local_eq y
    have positive : 0 < deg P y := by
      exact card_pos.mpr ⟨{x,y},mem_filter.mpr ⟨gpSub hg,by simp⟩⟩
    omega
  obtain ⟨d,allowed,proper⟩ := color_pairs_from_lists gp B b3 every
    (fun x _ => (mono_deg x).trans (degree x)) (fun y hy => (mono_deg y).trans (notHub y hy)) Λ aList cList
  have crossProper (L M : Line) (l : L ∈ G) (m : M ∈ T) (hit : (L ∩ M).Nonempty) :
      d L ≠ c M := by
    intro e
    have ban := (mem_sdiff.mp (allowed L l)).2
    obtain ⟨x,hx⟩ := hit
    obtain ⟨xl,xm⟩ := mem_inter.mp hx
    exact ban (mem_image.mpr ⟨M,mem_biUnion.mpr ⟨x,xl,mem_filter.mpr ⟨m,xm⟩⟩,e.symm⟩)
  have rest (L : Line) (hl : L ∈ H) (notPair : L ∉ G) : L ∈ T := by
    have l := sub hl
    have low := g.size L l
    have ne : L.card ≠ 2 := fun eq => notPair (mem_filter.mpr ⟨hl,eq⟩)
    exact mem_filter.mpr ⟨l,by omega⟩
  let col (L : Line) : Fin 13 := if L ∈ G then d L else c L
  apply badH
  refine ⟨fun L => (col L).val,fun L _ => (col L).isLt,?_⟩
  intro L l M m ne touch equal
  have ev : col L = col M := Fin.ext equal
  by_cases lp : L ∈ G <;> by_cases mp : M ∈ G
  · exact proper L lp M mp ne touch (by simpa [col,lp,mp] using ev)
  · exact crossProper L M lp (rest M m mp) touch (by simpa [col,lp,mp] using ev)
  · exact crossProper M L mp (rest L l lp) (by simpa [inter_comm] using touch)
      (by simpa [col,lp,mp] using ev.symm)
  · exact tripProper L (rest L l lp) M (rest M m mp) ne touch (by simpa [col,lp,mp] using ev)


theorem at_most_eight (Q : Family) (g : EFLLeeg15.Lineair Q) (p8 : count Q 2 ≤ 8)
    (oddSize : ∀ L ∈ Q, L.card ≠ 2 → L.card % 2 = 1) (colored : EFLCritical.Colorable (bulk Q) 13) :
    EFL13Completion.Colorable Q := by
  have gp : PairGraph (pairs Q) := fun _ h => (mem_filter.mp h).2
  have even := EFLOddLines.even_degree g oddSize
  change (pairs Q).card ≤ 8 at p8
  have cap (x : Fin 13) : deg (pairs Q) x ≤ 4 := by
    have h := EFLOddLines.thrice_degree gp even x
    have e : deg (pairs Q) x % 2 = 0 := even x
    omega
  apply from_bulk Q g colored cap _ (hub_bound gp (by omega))
  intro x out
  have ne : deg (pairs Q) x ≠ 4 := fun h => out (mem_hubs.mpr h)
  have e : deg (pairs Q) x % 2 = 0 := even x
  have := cap x
  omega
end EFLMixedPairs
