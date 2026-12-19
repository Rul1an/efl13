module
public import EFL13.ShortEightCases.TransportEight
@[expose] public section

namespace EFLShortEight
open Finset EFL13Geometry EFLShortQuadNine EFL13Completion EFL13RankSixCatalogue

abbrev Point := Fin 13

def bit (x : Point) : Nat := 2 ^ x.val

def pairMask (x y : Point) : Nat := bit x ||| bit y

def tripleMask (x y z : Point) : Nat := pairMask x y ||| bit z

@[simp] theorem line_bit (x : Point) : line (bit x) = {x} := by
  ext y
  simp only [mem_line,bit,Nat.testBit_two_pow,decide_eq_true_eq,mem_singleton]
  exact ⟨fun h => Fin.ext h.symm,fun h => congrArg Fin.val h.symm⟩

@[simp] theorem line_or (a b : Nat) : line (a ||| b) = line a ∪ line b := by
  ext x
  simp only [mem_line,Nat.testBit_or,Bool.or_eq_true,mem_union]

@[simp] theorem line_pairMask (x y : Point) : line (pairMask x y) = {x,y} := by
  simp [pairMask,singleton_union]

@[simp] theorem line_tripleMask (x y z : Point) : line (tripleMask x y z) = {x,y,z} := by
  simp [tripleMask,insert_union,singleton_union]

def maskFamily (ms : List Nat) : Family := (ms.map line).toFinset

@[simp] theorem mem_maskFamily {ms : List Nat} {L : Line} :
    L ∈ maskFamily ms ↔ ∃ k ∈ ms, line k = L := by simp [maskFamily]

def hasMask (rows : List Row) (m : Nat) : Bool := rows.any (fun r => r.1 == m)

private theorem hasMask_sound {rows : List Row} {m : Nat} (h : hasMask rows m = true) :
    line m ∈ family rows := by
  obtain ⟨r,hr,e⟩ := List.any_eq_true.mp h
  have eq : r.1 = m := beq_iff_eq.mp e
  exact List.mem_toFinset.mpr (List.mem_map.mpr ⟨r,hr,congrArg line eq⟩)

def pointPairs : List (Point × Point) :=
  (List.finRange 13).flatMap (fun x => (List.finRange 13).filterMap
    (fun y => if x < y then some (x,y) else none))

theorem mem_pointPairs {x y : Point} (h : x < y) : (x,y) ∈ pointPairs := by
  exact List.mem_flatMap.mpr ⟨x,List.mem_finRange x,
    List.mem_filterMap.mpr ⟨y,List.mem_finRange y,by simp [h]⟩⟩

def checkContainsCompletion (ms : List Nat) (rows : List Row) : Bool :=
  ms.all (hasMask rows) &&
    pointPairs.all (fun (x,y) => ms.any (fun m => m.testBit x.val && m.testBit y.val) ||
      hasMask rows (pairMask x y))

theorem checkContainsCompletion_sound {ms : List Nat} {rows : List Row}
    (h : checkContainsCompletion ms rows = true) :
    completion (maskFamily ms) ⊆ family rows := by
  obtain ⟨core,edges⟩ := Bool.and_eq_true_iff.mp h
  intro L hl
  rcases mem_union.mp hl with m | m
  · obtain ⟨k,hk,rfl⟩ := mem_maskFamily.mp m
    exact hasMask_sound (List.all_eq_true.mp core k hk)
  · obtain ⟨sz,miss⟩ := mem_missing.mp m
    have place (x y : Point) (lt : x < y) (eq : L = {x,y}) : L ∈ family rows := by
      have hh := List.all_eq_true.mp edges (x,y) (mem_pointPairs lt)
      simp only [Bool.or_eq_true] at hh
      rcases hh with bad | good
      · obtain ⟨k,hk,q⟩ := List.any_eq_true.mp bad
        obtain ⟨hx,hy⟩ := Bool.and_eq_true_iff.mp q
        have lk : line k ∈ maskFamily ms := mem_maskFamily.mpr ⟨k,hk,rfl⟩
        exact (miss (line k) lk (eq.symm ▸ insert_subset (mem_line.mpr hx)
          (singleton_subset_iff.mpr (mem_line.mpr hy)))).elim
      · simpa only [line_pairMask,← eq] using hasMask_sound good
    obtain ⟨x,y,ne,eq⟩ := card_eq_two.mp sz
    rcases ne.lt_or_gt with a | b
    · exact place x y a eq
    · exact place y x b (eq.trans (pair_comm _ _))

def orderedTriples : List (Point × Point × Point) :=
  (List.finRange 13).flatMap (fun x => (List.finRange 13).flatMap
    (fun y => if x < y then (List.finRange 13).filterMap
      (fun z => if y < z then some (x,y,z) else none) else []))

theorem mem_orderedTriples {x y z : Point} (xy : x < y) (yz : y < z) :
    (x,y,z) ∈ orderedTriples := by
  exact List.mem_flatMap.mpr ⟨x,List.mem_finRange x,List.mem_flatMap.mpr
    ⟨y,List.mem_finRange y,by
      simp only [xy,ite_true]
      exact List.mem_filterMap.mpr ⟨z,List.mem_finRange z,by simp [yz]⟩⟩⟩

private theorem ordered_triple {L : Line} (h : L.card = 3) :
    ∃ x y z : Point, x < y ∧ y < z ∧ L = {x,y,z} := by
  obtain ⟨x,y,z,xy,xz,yz,rfl⟩ := card_eq_three.mp h
  rcases xy.lt_or_gt with a | a <;> rcases xz.lt_or_gt with b | b <;> rcases yz.lt_or_gt with c | c
  · exact ⟨x,y,z,a,c,rfl⟩
  · exact ⟨x,z,y,b,c,by ext p; simp; tauto⟩
  · exact (not_lt_of_ge (le_of_lt (b.trans a)) c).elim
  · exact ⟨z,x,y,b,a,by ext p; simp; tauto⟩
  · exact ⟨y,x,z,a,b,by ext p; simp; tauto⟩
  · exact (not_lt_of_ge (le_of_lt (a.trans b)) c).elim
  · exact ⟨y,z,x,c,b,by ext p; simp; tauto⟩
  · exact ⟨z,y,x,c,a,by ext p; simp; tauto⟩

/-- Quad masks and a map from triple masks to concrete, colored completions. -/
def checkTripleCases (qs : List Nat) (records : List (Nat × List Row)) : Bool :=
  orderedTriples.all (fun (x,y,z) =>
    let t := tripleMask x y z
    if qs.all (fun m => decide ((line t ∩ line m).card ≤ 1))
    then (records.find? (fun row => row.1 == t)).isSome
    else true) &&
  records.all (fun (t,rows) => checkContainsCompletion (t :: qs) rows && checksFast rows)

theorem checkTripleCases_sound {qs : List Nat} {records : List (Nat × List Row)}
    (h : checkTripleCases qs records = true) :
    ∀ T : Line, T.card = 3 → (∀ L ∈ maskFamily qs, (T ∩ L).card ≤ 1) →
      EFL13Completion.Colorable (completion (insert T (maskFamily qs))) := by
  obtain ⟨alltr,allcert⟩ := Bool.and_eq_true_iff.mp h
  intro T tc ok
  obtain ⟨x,y,z,xy,yz,eq⟩ := ordered_triple tc
  have eq' : line (tripleMask x y z) = T := by rw [line_tripleMask,eq]
  have eligible : qs.all (fun m => decide ((line (tripleMask x y z) ∩ line m).card ≤ 1)) = true := by
    exact List.all_eq_true.mpr (fun m hm => decide_eq_true (eq'.symm ▸ ok (line m)
      (mem_maskFamily.mpr ⟨m,hm,rfl⟩)))
  have a := List.all_eq_true.mp alltr (x,y,z) (mem_orderedTriples xy yz)
  change (if qs.all (fun m => decide ((line (tripleMask x y z) ∩ line m).card ≤ 1))
    then (records.find? (fun row => row.1 == tripleMask x y z)).isSome else true) = true at a
  rw [eligible] at a
  simp only [ite_true] at a
  obtain ⟨r,hr⟩ := Option.isSome_iff_exists.mp a
  have mem := List.mem_of_find?_eq_some hr
  have same : r.1 = tripleMask x y z := beq_iff_eq.mp (List.find?_some (p := fun row : Nat × List Row => row.1 == tripleMask x y z) hr)
  obtain ⟨contained,proper⟩ := Bool.and_eq_true_iff.mp (List.all_eq_true.mp allcert _ mem)
  change checkContainsCompletion (r.1 :: qs) r.2 = true at contained
  rw [same] at contained
  have incl := checkContainsCompletion_sound contained
  have setEq : maskFamily (tripleMask x y z :: qs) = insert T (maskFamily qs) := by
    simp [maskFamily,eq']
  rw [setEq] at incl
  exact EFL13Completion.restrict incl (checksFastSound proper)

end EFLShortEight
