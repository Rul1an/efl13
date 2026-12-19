module
public import EFL13.Outer8.Limits
public import EFL13.Outer8Keys.S10
public import EFL13.Outer8Keys.S11
public import EFL13.Submission76Keys
@[expose] public section
namespace EFLOuter8Keys
open EFLOuter8 EFLRestColours EFL13Geometry EFLNextDec10 EFL13Completion
def closedIds : List Nat := [10,11,12,15,22,28,29]
def rest := lowSpaces.filter (fun n => !(closedIds.contains n.1))
theorem count_rest : rest.length = 22 ∧ (rest.map Prod.fst).Nodup := by decide +kernel
def KeyOK (n : Nat × List Nat) := ∀ key : Nat → Fin 6,
  let F := rawFamily (lineMasks n.2 (pack n.2 key))
  Owner F n.2 key → LL.Space F → PendingAfter36 F → Colorable F
theorem base_mem (s : List Nat) (k : Nat) : base ∈ rawFamily (lineMasks s k) :=
  List.mem_toFinset.mpr (List.mem_map.mpr ⟨31,List.mem_cons_self ..,rfl⟩)
theorem solve10 : KeyOK (10,[7, 25, 42, 52, 76, 82, 225, 130, 132, 136, 144]) := by
  intro key F own geom pending
  let n : Nat × List Nat := (10,[7, 25, 42, 52, 76, 82, 225, 130, 132, 136, 144])
  have lim : Limits n.2 key := limits (n := n) (by decide +kernel) key _ (base_mem _ _) own pending
  have fix := unmarked_large lim (q := 225) (by decide +kernel) (by decide +kernel)
  exact good10 _ (pack_mem_codes _ key fix)
theorem solve11 : KeyOK (11,[7, 25, 42, 52, 76, 146, 225, 66, 132, 136, 80]) := by
  intro key F own geom pending
  let n : Nat × List Nat := (11,[7, 25, 42, 52, 76, 146, 225, 66, 132, 136, 80])
  have lim : Limits n.2 key := limits (n := n) (by decide +kernel) key _ (base_mem _ _) own pending
  have fix := unmarked_large lim (q := 225) (by decide +kernel) (by decide +kernel)
  exact good11 _ (pack_mem_codes _ key fix)
theorem solve12 : KeyOK (12,[7, 25, 97, 170, 212, 129, 18, 66, 12, 36, 72, 48]) := by
  intro key F own geom pending
  let n : Nat × List Nat := (12,[7, 25, 97, 170, 212, 129, 18, 66, 12, 36, 72, 48])
  have lim : Limits n.2 key := limits (n := n) (by decide +kernel) key _ (base_mem _ _) own pending
  exact False.elim (no_two lim (q := 170) (r := 212) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide))
theorem solve15 : KeyOK (15,[7, 25, 106, 180, 33, 65, 129, 18, 130, 12, 68, 136, 80, 192]) := by
  intro key F own geom pending
  let n : Nat × List Nat := (15,[7, 25, 106, 180, 33, 65, 129, 18, 130, 12, 68, 136, 80, 192])
  have lim : Limits n.2 key := limits (n := n) (by decide +kernel) key _ (base_mem _ _) own pending
  exact False.elim (no_two lim (q := 106) (r := 180) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide))
theorem solve22 : KeyOK (22,[7, 57, 202, 65, 129, 18, 34, 12, 20, 36, 68, 132, 80, 144, 96, 160]) := by
  intro key F own geom pending
  let n : Nat × List Nat := (22,[7, 57, 202, 65, 129, 18, 34, 12, 20, 36, 68, 132, 80, 144, 96, 160])
  have lim : Limits n.2 key := limits (n := n) (by decide +kernel) key _ (base_mem _ _) own pending
  exact False.elim (no_two lim (q := 57) (r := 202) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide))
theorem solve28 : KeyOK (28,[15, 113, 129, 18, 34, 66, 130, 20, 36, 68, 132, 24, 40, 72, 136, 144, 160, 192]) := by
  intro key F own geom pending
  let n : Nat × List Nat := (28,[15, 113, 129, 18, 34, 66, 130, 20, 36, 68, 132, 24, 40, 72, 136, 144, 160, 192])
  have lim : Limits n.2 key := limits (n := n) (by decide +kernel) key _ (base_mem _ _) own pending
  exact False.elim (no_two lim (q := 15) (r := 113) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide))
theorem solve29 : KeyOK (29,[15, 240, 17, 33, 65, 129, 18, 34, 66, 130, 20, 36, 68, 132, 24, 40, 72, 136]) := by
  intro key F own geom pending
  let n : Nat × List Nat := (29,[15, 240, 17, 33, 65, 129, 18, 34, 66, 130, 20, 36, 68, 132, 24, 40, 72, 136])
  have lim : Limits n.2 key := limits (n := n) (by decide +kernel) key _ (base_mem _ _) own pending
  exact False.elim (no_two lim (q := 15) (r := 240) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide))
theorem reduce (h : ∀ n ∈ rest, KeyOK n) : LowKeyTask := by
  intro n hn
  by_cases old : n.1 ∈ closedIds
  · have hs : n ∈ lowSpaces.filter (fun r => closedIds.contains r.1) := List.mem_filter.mpr ⟨hn,by simpa using old⟩
    have exactList : lowSpaces.filter (fun r => closedIds.contains r.1) = [(10,[7, 25, 42, 52, 76, 82, 225, 130, 132, 136, 144]),(11,[7, 25, 42, 52, 76, 146, 225, 66, 132, 136, 80]),(12,[7, 25, 97, 170, 212, 129, 18, 66, 12, 36, 72, 48]),(15,[7, 25, 106, 180, 33, 65, 129, 18, 130, 12, 68, 136, 80, 192]),(22,[7, 57, 202, 65, 129, 18, 34, 12, 20, 36, 68, 132, 80, 144, 96, 160]),(28,[15, 113, 129, 18, 34, 66, 130, 20, 36, 68, 132, 24, 40, 72, 136, 144, 160, 192]),(29,[15, 240, 17, 33, 65, 129, 18, 34, 66, 130, 20, 36, 68, 132, 24, 40, 72, 136])] := by decide +kernel
    rw [exactList] at hs
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hs
    rcases hs with rfl | rfl | rfl | rfl | rfl | rfl | rfl
    · exact solve10
    · exact solve11
    · exact solve12
    · exact solve15
    · exact solve22
    · exact solve28
    · exact solve29
  · exact h n (List.mem_filter.mpr ⟨hn,by simpa using old⟩)
end EFLOuter8Keys
