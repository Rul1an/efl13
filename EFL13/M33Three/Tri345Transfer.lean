module
public import EFL13.M33Three.Tri345Pairs
public import EFL13.M33Three.FourRepairTransfer
@[expose] public section
namespace EFL13M33Three.Tri345
open EFL13Geometry EFL13Completion Finset BKW NineSplit
open FourRepair Outside
variable {Q : Family} {T : Line} {a b c x y z k i j : Fin 13} {g : Line → Fin 13}

noncomputable def donorLine (Q : Family) (T : Line) (g : Line → Fin 13) (x i : Fin 13) : Line :=
  {x,partner Q T g x i}

theorem can_move (ok : Proper (core Q T) g) (sz : ∀ L ∈ Q, 2 ≤ L.card)
    (cap : ∀ L ∈ Q, L.card ≤ 3) (hi : i ∈ avail Q T c g k x) :
    i.val < 9 ∧ k ≠ i ∧ ∀ L ∈ core Q T, L ≠ donorLine Q T g x i →
      (L ∩ ({c,x} : Line)).Nonempty → g L ≠ i := by
  obtain ⟨pal,no⟩ := mem_sdiff.mp hi
  refine ⟨?_,fun e => no (mem_union_left _ (mem_insert.mpr (.inl e.symm))),?_⟩
  · simp only [palette,mem_insert,mem_singleton] at pal
    rcases pal with h|h|h|h|h|h|h|h|h <;> rw [h] <;> decide
  rintro L l ne ⟨w,hw⟩ e
  obtain ⟨wl,h⟩ := mem_inter.mp hw
  simp only [mem_insert,mem_singleton] at h
  rcases h with rfl|rfl
  · exact no (mem_union_left _ (mem_insert_of_mem
      (mem_image.mpr ⟨L,mem_filter.mpr ⟨l,wl⟩,e⟩)))
  exact ne (donor ok sz cap hi l wl e)

theorem transfer345 (ok : Proper (core Q T) g)
    (sz : ∀ L ∈ Q, 2 ≤ L.card) (cap : ∀ L ∈ Q, L.card ≤ 3)
    (low : ∀ L ∈ core Q T, (g L).val < 9) (lk : k.val < 9)
    (blankK : ∀ L ∈ core Q T, (L ∩ T).Nonempty → g L ≠ k)
    (hi : i ∈ avail Q T c g k x) (hj : j ∈ avail Q T c g k z) (ij : i ≠ j) :
    Nine (insert ({c,z} : Line) (insert ({c,x} : Line)
      (insert T (core Q T \ {donorLine Q T g x i,donorLine Q T g z j})))) := by
  let H := core Q T \ {donorLine Q T g x i,donorLine Q T g z j}
  have sub : H ⊆ core Q T := sdiff_subset
  obtain ⟨li,ki,xi⟩ := can_move ok sz cap hi
  obtain ⟨lj,kj,zj⟩ := can_move ok sz cap hj
  have sm : ∀ L ∈ H, (g L).val < 9 := fun L h => low L (sub h)
  have pg : Proper H g := fun L l M m => ok L (sub l) M (sub m)
  obtain ⟨sm1,pg1⟩ := extend sm pg lk (fun L l => blankK L (sub l))
  have valid (L) (l : L ∈ insert T H) (meet : (L ∩ ({c,x} : Line)).Nonempty) :
      put g T k L ≠ i := by
    unfold put
    split
    · exact ki
    next ne =>
      have h := (mem_insert.mp l).resolve_left ne
      exact xi L (sub h) (fun e => (mem_sdiff.mp h).2 (mem_insert.mpr (.inl e))) meet
  obtain ⟨sm2,pg2⟩ := extend sm1 pg1 li valid
  refine ⟨_,extend sm2 pg2 lj ?_⟩
  intro L l meet
  unfold put
  split
  · exact ij
  next h =>
    have l1 := (mem_insert.mp l).resolve_left h
    split
    · exact kj
    next ne =>
      have h2 := (mem_insert.mp l1).resolve_left ne
      exact zj L (sub h2) (fun e => (mem_sdiff.mp h2).2
        (mem_insert_of_mem (mem_singleton.mpr e))) meet
end EFL13M33Three.Tri345
