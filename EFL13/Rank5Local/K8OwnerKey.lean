module
public import EFL13.Rank5Local.K8OwnerTransport
public import EFL13.Rank5Local.K8IndexBridge
@[expose] public section

namespace EFLK8Owners
open Finset EFLK8Index EFLK8Canon EFLK8Twelve EFLRainbow8 EFLOuter8 EFL13Completion

def Represents (k : Nat → Fin 6) (anchors : Anchor ≃ Fin 5) (o : Owner) : Prop :=
  ∀ i a, k (word i) = digit a ↔ ∃ j, o i = some j ∧ anchors (.inl j) = a

theorem absent_at_crossing {k : Nat → Fin 6} {p} (hp : p ∈ crossings k) {i}
    (hi : k (word i) = digit p.1) : p.2 ∉ ends i := by
  intro inside
  have avail := (mem_filter.mp hp).2
  have m : word i ∈ edges := by
    rw [← listing]
    exact List.mem_map.mpr ⟨i,List.mem_finRange i,rfl⟩
  have mem : p.2 ∈ vertices (word i) := by rw [points]; exact inside
  have b : (word i).testBit p.2.val = true := (mem_filter.mp mem).2
  have hit : edges.any (fun m => ((k m).val == p.1.val+1) && m.testBit p.2.val) = true :=
    List.any_eq_true.mpr ⟨_,m,Bool.and_eq_true_iff.mpr ⟨beq_iff_eq.mpr (congrArg Fin.val hi),b⟩⟩
  simp [available,hit] at avail

theorem key_of_proper {k : Nat → Fin 6} {a : Anchor ≃ Fin 5} {o : Owner}
    (rep : Represents k a o) (ready : ∃ f h, Proper o f h) : Colorable (keyFamily edges k) := by
  classical
  obtain ⟨f,h,P⟩ := ready
  let pull (p : Fin 5 × Fin 8) := (a.symm p.1,p.2)
  have hc (p) (hp : p ∈ crossings k) : isCross o (pull p) := by
    rcases p with ⟨b,x⟩
    cases t : a.symm b with
    | inr j => simp [pull,isCross,t]
    | inl j =>
      have ab : a (.inl j) = b := by rw [← t,a.apply_symm_apply]
      simp only [pull,isCross,t,Sum.elim_inl]
      intro mem
      obtain ⟨i,hi,hx⟩ := mem_cov.mp mem
      exact absent_at_crossing hp ((rep i b).mpr ⟨j,hi,ab⟩) hx
  apply EFLK8Index.assembled k f (h ∘ pull)
  · intro i j ne meet
    exact P.point i j ne (fun d => by
      obtain ⟨x,hx⟩ := meet
      exact disjoint_left.mp d (mem_inter.mp hx).1 (mem_inter.mp hx).2)
  · intro b i j ne hi hj
    obtain ⟨s,hs,eq⟩ := (rep i b).mp hi
    obtain ⟨t,ht,eq'⟩ := (rep j b).mp hj
    obtain rfl : s = t := Sum.inl.inj (a.injective (eq.trans eq'.symm))
    exact P.owner _ _ _ ne hs ht
  · intro i nz
    apply P.carried
    obtain ⟨b,hb⟩ : ∃ b, k (word i) = digit b := by
      rcases EFLOuter8.digit_cases (k (word i)) with z|s
      · exact (nz z).elim
      · exact s
    obtain ⟨j,hj,_⟩ := (rep i b).mp hb
    simp [hj]
  · intro p _; exact P.positive _
  · intro p hp i hx; exact P.crossPoint _ (hc p hp) _ hx
  · intro p hp i hi
    obtain ⟨j,hj,eq⟩ := (rep i p.1).mp hi
    have e : a.symm p.1 = .inl j := by rw [← eq,a.symm_apply_apply]
    have c := hc p hp
    change Sum.elim (fun j => p.2 ∉ cov o j) (fun _ => True) (a.symm p.1) at c
    rw [e] at c
    change h (a.symm p.1,p.2) ≠ f i
    rw [e]
    exact P.crossOwner _ _ c _ hj
  · intro p hp q hq ne touching
    apply P.crossBip _ _ (hc p hp) (hc q hq)
    · intro eq
      have h1 : (pull p).1 = (pull q).1 := congrArg Prod.fst eq
      have h2 : (pull p).2 = (pull q).2 := congrArg Prod.snd eq
      exact ne (Prod.ext (a.symm.injective h1) h2)
    · exact touching.imp (congrArg a.symm) id

end EFLK8Owners
