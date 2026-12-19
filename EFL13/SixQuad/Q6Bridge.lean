module
public import EFL13.SixQuad.Q6Kernel
public import EFL13.SixQuad.Representatives
public import EFL13.SixQuad.NFBridge
@[expose] public section

namespace EFLQ6
open Finset EFLLeeg15 EFLLeeg15.FastNF

def CandidateCover (k : Nat) (cs : List Nat) : Prop :=
  ∀ t, condC k (ofMask ((base k).getD 1 0)) (ofMask ((base k).getD 2 0)) t = true → t ∈ cs.map ofMask

theorem pair_meaning (k a b : Nat) :
    NFKernel.pairMask k a b = true ↔
      (ofMask a ∩ ofMask b).card ≤ 1 ∧ k ≤ geval F0 (ofMask a) (ofMask b) := by
  change pairMask k a b = true ↔ _
  simp only [pairMask, decide_eq_true_eq, caseMask_eq, ← countBits_card, ofMask_and]

theorem selected (k : Nat) (T : Finset Line) (cs : List Nat)
    (ht : Form k T) (covered : CandidateCover k cs) (nodup : (cs.map ofMask).Nodup) :
    ∃ ms ∈ Q6Kernel.choose k 4 [] cs, sk ms = T := by
  let ms := cs.filter (fun m => decide (ofMask m ∈ T))
  have sub : ms.Sublist cs := List.filter_sublist
  have selectedNodup : (ms.map ofMask).Nodup := nodup.sublist (sub.map ofMask)
  have heq : sk ms = T := by
    ext L
    simp only [mem_sk, ms, List.mem_filter, decide_eq_true_eq]
    constructor
    · rintro ⟨m, ⟨_, hm⟩, rfl⟩
      exact hm
    · intro hL
      obtain ⟨m, hm, rfl⟩ := List.mem_map.mp (covered L (ht.2.1 L hL))
      exact ⟨m, ⟨hm, hL⟩, rfl⟩
  have hlen : ms.length = 4 := by
    have hc := List.toFinset_card_of_nodup selectedNodup
    change (sk ms).card = (ms.map ofMask).length at hc
    rw [heq, ht.1, List.length_map] at hc
    exact hc.symm
  have hpairs : (ms.map ofMask).Pairwise (fun a b => (a ∩ b).card ≤ 1 ∧ k ≤ geval F0 a b) := by
    apply List.Pairwise.imp_of_mem (R := fun a b => a ≠ b) _ selectedNodup
    intro a b ha hb hne
    exact ht.2.2 a (heq ▸ List.mem_toFinset.mpr ha) b (heq ▸ List.mem_toFinset.mpr hb) hne
  have hmask : ms.Pairwise (fun a b => NFKernel.pairMask k a b = true) :=
    (List.pairwise_map.mp hpairs).imp (fun h => (pair_meaning _ _ _).mpr h)
  have hm := Q6Kernel.choose_mem k sub [] hmask (by simp)
  simp only [List.reverse_nil, List.nil_append, hlen] at hm
  exact ⟨ms, hm, heq⟩

def certificateMasks : List (List Nat) := certificates.map EFLSK.Cert.skel

theorem find_certificate (bs ms : List Nat) (w : NFKernel.Witness)
    (h : Q6Kernel.check certificateMasks bs ms w = true) :
    ∃ e : Equiv.Perm P, ∃ c : EFLSK.Cert, c.StarCheck ∧
      (sk (bs ++ ms)).map (lineEmb e) = c.lines := by
  obtain ⟨hh, hi⟩ := Bool.and_eq_true_iff.mp h
  have hi' : w.1 < certificates.length := by simpa [certificateMasks] using of_decide_eq_true hi
  let c := certificates[w.1]
  have hc : c ∈ certificates := List.getElem_mem _
  have masks : certificateMasks.getD w.1 [] = c.skel := by
    simp [certificateMasks, c, List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hi']
  change NFKernel.check certificateMasks bs ms w = true at hh
  simp only [NFKernel.check, Bool.and_eq_true, decide_eq_true_eq, masks] at hh
  obtain ⟨⟨⟨hinj, hsub⟩, hsup⟩, _⟩ := hh
  let e : Equiv.Perm P := Equiv.ofBijective (fl w.2)
    (Finite.injective_iff_bijective.mp (List.nodup_ofFn.mp hinj))
  have hEq := Finset.Subset.antisymm (subset_sound hsub) (subset_sound hsup)
  change sk (c.skel.map (remap (fl w.2))) = sk (bs ++ ms) at hEq
  rw [← sk_image] at hEq
  have hfun : (lineEmb e : Line → Line) = fun L => L.image (fl w.2) := by
    funext L
    rw [lineEmb_apply, map_eq_image]
    rfl
  have mapped : c.lines.map (lineEmb e) = sk (bs ++ ms) := by
    change (sk c.skel).map (lineEmb e) = _
    rw [map_eq_image, hfun, hEq]
  refine ⟨e.symm, c, certificates_star c hc, ?_⟩
  rw [← mapped, map_lineEmb_symm]

theorem cover_case (k : Nat) (cs : List Nat) (ws : List NFKernel.Witness)
    (covered : CandidateCover k cs) (nodup : (cs.map ofMask).Nodup)
    (checked : NFKernel.paired (Q6Kernel.check certificateMasks (base k))
      (Q6Kernel.rows k (NFKernel.layers cs)) ws = true)
    (T : Finset Line) (ht : Form k T) :
    ∃ e : Equiv.Perm P, ∃ c : EFLSK.Cert, c.StarCheck ∧
      (sk (base k) ∪ T).map (lineEmb e) = c.lines := by
  obtain ⟨ms, hm, hms⟩ := selected k T cs ht covered nodup
  rw [Q6Kernel.rows_eq, paired_eq] at checked
  obtain ⟨w, _, hw⟩ := allPairs_mem checked ms hm
  have hc := find_certificate (base k) ms w hw
  simpa only [sk, List.map_append, List.toFinset_append, ← hms] using hc

end EFLQ6
