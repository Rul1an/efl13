module
public import EFL13.C9.Domain
@[expose] public section

namespace EFL13C9
open Finset EFL13Geometry EFL13Completion EFL13RankSixCatalogue

def swapPerm : List (Fin 13 × Fin 13) → Equiv.Perm (Fin 13)
  | [] => Equiv.refl _
  | (a,b) :: rest => (Equiv.swap a b).trans (swapPerm rest)

structure Cert where
  last : EFL13C9.Row
  target : Fin 14
  swaps : List (Fin 13 × Fin 13)
  pairs : List (Nat × Nat)

def pointCheck (p : Equiv.Perm (Fin 13)) (a b : Nat) : Bool :=
  (List.finRange 13).all (fun x => a.testBit x.val == b.testBit (p x).val)

theorem pointCheck_sound {p : Equiv.Perm (Fin 13)} {a b : Nat}
    (h : pointCheck p a b = true) : (line a).map p.toEmbedding = line b := by
  ext y
  let x := p.symm y
  have he := List.all_eq_true.mp h x (List.mem_finRange x)
  have he' : a.testBit x.val = b.testBit y.val := by simpa [x] using he
  constructor
  · intro hm
    obtain ⟨z, hz, hz'⟩ := mem_map.mp hm
    have e : z = x := p.injective (hz'.trans (p.apply_symm_apply y).symm)
    subst z
    exact mem_line.mpr (he'.symm.trans (mem_line.mp hz))
  · intro hm
    exact mem_map.mpr ⟨x, mem_line.mpr (he'.trans (mem_line.mp hm)), p.apply_symm_apply y⟩

def equalMasks (l r : List Nat) : Bool :=
  l.all (fun m => decide (m ∈ r)) && r.all (fun m => decide (m ∈ l))

def certificateCheck (a b : EFL13C9.Row) (r : Cert) : Bool :=
  (equalMasks (r.pairs.map Prod.fst) (masks (a,b,r.last)) &&
    decide (r.pairs.map Prod.snd = (representatives r.target).map Prod.fst)) &&
  r.pairs.all (fun (t,u) => pointCheck (swapPerm r.swaps) t u)

theorem certificate_sound {a b : EFL13C9.Row} {r : Cert} (h : certificateCheck a b r = true) :
    Colorable (geometry (a,b,r.last)) := by
  obtain ⟨h0,h1⟩ := Bool.and_eq_true_iff.mp h
  obtain ⟨hmasks,hrep⟩ := Bool.and_eq_true_iff.mp h0
  have raw (m : Nat) : m ∈ r.pairs.map Prod.fst ↔ m ∈ masks (a,b,r.last) := by
    obtain ⟨forward,backward⟩ := Bool.and_eq_true_iff.mp hmasks
    exact ⟨fun hm => of_decide_eq_true (List.all_eq_true.mp forward m hm),
      fun hm => of_decide_eq_true (List.all_eq_true.mp backward m hm)⟩
  have target : maskFamily (r.pairs.map Prod.snd) = family (representatives r.target) :=
    (congrArg maskFamily (of_decide_eq_true hrep)).trans (maskFamily_representatives r.target)
  let p := swapPerm r.swaps
  have roweq (w : Nat × Nat) (hw : w ∈ r.pairs) : (line w.1).map p.toEmbedding = line w.2 :=
    pointCheck_sound (List.all_eq_true.mp h1 w hw)
  apply transported_colorable r.target p
  rw [← target]
  ext L
  simp only [permFamily, geometry, maskFamily, mem_image, List.mem_toFinset, List.mem_map]
  constructor
  · rintro ⟨_, ⟨m, hm, rfl⟩, hL⟩
    obtain ⟨w, hw, rfl⟩ := List.mem_map.mp ((raw m).mpr hm)
    exact ⟨w.2, ⟨w, hw, rfl⟩, (roweq w hw).symm.trans hL⟩
  · rintro ⟨_, ⟨w, hw, rfl⟩, rfl⟩
    exact ⟨line w.1, ⟨w.1, (raw w.1).mp (List.mem_map.mpr ⟨w,hw,rfl⟩), rfl⟩, roweq w hw⟩

def shardCheck (a b : EFL13C9.Row) (rs : List Cert) : Bool :=
  (lastRows a b).all (fun c => rs.any (fun r => decide (r.last = c))) &&
    rs.all (certificateCheck a b)

theorem shard_sound {a b c : EFL13C9.Row} {rs : List Cert}
    (checked : shardCheck a b rs = true) (hc : c ∈ lastRows a b) :
    Colorable (geometry (a,b,c)) := by
  obtain ⟨all,valid⟩ := Bool.and_eq_true_iff.mp checked
  obtain ⟨r, hr, hrc⟩ := List.any_eq_true.mp (List.all_eq_true.mp all c hc)
  have he : r.last = c := of_decide_eq_true hrc
  rw [← he]
  exact certificate_sound (List.all_eq_true.mp valid r hr)


end EFL13C9
