module
public import EFL13.M33Three.ReciprocalTwoBatchOddFourPalette
public import EFL13.M33Three.ReciprocalTwoBatchOddThreeMemo
@[expose] public section

namespace EFL13M33Three.QuadNine.OddFour.Tables
open Finset LL NineRows OddThree.OrbitRows
open EFL13Geometry (Family)
open EFLOuter (mask img emb mask_injective img_mask)
set_option maxHeartbeats 3200000
set_option maxRecDepth 8192

/-- Some three-edge rows have over 64 representatives. -/
def jump (r : Rep) (heads : Layer) (t : Rep) (code : ℕ) : Bool :=
  let p := code >>> 7
  match heads[code % 128]? with
  | none => false
  | some dst => img p 8191 == 8191 && img p 511 == 511 &&
      moveEdgeOK r r p && moveEdgeOK t dst p

def jumps (r : Rep) (heads : Layer) : Layer → List ℕ → Bool
  | [], [] => true
  | a::as, k::ks => jump r heads a k && jumps r heads as ks
  | _, _ => false

variable {r : Rep} {heads xs ys : Layer} {cs ds : List ℕ}

theorem joinJumps (h : jumps r heads xs cs = true) (g : jumps r heads ys ds = true) :
    jumps r heads (xs ++ ys) (cs ++ ds) = true := by
  induction xs generalizing cs with
  | nil =>
    cases cs with
    | nil => exact g
    | cons => simp [jumps] at h
  | cons a rest ih =>
    cases cs with
    | nil => simp [jumps] at h
    | cons b tail =>
      rw [jumps,Bool.and_eq_true] at h
      rw [List.cons_append,List.cons_append,jumps,Bool.and_eq_true]
      exact ⟨h.1,ih h.2⟩

private theorem hit {t : Rep} (h : jumps r heads xs cs = true) (m : t ∈ xs) :
    ∃ code, jump r heads t code = true := by
  induction xs generalizing cs with
  | nil => simp at m
  | cons a rest ih =>
    cases cs with
    | nil => simp [jumps] at h
    | cons b tail =>
      rw [jumps,Bool.and_eq_true] at h
      rcases List.mem_cons.mp m with rfl|u
      · exact ⟨b,h.1⟩
      exact ih h.2 u

theorem normalized {n : ℕ} (tr : ∀ M ∈ base r, M.card = 3)
    (ok : jumps r heads (rows r n) cs = true)
    (A : Family) (v : OddThree.Eligible (base r) n A) :
    ∃ σ : Point ↪ Point, firstNine.map σ = firstNine ∧ send σ (base r) = base r ∧
      send σ A ∈ heads.map base := by
  obtain ⟨t,mt,rfl⟩ := cover tr v.1 v.2.1 v.2.2
  obtain ⟨code,h⟩ := hit ok mt
  simp only [jump] at h
  split at h
  · contradiction
  next dst eq =>
    simp only [Bool.and_eq_true,beq_iff_eq] at h
    obtain ⟨⟨⟨full,nine⟩,root⟩,move⟩ := h
    refine ⟨emb _ full,?_,moveEdgeOK_sound full root,
      List.mem_map.mpr ⟨dst,List.mem_of_getElem? eq,(moveEdgeOK_sound full move).symm⟩⟩
    apply mask_injective
    rw [← img_mask (code >>> 7) _ (fun _ => rfl),firstMask,nine]

theorem joinAll {α : Type} {f : α → Bool} {x y : List α}
    (a : x.all f = true) (b : y.all f = true) : (x ++ y).all f = true := by
  simp only [List.all_append,a,b,Bool.true_and]

def deck (a b c d : List ℕ) : ℕ → List ℕ
  | 0 => a
  | 1 => b
  | 2 => c
  | 3 => d
  | _ => []

variable (K : Slim.Kit r) (data : ℕ → List ℕ) (pack : Slim.Kit.Bundle)

def Facts : Prop := ∀ n, Memo.valid (K.bits n) 0 (data n) = true

theorem facts {a b c d : List ℕ}
    (h0 : Memo.valid (K.bits 0) 0 a = true)
    (h1 : Memo.valid (K.bits 1) 0 b = true)
    (h2 : Memo.valid (K.bits 2) 0 c = true)
    (h3 : Memo.valid (K.bits 3) 0 d = true) : Facts K (deck a b c d) := by
  intro n
  match n with
  | 0 => exact h0
  | 1 => exact h1
  | 2 => exact h2
  | 3 => exact h3
  | _ + 4 => rfl

def cached (n : ℕ) := Memo.fetch (K.bits n) 0 (data n)
def rowCheck (a b c d : ℕ) (t : Rep) :=
  Memo.run (K.flag t) (rows r b).length (rows r c).length (rows r d).length
    (cached K data b) (cached K data c) (cached K data d) (K.lookup pack a b t)

def Book : Prop := ∀ a b c d, (a,b,c,d) ∈ shape7 → ∀ t ∈ K.heads a,
  rowCheck K data pack a b c d t = true

theorem pending (h : Facts K data) (p : Book K data pack) : K.Pending pack := by
  intro a b c d hs t mt
  have eq (n : ℕ) : cached K data n = K.bits n := Memo.exactCache (h n)
  exact Memo.sound (c:=K.marks c) (b:=K.bits b) (d:=K.bits d)
    (fun _ => List.length_map _) (eq b) (eq c) (eq d) (p a b c d hs t mt)

theorem dispatch
    (p4300 : (K.heads 4).all (rowCheck K data pack 4 3 0 0) = true)
    (p4210 : (K.heads 4).all (rowCheck K data pack 4 2 1 0) = true)
    (p4111 : (K.heads 4).all (rowCheck K data pack 4 1 1 1) = true)
    (p3310 : (K.heads 3).all (rowCheck K data pack 3 3 1 0) = true)
    (p3220 : (K.heads 3).all (rowCheck K data pack 3 2 2 0) = true)
    (p3211 : (K.heads 3).all (rowCheck K data pack 3 2 1 1) = true)
    (p2221 : (K.heads 2).all (rowCheck K data pack 2 2 2 1) = true) :
    Book K data pack := by
  intro a b c d hs t ht
  simp only [shape7,List.mem_cons,List.not_mem_nil,or_false,Prod.mk.injEq] at hs
  rcases hs with ⟨rfl,rfl,rfl,rfl⟩ | ⟨rfl,rfl,rfl,rfl⟩ | ⟨rfl,rfl,rfl,rfl⟩ |
    ⟨rfl,rfl,rfl,rfl⟩ | ⟨rfl,rfl,rfl,rfl⟩ | ⟨rfl,rfl,rfl,rfl⟩ | ⟨rfl,rfl,rfl,rfl⟩
  · exact List.all_eq_true.mp p4300 t ht
  · exact List.all_eq_true.mp p4210 t ht
  · exact List.all_eq_true.mp p4111 t ht
  · exact List.all_eq_true.mp p3310 t ht
  · exact List.all_eq_true.mp p3220 t ht
  · exact List.all_eq_true.mp p3211 t ht
  · exact List.all_eq_true.mp p2221 t ht

end EFL13M33Three.QuadNine.OddFour.Tables
