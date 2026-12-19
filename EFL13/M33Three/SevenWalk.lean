module
public import EFL13.M33Three.SevenInk
@[expose] public section
namespace EFL13M33Three.Seven
open EFL13Geometry EFL13Completion EFL13RankSixCatalogue EFL13M33Stars Outside Outside.Regular Finset
open TenSlots NineMatch ExtraPalette

def edges : List Edge := (List.range 12).flatMap (fun x =>
  ((List.range 12).filter (x < ·)).map (fun y => (x,y)))

def walk (ban : Nat) (ws : List Ink) : Nat → List Nat → Pairing → Bool
  | _,[],acc => ws.any (fun w => fits w acc 0 w.spare)
  | 0,_::_,_ => false
  | fuel+1,x::xs,acc => xs.all (fun y =>
    ban.testBit (idx (x,y)) || walk ban ws fuel (xs.erase y) (acc ++ [(x,y)]))

theorem walk_ok (ban : Nat) (ws : List Ink) (fuel : Nat) (xs : List Nat) (acc p : Pairing)
    (test : walk ban ws fuel xs acc = true) (hp : p ∈ pairings xs)
    (valid : ∀ e ∈ p, ban.testBit (idx e) = false) :
    ∃ w ∈ ws, fits w (acc ++ p) 0 w.spare = true := by
  induction fuel generalizing xs acc p with
  | zero =>
    cases xs with
    | nil =>
      simp [pairings] at hp
      subst p
      simpa using List.any_eq_true.mp test
    | cons x xs => simp [walk] at test
  | succ n ih =>
    cases xs with
    | nil =>
      simp [pairings] at hp
      subst p
      simpa using List.any_eq_true.mp test
    | cons x tail =>
      rw [pairings] at hp
      obtain ⟨y,hy,h⟩ := List.mem_flatMap.mp hp
      obtain ⟨q,hq,rfl⟩ := List.mem_map.mp h
      rw [walk] at test
      have step := List.all_eq_true.mp test y hy
      rw [valid _ List.mem_cons_self,Bool.false_or] at step
      simpa using ih _ _ _ step hq (fun e he => valid e (List.mem_cons_of_mem _ he))

theorem domain (xs : List Nat) (lt : xs.Pairwise (· < ·)) (bound : ∀ x ∈ xs, x < 12)
    (p : Pairing) (hp : p ∈ pairings xs) : ∀ e ∈ p, e ∈ edges := by
  cases xs with
  | nil => simp [pairings] at hp; simp [hp]
  | cons x tail =>
    rw [pairings] at hp
    obtain ⟨y,hy,h⟩ := List.mem_flatMap.mp hp
    obtain ⟨q,hq,rfl⟩ := List.mem_map.mp h
    obtain ⟨first,rest⟩ := List.pairwise_cons.mp lt
    intro e he
    rcases List.mem_cons.mp he with rfl|inQ
    · exact List.mem_flatMap.mpr ⟨x,List.mem_range.mpr (bound x List.mem_cons_self),
        List.mem_map.mpr ⟨y,List.mem_filter.mpr ⟨List.mem_range.mpr
        (bound y (List.mem_cons_of_mem _ hy)),decide_eq_true (first y hy)⟩,rfl⟩⟩
    exact domain (tail.erase y) (rest.sublist List.erase_sublist)
      (fun z hz => bound z (List.mem_cons_of_mem _ (List.mem_of_mem_erase hz))) q hq e inQ
termination_by xs.length
decreasing_by
  subst_vars
  have le : (tail.erase y).length ≤ tail.length := List.length_erase_le
  exact Nat.lt_succ_of_le le

def conflict (s : List Nat) (ban : Nat) := edges.all (fun e => !ban.testBit (idx e) ||
  s.any (fun m => decide (line m ≠ line (wordMask 12 e) ∧ 1 < (line m ∩ line (wordMask 12 e)).card)))

theorem unblocked (s : List Nat) (ban : Nat) (p : Pairing) (conf : conflict s ban = true)
    (dom : ∀ e ∈ p, e ∈ edges) {P : Family} (lin : Linear P)
    (core : decoded s ⊆ P) (fanIn : decoded (fanMasks 12 p) ⊆ P) :
    ∀ e ∈ p, ban.testBit (idx e) = false := by
  intro e he
  have check := List.all_eq_true.mp conf _ (dom _ he)
  rcases Bool.or_eq_true_iff.mp check with no|yes
  · simpa using no
  obtain ⟨m,hm,hit⟩ := List.any_eq_true.mp yes
  obtain ⟨ne,large⟩ := of_decide_eq_true hit
  have a : line m ∈ P := core (mem_image_of_mem _ (List.mem_toFinset.mpr hm))
  have b : line (wordMask 12 e) ∈ P := fanIn (mem_image_of_mem _
    (List.mem_toFinset.mpr (List.mem_map_of_mem he)))
  exact (not_lt.mpr (lin _ a _ b ne) large).elim
end EFL13M33Three.Seven
