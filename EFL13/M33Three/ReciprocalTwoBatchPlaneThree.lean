module
public import EFL13.M33Three.ReciprocalTwoBatchPlaneCases
@[expose] public section
namespace EFL13M33Three.QuadNine.OddTwo.Small.Range.Fast4.HeadThree
open Finset LL
open Tri (Rows)
open Stripe3 (Listed)
open Stripe3.Two.Next (permutes permutes_ok)
open EFL13Geometry (Family)
open EFLOuter (mask mask_injective)
open Walk10.Batch (combine)
set_option maxHeartbeats 3200000
set_option maxRecDepth 8192

def avoidsHead (r w : Word) := w.all (fun e => !r.contains e)
def lowerRows (r : Word) := (pages ++ matching 0).filter (avoidsHead r)
def upperRows (r : Word) := (matching 3 ++ pages).filter (avoidsHead r)

theorem avoidsHeadOK {A B : Family} {r w : Word} (a : Listed A r) (b : Listed B w)
    (apart : Disjoint A B) : avoidsHead r w = true := by
  apply List.all_eq_true.mpr
  intro e h
  simp only [Bool.not_eq_true',Bool.eq_false_iff]
  intro j
  have hm := List.mem_toFinset.mpr h
  have jm := List.mem_toFinset.mpr (List.contains_iff_mem.mp j)
  unfold Listed at a b
  rw [← b] at hm
  rw [← a] at jm
  obtain ⟨M,m,eq⟩ := mem_image.mp hm
  obtain ⟨N,n,w'⟩ := mem_image.mp jm
  exact disjoint_left.mp apart n (mask_injective (eq.trans w'.symm) ▸ m)

def lowerCode (V : Deck) (w : Word) := combine 1 1 (stamp V w)
def upperCode (e : ℕ) (V : Deck) (w : Word) :=
  combine 1 (if w.contains e then 1 else 0) (stamp V w)
def lowerTable (r : Word) (V : Deck) := (lowerRows r).map (lowerCode V)
def upperTable (e : ℕ) (r : Word) (V : Deck) := (upperRows r).map (upperCode e V)


def Traces (n : ℕ) (X Y : List ℕ) : Prop :=
  ∀ x ∈ X, ∀ y ∈ Y, ∀ z ∈ Y, ∃ k < n, x.testBit k = true ∧ y.testBit k = true ∧ z.testBit k = true

theorem concrete {n : ℕ} {X Y : List ℕ} (h : cube n X Y = true) : Traces n X Y :=
  fun _ a _ b _ c => cubeOK h a b c

theorem combineTraces {n : ℕ} {X Z Y : List ℕ} (h : Traces n X Y) (k : Traces n Z Y) :
    Traces n (X ++ Z) Y := by
  intro x m
  rcases List.mem_append.mp m with a|a
  · exact h x a
  exact k x a

def compresses (X U : List ℕ) : Bool := X.all fun x => U.any fun u => (x &&& u) == u

theorem pullDown {X U : List ℕ} (h : compresses X U = true) {x : ℕ} (m : x ∈ X) :
    ∃ u ∈ U, ∀ k : ℕ, u.testBit k = true → x.testBit k = true := by
  obtain ⟨u,i,t⟩ := List.any_eq_true.mp (List.all_eq_true.mp h x m)
  refine ⟨u,i,fun k good => ?_⟩
  have b := congrArg (fun v : ℕ => v.testBit k) (beq_iff_eq.mp t)
  rw [Nat.testBit_and,good,Bool.and_true] at b
  exact b

theorem inflate {n : ℕ} {X Y U V : List ℕ} (a : compresses X U = true)
    (b : compresses Y V = true) (h : Traces n U V) : Traces n X Y := by
  intro x mx y my z mz
  obtain ⟨u,i,s⟩ := pullDown a mx
  obtain ⟨v,j,t⟩ := pullDown b my
  obtain ⟨w,l,r⟩ := pullDown b mz
  obtain ⟨k,q,g,f,e⟩ := h _ i _ j _ l
  exact ⟨k,q,s _ g,t _ f,r _ e⟩


/-- The low bit allows only pairs of rows sharing a specified edge. -/
theorem obtainVote {e : ℕ} {r x y z : Word} {V : Deck}
    (head : headOK r V = true)
    (all : Traces (V.length+1) (lowerTable r V) (upperTable e r V))
    (a : x ∈ upperRows r) (b : y ∈ upperRows r) (c : z ∈ lowerRows r)
    (apart : avoidsHead x y = true) :
    ∃ v : Bet, permutes roots v.2 = true ∧ fits v r ∧ fits v x ∧
      fits v y ∧ fits v z := by
  have mx : upperCode e V x ∈ upperTable e r V := List.mem_map_of_mem a
  have my : upperCode e V y ∈ upperTable e r V := List.mem_map_of_mem b
  have mz : lowerCode V z ∈ lowerTable r V := List.mem_map_of_mem c
  obtain ⟨k,limit,w,u,t⟩ := all _ mz _ mx _ my
  cases k with
  | zero =>
    simp only [upperCode,Walk10.Batch.low _ _ (by decide : 0 < 1)] at u t
    have xin : x.contains e = true := by
      by_contra h
      rw [ite_eq_right h] at u; simp at u
    have yin : y.contains e = true := by
      by_contra h
      rw [ite_eq_right h] at t; simp at t
    have h := List.all_eq_true.mp apart e (List.contains_iff_mem.mp yin)
    change (!x.contains e) = true at h
    rw [xin] at h
    contradiction
  | succ k =>
    rw [upperCode,Nat.add_comm k,Walk10.Batch.high] at u t
    rw [lowerCode,Nat.add_comm k,Walk10.Batch.high] at w
    have h := Nat.lt_of_succ_lt_succ limit
    unfold headOK at head
    have d := List.all_eq_true.mp head V[k] (List.getElem_mem h)
    simp only [Bool.and_eq_true] at d
    exact ⟨(V[k].1.chip,V[k].2),d.1.2,⟨V[k].1,rfl,d.2⟩,
      ⟨V[k].1,rfl,passRow h d.1.1 u⟩,⟨V[k].1,rfl,passRow h d.1.1 t⟩,
      ⟨V[k].1,rfl,passRow h d.1.1 w⟩⟩

theorem singleThree {r : Word} {V : Deck} {e : ℕ}
    (len : r.length = 3) (head : headOK r V = true)
    (all : Traces (V.length+1) (lowerTable r V) (upperTable e r V)) :
    FirstRows 3 [r] := by
  rintro n lo hi A s size name mem rep
  rw [List.mem_singleton] at mem
  subst name
  have ab : (A 1).card ≤ (A 0).card := s.sorted (by decide : (0 : Fin 4) ≤ 1)
  have bc : (A 2).card ≤ (A 1).card := s.sorted (by decide : (1 : Fin 4) ≤ 2)
  have cd : (A 3).card ≤ (A 2).card := s.sorted (by decide : (2 : Fin 4) ≤ 3)
  have mass := s.mass
  unfold Tri.total at mass
  have get (i : Fin 4) (ne : (0 : Fin 4) ≠ i)
      (h : (A i).card = 3 ∨ (A i).card = 2 ∨ (A i).card = 1) :
      ∃ x ∈ upperRows r, Listed (A i) x ∧ x.length = (A i).card := by
    obtain ⟨x,m,f,l⟩ := located (s.matchings i) (s.across i) rfl
    refine ⟨x,List.mem_filter.mpr ⟨?_,avoidsHeadOK rep f (s.apart _ _ ne)⟩,f,l⟩
    simp only [pages,List.mem_append]
    rcases h with g|g|g <;> rw [g] at m
    · exact .inl m
    · exact .inr (.inl m)
    exact .inr (.inr m)
  obtain ⟨x,a,a',ax⟩ := get 1 (by decide) (by omega)
  obtain ⟨y,b,b',by'⟩ := get 2 (by decide) (by omega)
  obtain ⟨z,m,c',cz⟩ := located (s.matchings 3) (s.across 3) rfl
  have c : z ∈ lowerRows r := by
    refine List.mem_filter.mpr ⟨?_,avoidsHeadOK rep c' (s.apart 0 3 (by decide))⟩
    simp only [pages,List.mem_append]
    rcases (show (A 3).card = 2 ∨ (A 3).card = 1 ∨ (A 3).card = 0 by omega)
      with g|g|g <;> rw [g] at m
    · exact .inl (.inl m)
    · exact .inl (.inr m)
    exact .inr m
  obtain ⟨v,pm,i,j,k,l⟩ := obtainVote head all a b c
    (avoidsHeadOK a' b' (s.apart 1 2 (by decide)))
  obtain ⟨σ,move,transport⟩ := permutes_ok listed pm
  obtain ⟨p,hp,h,eq⟩ := v.1.backed
  left
  refine ⟨p,hp,by omega,σ,move.nine,move.triples,?_⟩
  have std := s.move move.nine move.triples
  intro u
  rw [eq]
  rcases fourIdx u with rfl|rfl|rfl|rfl
  · exact sound _ _ i _ (std.matchings 0) (std.across 0) (transport rep)
      ((send_size σ (A 0)).trans (size.trans len.symm))
  · exact sound _ _ j _ (std.matchings 1) (std.across 1) (transport a')
      ((send_size σ (A 1)).trans ax.symm)
  · exact sound _ _ k _ (std.matchings 2) (std.across 2) (transport b')
      ((send_size σ (A 2)).trans by'.symm)
  exact sound _ _ l _ (std.matchings 3) (std.across 3) (transport c')
    ((send_size σ (A 3)).trans cz.symm)

theorem mergeThree {xs ys : List Word} (h : FirstRows 3 xs) (i : FirstRows 3 ys) :
    FirstRows 3 (xs ++ ys) := by
  intro n lo hi A s eq x m l
  rcases List.mem_append.mp m with a|a
  · exact h n lo hi A s eq x a l
  exact i n lo hi A s eq x a l

end EFL13M33Three.QuadNine.OddTwo.Small.Range.Fast4.HeadThree
