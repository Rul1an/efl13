module
public import EFL13.M33Three.ReciprocalTwoBatchOddExcept
public import EFL13.M33Three.ReciprocalTwoBatchGridSquare
@[expose] public section

namespace EFL13M33Three.QuadNine.OddTwo.Small.Range
open Walk10 Walk10.Batch Walk10.Few
set_option maxHeartbeats 3200000
set_option maxRecDepth 8192

/-- A common set of tickets for three rows.  The first may use an arbitrary
    row table X.  Both others use the same table Y. -/
def cube (n : ℕ) (X Y : List ℕ) : Bool :=
  let B : List Card10 := Y.map (fun v => (0,v))
  let cols := pack (B.length+1) Prod.snd B
  let planes := (List.range n).map (fun k => (k,squared B ((cols >>> k) &&& oneGrid B)))
  let target := pack (B.length+1) (fun _ => 2^B.length - 1) B
  decide (n ≤ B.length) && X.all (fun r => combine333 r planes == target)

theorem cubeOK {n x y z : ℕ} {X Y : List ℕ} (h : cube n X Y = true)
    (a : x ∈ X) (b : y ∈ Y) (c : z ∈ Y) :
    ∃ k < n, x.testBit k = true ∧ y.testBit k = true ∧ z.testBit k = true := by
  let B : List Card10 := Y.map (fun v => (0,v))
  obtain ⟨j,hj,bj⟩ := position (show (0,y) ∈ B from List.mem_map_of_mem b) (B.length+1)
  obtain ⟨l,hl,bl⟩ := position (show (0,z) ∈ B from List.mem_map_of_mem c) (B.length+1)
  unfold cube at h
  obtain ⟨sz,all⟩ := Bool.and_eq_true_iff.mp h
  have size : n ≤ B.length := of_decide_eq_true sz
  have eq := beq_iff_eq.mp (List.all_eq_true.mp all x a)
  have f : (pack (B.length+1) (fun _ => 2^B.length-1) B).testBit ((B.length+1)*j+l) = true := by
    rw [bj _ _ (by omega),Nat.testBit_two_pow_sub_one]
    exact decide_eq_true hl
  unfold B at f
  rw [← eq] at f
  obtain ⟨k,v,mem,hit,lit⟩ := hit333 f
  obtain ⟨p,hp,e⟩ := List.mem_map.mp mem
  simp only [Prod.mk.injEq] at e
  obtain ⟨rfl,rfl⟩ := e
  have lim : p < n := List.mem_range.mp hp
  obtain ⟨u,w⟩ := squareHit hj hl lit
  simp only [Nat.testBit_and,Nat.testBit_shiftRight,Bool.and_eq_true] at u w
  refine ⟨p,lim,hit,?_,?_⟩
  · change (Prod.snd ((0,y) : Card10)).testBit p = true
    rw [← bj Prod.snd p (by omega : p < B.length + 1),Nat.add_comm ((B.length+1)*j) p]
    exact u.1
  change (Prod.snd ((0,z) : Card10)).testBit p = true
  rw [← bl Prod.snd p (by omega : p < B.length + 1),Nat.add_comm ((B.length+1)*l) p]
  exact w.1

end EFL13M33Three.QuadNine.OddTwo.Small.Range

namespace EFL13M33Three.QuadNine.OddTwo.Small.Range
open Finset LL
open Tri (Rows)
open Stripe3 (Listed)
open Stripe3.Two (act)
open Stripe3.Two.Next (permutes permutes_ok)
open Walk10.Batch (combine low high)
set_option maxHeartbeats 3200000
set_option maxRecDepth 8192

structure Chip where
  w : ℕ
  pool : CellList
  pass : safe w pool = true
  nd : pool.Nodup
  backed : ∃ p ∈ bank, p.first = 7 ∧ p.H = make w pool pass

abbrev Bet := Chip × ℕ
abbrev Word := List ℕ

def trial (v : Bet) (r : Word) : Bool := permit v.1.w v.1.pool (act v.2 r) r.length

def tokens (r : Word) : List Bet → ℕ
  | [] => 0
  | v::V => combine 1 (if trial v r then 1 else 0) (tokens r V)

theorem triple {x y z : Word} {k : ℕ} {V : List Bet}
    (a : (tokens x V).testBit k = true) (b : (tokens y V).testBit k = true)
    (c : (tokens z V).testBit k = true) :
    ∃ v ∈ V, trial v x = true ∧ trial v y = true ∧ trial v z = true := by
  induction V generalizing k with
  | nil => simp [tokens] at a
  | cons v V ih =>
    cases k with
    | zero =>
      simp only [tokens,Walk10.Batch.low _ _ (by decide : 0 < 1)] at a b c
      refine ⟨v,List.mem_cons_self,?_,?_,?_⟩
      · by_contra! h
        simp [h] at a
      · by_contra! h
        simp [h] at b
      by_contra! h
      simp [h] at c
    | succ k =>
      rw [tokens,Nat.add_comm k,Walk10.Batch.high] at a b c
      obtain ⟨u,m,h⟩ := ih a b c
      exact ⟨u,List.mem_cons_of_mem _ m,h⟩

def shown (r : Word) (V : List Bet) := V.all (fun v => permutes roots v.2 && trial v r)
def pages := matching 2 ++ matching 1
def table (V : List Bet) := pages.map (fun x => tokens x V)
def cert (r : Word) (V : List Bet) :=
  shown r V && cube V.length (table V) (table V)

theorem winBet {r x y z : Word} {V : List Bet} (pass : cert r V = true)
    (a : x ∈ pages) (b : y ∈ pages) (c : z ∈ pages) :
    ∃ v : Bet, permutes roots v.2 = true ∧ trial v r = true ∧ trial v x = true ∧
      trial v y = true ∧ trial v z = true := by
  obtain ⟨head,all⟩ := Bool.and_eq_true_iff.mp pass
  have mapped {w : Word} (h : w ∈ pages) : tokens w V ∈ table V := List.mem_map_of_mem h
  obtain ⟨_,_,u,t,l⟩ := cubeOK all (mapped a) (mapped b) (mapped c)
  obtain ⟨v,m,h⟩ := triple u t l
  obtain ⟨g,f⟩ := Bool.and_eq_true_iff.mp (List.all_eq_true.mp head v m)
  exact ⟨v,g,f,h⟩

def Ready (r : Word) := ∃ V, cert r V = true

theorem single {r : Word} (len : r.length = 2) (test : Ready r) :
    FirstRows 2 [r] := by
  rintro n lo _ A s size name mem rep
  rw [List.mem_singleton] at mem
  subst name
  have ab : (A 1).card ≤ (A 0).card := s.sorted (by decide : (0 : Fin 4) ≤ 1)
  have bc : (A 2).card ≤ (A 1).card := s.sorted (by decide : (1 : Fin 4) ≤ 2)
  have cd : (A 3).card ≤ (A 2).card := s.sorted (by decide : (2 : Fin 4) ≤ 3)
  have mass := s.mass
  unfold Tri.total at mass
  have get (i : Fin 4) (h : (A i).card = 2 ∨ (A i).card = 1) :
      ∃ x ∈ pages, Listed (A i) x ∧ x.length = (A i).card := by
    obtain ⟨x,m,e,l⟩ := located (s.matchings i) (s.across i) rfl
    refine ⟨x,List.mem_append.mpr ?_,e,l⟩
    rcases h with g|g <;> rw [g] at m
    · exact .inl m
    exact .inr m
  obtain ⟨x,a,a',ax⟩ := get 1 (by omega)
  obtain ⟨y,b,b',by'⟩ := get 2 (by omega)
  obtain ⟨z,c,c',cz⟩ := get 3 (by omega)
  obtain ⟨V,h⟩ := test
  obtain ⟨v,m,i,j,k,l⟩ := winBet h a b c
  obtain ⟨σ,move,transport⟩ := permutes_ok listed m
  obtain ⟨p,hp,e,eq⟩ := v.1.backed
  left
  refine ⟨p,hp,by omega,σ,move.nine,move.triples,?_⟩
  intro u
  rw [eq]
  rcases fourIdx u with rfl|rfl|rfl|rfl
  · exact permitOK v.1.pass v.1.nd (transport rep) (by rw [send_size,size,← len];exact i)
  · exact permitOK v.1.pass v.1.nd (transport a') (by rw [send_size,← ax];exact j)
  · exact permitOK v.1.pass v.1.nd (transport b') (by rw [send_size,← by'];exact k)
  exact permitOK v.1.pass v.1.nd (transport c') (by rw [send_size,← cz];exact l)

end EFL13M33Three.QuadNine.OddTwo.Small.Range

namespace EFL13M33Three.QuadNine.OddTwo.Small.Range
set_option maxHeartbeats 6200000
set_option maxRecDepth 8192
def chip0 : Chip := ⟨w0,cells0,safe0,by decide +kernel, ⟨⟨H0,7,robust0⟩,by unfold bank; exact List.mem_cons_self,rfl,rfl⟩⟩
def chip1 : Chip := ⟨w1,cells1,safe1,by decide +kernel, ⟨⟨H1,7,robust1⟩,by unfold bank; exact List.mem_cons_of_mem _ (List.mem_cons_self),rfl,rfl⟩⟩
def chip3 : Chip := ⟨w3,cells3,safe3,by decide +kernel, ⟨⟨H3,7,robust3⟩,by unfold bank; exact List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_self))),rfl,rfl⟩⟩
def chip4 : Chip := ⟨w4,cells4,safe4,by decide +kernel, ⟨⟨H4,7,robust4⟩,by unfold bank; exact List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_self)))),rfl,rfl⟩⟩
def chip5 : Chip := ⟨w5,cells5,safe5,by decide +kernel, ⟨⟨H5,7,robust5⟩,by unfold bank; exact List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_self))))),rfl,rfl⟩⟩
def chip6 : Chip := ⟨w6,cells6,safe6,by decide +kernel, ⟨⟨H6,7,robust6⟩,by unfold bank; exact List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_self)))))),rfl,rfl⟩⟩
def chip7 : Chip := ⟨w7,cells7,safe7,by decide +kernel, ⟨⟨H7,7,robust7⟩,by unfold bank; exact List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_self))))))),rfl,rfl⟩⟩
def chip8 : Chip := ⟨w8,cells8,safe8,by decide +kernel, ⟨⟨H8,7,robust8⟩,by unfold bank; exact List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_self)))))))),rfl,rfl⟩⟩
def chip9 : Chip := ⟨w9,cells9,safe9,by decide +kernel, ⟨⟨H9,7,robust9⟩,by unfold bank; exact List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_self))))))))),rfl,rfl⟩⟩
def chip10 : Chip := ⟨w10,cells10,safe10,by decide +kernel, ⟨⟨H10,7,robust10⟩,by unfold bank; exact List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_self)))))))))),rfl,rfl⟩⟩
def chip11 : Chip := ⟨w11,cells11,safe11,by decide +kernel, ⟨⟨H11,7,robust11⟩,by unfold bank; exact List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_self))))))))))),rfl,rfl⟩⟩
end EFL13M33Three.QuadNine.OddTwo.Small.Range

namespace EFL13M33Three.QuadNine.OddTwo.Small.Range

theorem joinChecks {xs ys : List Word} (h : FirstRows 2 xs) (i : FirstRows 2 ys) :
    FirstRows 2 (xs ++ ys) := by
  intro n lo hi A s eq x m l
  rcases List.mem_append.mp m with a|a
  · exact h n lo hi A s eq x a l
  exact i n lo hi A s eq x a l

theorem collectChecks
    (c0 : FirstRows 2 [[10,33]]) (c1 : FirstRows 2 [[33,66]])
    (c2 : FirstRows 2 [[33,192]]) (c3 : FirstRows 2 [[10,20]])
    (c4 : FirstRows 2 [[10,36]]) (c5 : FirstRows 2 [[10,96]])
    (c6 : FirstRows 2 [[34,68]]) (c7 : FirstRows 2 [[34,72]])
    (c8 : FirstRows 2 [[34,192]]) (c9 : FirstRows 2 [[96,384]]) :
    FirstRows 2 heads2 :=
  joinChecks c0 (joinChecks c1 (joinChecks c2 (joinChecks c3 (joinChecks c4
    (joinChecks c5 (joinChecks c6 (joinChecks c7 (joinChecks c8 c9))))))))
end EFL13M33Three.QuadNine.OddTwo.Small.Range
