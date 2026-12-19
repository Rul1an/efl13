module
public import EFL13.M33Three.SevenBits
@[expose] public section
namespace EFL13M33Three.NineSplit
open EFL13Geometry EFL13Completion Finset
open EFL13RankSixCatalogue EFL13M33Stars Seven

def Kind (k : Bool) (a b c : Fin 13) (L : Line) :=
  L.card = 3 ∧ b ∉ L ∧ c ∉ L ∧ (a ∈ L ↔ k = true)

instance (k : Bool) (a b c : Fin 13) (L : Line) : Decidable (Kind k a b c L) := by
  unfold Kind
  infer_instance

def pool9 (k : Bool) : List Nat :=
  if k then (List.range 10).flatMap (fun x =>
    (List.range' (x+1) (9-x)).map (fun y => mask 10 ||| mask x ||| mask y))
  else (List.range 10).flatMap (fun x => (List.range' (x+1) (9-x)).flatMap
    (fun y => (List.range' (y+1) (9-y)).map (fun z => mask x ||| mask y ||| mask z)))

set_option maxHeartbeats 0 in
theorem pool_exact (k : Bool) : decoded (pool9 k) =
    ((univ : Line).powersetCard 3).filter (Kind k 10 11 12) := by
  cases k <;> decide +kernel

def Fix (σ : Equiv.Perm (Fin 13)) (a b c : Fin 13) := σ a = 10 ∧ σ b = 11 ∧ σ c = 12

def Step9 (k : Bool) (s : List Nat) (next : Layer) :=
  ∀ L, Kind k 10 11 12 L → (∀ M ∈ decoded s, (L ∩ M).card ≤ 1) →
    ∃ z ∈ next, ∃ σ : Equiv.Perm (Fin 13),
      Fix σ 10 11 12 ∧ permFamily σ (insert L (decoded s)) = decoded z

def fits9 (s : List Nat) (next : Layer) (l : Link) : Bool :=
  decide (l.j < next.length) && inverse l.fw l.bw && inverse l.bw l.fw &&
  raw l.fw 10 == 10 && raw l.fw 11 == 11 && raw l.fw 12 == 12 &&
  ((l.t::s).map (turn l.fw)).toFinset == next[l.j]!.toFinset

def choices9 (k : Bool) (s : List Nat) := (pool9 k).filter (fun t =>
  s.all (fun m => decide ((line (t &&& m)).card ≤ 1)))

theorem move9 {k : Bool} {s : List Nat} {next : Layer} (links : List Link)
    (cov : choices9 k s = links.map Link.t)
    (pass : links.all (fits9 s next) = true) : Step9 k s next := by
  intro L h sep
  have mem : L ∈ decoded (pool9 k) := by
    rw [pool_exact]
    exact mem_filter.mpr ⟨mem_powersetCard.mpr ⟨subset_univ _,h.1⟩,h⟩
  obtain ⟨m,hm,rfl⟩ := mem_image.mp mem
  have cand : m ∈ choices9 k s := by
    refine List.mem_filter.mpr ⟨List.mem_toFinset.mp hm,List.all_eq_true.mpr ?_⟩
    intro n hn
    have eq : line (m &&& n) = line m ∩ line n := by
      ext p
      rw [mem_line,mem_inter,mem_line,mem_line,Nat.testBit_and,Bool.and_eq_true]
    rw [eq]
    exact decide_eq_true (sep _ (mem_image.mpr ⟨n,List.mem_toFinset.mpr hn,rfl⟩))
  rw [cov] at cand
  obtain ⟨l,hl,rfl⟩ := List.mem_map.mp cand
  have check := List.all_eq_true.mp pass _ hl
  simp only [fits9,Bool.and_eq_true,beq_iff_eq,decide_eq_true_eq] at check
  obtain ⟨⟨⟨⟨⟨⟨bound,fg⟩,gf⟩,a⟩,b⟩,c⟩,eq⟩ := check
  let σ : Equiv.Perm (Fin 13) := ⟨TenTwo.point l.fw,TenTwo.point l.bw,
    fun i => (point_spec fg i).2,fun i => (point_spec gf i).2⟩
  have member : next[l.j]! ∈ next := by
    simp [List.getElem!_eq_getElem?_getD,List.getElem?_eq_getElem bound]
  refine ⟨_,member,σ,⟨Fin.ext ((point_spec fg 10).1.trans a),Fin.ext ((point_spec fg 11).1.trans b),
    Fin.ext ((point_spec fg 12).1.trans c)⟩,?_⟩
  rw [← show decoded (l.t::s) = insert (line l.t) (decoded s) by simp [decoded],
      ← moved fg _ σ (fun _ => rfl)]
  exact congrArg (fun A : Finset Nat => A.image line) eq
end EFL13M33Three.NineSplit
