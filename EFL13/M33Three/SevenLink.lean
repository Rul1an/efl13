module
public import EFL13.M33Three.TenTwoLinks
public import EFL13.M33Three.AlmostCore
@[expose] public section
namespace EFL13M33Three.Seven
open EFL13Geometry EFL13Completion EFL13RankSixCatalogue EFL13M33Stars Outside Outside.Regular Finset
def allowed (F : Family) (L : Line) :=
  L.card = 3 ∧ (12 : Fin 13) ∉ L ∧ (∀ M ∈ F, (L ∩ M).card ≤ 1) ∧
  ∀ x ∈ L, (F.filter (x ∈ ·)).card ≤ 1

instance (F : Family) (L : Line) : Decidable (allowed F L) := by unfold allowed; infer_instance

abbrev Layer := List (List Nat)
def Step (s : List Nat) (next : Layer) :=
  ∀ L, allowed (decoded s) L → ∃ z ∈ next, ∃ σ : Equiv.Perm (Fin 13),
    σ 12 = 12 ∧ permFamily σ (insert L (decoded s)) = decoded z

def ts := (List.range 12).flatMap (fun x => ((List.range' (x+1) (11-x)).flatMap
  (fun y => (List.range' (y+1) (11-y)).map (fun z => mask x ||| mask y ||| mask z))))
set_option maxHeartbeats 0 in
theorem total : decoded ts = ((univ : Line).erase 12).powersetCard 3 := by decide +kernel

structure Link where
  t : Nat
  j : Nat
  fw : Nat
  bw : Nat

def valid (s : List Nat) (next : Layer) (l : Link) : Bool :=
  let f := TenTwo.point l.fw
  let g := TenTwo.point l.bw
  decide (l.j < next.length) &&
    decide (∀ p : Fin 13, g (f p)=p ∧ f (g p)=p) && f 12 == 12 &&
    (insert (line l.t) (decoded s)).image (fun T => T.image f) == decoded next[l.j]!

def candidates (s : List Nat) := ts.filter (fun t => decide (allowed (decoded s) (line t)))

theorem step {s : List Nat} {next : Layer} (links : List Link)
    (cov : candidates s = links.map Link.t)
    (pass : links.all (valid s next) = true) : Step s next := by
  intro L h
  have mem : L ∈ decoded ts := by
    rw [total]
    exact mem_powersetCard.mpr ⟨fun x hx => mem_erase.mpr ⟨fun e => h.2.1 (e ▸ hx),mem_univ _⟩,h.1⟩
  obtain ⟨m,hm,rfl⟩ := mem_image.mp mem
  have cand : m ∈ candidates s := List.mem_filter.mpr ⟨List.mem_toFinset.mp hm,decide_eq_true h⟩
  rw [cov] at cand
  obtain ⟨l,hl,rfl⟩ := List.mem_map.mp cand
  have check := List.all_eq_true.mp pass _ hl
  simp only [valid,Bool.and_eq_true,beq_iff_eq,decide_eq_true_eq] at check
  obtain ⟨⟨⟨bound,inv⟩,fix⟩,eq⟩ := check
  let σ : Equiv.Perm (Fin 13) := ⟨TenTwo.point l.fw,TenTwo.point l.bw,fun i => (inv i).1,fun i => (inv i).2⟩
  have member : next[l.j]! ∈ next := by
    simp [List.getElem!_eq_getElem?_getD,List.getElem?_eq_getElem bound]
  refine ⟨_,member,σ,fix,?_⟩
  rw [← eq]
  apply image_congr
  intro T _
  exact map_eq_image _ _
end EFL13M33Three.Seven
