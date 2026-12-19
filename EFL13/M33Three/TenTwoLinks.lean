module
public import EFL13.M33Three.TenTwoStep

@[expose] public section
namespace EFL13M33Three.TenTwo
open EFL13Geometry EFL13RankSixCatalogue EFL13M33Stars Finset
structure Link where
  x : Fin 13
  y : Fin 13
  j : Nat
  fw : Nat
  bw : Nat

def point (w : Nat) (x : Fin 13) : Fin 13 := Fin.ofNat 13 ((w >>> (4*x.val)) &&& 15)
def candidates (s : State) := (List.finRange 13).flatMap (fun x =>
  ((List.finRange 13).filter (fun y => decide (2 ≤ x.val ∧ x<y) &&
    (s.1++s.2).all (fun n => decide ((line n ∩ added x y).card ≤ 1)))).map (fun y => (x,y)))

def valid (s : State) (next : List State) (l : Link) : Bool :=
  let f := point l.fw
  let g := point l.bw
  let z := next[l.j]!
  decide (l.j < next.length) &&
    decide (∀ p : Fin 13, g (f p)=p ∧ f (g p)=p) && f 0 == 0 && f 1 == 1 &&
    (decoded s.1).image (fun T => T.image f) == decoded z.1 &&
    (insert (added l.x l.y) (decoded s.2)).image (fun T => T.image f) == decoded z.2

def checked (s : State) (next : List State) (links : List Link) :=
  candidates s == links.map (fun l => (l.x,l.y)) && links.all (valid s next)

theorem step_of_checked {s : State} {next : List State} {links : List Link}
    (ok : checked s next links = true) : Step s next := by
  intro x y allow
  obtain ⟨low,order,compat⟩ := allow
  have candidate : (x,y) ∈ candidates s := by
    refine List.mem_flatMap.mpr ⟨x,by simp,List.mem_map.mpr ⟨y,List.mem_filter.mpr ⟨by simp,?_⟩,rfl⟩⟩
    apply Bool.and_eq_true_iff.mpr
    refine ⟨decide_eq_true ⟨low,order⟩,List.all_eq_true.mpr (fun n hn => decide_eq_true ?_)⟩
    exact compat _ (mem_image_of_mem _ (List.mem_toFinset.mpr hn))
  obtain ⟨cov,audit⟩ := Bool.and_eq_true_iff.mp ok
  rw [beq_iff_eq.mp cov] at candidate
  obtain ⟨l,hl,e⟩ := List.mem_map.mp candidate
  have good := List.all_eq_true.mp audit _ hl
  simp only [valid,Bool.and_eq_true,beq_iff_eq,decide_eq_true_eq] at good
  obtain ⟨⟨⟨⟨⟨inRange,inv⟩,zero⟩,one⟩,red⟩,blue⟩ := good
  let τ : Equiv.Perm (Fin 13) := ⟨point l.fw,point l.bw,fun i => (inv i).1,fun i => (inv i).2⟩
  have imageEq (F : Family) : permFamily τ F = F.image (fun M => M.image (point l.fw)) := by
    apply image_congr
    intro L _
    change L.map τ.toEmbedding=L.image (point l.fw)
    exact map_eq_image _ _
  have mem : next[l.j]! ∈ next := by simp [List.getElem!_eq_getElem?_getD,List.getElem?_eq_getElem inRange]
  refine ⟨_,mem,τ,zero,one,(imageEq _).trans red,?_⟩
  rw [← show l.x=x from congrArg Prod.fst e,← show l.y=y from congrArg Prod.snd e]
  exact (imageEq _).trans blue
end EFL13M33Three.TenTwo
