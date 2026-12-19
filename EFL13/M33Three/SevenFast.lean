module
public import EFL13.M33Three.SevenBits
@[expose] public section
namespace EFL13M33Three.Seven
open EFL13Geometry EFL13Completion EFL13RankSixCatalogue EFL13M33Stars Outside Outside.Regular Finset
def fast (s : List Nat) (next : Layer) (l : Link) : Bool :=
  decide (l.j < next.length) && inverse l.fw l.bw && inverse l.bw l.fw &&
  raw l.fw 12 == 12 && ((l.t::s).map (turn l.fw)).toFinset == next[l.j]!.toFinset

def saturated (s : List Nat) :=
  (List.finRange 13).filter (fun x => decide (1 < ((decoded s).filter (x ∈ ·)).card))

def quick (s : List Nat) := ts.filter (fun t =>
  s.all (fun m => decide ((line (t &&& m)).card ≤ 1)) &&
  (saturated s).all (fun x => !t.testBit x.val))

theorem quick_mem {s : List Nat} {t : Nat} (ht : t ∈ ts) (h : allowed (decoded s) (line t)) :
    t ∈ quick s := by
  refine List.mem_filter.mpr ⟨ht,Bool.and_eq_true_iff.mpr ⟨List.all_eq_true.mpr ?_,List.all_eq_true.mpr ?_⟩⟩
  · intro m hm
    have eq : line (t &&& m) = line t ∩ line m := by
      ext p
      rw [mem_line,mem_inter,mem_line,mem_line,Nat.testBit_and,Bool.and_eq_true]
    rw [eq]
    exact decide_eq_true (h.2.2.1 _ (mem_image.mpr ⟨m,List.mem_toFinset.mpr hm,rfl⟩))
  intro x hx
  have large := of_decide_eq_true (List.mem_filter.mp hx).2
  have no : t.testBit x.val ≠ true := fun yes => (not_lt.mpr (h.2.2.2 x (mem_line.mpr yes))) large
  simpa using no

theorem fast_step {s : List Nat} {next : Layer} (links : List Link)
    (cov : quick s = links.map Link.t)
    (pass : links.all (fast s next) = true) : Step s next := by
  intro L h
  have mem : L ∈ decoded ts := by
    rw [total]
    exact mem_powersetCard.mpr ⟨fun x hx => mem_erase.mpr ⟨fun e => h.2.1 (e ▸ hx),mem_univ _⟩,h.1⟩
  obtain ⟨m,hm,rfl⟩ := mem_image.mp mem
  have cand := quick_mem (List.mem_toFinset.mp hm) h
  rw [cov] at cand
  obtain ⟨l,hl,rfl⟩ := List.mem_map.mp cand
  have check := List.all_eq_true.mp pass _ hl
  simp only [fast,Bool.and_eq_true,beq_iff_eq,decide_eq_true_eq] at check
  obtain ⟨⟨⟨⟨bound,fg⟩,gf⟩,fix⟩,eq⟩ := check
  let σ : Equiv.Perm (Fin 13) := ⟨TenTwo.point l.fw,TenTwo.point l.bw,
    fun i => (point_spec fg i).2,fun i => (point_spec gf i).2⟩
  have member : next[l.j]! ∈ next := by
    simp [List.getElem!_eq_getElem?_getD,List.getElem?_eq_getElem bound]
  refine ⟨_,member,σ,Fin.ext ((point_spec fg 12).1.trans fix),?_⟩
  rw [← show decoded (l.t::s) = insert (line l.t) (decoded s) by simp [decoded],
      ← moved fg _ σ (fun _ => rfl)]
  exact congrArg (fun A : Finset Nat => A.image line) eq
end EFL13M33Three.Seven
