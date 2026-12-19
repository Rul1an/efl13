module
public import EFL13.M33Three.GridBound
@[expose] public section
namespace EFL13M33Three.Outside.Regular
open EFL13Geometry EFL13Completion Finset
variable {Q K S : Family} {h k x y : Fin 13} {A B C D E L : Line} {c : Line → Fin 6}
theorem Grid.topBound (g : Grid Q A B C D h k x y) (lin : Linear Q) (cap : ∀ p, degree Q p ≤ 4) (tl : L ∈ tri Q) :
    (touch (tri Q) L).card ≤ 6 + (if h ∈ L then 1 else 0) + (if k ∈ L then 1 else 0) := by
  have le := sum_le_sum (s:=L) (fun p _ => show degree (tri Q) p ≤
       3 + (if h = p then 1 else 0) + (if k = p then 1 else 0) from by
    have := deg_mono (Subset.rfl : tri Q ⊆ tri Q) p
    have := cap p
    have e := g.high p
    split_ifs <;> omega)
  rw [sum_add_distrib,sum_add_distrib,sum_const,smul_eq_mul,(mem_filter.mp tl).2,sum_ite_eq,sum_ite_eq] at le
  have := touch_score lin (Subset.rfl : tri Q ⊆ tri Q) tl
  omega

set_option maxHeartbeats 850000 in
theorem Grid.hubsBound (g : Grid Q A B C D h k x y) (lin : Linear Q) (cap : ∀ p, degree Q p ≤ 4) (crit : Critical (tri Q)) :
    ∃ K E, Hubs Q K A B E h k := by
  obtain ⟨E,le,nh,nk,ae,be,ce,de⟩ := g.fifthBound lin cap crit
  obtain ⟨ab,ac,ad,bc,bd,cd⟩ := g.ne
  have ea := (adjacent_data ae).1
  have eb := (adjacent_data be).1
  have ec := (adjacent_data ce).1
  have ed := (adjacent_data de).1
  let K : Family := {E,A,B,C,D}
  have five : K.card = 5 := by simp [K,ea,eb,ec,ed,ab,ac,ad,bc,bd,cd]
  have low (L) (hl : L ∈ K) : LowLine (tri Q) L := by
    simp only [K,mem_insert,mem_singleton] at hl
    rcases hl with rfl|rfl|rfl|rfl|rfl
    · exact le
    · exact g.la
    · exact g.lb
    · exact g.lc
    · exact g.ld
  have block : Block (tri Q) K := by
    refine ⟨low,?_⟩
    have ab' := arm_adj g.lb.1 ab g.xa g.xb
    have ac' := arm_adj g.lc.1 ac g.ha g.hc
    have ad' := hit_from g.la.1 ad (g.cross crit).1
    have bc' := hit_from g.lb.1 bc (g.cross crit).2
    have bd' := arm_adj g.ld.1 bd g.kb g.kd
    have cd' := arm_adj g.ld.1 cd g.yc g.yd
    intro X kx Y ky ne
    simp only [K,mem_insert,mem_singleton] at kx ky
    have := adjacent_sym g.la.1 ae
    have := adjacent_sym g.lb.1 be
    have := adjacent_sym g.lc.1 ce
    have := adjacent_sym g.ld.1 de
    have := adjacent_sym g.la.1 ab'
    have := adjacent_sym g.la.1 ac'
    have := adjacent_sym g.ld.1 ad'
    have := adjacent_sym g.lc.1 bc'
    have := adjacent_sym g.lb.1 bd'
    have := adjacent_sym g.lc.1 cd'
    grind only
  have a : A ∈ K := by simp [K]
  have b : B ∈ K := by simp [K]
  have e : E ∈ K := by simp [K]
  have hk : h ≠ k := fun z => g.ak (z ▸ g.ha)
  have hu : K.filter (h ∈ ·) = {A,C} := by
    ext M
    simp only [K,mem_filter,mem_insert,mem_singleton]
    have := g.ha
    have := g.hc
    have := g.bh
    have := g.dh'
    grind only
  have kv : K.filter (k ∈ ·) = {B,D} := by
    ext M
    simp only [K,mem_filter,mem_insert,mem_singleton]
    have := g.kb
    have := g.kd
    have := g.ak
    have := g.ck
    grind only
  refine ⟨K,E,block,five,a,b,e,hk,hub_set block five a g.ha g.dh (by rw [hu]; simp [ac]),
    hub_set block five b g.kb g.dk (by rw [kv]; simp [bd]),?_⟩
  intro L rl
  obtain ⟨tl,nl⟩ := mem_sdiff.mp rl
  have bound := g.topBound lin cap tl
  have cut := split_touch Q K L
  let J := touch (tri Q) L ∩ K
  have reach (T) (kt : T ∈ K) (p) (pt : p ∈ T) (pl : p ∈ L) : T ∈ J :=
    mem_inter.mpr ⟨arm_adj (low T kt).1 (fun z => nl (z.symm ▸ kt)) pl pt,kt⟩
  have uh : h ∈ L → A ∈ J ∧ C ∈ J :=
    fun z => ⟨reach A a h g.ha z,reach C (by simp [K]) h g.hc z⟩
  have vk : k ∈ L → B ∈ J ∧ D ∈ J :=
    fun z => ⟨reach B b k g.kb z,reach D (by simp [K]) k g.kd z⟩
  have add : L ∈ extNbr (tri Q) K E → E ∈ J :=
    fun z => mem_inter.mpr ⟨adjacent_sym le.1 (mem_sdiff.mp z).1,e⟩
  have js : J.card = ∑ T ∈ K, if T ∈ J then 1 else 0 := by
    rw [← card_filter]
    congr 1
    ext T; simp [J,and_comm]
  unfold K at js
  rw [sum_insert (by simp [ea,eb,ec,ed]),sum_insert (by simp [ab,ac,ad]),
    sum_insert (by simp [bc,bd]),sum_insert (by simp [cd]),sum_singleton] at js
  change _ + J.card = _ at cut
  grind (splits := 24) only
end EFL13M33Three.Outside.Regular
