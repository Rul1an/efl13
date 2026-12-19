module
public import EFL13.C9.Batch0
public import EFL13.C9.Batch1
@[expose] public section

namespace EFL13C9

def listed (k : Key) : Prop :=
  (k.1 = (0,3,4) ∧ ∃ g ∈ groups0, g.1 = k.2.1 ∧ ∃ r ∈ g.2, r.last = k.2.2) ∨
  (k.1 = (3,4,5) ∧ ∃ g ∈ groups1, g.1 = k.2.1 ∧ ∃ r ∈ g.2, r.last = k.2.2)

private theorem locates {a b c : EFL13C9.Row}
    {groups : List (EFL13C9.Row × List Cert)}
    (cover : (candidateRows 1).all (fun b => groups.any (fun g => decide (g.1 = b))) = true)
    (sound : List.Forall (fun g => shardCheck a g.1 g.2 = true) groups)
    (hb : b ∈ candidateRows 1) (hc : c ∈ lastRows a b) :
    ∃ g ∈ groups, g.1 = b ∧ ∃ r ∈ g.2, r.last = c := by
  obtain ⟨g, hg, he⟩ := List.any_eq_true.mp (List.all_eq_true.mp cover b hb)
  have he' : g.1 = b := of_decide_eq_true he
  have hc' : c ∈ lastRows a g.1 := by rwa [he']
  have tests := (List.forall_iff_forall_mem.mp sound) g hg
  have first := (Bool.and_eq_true_iff.mp tests).1
  obtain ⟨r, hr, hrc⟩ := List.any_eq_true.mp (List.all_eq_true.mp first c hc')
  exact ⟨g,hg,he',r,hr,of_decide_eq_true hrc⟩

theorem domain_listed {k : Key} (h : Domain k) : listed k := by
  rcases k with ⟨a,b,c⟩
  rcases h with ⟨ha, _, hb, hc, hcol, hused⟩
  have hb' := mem_candidates.mpr hb
  have hc' := mem_lastRows.mpr ⟨hc, hcol, hused⟩
  simp only [front, List.mem_cons, List.not_mem_nil, or_false] at ha
  rcases ha with rfl | rfl
  · exact Or.inl ⟨rfl, locates groups0_coverage groups0_sound hb' hc'⟩
  · exact Or.inr ⟨rfl, locates groups1_coverage groups1_sound hb' hc'⟩

private def groupDomain (a : EFL13C9.Row) (gs : List (EFL13C9.Row × List Cert)) : Bool :=
  gs.all (fun g => decide (legal 1 g.1) &&
    g.2.all (fun r => decide (r.last ∈ lastRows a g.1)))

set_option maxHeartbeats 8000000 in
set_option maxRecDepth 8192 in
private theorem group0_domain : groupDomain (0,3,4) groups0 = true := by decide +kernel

set_option maxHeartbeats 8000000 in
set_option maxRecDepth 8192 in
private theorem group1_domain : groupDomain (3,4,5) groups1 = true := by decide +kernel

private theorem fromGroup {a b c : EFL13C9.Row} {gs : List (EFL13C9.Row × List Cert)}
    (ha : a ∈ front) (ha' : legal 0 a) (hv : groupDomain a gs = true)
    (h : ∃ g ∈ gs, g.1 = b ∧ ∃ r ∈ g.2, r.last = c) : Domain (a,b,c) := by
  obtain ⟨g,hg,hb,r,hr,hc⟩ := h
  obtain ⟨leg, all⟩ := Bool.and_eq_true_iff.mp (List.all_eq_true.mp hv g hg)
  have hm := mem_lastRows.mp (of_decide_eq_true (List.all_eq_true.mp all r hr))
  rw [hb, hc] at hm
  exact ⟨ha,ha',hb ▸ of_decide_eq_true leg,hm.1,hm.2⟩

theorem listed_domain {k : Key} (h : listed k) : Domain k := by
  rcases k with ⟨a,b,c⟩
  rcases h with ⟨rfl,h⟩ | ⟨rfl,h⟩
  · exact fromGroup (by decide) (by decide) group0_domain h
  · exact fromGroup (by decide) (by decide) group1_domain h

theorem domain_iff_listed {k : Key} : Domain k ↔ listed k := ⟨domain_listed, listed_domain⟩

theorem certificates_count :
    (groups0.map (fun g => g.2.length)).sum = 84 ∧
    (groups1.map (fun g => g.2.length)).sum = 50 := by decide +kernel

def tableKeys (a : EFL13C9.Row) (gs : List (EFL13C9.Row × List Cert)) : List Key :=
  gs.flatMap (fun g => g.2.map (fun r => (a,g.1,r.last)))

set_option maxHeartbeats 8000000 in
set_option maxRecDepth 8192 in
theorem certificates_distinct :
    (tableKeys (0,3,4) groups0 ++ tableKeys (3,4,5) groups1).Nodup := by decide +kernel


end EFL13C9
