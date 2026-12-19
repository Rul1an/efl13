module
public import EFL13.M33Three.FiveMoves

@[expose] public section
namespace EFL13M33Three.TriFive
open Tri345 FourRepair EFL13Geometry EFL13Completion Finset BKW NineSplit
open Outside Outside.Regular FiveBoard
variable {Q H : Family} {T A B C : Line} {a b c k x y z : Fin 13} {g : Line → Fin 13}

variable {ms : List Move}

def grow (G : Family) : List Move → Family
  | [] => G
  | m::l => grow (insert m.edge G) l

theorem mem_grow {G : Family} {L : Line} :
    L ∈ grow G ms ↔ L ∈ G ∨ ∃ m ∈ ms, L = m.edge := by
  induction ms generalizing G with
  | nil => simp [grow]
  | cons m l ih =>
    rw [grow,ih]
    simp only [mem_insert,List.exists_mem_cons_iff]
    tauto

theorem grow_correct {G : Family} (lo : ∀ L ∈ G, (g L).val < 9) (pg : Proper G g)
    (ok : ms.Pairwise compatible)
    (out : ∀ m ∈ ms, m.r ∈ T ∧ m.x ∉ T)
    (good : ∀ m ∈ ms, m.i.val < 9 ∧ ∀ L ∈ G, (L ∩ m.edge).Nonempty → g L ≠ m.i) :
    Nine (grow G ms) := by
  induction ms generalizing G g with
  | nil => exact ⟨g,lo,pg⟩
  | cons m l ih =>
    obtain ⟨head,tail⟩ := List.pairwise_cons.mp ok
    obtain ⟨sm,free⟩ := good _ List.mem_cons_self
    obtain ⟨low,proper⟩ := extend lo pg sm free
    apply ih low proper tail (fun n h => out n (List.mem_cons_of_mem _ h))
    intro n hn
    obtain ⟨s,f⟩ := good n (List.mem_cons_of_mem _ hn)
    refine ⟨s,?_⟩
    intro L h meet
    unfold put
    split
    · next eq =>
      subst L
      rcases (head _ hn).2 with ne|⟨rr,xx⟩
      · exact ne
      obtain ⟨mr,mx⟩ := out m List.mem_cons_self
      obtain ⟨nr,nx⟩ := out n (List.mem_cons_of_mem _ hn)
      have rx : n.x ≠ m.r := fun e => nx (e.symm ▸ mr)
      have xr : n.r ≠ m.x := fun e => mx (e ▸ nr)
      have dis : Disjoint m.edge n.edge := by simp [Move.edge,rr.symm,xx.symm,rx,xr]
      obtain ⟨w,hw⟩ := meet
      exact False.elim (disjoint_left.mp dis (mem_inter.mp hw).1 (mem_inter.mp hw).2)
    next ne => exact f _ ((mem_insert.mp h).resolve_left ne) meet

theorem nineMoves (lin : Linear Q) (ht : T ∈ tri Q) (bt : b ∈ T) (ct : c ∈ T)
    (sz : ∀ L ∈ Q, 2 ≤ L.card) (cap : ∀ L ∈ Q, L.card ≤ 3)
    (low : ∀ L ∈ core Q T, (g L).val < 9) (pg : Proper (core Q T) g)
    (lk : k.val < 9) (blankK : ∀ L ∈ core Q T, (L ∩ T).Nonempty → g L ≠ k)
    (ok : ms.Pairwise compatible) (ready : Ready Q T g k b c ms) :
    Nine (grow (insert T (core Q T \ drops (partner Q T g) ms)) ms) := by
  let G := core Q T \ drops (partner Q T g) ms
  have sub : G ⊆ core Q T := sdiff_subset
  have p : Proper G g := fun L l M m => pg L (sub l) M (sub m)
  obtain ⟨sm,pr⟩ := extend (fun L l => low L (sub l)) p lk (fun L l => blankK L (sub l))
  apply grow_correct sm pr ok
  · intro m h
    obtain ⟨alt,hx,_⟩ := ready m h
    have r : m.r ∈ T := alt.elim (fun e => e.symm ▸ bt) (fun e => e.symm ▸ ct)
    exact ⟨r,excluded lin hx ht r⟩
  intro m h
  obtain ⟨s,d,f⟩ := can_move pg sz cap (ready m h).2.2
  refine ⟨s,?_⟩
  intro L l meet
  unfold put
  split
  · exact d
  next ne =>
    have u := (mem_insert.mp l).resolve_left ne
    apply f _ (sub u) _ meet
    intro e
    by_cases q : partner Q T g m.x m.i = m.x
    · have ll := sz L (mem_erase.mp (mem_filter.mp (sub u)).1).2
      simp [e,donorLine,q] at ll
    exact (mem_sdiff.mp u).2 (mem_drop.mpr ⟨m,h,q,e⟩)
end EFL13M33Three.TriFive
