module
public import EFL13.M33Three.FiveDebt
public import EFL13.M33Three.FiveBands
public import EFL13.M33Three.FiveLow

@[expose] public section
namespace EFL13M33Three.TriFive
open Tri345 FourRepair EFL13Geometry EFL13Completion Finset BKW NineSplit
open Outside Outside.Regular FiveBoard
variable {Q H : Family} {T A B C : Line} {a b c k x y z : Fin 13} {g : Line → Fin 13}

variable {ms : List Move}

structure Plan (Q : Family) (T : Line) (g : Line → Point) (k a b c : Point) (ms : List Move) : Prop where
  length : ms.length ≤ 4
  ok : ms.Pairwise compatible
  ready : Ready Q T g k b c ms
  cost : Cost (partner Q T g) (adj Q a) (adj Q b) (adj Q c) ms
  nb : (adj Q b).card = 4 + starts b ms
  nc : (adj Q c).card = 4 + starts c ms

theorem dropFacts (lin : Linear Q) (ht : T ∈ tri Q) (bt : b ∈ T) (ct : c ∈ T)
    (ready : Ready Q T g k b c ms)
    {L : Line} (hl : L ∈ drops (partner Q T g) ms) :
    L.card = 2 ∧ Disjoint L T ∧ ∃ x ∈ L, x ∉ rest (adj Q b) b ms ∩ rest (adj Q c) c ms := by
  obtain ⟨m,hm,ne,rfl⟩ := mem_drop.mp hl
  obtain ⟨alt,hx,_⟩ := ready m hm
  have rt : m.r ∈ T := alt.elim (fun e => e.symm ▸ bt) (fun e => e.symm ▸ ct)
  refine ⟨by simp [Ne.symm ne],avoids Q T g m.i (excluded lin hx ht rt),m.x,mem_insert_self _ _,?_⟩
  intro hit
  obtain ⟨l,r⟩ := mem_inter.mp hit
  rcases alt with e|e
  · exact (mem_filter.mp l).2 ⟨m,hm,e,rfl⟩
  exact (mem_filter.mp r).2 ⟨m,hm,e,rfl⟩

theorem finishPlan (lin : Linear Q) (sz : ∀ L ∈ Q, 2 ≤ L.card) (cap : ∀ L ∈ Q, L.card ≤ 3)
    (ab : a ≠ b) (ac : a ≠ c) (bc : b ≠ c) (eq : T = {a,b,c}) (ht : T ∈ tri Q)
    (low : ∀ L ∈ core Q T, (g L).val < 9) (pg : Proper (core Q T) g)
    (lk : k.val < 9) (blankK : ∀ L ∈ core Q T, (L ∩ T).Nonempty → g L ≠ k)
    (na : (adj Q a).card = 2) (plan : Plan Q T g k a b c ms) : Colorable Q := by
  let B := rest (adj Q b) b ms
  let C := rest (adj Q c) c ms
  let H := drops (partner Q T g) ms
  have at' : a ∈ T := by simp [eq]
  have bt : b ∈ T := by simp [eq]
  have ct : c ∈ T := by simp [eq]
  have nb : B.card = 4 := Nat.add_right_cancel ((rest_size b plan.ok plan.ready).trans plan.nb)
  have nc : C.card = 4 := Nat.add_right_cancel ((rest_size c plan.ok plan.ready).trans plan.nc)
  have facts := fun L (l : L ∈ H) => dropFacts lin ht bt ct plan.ready l
  have bound (y : Point) : FiveBoard.count (flags (adj Q a) B C y) + degD H y ≤ 4 := by
    rw [as_load]
    exact (account _ y plan.ok plan.ready).trans (plan.cost y)
  obtain ⟨d,small,inj,paint⟩ := highWithDonors na nb nc
    ((drops_size _ _).trans plan.length) (fun L l => (facts L l).1) (fun L l => (facts L l).2.2) bound
  have out (r x) (h : Entry (adj Q a) B C r x) : x ∉ T := by
    rcases h with ⟨_,u⟩|⟨_,u⟩|⟨_,u⟩
    · exact excluded lin u ht at'
    · exact excluded lin (mem_filter.mp u).1 ht bt
    exact excluded lin (mem_filter.mp u).1 ht ct
  obtain ⟨R,sep,donors,rows⟩ := bandsFive eq ab ac bc out (fun L l => (facts L l).2.1) small inj paint
  apply Tri344.join4 (nineMoves lin ht bt ct sz cap low pg lk blankK plan.ok plan.ready) R sep
  intro L l no
  rw [mem_grow] at no
  have nt : L ≠ T := fun e => no (.inl (mem_insert.mpr (.inl e)))
  by_cases m : L ∈ core Q T
  · by_cases hh : L ∈ H
    · exact donors _ hh
    exact (no (.inl (mem_insert_of_mem (mem_sdiff.mpr ⟨m,hh⟩)))).elim
  have missing : ¬ (L.card = 3 ∨ Disjoint L T) :=
    fun h => m (mem_filter.mpr ⟨mem_erase.mpr ⟨nt,l⟩,h⟩)
  obtain ⟨r,rl,rt⟩ := not_disjoint_iff.mp (not_or.mp missing).2
  have two : L.card = 2 := by have := sz _ l;have := cap _ l;have := (not_or.mp missing).1;omega
  obtain ⟨p,hp⟩ := card_eq_one.mp (show (L.erase r).card = 1 by rw [card_erase_of_mem rl,two])
  have pr := (mem_erase.mp (show p ∈ L.erase r by rw [hp];simp)).1
  have id : ({r,p} : Line) = L := by rw [← hp,insert_erase rl]
  have pp : p ∈ adj Q r := adj_iff.mpr ⟨pr.symm,by rwa [id]⟩
  have rem : p ∈ rest (adj Q r) r ms := by
    refine mem_filter.mpr ⟨pp,?_⟩
    rintro ⟨q,hq,qr,qx⟩
    exact no (.inr ⟨q,hq,by rw [Move.edge,qr,qx,id]⟩)
  rw [← id]
  simp only [eq,mem_insert,mem_singleton] at rt
  rcases rt with e|e|e
  · subst r; exact rows 0 p (.inl ⟨rfl,pp⟩)
  · subst r; exact rows 1 p (.inr (.inl ⟨rfl,rem⟩))
  subst r; exact rows 2 p (.inr (.inr ⟨rfl,rem⟩))
end EFL13M33Three.TriFive
