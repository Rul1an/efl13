module
public import EFL13.M33Three.FourRepairPick
public import EFL13.M33Three.FourRepairFinish
@[expose] public section
namespace EFL13M33Three.FourRepair
open EFL13Geometry EFL13Completion Finset BKW NineSplit
open Outside Outside.Regular
variable {Q : Family} {T : Line} {a b c x y : Fin 13}

theorem blank {H : Family} {L : Line}
    (eq : T = {a,b,c}) (g : Line → Fin 13)
    (pa : L ∈ through H a) (sa : (through H a).card = 3)
    (sb : (through H b).card = 3) (sc : (through H c).card = 3) :
    ∃ k : Fin 13, k.val < 9 ∧ ∀ M ∈ H, M ≠ L → (M ∩ T).Nonempty → g M ≠ k := by
  let S := (univ : Line).filter (fun x => x.val < 9)
  let F := (through H a).erase L ∪ through H b ∪ through H c
  have large : S.card = 9 := by decide +kernel
  have small : F.card ≤ 8 := by
    have d : ((through H a).erase L).card = 2 := by rw [card_erase_of_mem pa,sa]
    have := card_union_le ((through H a).erase L) (through H b)
    have := card_union_le ((through H a).erase L ∪ through H b) (through H c)
    unfold F
    omega
  obtain ⟨k,hk⟩ := sdiff_nonempty_of_card_lt_card
    (show (F.image g).card < S.card from card_image_le.trans_lt (by omega))
  obtain ⟨m,n⟩ := mem_sdiff.mp hk
  refine ⟨k,(mem_filter.mp m).2,?_⟩
  rintro M hM ne ⟨x,hx⟩ same
  obtain ⟨xm,xt⟩ := mem_inter.mp hx
  apply n
  refine mem_image.mpr ⟨M,?_,same⟩
  simp only [eq,mem_insert,mem_singleton] at xt
  simp only [F,through,mem_union,mem_erase,mem_filter]
  grind

def put (g : Line → Fin 13) (T : Line) (k : Fin 13) (M : Line) := if M = T then k else g M

theorem extend {H : Family} {g : Line → Fin 13} {k : Fin 13}
    (lo : ∀ M ∈ H, (g M).val < 9) (pg : Proper H g)
    (low : k.val < 9) (good : ∀ M ∈ H, (M ∩ T).Nonempty → g M ≠ k) :
    (∀ M ∈ insert T H, (put g T k M).val < 9) ∧ Proper (insert T H) (put g T k) := by
  constructor
  · intro M m
    by_cases h : M = T
    · simpa [put,h] using low
    simpa [put,h] using lo M ((mem_insert.mp m).resolve_left h)
  intro L l M m ne hit
  by_cases h : L = T
  · subst L
    have hf := good M ((mem_insert.mp m).resolve_left ne.symm) (by rwa [inter_comm])
    simpa [put,ne.symm] using hf.symm
  have lh := (mem_insert.mp l).resolve_left h
  by_cases j : M = T
  · subst M
    simpa [put,h] using good L lh hit
  simpa [put,h,j] using pg L lh M ((mem_insert.mp m).resolve_left j) ne hit

theorem transfer {L : Line} {g : Line → Fin 13} {k : Fin 13}
    (lo : ∀ M ∈ core Q T, (g M).val < 9) (pg : Proper (core Q T) g)
    (xt : x ∉ T) (opt : y ∈ options Q T a x g)
    (low : k.val < 9) (good : ∀ M ∈ core Q T, M ≠ L → (M ∩ T).Nonempty → g M ≠ k)
    (diff : g {x,y} ≠ k) :
    Nine (insert T (insert ({a,x} : Line) (core Q T \ {L,({x,y} : Line)}))) := by
  let P : Line := {x,y}
  let H := core Q T \ {L,P}
  obtain ⟨h,no⟩ := mem_filter.mp opt
  obtain ⟨edge,yt⟩ := mem_sdiff.mp h
  have neq : P ≠ T := by intro e; exact xt (by rw [← e];simp [P])
  have p : P ∈ core Q T := mem_filter.mpr ⟨mem_erase.mpr ⟨neq,(adj_iff.mp edge).2⟩,
    Or.inr (by simp [P,xt,yt])⟩
  have sub : H ⊆ core Q T := sdiff_subset
  have safe (M) (m : M ∈ H) (hit : (M ∩ ({a,x} : Line)).Nonempty) : g M ≠ g P := by
    obtain ⟨i,hi⟩ := hit
    obtain ⟨im,ia⟩ := mem_inter.mp hi
    simp only [mem_insert,mem_singleton] at ia
    rcases ia with rfl|rfl
    · intro same
      exact no (mem_image.mpr ⟨M,mem_filter.mpr ⟨sub m,im⟩,same⟩)
    have ne : M ≠ P := fun e => (mem_sdiff.mp m).2 (by simp [e])
    exact pg M (sub m) P p ne ⟨i,mem_inter.mpr ⟨im,by simp [P]⟩⟩
  obtain ⟨low1,ok1⟩ := extend (fun M m => lo M (sub m))
    (fun M m N n => pg M (sub m) N (sub n)) (lo P p) safe
  have cover (M) (m : M ∈ insert ({a,x} : Line) H) (hit : (M ∩ T).Nonempty) :
      put g {a,x} (g P) M ≠ k := by
    by_cases e : M = {a,x}
    · simpa [put,e,P] using diff
    have u := (mem_insert.mp m).resolve_left e
    have ne : M ≠ L := fun z => (mem_sdiff.mp u).2 (by simp [z])
    simpa [put,e] using good M (sub u) ne hit
  exact ⟨_,extend low1 ok1 low cover⟩
end EFL13M33Three.FourRepair
