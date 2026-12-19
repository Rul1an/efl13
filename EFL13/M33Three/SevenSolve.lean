module
public import EFL13.M33Three.SevenWalk
@[expose] public section
namespace EFL13M33Three.Seven
open EFL13Geometry EFL13Completion EFL13RankSixCatalogue EFL13M33Stars Outside Outside.Regular Finset
open TenSlots NineMatch ExtraPalette

def table (s : List Nat) := (MaskCompletion.filled s).filter (fun m => !m.testBit 12)

def Ready (s : List Nat) (ban : Nat) (w : Ink) := ∃ b : List Entry,
    correct b = true ∧ (∀ L ∈ onBook b, 2 ≤ L.card) ∧ onBook b = decoded (table s) ∧
    ∀ e ∈ edges, ban.testBit (idx e) = false → Offered b w e

def checkOffer (b : List Entry) (ban : Nat) (w : Ink) := edges.all (fun e =>
    ban.testBit (idx e) || (List.finRange 13).all (fun c =>
      !(decide (c.val = raw w.word (idx e) ∨ w.spare ≤ c.val)) ||
      ExtraPalette.allowed b (wordMask 12 e) c))

theorem prepare {s : List Nat} {ban : Nat} {w : Ink} (b : List Entry)
    (ok : correct b = true)
    (same : (b.map Prod.fst).toFinset = (table s).toFinset)
    (size : (table s).all (fun m => decide (2 ≤ (line m).card)) = true)
    (test : checkOffer b ban w = true) : Ready s ban w := by
  have eq : onBook b = decoded (table s) := congrArg (fun A : Finset Nat => A.image line) same
  refine ⟨b,ok,?_,eq,?_⟩
  · rw [eq]
    intro L h
    obtain ⟨m,hm,rfl⟩ := mem_image.mp h
    exact of_decide_eq_true (List.all_eq_true.mp size _ (List.mem_toFinset.mp hm))
  intro e he clear c hc
  have val := List.all_eq_true.mp test _ he
  rw [clear,Bool.false_or] at val
  have entry := List.all_eq_true.mp val c (List.mem_finRange c)
  simpa only [decide_eq_true hc,Bool.not_true,Bool.false_or] using entry

theorem solve {s : List Nat} {ban : Nat} {ws : List Ink}
    (conf : conflict s ban = true) (ready : ∀ w ∈ ws, Ready s ban w)
    (works : walk ban ws 6 (List.range 12) [] = true) : Solves s := by
  intro p hp P lin sz core fanIn long through
  have dom := domain (List.range 12) (by decide +kernel) (fun _ hx => List.mem_range.mp hx) p hp
  have valid := unblocked s ban p conf dom lin core fanIn
  obtain ⟨w,hw,fit⟩ := walk_ok ban ws _ _ _ p works hp valid
  obtain ⟨b,ok,size,eq,off⟩ := ready w hw
  apply ink_colour lin b w p ok size _ (fun e he => off e (dom _ he) (valid _ he))
  · simpa using fit
  intro L hl he
  have h := retained lin sz core long hl he
  rw [← MaskCompletion.physical] at h
  obtain ⟨m,hm,rfl⟩ := mem_image.mp h
  have no : m.testBit 12 ≠ true := fun yes => he (through _ hl (mem_line.mpr yes))
  rw [eq]
  exact mem_image_of_mem _ (List.mem_toFinset.mpr (List.mem_filter.mpr
    ⟨List.mem_toFinset.mp hm,by simpa using no⟩))
end EFL13M33Three.Seven
