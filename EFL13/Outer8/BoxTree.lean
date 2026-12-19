module
public import EFL13.Outer8.FreeCover
@[expose] public section
namespace EFLFreeBox
open EFLOuter8 EFLMask
inductive Cert where
  | leaf (colour : Nat)
  | fork (branches : List Cert)

def aligned (test : Nat → Cert → Bool) : List Nat → List Cert → Bool
  | [],[] => true
  | d::ds,t::ts => test d t && aligned test ds ts
  | _,_ => false

theorem aligned_sound {P : Nat → Prop} (test : Nat → Cert → Bool) (ds : List Nat) (trees : List Cert)
    (ok : aligned test ds trees = true) (transfer : ∀ d ∈ ds, ∀ t, test d t = true → P d) : everyDigit P ds := by
  induction ds generalizing trees with
  | nil => trivial
  | cons d ds ih =>
    cases trees with
    | nil => simp [aligned] at ok
    | cons t ts =>
      obtain ⟨hit,next⟩ := Bool.and_eq_true_iff.mp ok
      exact ⟨transfer d (List.mem_cons_self ..) t hit,ih ts next (fun a h => transfer a (List.mem_cons_of_mem _ h))⟩

def verify (except : Nat) (s : List Nat) : List Nat → Nat → History → Cert → Bool
  | [],_,past,.leaf v => boxTest except s past v
  | [],_,_,.fork _ => false
  | _::_,_,past,.leaf v => boxTest except s past v
  | m::ms,hi,past,.fork ts => aligned (fun d t => verify except s ms (max hi d) ((m,d)::past) t)
      (EFLFreeBox.next except m hi past) ts

theorem verify_sound {s : List Nat} (bound : ∀ m ∈ s, m < 256)
    (sizes : ∀ m ∈ s, 2 ≤ (decode 8 m).card) (except : Nat)
    (remaining : List Nat) (hi : Nat) (past : History) (cert : Cert)
    (sub : ∀ m ∈ remaining, m ∈ s) (nd : remaining.Nodup)
    (seen : ∀ e ∈ past, e.1 ∈ s ∧ e.1 ∉ remaining)
    (ok : verify except s remaining hi past cert = true) : CoverNode except s remaining hi past := by
  induction remaining generalizing hi past cert with
  | nil =>
    cases cert with
    | leaf v => exact EFLFreeBox.stop bound sizes (fun e he => (seen e he).1) v ok
    | fork => simp [verify] at ok
  | cons m ms ih =>
    cases cert with
    | leaf v => exact EFLFreeBox.stop bound sizes (fun e he => (seen e he).1) v ok
    | fork trees =>
      have mem := sub m (List.mem_cons_self ..)
      have uniq := List.nodup_cons.mp nd
      apply EFLFreeBox.node_split m hi past _ mem (fun e he => ⟨(seen e he).1,fun h => (seen e he).2 (List.mem_cons.mpr (.inl h))⟩) rfl
      apply aligned_sound _ _ trees ok
      intro d _ t hit
      apply ih _ _ _ (fun n hn => sub n (List.mem_cons_of_mem _ hn)) uniq.2 _ hit
      intro e he
      rcases List.mem_cons.mp he with rfl | old
      · exact ⟨mem,uniq.1⟩
      · exact ⟨(seen e old).1,fun h => (seen e old).2 (List.mem_cons_of_mem _ h)⟩
end EFLFreeBox
