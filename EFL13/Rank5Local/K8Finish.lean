module
public import EFL13.Rank5Local.K8Inverse
@[expose] public section

namespace EFLK8Fourth
open EFLK8Rows EFLMask

theorem closeCodes {r s t a b c minimum : Nat} {keys : List Nat}
    (cut : minimum = max (decode 28 t).card
      (8 - ((decode 28 r).card + (decode 28 s).card + (decode 28 t).card)))
    (cov : allowed (r ||| s ||| t) minimum = keys)
    (pre : original a b c = [r,s,t])
    (all : ∀ n ∈ keys, Admissible (original a b c ++ [n]) →
      EFL13Completion.Colorable (EFLK8Packing.family (original a b c ++ [n]))) :
    Complete r s t := by
  exact closeAtlas (r := r) (s := s) (t := t) (minimum := minimum) (keys := keys) cut cov
    (by simpa only [pre,List.cons_append,List.nil_append] using all)

end EFLK8Fourth
