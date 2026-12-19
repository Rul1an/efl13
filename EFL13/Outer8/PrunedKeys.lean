module
public import EFL13.Outer8.Fibre
public import EFL13.Outer8.CanonCodes
public import EFL13.Outer8.Branch
@[expose] public section
namespace EFLOuter8
open Finset EFLMask EFLRestColours
theorem named_nodup : ∀ n ∈ lowSpaces, n.2.Nodup := by decide +kernel
theorem one_quad_keys {n : Nat × List Nat} (hn : n ∈ lowSpaces) {q : Nat}
    (mq : q ∈ n.2) (sz : (decode 8 q).card = 4) (good : NodeOK n.2 n.2 0 [] 0 1) : EFLOuter8Keys.KeyOK n := by
  apply key_of_canonical hn
  intro k valid g pending
  have own := raw_owner hn k g
  have lim := limits hn k _ (EFLOuter8Keys.base_mem _ _) own pending
  have fix := unmarked_large lim mq sz
  have dis (m) (hm : m ∈ n.2) (j) (hj : j ∈ n.2) := disjoint_digits (bounded n hn) g own hm hj
  have mem := keyLeaves_complete n.2 k fix dis (named_nodup n hn) 0 0 1 [] valid (by simp [compatible])
  exact good _ (by simpa using mem)
end EFLOuter8
