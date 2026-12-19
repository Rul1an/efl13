module
public import EFL13.M33Three.PairDerivationSound
public import EFL13.M33Three.ReversedWords
@[expose] public section
namespace EFLPairDerivation
open EFL13M33Three EFL13M33Stars
theorem sound_rev {ms : List Nat} (h : Done ms.reverse) : CoreSol (decoded ms) := by
  have eq : decoded ms.reverse = decoded ms := by ext L; simp [decoded]
  exact eq ▸ sound h
end EFLPairDerivation
