module
public import EFL13.M33Three.ReversedGeometry
public import EFL13.M33Three.PairReversedVierVrij.Part0706
@[expose] public section
namespace EFLPairReversedVierVrij
theorem complete : EFL13M33Three.CoreSol (EFL13M33Stars.decoded [15, 480]) :=
  EFLPairDerivation.sound_rev (ms := [15, 480]) n45211
end EFLPairReversedVierVrij
