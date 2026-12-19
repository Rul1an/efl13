module
public import EFL13.M30Mixed.Graph000
public import EFL13.M30Mixed.Graph001
public import EFL13.M30Mixed.Graph002
public import EFL13.M30Mixed.Graph003
public import EFL13.M30Mixed.Graph004
public import EFL13.M30Mixed.Graph005
public import EFL13.M30Mixed.Graph006
public import EFL13.M30Mixed.Graph007
public import EFL13.M30Mixed.Graph008
public import EFL13.M30Mixed.Graph009
public import EFL13.M30Mixed.Graph010
public import EFL13.M30Mixed.Graph011
public import EFL13.M30Mixed.Graph012
public import EFL13.M30Mixed.Graph013
public import EFL13.M30Mixed.Graph014
public import EFL13.M30Mixed.Graph015
public import EFL13.M30Mixed.Graph016
public import EFL13.M30Mixed.Graph017
public import EFL13.M30Mixed.Graph018
public import EFL13.M30Mixed.Graph019
public import EFL13.M30Mixed.Graph020
public import EFL13.M30Mixed.Graph021
public import EFL13.M30Mixed.Graph022
public import EFL13.M30Mixed.Graph023
@[expose] public section
namespace EFLM30Mixed.Paint000
def sources : List (List Nat) := [Graph000.es,Graph001.es,Graph002.es,Graph003.es,Graph004.es,Graph005.es,Graph006.es,Graph007.es,Graph008.es,Graph009.es,Graph010.es,Graph011.es,Graph012.es,Graph013.es,Graph014.es,Graph015.es,Graph016.es,Graph017.es,Graph018.es,Graph019.es,Graph020.es,Graph021.es,Graph022.es,Graph023.es]
theorem paint : ∀ es ∈ sources, GraphSol (EFLRestColours.rawFamily es) := by
  apply EFLM36Census.mem_every
  exact ⟨Graph000.certified,Graph001.certified,Graph002.certified,Graph003.certified,Graph004.certified,Graph005.certified,Graph006.certified,Graph007.certified,Graph008.certified,Graph009.certified,Graph010.certified,Graph011.certified,Graph012.certified,Graph013.certified,Graph014.certified,Graph015.certified,Graph016.certified,Graph017.certified,Graph018.certified,Graph019.certified,Graph020.certified,Graph021.certified,Graph022.certified,Graph023.certified,True.intro⟩
end EFLM30Mixed.Paint000

