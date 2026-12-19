module
public import EFL13.M33Three.CoreOrbit
@[expose] public section
namespace EFL13M33Three.Aliases
open EFL13Geometry EFL13RankSixCatalogue
def fixed20 : Family := {{1,2,3,4},{5,6,7,8},{9,10,11,12},{0,1,8},{1,5},{1,6},{1,7},{1,9},{1,10},{1,11},{1,12}}
def fixed21 : Family := {{1,2,3,4},{5,6,7,8},{9,10,11,12},{0,1,12},{1,5},{1,6},{1,7},{1,8},{1,9},{1,10},{1,11}}
def fixed23 : Family := {{1,2,3,4},{5,6,7,8},{9,10,11,12},{0,1,8},{1,7,12},{1,5},{1,6},{1,9},{1,10},{1,11}}
def fixed24 : Family := {{1,2,3,4},{5,6,7,8},{9,10,11,12},{0,1,12},{1,8,11},{1,5},{1,6},{1,7},{1,9},{1,10}}
def fixed26 : Family := {{1,2,3,4},{5,6,7,8},{9,10,11,12},{0,1,8},{1,7,12},{1,6,11},{1,5},{1,9},{1,10}}
def fixed27 : Family := {{1,2,3,4},{5,6,7,8},{9,10,11,12},{0,1,12},{1,8,11},{1,7,10},{1,5},{1,6},{1,9}}
def fixed29 : Family := {{1,2,3,4},{5,6,7,8},{9,10,11,12},{0,1,8},{1,7,12},{1,6,11},{1,5,10},{1,9}}
def fixed30 : Family := {{1,2,3,4},{5,6,7,8},{9,10,11,12},{0,1,12},{1,8,11},{1,7,10},{1,6,9},{1,5}}
def sigma21 : Equiv.Perm (Fin 13) := (((((Equiv.refl (Fin 13)).trans (Equiv.swap 5 9)).trans (Equiv.swap 6 10)).trans (Equiv.swap 7 11)).trans (Equiv.swap 8 12))
theorem root21 : CoreSol fixed20 → CoreSol fixed21 := core_orbit sigma21 (by decide +kernel)
def sigma24 : Equiv.Perm (Fin 13) := (((((Equiv.refl (Fin 13)).trans (Equiv.swap 5 9)).trans (Equiv.swap 6 10)).trans (Equiv.swap 7 11)).trans (Equiv.swap 8 12))
theorem root24 : CoreSol fixed23 → CoreSol fixed24 := core_orbit sigma24 (by decide +kernel)
def sigma27 : Equiv.Perm (Fin 13) := (((((Equiv.refl (Fin 13)).trans (Equiv.swap 5 9)).trans (Equiv.swap 6 10)).trans (Equiv.swap 7 11)).trans (Equiv.swap 8 12))
theorem root27 : CoreSol fixed26 → CoreSol fixed27 := core_orbit sigma27 (by decide +kernel)
def sigma30 : Equiv.Perm (Fin 13) := (((((Equiv.refl (Fin 13)).trans (Equiv.swap 5 9)).trans (Equiv.swap 6 10)).trans (Equiv.swap 7 11)).trans (Equiv.swap 8 12))
theorem root30 : CoreSol fixed29 → CoreSol fixed30 := core_orbit sigma30 (by decide +kernel)
end EFL13M33Three.Aliases
