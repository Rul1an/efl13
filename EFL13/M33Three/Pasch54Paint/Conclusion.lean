module
public import Mathlib.Tactic.FinCases
public import EFL13.M33Three.Pasch54Paint.Part0
public import EFL13.M33Three.Pasch54Paint.Part1
public import EFL13.M33Three.Pasch54Paint.Part2
public import EFL13.M33Three.Pasch54Paint.Part3
public import EFL13.M33Three.Pasch54Paint.Part4
public import EFL13.M33Three.Pasch54Paint.Part5
public import EFL13.M33Three.Pasch54Paint.Part6
@[expose] public section
namespace EFL13M33Three.Pasch54
open EFL13M33Stars
theorem painted (a b c : Fin 7) : EFLCritical.Colorable (decoded (ms a b c)) 13 := by
  fin_cases a
  · exact paint0 b c
  · exact paint1 b c
  · exact paint2 b c
  · exact paint3 b c
  · exact paint4 b c
  · exact paint5 b c
  · exact paint6 b c
end EFL13M33Three.Pasch54
