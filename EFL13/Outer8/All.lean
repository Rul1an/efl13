module
public import EFL13.Outer8.R00
public import EFL13.Outer8.R01
public import EFL13.Outer8.R02
public import EFL13.Outer8.R03
public import EFL13.Outer8.R04
public import EFL13.Outer8.R05
public import EFL13.Outer8.R06
public import EFL13.Outer8.R07
public import EFL13.Outer8.R08
public import EFL13.Outer8.R09
public import EFL13.Outer8.R10
public import EFL13.Outer8.R11
public import EFL13.Outer8.R12
public import EFL13.Outer8.R13
public import EFL13.Outer8.R14
public import EFL13.Outer8.R15
public import EFL13.Outer8.R16
public import EFL13.Outer8.R17
public import EFL13.Outer8.R18
public import EFL13.Outer8.R19
public import EFL13.Outer8.R20
public import EFL13.Outer8.R21
public import EFL13.Outer8.R22
public import EFL13.Outer8.R23
public import EFL13.Outer8.R24
public import EFL13.Outer8.R25
public import EFL13.Outer8.R26
public import EFL13.Outer8.R27
public import EFL13.Outer8.R28
public import EFL13.Outer8.R29
public import EFL13.Outer8.R30
public import EFL13.Outer8.R31
public import EFL13.Outer8.R32
public import EFL13.Outer8.R33
public import EFL13.Outer8.R34
public import EFL13.Outer8.R35
public import EFL13.Outer8.R36
public import EFL13.Outer8.R37
public import EFL13.Outer8.R38
public import EFL13.Outer8.R39
public import EFL13.Outer8.R40
public import EFL13.Outer8.R41
public import EFL13.Outer8.R42
public import EFL13.Outer8.R43
public import EFL13.Outer8.R44
public import EFL13.Outer8.R45
public import EFL13.Outer8.R46
public import EFL13.Outer8.R47
public import EFL13.Outer8.R48
public import EFL13.Outer8.R49
public import EFL13.Outer8.R50
public import EFL13.Outer8.R51
public import EFL13.Outer8.R52
public import EFL13.Outer8.R53
public import EFL13.Outer8.R54
public import EFL13.Outer8.R55
public import EFL13.Outer8.R56
public import EFL13.Outer8.R57
public import EFL13.Outer8.R58
@[expose] public section
namespace EFLOuter8
theorem atlas_complete (S : System) (h : Packing S) :
    ∃ (p : Equiv.Perm Pt), ∃ r ∈ atlas, move p S = sys r := by
  apply classify atlas (by decide +kernel) _ S h
  simp only [atlas,List.forall_mem_cons,List.not_mem_nil,false_implies,implies_true]
  exact ⟨fun b hb => check_sound R00.accepted b hb,
    fun b hb => check_sound R01.accepted b hb,
    fun b hb => check_sound R02.accepted b hb,
    fun b hb => check_sound R03.accepted b hb,
    fun b hb => check_sound R04.accepted b hb,
    fun b hb => check_sound R05.accepted b hb,
    fun b hb => check_sound R06.accepted b hb,
    fun b hb => check_sound R07.accepted b hb,
    fun b hb => check_sound R08.accepted b hb,
    fun b hb => check_sound R09.accepted b hb,
    fun b hb => check_sound R10.accepted b hb,
    fun b hb => check_sound R11.accepted b hb,
    fun b hb => check_sound R12.accepted b hb,
    fun b hb => check_sound R13.accepted b hb,
    fun b hb => check_sound R14.accepted b hb,
    fun b hb => check_sound R15.accepted b hb,
    fun b hb => check_sound R16.accepted b hb,
    fun b hb => check_sound R17.accepted b hb,
    fun b hb => check_sound R18.accepted b hb,
    fun b hb => check_sound R19.accepted b hb,
    fun b hb => check_sound R20.accepted b hb,
    fun b hb => check_sound R21.accepted b hb,
    fun b hb => check_sound R22.accepted b hb,
    fun b hb => check_sound R23.accepted b hb,
    fun b hb => check_sound R24.accepted b hb,
    fun b hb => check_sound R25.accepted b hb,
    fun b hb => check_sound R26.accepted b hb,
    fun b hb => check_sound R27.accepted b hb,
    fun b hb => check_sound R28.accepted b hb,
    fun b hb => check_sound R29.accepted b hb,
    fun b hb => check_sound R30.accepted b hb,
    fun b hb => check_sound R31.accepted b hb,
    fun b hb => check_sound R32.accepted b hb,
    fun b hb => check_sound R33.accepted b hb,
    fun b hb => check_sound R34.accepted b hb,
    fun b hb => check_sound R35.accepted b hb,
    fun b hb => check_sound R36.accepted b hb,
    fun b hb => check_sound R37.accepted b hb,
    fun b hb => check_sound R38.accepted b hb,
    fun b hb => check_sound R39.accepted b hb,
    fun b hb => check_sound R40.accepted b hb,
    fun b hb => check_sound R41.accepted b hb,
    fun b hb => check_sound R42.accepted b hb,
    fun b hb => check_sound R43.accepted b hb,
    fun b hb => check_sound R44.accepted b hb,
    fun b hb => check_sound R45.accepted b hb,
    fun b hb => check_sound R46.accepted b hb,
    fun b hb => check_sound R47.accepted b hb,
    fun b hb => check_sound R48.accepted b hb,
    fun b hb => check_sound R49.accepted b hb,
    fun b hb => check_sound R50.accepted b hb,
    fun b hb => check_sound R51.accepted b hb,
    fun b hb => check_sound R52.accepted b hb,
    fun b hb => check_sound R53.accepted b hb,
    fun b hb => check_sound R54.accepted b hb,
    fun b hb => check_sound R55.accepted b hb,
    fun b hb => check_sound R56.accepted b hb,
    fun b hb => check_sound R57.accepted b hb,
    fun b hb => check_sound R58.accepted b hb,True.intro⟩
end EFLOuter8
