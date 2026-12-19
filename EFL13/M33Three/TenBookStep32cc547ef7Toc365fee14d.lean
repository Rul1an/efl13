module
public import EFL13.M33Three.TenQuartetTransfer32cc547ef7
public import EFL13.M33Three.TenQuartetTransferc365fee14d
public import EFL13.M33Three.TenQuartet43R04.Physical
public import EFL13.M33Three.TenQuartet43R05.Physical
public import EFL13.M33Three.TenQuartet43R06.Physical
public import EFL13.M33Three.TenQuartet43R07.Physical
public import EFL13.M33Three.TenQuartet43R08.Physical
public import EFL13.M33Three.TenQuartet43R01.Physical
public import EFL13.M33Three.TenQuartet43R02.Physical
public import EFL13.M33Three.TenQuartet43R03.Physical
public import EFL13.M33Three.TenQuartet43R00.Physical
public import EFL13.M33Three.TenDomainReuse04P648
public import EFL13.M33Three.TenDomainReuse04P1160
public import EFL13.M33Three.TenDomainReuse04P152
public import EFL13.M33Three.TenDomainReuse04P536
public import EFL13.M33Three.TenDomainReuse04P1048
public import EFL13.M33Three.TenDomainReuse04P140
public import EFL13.M33Three.TenDomainReuse04P524
public import EFL13.M33Three.TenDomainReuse04P1036
public import EFL13.M33Three.TenDomainReuse04P2568
public import EFL13.M33Three.TenDomainReuse04P28
public import EFL13.M33Three.TenSplit05P28.Physical
public import EFL13.M33Three.TenCompact05P56
public import EFL13.M33Three.TenCompact05P280
public import EFL13.M33Three.TenCompact05P536
public import EFL13.M33Three.TenCompact05P1048
public import EFL13.M33Three.TenCompact05P2072
public import EFL13.M33Three.TenDomainReuse05P4120
public import EFL13.M33Three.TenCompact05P268
public import EFL13.M33Three.TenCompact05P524
public import EFL13.M33Three.TenCompact05P1036
public import EFL13.M33Three.TenCompact05P1288
public import EFL13.M33Three.TenCompact05P2060
public import EFL13.M33Three.TenCompact05P2312
public import EFL13.M33Three.TenQuartet33R05P2568.Physical
public import EFL13.M33Three.TenQuartet33R06P536.Physical
public import EFL13.M33Three.TenQuartet33R06P524.Physical
public import EFL13.M33Three.TenSplit01P328.Physical
public import EFL13.M33Three.TenSplit01P76.Physical
public import EFL13.M33Three.TenSplit01P88.Physical
public import EFL13.M33Three.TenDomainReuse01P268
public import EFL13.M33Three.TenDomainReuse01P280
public import EFL13.M33Three.TenCompact01P1096
public import EFL13.M33Three.TenCompact01P1288
public import EFL13.M33Three.TenCompact01P2120
public import EFL13.M33Three.TenCompact01P2312
public import EFL13.M33Three.TenCompact01P4168
public import EFL13.M33Three.TenDomainReuse01P4360
public import EFL13.M33Three.TenCompact01P324
public import EFL13.M33Three.TenCompact01P1344
public import EFL13.M33Three.TenCompact01P2368
public import EFL13.M33Three.TenDomainReuse01P4416
public import EFL13.M33Three.TenCompact01P28
public import EFL13.M33Three.TenCompact01P1036
public import EFL13.M33Three.TenCompact01P1048
public import EFL13.M33Three.TenQuartet33R01P2060.Physical
public import EFL13.M33Three.TenQuartet33R01P2072.Physical
public import EFL13.M33Three.TenSplit02P152.Physical
public import EFL13.M33Three.TenSplit02P280.Physical
public import EFL13.M33Three.TenDomainReuse02P536
public import EFL13.M33Three.TenCompact02P140
public import EFL13.M33Three.TenCompact02P268
public import EFL13.M33Three.TenDomainReuse02P524
public import EFL13.M33Three.TenCompact02P648
public import EFL13.M33Three.TenCompact02P1288
public import EFL13.M33Three.TenCompact02P1544
public import EFL13.M33Three.TenDomainReuse02P2568
public import EFL13.M33Three.TenCompact02P28
public import EFL13.M33Three.TenCompact02P56
public import EFL13.M33Three.TenQuartet33R02P1160.Physical
public import EFL13.M33Three.TenSplit03P648.Physical
public import EFL13.M33Three.TenSplit03P1160.Physical
public import EFL13.M33Three.TenCompact03P152
public import EFL13.M33Three.TenCompact03P536
public import EFL13.M33Three.TenCompact03P1048
public import EFL13.M33Three.TenCompact03P140
public import EFL13.M33Three.TenCompact03P524
public import EFL13.M33Three.TenCompact03P1036
public import EFL13.M33Three.TenCompact03P2568
public import EFL13.M33Three.TenQuartet33R03P28.Physical
public import EFL13.M33Three.TenSplit00P552.Physical
public import EFL13.M33Three.TenCompact00P548
public import EFL13.M33Three.TenCompact00P672
public import EFL13.M33Three.TenDomainReuse00P2592
public import EFL13.M33Three.TenCompact00P44
public import EFL13.M33Three.TenCompact00P168
public import EFL13.M33Three.TenDomainReuse00P524
public import EFL13.M33Three.TenQuartet33R00P2568.Physical

@[expose] public section
namespace EFL13M33Three.TenBookStep32cc547ef7Toc365fee14d
open EFL13Geometry EFL13Completion EFL13M33Stars Outside TenPivot
set_option maxHeartbeats 0
theorem liftBooks (_books : TenQuartetTransferc365fee14d.Books) : TenQuartetTransfer32cc547ef7.Books := by
  constructor
  · exact TenQuartet43R04.colour
  · exact TenQuartet43R05.colour
  · exact TenQuartet43R06.colour
  · exact TenQuartet43R07.colour
  · exact TenQuartet43R08.colour
  · exact TenQuartet43R01.colour
  · exact TenQuartet43R02.colour
  · exact TenQuartet43R03.colour
  · exact TenQuartet43R00.colour
  · intro j hj
    simp only [TenPivotRoot04Physical03.leftOver,List.mem_cons,List.not_mem_nil,or_false] at hj
    rcases hj with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl
    · exact TenDomainReuse04P648.physical
    · exact TenDomainReuse04P1160.physical
    · exact TenDomainReuse04P152.physical
    · exact TenDomainReuse04P536.physical
    · exact TenDomainReuse04P1048.physical
    · exact TenDomainReuse04P140.physical
    · exact TenDomainReuse04P524.physical
    · exact TenDomainReuse04P1036.physical
    · exact TenDomainReuse04P2568.physical
    · exact TenDomainReuse04P28.physical
  · intro j hj
    simp only [TenPivotRoot05Physical02.leftOver,List.mem_cons,List.not_mem_nil,or_false] at hj
    rcases hj with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl
    · exact TenSplit05P28.physical
    · exact TenCompact05P56.physical
    · exact TenCompact05P280.physical
    · exact TenCompact05P536.physical
    · exact TenCompact05P1048.physical
    · exact TenCompact05P2072.physical
    · exact TenDomainReuse05P4120.physical
    · exact TenCompact05P268.physical
    · exact TenCompact05P524.physical
    · exact TenCompact05P1036.physical
    · exact TenCompact05P1288.physical
    · exact TenCompact05P2060.physical
    · exact TenCompact05P2312.physical
    · exact TenQuartet33R05P2568.physical
  · intro j hj
    simp only [TenPivotRoot06Physical02.leftOver,List.mem_cons,List.not_mem_nil,or_false] at hj
    rcases hj with rfl|rfl
    · exact TenQuartet33R06P536.physical
    · exact TenQuartet33R06P524.physical
  · intro j hj
    simp only [TenPivotRoot01Physical05.leftOver,List.mem_cons,List.not_mem_nil,or_false] at hj
    rcases hj with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl
    · exact TenSplit01P328.physical
    · exact TenSplit01P76.physical
    · exact TenSplit01P88.physical
    · exact TenDomainReuse01P268.physical
    · exact TenDomainReuse01P280.physical
    · exact TenCompact01P1096.physical
    · exact TenCompact01P1288.physical
    · exact TenCompact01P2120.physical
    · exact TenCompact01P2312.physical
    · exact TenCompact01P4168.physical
    · exact TenDomainReuse01P4360.physical
    · exact TenCompact01P324.physical
    · exact TenCompact01P1344.physical
    · exact TenCompact01P2368.physical
    · exact TenDomainReuse01P4416.physical
    · exact TenCompact01P28.physical
    · exact TenCompact01P1036.physical
    · exact TenCompact01P1048.physical
    · exact TenQuartet33R01P2060.physical
    · exact TenQuartet33R01P2072.physical
  · intro j hj
    simp only [TenPivotRoot02Physical04.leftOver,List.mem_cons,List.not_mem_nil,or_false] at hj
    rcases hj with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl
    · exact TenSplit02P152.physical
    · exact TenSplit02P280.physical
    · exact TenDomainReuse02P536.physical
    · exact TenCompact02P140.physical
    · exact TenCompact02P268.physical
    · exact TenDomainReuse02P524.physical
    · exact TenCompact02P648.physical
    · exact TenCompact02P1288.physical
    · exact TenCompact02P1544.physical
    · exact TenDomainReuse02P2568.physical
    · exact TenCompact02P28.physical
    · exact TenCompact02P56.physical
    · exact TenQuartet33R02P1160.physical
  · intro j hj
    simp only [TenPivotRoot03Physical03.leftOver,List.mem_cons,List.not_mem_nil,or_false] at hj
    rcases hj with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl
    · exact TenSplit03P648.physical
    · exact TenSplit03P1160.physical
    · exact TenCompact03P152.physical
    · exact TenCompact03P536.physical
    · exact TenCompact03P1048.physical
    · exact TenCompact03P140.physical
    · exact TenCompact03P524.physical
    · exact TenCompact03P1036.physical
    · exact TenCompact03P2568.physical
    · exact TenQuartet33R03P28.physical
  · intro j hj
    simp only [TenPivotRoot00Physical02.leftOver,List.mem_cons,List.not_mem_nil,or_false] at hj
    rcases hj with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl
    · exact TenSplit00P552.physical
    · exact TenCompact00P548.physical
    · exact TenCompact00P672.physical
    · exact TenDomainReuse00P2592.physical
    · exact TenCompact00P44.physical
    · exact TenCompact00P168.physical
    · exact TenDomainReuse00P524.physical
    · exact TenQuartet33R00P2568.physical
theorem advance {P : Prop} (previous : TenQuartetTransfer32cc547ef7.Books → P) (books : TenQuartetTransferc365fee14d.Books) : P :=
  previous (liftBooks books)
end EFL13M33Three.TenBookStep32cc547ef7Toc365fee14d
