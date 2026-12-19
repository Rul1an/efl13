module
public import EFL13.M33Three.QuadNinePanelFinish
public import EFL13.M33Three.QuadNinePanelV4X00
public import EFL13.M33Three.QuadNinePanelV4X01
public import EFL13.M33Three.QuadNinePanelV4X02
public import EFL13.M33Three.QuadNinePanelV4X03
public import EFL13.M33Three.QuadNinePanelV4X04
public import EFL13.M33Three.QuadNinePanelV4X05
public import EFL13.M33Three.QuadNinePanelV4X06
public import EFL13.M33Three.QuadNinePanelV4X07
public import EFL13.M33Three.QuadNinePanelV4X08
public import EFL13.M33Three.QuadNinePanelV4X09
public import EFL13.M33Three.QuadNinePanelV4X10
public import EFL13.M33Three.QuadNinePanelV4X11
public import EFL13.M33Three.QuadNinePanelV4X12
public import EFL13.M33Three.QuadNinePanelV4X13
public import EFL13.M33Three.QuadNinePanelV4X14
public import EFL13.M33Three.QuadNinePanelV4X15
public import EFL13.M33Three.QuadNinePanelV4X16
public import EFL13.M33Three.QuadNinePanelV4X17
public import EFL13.M33Three.QuadNinePanelV4X18
public import EFL13.M33Three.QuadNinePanelV4X19
public import EFL13.M33Three.QuadNinePanelV4X20
public import EFL13.M33Three.QuadNinePanelV4X21
public import EFL13.M33Three.QuadNinePanelV4X22
public import EFL13.M33Three.QuadNinePanelV4X23
public import EFL13.M33Three.QuadNinePanelV4X24
public import EFL13.M33Three.QuadNinePanelV4X25
public import EFL13.M33Three.QuadNinePanelV4X26
public import EFL13.M33Three.QuadNinePanelV4X27
public import EFL13.M33Three.QuadNinePanelV4X28
public import EFL13.M33Three.QuadNinePanelV4X29
public import EFL13.M33Three.QuadNinePanelV4X30
public import EFL13.M33Three.QuadNinePanelV4X31
@[expose] public section
namespace EFL13M33Three.QuadNine.Panel
set_option maxHeartbeats 32000000
set_option maxRecDepth 8192
theorem bank4 : TwoBases.Wide TwoBases.last := by
  apply finish (join (join (join (join (join V4X00.verified V4X01.verified) (join V4X02.verified V4X03.verified)) (join (join V4X04.verified V4X05.verified) (join V4X06.verified V4X07.verified))) (join (join (join V4X08.verified V4X09.verified) (join V4X10.verified V4X11.verified)) (join (join V4X12.verified V4X13.verified) (join V4X14.verified V4X15.verified)))) (join (join (join (join V4X16.verified V4X17.verified) (join V4X18.verified V4X19.verified)) (join (join V4X20.verified V4X21.verified) (join V4X22.verified V4X23.verified))) (join (join (join V4X24.verified V4X25.verified) (join V4X26.verified V4X27.verified)) (join (join V4X28.verified V4X29.verified) (join V4X30.verified V4X31.verified)))))
  decide +kernel
end EFL13M33Three.QuadNine.Panel
