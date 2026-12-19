module
public import EFL13.M33Three.QuadNinePanelFinish
public import EFL13.M33Three.QuadNinePanelV1X00
public import EFL13.M33Three.QuadNinePanelV1X01
public import EFL13.M33Three.QuadNinePanelV1X02
public import EFL13.M33Three.QuadNinePanelV1X03
public import EFL13.M33Three.QuadNinePanelV1X04
public import EFL13.M33Three.QuadNinePanelV1X05
public import EFL13.M33Three.QuadNinePanelV1X06
public import EFL13.M33Three.QuadNinePanelV1X07
public import EFL13.M33Three.QuadNinePanelV1X08
public import EFL13.M33Three.QuadNinePanelV1X09
public import EFL13.M33Three.QuadNinePanelV1X10
public import EFL13.M33Three.QuadNinePanelV1X11
public import EFL13.M33Three.QuadNinePanelV1X12
public import EFL13.M33Three.QuadNinePanelV1X13
public import EFL13.M33Three.QuadNinePanelV1X14
public import EFL13.M33Three.QuadNinePanelV1X15
public import EFL13.M33Three.QuadNinePanelV1X16
public import EFL13.M33Three.QuadNinePanelV1X17
public import EFL13.M33Three.QuadNinePanelV1X18
public import EFL13.M33Three.QuadNinePanelV1X19
public import EFL13.M33Three.QuadNinePanelV1X20
public import EFL13.M33Three.QuadNinePanelV1X21
public import EFL13.M33Three.QuadNinePanelV1X22
public import EFL13.M33Three.QuadNinePanelV1X23
public import EFL13.M33Three.QuadNinePanelV1X24
public import EFL13.M33Three.QuadNinePanelV1X25
public import EFL13.M33Three.QuadNinePanelV1X26
public import EFL13.M33Three.QuadNinePanelV1X27
public import EFL13.M33Three.QuadNinePanelV1X28
public import EFL13.M33Three.QuadNinePanelV1X29
public import EFL13.M33Three.QuadNinePanelV1X30
public import EFL13.M33Three.QuadNinePanelV1X31
@[expose] public section
namespace EFL13M33Three.QuadNine.Panel
set_option maxHeartbeats 32000000
set_option maxRecDepth 8192
theorem bank1 : TwoBases.Wide TwoBases.first := by
  apply finish (join (join (join (join (join V1X00.verified V1X01.verified) (join V1X02.verified V1X03.verified)) (join (join V1X04.verified V1X05.verified) (join V1X06.verified V1X07.verified))) (join (join (join V1X08.verified V1X09.verified) (join V1X10.verified V1X11.verified)) (join (join V1X12.verified V1X13.verified) (join V1X14.verified V1X15.verified)))) (join (join (join (join V1X16.verified V1X17.verified) (join V1X18.verified V1X19.verified)) (join (join V1X20.verified V1X21.verified) (join V1X22.verified V1X23.verified))) (join (join (join V1X24.verified V1X25.verified) (join V1X26.verified V1X27.verified)) (join (join V1X28.verified V1X29.verified) (join V1X30.verified V1X31.verified)))))
  decide +kernel
end EFL13M33Three.QuadNine.Panel
