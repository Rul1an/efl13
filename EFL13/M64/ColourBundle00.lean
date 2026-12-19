module
public import EFL13.M64.TableLink0000
public import EFL13.M64.TableLink0012
public import EFL13.M64.TableLink0024
public import EFL13.M64.TableLink0036
public import EFL13.M64.TableLink0048
public import EFL13.M64.TableLink0060
public import EFL13.M64.TableLink0072
public import EFL13.M64.TableLink0084
public import EFL13.M64.TableLink0096
public import EFL13.M64.TableLink0108
@[expose] public section

namespace EFL64Assembly.ColourBundle00
theorem covered : CoversRange TableAt 0 120 := join (join (join (join (join (join (join (join (join (TableLink0000.covered) TableLink0012.covered) TableLink0024.covered) TableLink0036.covered) TableLink0048.covered) TableLink0060.covered) TableLink0072.covered) TableLink0084.covered) TableLink0096.covered) TableLink0108.covered
end EFL64Assembly.ColourBundle00
