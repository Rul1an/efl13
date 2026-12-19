module
public import EFL13.M64.ColourBundle00
public import EFL13.M64.ColourBundle01
public import EFL13.M64.ColourBundle02
public import EFL13.M64.ColourBundle03
public import EFL13.M64.ColourBundle04
public import EFL13.M64.ColourBundle05
public import EFL13.M64.ColourBundle06
public import EFL13.M64.ColourBundle07
public import EFL13.M64.ColourBundle08
public import EFL13.M64.ColourBundle09
public import EFL13.M64.ColourBundle10
public import EFL13.M64.ColourBundle11
@[expose] public section

namespace EFL64Assembly.ColourTotal
theorem covered : CoversRange TableAt 0 1419 := join (join (join (join (join (join (join (join (join (join (join (ColourBundle00.covered) ColourBundle01.covered) ColourBundle02.covered) ColourBundle03.covered) ColourBundle04.covered) ColourBundle05.covered) ColourBundle06.covered) ColourBundle07.covered) ColourBundle08.covered) ColourBundle09.covered) ColourBundle10.covered) ColourBundle11.covered
end EFL64Assembly.ColourTotal
