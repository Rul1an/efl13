module
public import EFL13.M30Mixed.Atlas
@[expose] public section
namespace EFLM30Mixed.Degree013
set_option maxHeartbeats 0
set_option maxRecDepth 100000
private def orders : List (Order atlas) := [⟨⟨141,by decide⟩,[11, 12, 1, 2, 0, 9, 10, 3, 4, 5, 6, 7, 8]⟩,⟨⟨141,by decide⟩,[11, 12, 1, 0, 2, 9, 10, 3, 4, 5, 6, 7, 8]⟩,⟨⟨141,by decide⟩,[11, 12, 0, 1, 2, 9, 10, 3, 4, 5, 6, 7, 8]⟩,⟨⟨141,by decide⟩,[12, 11, 1, 2, 0, 9, 10, 3, 4, 5, 6, 7, 8]⟩,⟨⟨141,by decide⟩,[12, 11, 1, 0, 2, 9, 10, 3, 4, 5, 6, 7, 8]⟩,⟨⟨141,by decide⟩,[12, 11, 0, 1, 2, 9, 10, 3, 4, 5, 6, 7, 8]⟩,⟨⟨272,by decide⟩,[12, 0, 9, 10, 11, 1, 2, 3, 4, 5, 6, 7, 8]⟩,⟨⟨272,by decide⟩,[0, 12, 9, 10, 11, 1, 2, 3, 4, 5, 6, 7, 8]⟩,⟨⟨305,by decide⟩,[11, 12, 2, 0, 1, 10, 9, 3, 4, 5, 6, 7, 8]⟩,⟨⟨305,by decide⟩,[11, 12, 0, 2, 1, 9, 10, 3, 4, 5, 6, 7, 8]⟩,⟨⟨305,by decide⟩,[11, 12, 0, 1, 2, 9, 10, 3, 4, 5, 6, 7, 8]⟩]
theorem covers : Root atlas [4, 4, 3, 3, 3, 2, 2, 1, 0, 0, 0, 0, 0] := finite_root _ _ orders (by decide +kernel) (by decide +kernel)
end EFLM30Mixed.Degree013

namespace EFLM30Mixed.Degree020
set_option maxHeartbeats 0
set_option maxRecDepth 100000
private def orders : List (Order atlas) := [⟨⟨267,by decide⟩,[11, 0, 12, 10, 9, 2, 3, 1, 4, 5, 6, 7, 8]⟩,⟨⟨268,by decide⟩,[10, 12, 0, 11, 9, 1, 3, 2, 4, 5, 6, 7, 8]⟩,⟨⟨268,by decide⟩,[10, 0, 12, 11, 9, 1, 3, 2, 4, 5, 6, 7, 8]⟩,⟨⟨267,by decide⟩,[10, 0, 12, 11, 9, 1, 2, 3, 4, 5, 6, 7, 8]⟩,⟨⟨268,by decide⟩,[12, 10, 0, 11, 9, 3, 1, 2, 4, 5, 6, 7, 8]⟩,⟨⟨268,by decide⟩,[12, 0, 10, 11, 9, 3, 1, 2, 4, 5, 6, 7, 8]⟩,⟨⟨267,by decide⟩,[0, 11, 12, 10, 9, 2, 3, 1, 4, 5, 6, 7, 8]⟩,⟨⟨268,by decide⟩,[0, 10, 12, 11, 9, 1, 3, 2, 4, 5, 6, 7, 8]⟩,⟨⟨267,by decide⟩,[0, 10, 12, 11, 9, 1, 2, 3, 4, 5, 6, 7, 8]⟩,⟨⟨268,by decide⟩,[0, 12, 10, 11, 9, 3, 1, 2, 4, 5, 6, 7, 8]⟩,⟨⟨267,by decide⟩,[0, 12, 11, 10, 9, 2, 3, 1, 4, 5, 6, 7, 8]⟩,⟨⟨267,by decide⟩,[0, 12, 10, 11, 9, 1, 2, 3, 4, 5, 6, 7, 8]⟩]
theorem covers : Root atlas [4, 4, 4, 4, 3, 1, 1, 1, 0, 0, 0, 0, 0] := finite_root _ _ orders (by decide +kernel) (by decide +kernel)
end EFLM30Mixed.Degree020
