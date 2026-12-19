module
public import EFL13.F2Q0.CoverMaskJoin
public import EFL13.F2Q0.Lookup
@[expose] public section

namespace EFLF2Q0

/-- All maximal partial Latin squares of order four reach the retained atlas. -/
theorem template_cover : TemplateCover :=
  template_cover_from_lookup lookup_cover

end EFLF2Q0
