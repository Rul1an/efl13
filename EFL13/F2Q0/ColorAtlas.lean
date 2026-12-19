module
public import EFL13.F2Q0.CoverJoin
public import EFL13.F2Q0.Color00
public import EFL13.F2Q0.Color01
public import EFL13.F2Q0.Color02
public import EFL13.F2Q0.Color03
public import EFL13.F2Q0.Color04
public import EFL13.F2Q0.Color05
public import EFL13.F2Q0.Color06
public import EFL13.F2Q0.Color07
public import EFL13.F2Q0.Color08
public import EFL13.F2Q0.Color09
public import EFL13.F2Q0.Color10
public import EFL13.F2Q0.Color11
public import EFL13.F2Q0.Color12
public import EFL13.F2Q0.Color13
public import EFL13.F2Q0.Color14
public import EFL13.F2Q0.Color15
public import EFL13.F2Q0.Color16
public import EFL13.F2Q0.Color17
public import EFL13.F2Q0.Color18
public import EFL13.F2Q0.Color19
public import EFL13.F2Q0.Color20
public import EFL13.F2Q0.Color21
public import EFL13.F2Q0.Color22
public import EFL13.F2Q0.Color23
public import EFL13.F2Q0.Color24
public import EFL13.F2Q0.Color25
public import EFL13.F2Q0.Color26
public import EFL13.F2Q0.Color27
public import EFL13.F2Q0.Color28
public import EFL13.F2Q0.Color29
public import EFL13.F2Q0.Color30
public import EFL13.F2Q0.Color31
public import EFL13.F2Q0.Color32
public import EFL13.F2Q0.Color33
public import EFL13.F2Q0.Color34
public import EFL13.F2Q0.Color35
public import EFL13.F2Q0.Color36
public import EFL13.F2Q0.Color37
public import EFL13.F2Q0.Color38
public import EFL13.F2Q0.Color39
public import EFL13.F2Q0.Color40
public import EFL13.F2Q0.Color41
public import EFL13.F2Q0.Color42
public import EFL13.F2Q0.Color43
public import EFL13.F2Q0.Color44
public import EFL13.F2Q0.Color45
public import EFL13.F2Q0.Color46
public import EFL13.F2Q0.Color47
public import EFL13.F2Q0.Color48
public import EFL13.F2Q0.Color49
@[expose] public section

namespace EFLF2Q0
open EFL13Geometry

/-- Each atlas row carries the independently checked 13-colouring theorem. -/
theorem colorAtlas_rows (row : RowSpec) (hr : row ∈ coverAtlas) (F : Nat → Prop)
    (lin : EFLTree.Linear 13 F) (cover : ∀ a, F a → a ∈ row.active) :
    EFLTree.Colourable 13 13 F := by
  simp only [coverAtlas, List.mem_cons, List.not_mem_nil, or_false] at hr
  rcases hr with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact rootColor01 F lin cover
  · exact rootColor02 F lin cover
  · exact rootColor03 F lin cover
  · exact rootColor04 F lin cover
  · exact rootColor05 F lin cover
  · exact rootColor06 F lin cover
  · exact rootColor07 F lin cover
  · exact rootColor08 F lin cover
  · exact rootColor09 F lin cover
  · exact rootColor10 F lin cover
  · exact rootColor11 F lin cover
  · exact rootColor12 F lin cover
  · exact rootColor13 F lin cover
  · exact rootColor14 F lin cover
  · exact rootColor15 F lin cover
  · exact rootColor16 F lin cover
  · exact rootColor17 F lin cover
  · exact rootColor18 F lin cover
  · exact rootColor19 F lin cover
  · exact rootColor20 F lin cover
  · exact rootColor21 F lin cover
  · exact rootColor22 F lin cover
  · exact rootColor23 F lin cover
  · exact rootColor24 F lin cover
  · exact rootColor25 F lin cover
  · exact rootColor26 F lin cover
  · exact rootColor27 F lin cover
  · exact rootColor28 F lin cover
  · exact rootColor29 F lin cover
  · exact rootColor30 F lin cover
  · exact rootColor31 F lin cover
  · exact rootColor32 F lin cover
  · exact rootColor33 F lin cover
  · exact rootColor34 F lin cover
  · exact rootColor35 F lin cover
  · exact rootColor36 F lin cover
  · exact rootColor37 F lin cover
  · exact rootColor38 F lin cover
  · exact rootColor39 F lin cover
  · exact rootColor40 F lin cover
  · exact rootColor41 F lin cover
  · exact rootColor42 F lin cover
  · exact rootColor43 F lin cover
  · exact rootColor44 F lin cover
  · exact rootColor45 F lin cover
  · exact rootColor46 F lin cover
  · exact rootColor47 F lin cover
  · exact rootColor48 F lin cover
  · exact rootColor49 F lin cover

/-- Two 5-lines and no 4-line, using the finite atlas completeness theorem. -/
theorem f2q0_colorable_of_template_cover (complete : TemplateCover) {Q : Family}
    (size : ∀ L ∈ Q, 2 ≤ L.card) (lin : Linear Q)
    (cap : ∀ L ∈ Q, L.card ≤ 5) (fives : count Q 5 = 2) (noQuads : count Q 4 = 0) :
    EFL13Completion.Colorable Q :=
  f2q0_from_rows complete size lin cap fives noQuads rootColor00 colorAtlas_rows

end EFLF2Q0
