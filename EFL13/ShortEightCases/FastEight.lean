module
public import EFL13.M22.Kernel
@[expose] public section

namespace EFLShortEight
open EFL13RankSixCatalogue

def checksFast (rows : List Row) : Bool :=
  rows.all (fun r => decide (r.2 < 13) &&
    rows.all (fun s => r.2 != s.2 || (r.1 == s.1 || (r.1 &&& s.1) == 0)))

theorem checksFastSound {rows : List Row} (ok : checksFast rows = true) :
    EFL13Completion.Colorable (family rows) := by
  apply colors_sound
  unfold checksFast at ok
  unfold checksColors
  simpa only [Bool.or_assoc, Bool.or_left_comm, Bool.or_comm] using ok

def checkChunk (chunk : List (List Row)) : Bool := chunk.all checksFast

theorem chunkSound {chunk : List (List Row)} (ok : checkChunk chunk = true) :
    ∀ record ∈ chunk, EFL13Completion.Colorable (family record) :=
  fun record mem => checksFastSound (List.all_eq_true.mp ok record mem)

end EFLShortEight
