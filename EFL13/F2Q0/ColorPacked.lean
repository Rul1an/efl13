module
public import EFL13.TwoFivesTwoQuads.Kernel
@[expose] public section

/-! Gepakte boomcertificaten (Claude, 9 december 2026).
Een `Tree` van `EFLTwoFivesTwoQuads` wordt als één natuurlijk getal opgeslagen (bitstroom, minst significante
bit eerst) en in de kernel gedecodeerd. De soundness komt ongewijzigd uit `accepted_sound` / `colours_of_core`:
er wordt alleen een andere term voor de boom gebruikt. -/

namespace EFLPacked
open EFLTwoFivesTwoQuads

/-- Lees `k` getallen van `w` bits. -/
def readList (w : Nat) : Nat → Nat → List Nat × Nat
  | 0, n => ([], n)
  | k + 1, n =>
    let r := readList w k (n / 2 ^ w)
    (n % 2 ^ w :: r.1, r.2)

/-- Lees `k` kleurklassen: per klasse een lengte van 7 bits en dan maskers van 13 bits. -/
def readClasses : Nat → Nat → List (List Nat) × Nat
  | 0, n => ([], n)
  | k + 1, n =>
    let c := readList 13 (n % 128) (n / 128)
    let r := readClasses k c.2
    (c.1 :: r.1, r.2)

/-- Decodeer een boom; `fuel` begrenst de diepte. Tag-bit 0 = blad (4 bits aantal klassen), 1 = splitsing
(13 bits pivot, dan ja-deelboom, dan nee-deelboom). -/
def decode : Nat → Nat → Tree × Nat
  | 0, n => (.leaf [], n)
  | f + 1, n =>
    if n % 2 == 0 then
      let c := readClasses ((n / 2) % 16) (n / 32)
      (.leaf c.1, c.2)
    else
      let y := decode f (n / 16384)
      let o := decode f y.2
      (.split ((n / 2) % 8192) y.1 o.1, o.2)

end EFLPacked
