module
public import EFL13.F2Q0.LookupMasks
public import EFL13.F2Q0.CoverAtlas
@[expose] public section

namespace EFLF2Q0

def lookupDigit (w : Nat) (i : Coord) : Coord :=
  ⟨(w >>> (2*i.val)) % 4, Nat.mod_lt _ (by decide)⟩

def lookupPermOK (w : Nat) : Bool :=
  (List.finRange 4).all (fun i => (List.finRange 4).all fun j => i == j || lookupDigit w i != lookupDigit w j)

theorem lookupDigit_injective {w : Nat} (ok : lookupPermOK w = true) :
    Function.Injective (lookupDigit w) := by
  intro i j eq
  have good := List.all_eq_true.mp (List.all_eq_true.mp ok i (List.mem_finRange i))
    j (List.mem_finRange j)
  simpa [eq] using good

noncomputable def lookupPerm (w : Nat) (ok : lookupPermOK w = true) : Equiv.Perm Coord :=
  Equiv.ofBijective (lookupDigit w) (Finite.injective_iff_bijective.mp (lookupDigit_injective ok))

def lookupRow (w : Nat) : Option RowSpec := coverAtlas[w%64]?
def lookupR (w : Nat) := w/64%256
def lookupC (w : Nat) := w/16384%256
def lookupS (w : Nat) := w/4194304%256

def lookupPresent (k a b c : Nat) (p : Ticket) : Bool :=
  (lookupLayers k a b c p.2.2).testBit (4*p.1.val+p.2.1.val)

def lookupWitnessOK (k a b c w : Nat) : Bool :=
  let r := lookupR w
  let col := lookupC w
  let s := lookupS w
  lookupPermOK r && lookupPermOK col && lookupPermOK s &&
    match lookupRow w with
    | none => false
    | some row => allTickets.all (fun p => !(lookupPresent k a b c p) ||
        ticketIncluded row.layers (lookupDigit r p.1,lookupDigit col p.2.1,lookupDigit s p.2.2))

def LookupResult (k a b c : Nat) : Prop :=
  ∃ row ∈ coverAtlas, ∃ r col s : Equiv.Perm Coord,
    ∀ p : Ticket, lookupPresent k a b c p = true →
      ticketIncluded row.layers (moveTicket r col s p) = true

theorem lookupWitness_sound {k a b c w : Nat} (h : lookupWitnessOK k a b c w = true) :
    LookupResult k a b c := by
  simp only [lookupWitnessOK,Bool.and_eq_true] at h
  obtain ⟨⟨⟨r,col⟩,s⟩,ok⟩ := h
  cases hh : lookupRow w with
  | none => simp [hh] at ok
  | some row =>
    rw [hh] at ok
    refine ⟨row,List.mem_of_getElem? hh,lookupPerm _ r,lookupPerm _ col,lookupPerm _ s,?_⟩
    intro p hp
    have checks := List.all_eq_true.mp ok p (mem_allTickets p)
    simpa [hp,moveTicket,lookupPerm] using checks

end EFLF2Q0
