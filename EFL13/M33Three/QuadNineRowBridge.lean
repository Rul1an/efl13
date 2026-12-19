module
public import EFL13.M33Three.QuadNineRowScan
public import EFL13.M33Three.QuadNineRowTransport
@[expose] public section
namespace EFL13M33Three.QuadNine.NineRows
open Finset LL EFL13Completion
open EFL13Geometry (Family)
set_option maxHeartbeats 8000000
set_option maxRecDepth 8192
abbrev Ticket := ℕ × ℕ × ℕ
def leads (v w : Trio) (u : Ticket) :=
  moveOK v.1 v.2.1 v.2.2 w.1 w.2.1 w.2.2 u.2.1 u.2.2

def extraOK (v : Trio) (a : Rep) (u : Ticket) :=
  match book[u.1]? with
  | none => false
  | some q => leads v q.2 u && moveEdgeOK a q.1 u.2.1

def shortOK (ds : List Trio) (d : ℕ) (t : PairState) (s : Rep) (u : Ticket) :=
  skipClique d t s ||
  match ds[u.1]? with
  | none => false
  | some w => leads (t.1,t.2,s) w u

theorem byBook {v : Trio} (ok : LegalShort v) (us : List Ticket)
    (test : scanMoves (extraOK v) (pool 4 v) us = true) : Solved 4 v := by
  apply solvePool ok
  intro a m
  obtain ⟨u,h⟩ := readScan test m
  unfold extraOK at h
  split at h
  · contradiction
  next q eq =>
    obtain ⟨lead,edge⟩ := Bool.and_eq_true_iff.mp h
    obtain ⟨γ,ρ,stay,_,mv,act⟩ := moveOK_sound lead
    refine ⟨γ,ρ,named q,stay,?_,Or.inr ⟨q,List.mem_of_getElem? eq,rfl⟩⟩
    intro i
    have e := mv (base a) i
    rw [act _ _ edge] at e
    exact e

theorem byImages {ds : List Trio} {d : ℕ} (all : ∀ w ∈ ds, Solved (5-d) w)
    (t : PairState) (us : List Ticket)
    (test : scanMoves (shortOK ds d t) (locations d t) us = true) : SectionOK d t := by
  intro s m use
  obtain ⟨u,h⟩ := readScan test m
  unfold shortOK at h
  have go := (Bool.or_eq_true_iff.mp h).resolve_left (fun bad => skipImpossible bad use)
  split at go
  · contradiction
  next w eq =>
    obtain ⟨γ,ρ,stay,zero,mv,_⟩ := moveOK_sound go
    exact passShort γ ρ stay zero mv (all w (List.mem_of_getElem? eq))

end EFL13M33Three.QuadNine.NineRows
