module
public import EFL13.F2Q0.LookupK0
public import EFL13.F2Q0.LookupK1
public import EFL13.F2Q0.LookupK2
public import EFL13.F2Q0.LookupK3
public import EFL13.F2Q0.LookupK4
@[expose] public section

namespace EFLF2Q0

structure LookupConditions (k a b c : Nat) : Prop where
  ha : a ∈ lookupOptions k
  hb : b ∈ lookupOptions k
  hc : c ∈ lookupOptions k
  ab : a &&& b = 0
  ac : a &&& c = 0
  bc : b &&& c = 0
  sat : lookupSaturated k a b c = true

private theorem or12 (d a b c : Nat) :
    d ||| a ||| b ||| c = d ||| b ||| a ||| c := by
  rw [Nat.or_assoc d a b,Nat.or_assoc d b a,Nat.or_comm a b]

private theorem or23 (d a b c : Nat) :
    d ||| a ||| b ||| c = d ||| a ||| c ||| b := by
  rw [Nat.or_assoc (d ||| a) b c,Nat.or_assoc (d ||| a) c b,Nat.or_comm b c]

theorem LookupConditions.swap12 {k a b c : Nat} (h : LookupConditions k a b c) :
    LookupConditions k b a c := by
  refine ⟨h.hb,h.ha,h.hc,?_,h.bc,h.ac,?_⟩
  · rw [Nat.and_comm]; exact h.ab
  · unfold lookupSaturated
    rw [or12 (lookupAdd (lookupDiag k)) (lookupAdd b) (lookupAdd a),or12 (lookupDiag k) b a]
    exact h.sat

theorem LookupConditions.swap23 {k a b c : Nat} (h : LookupConditions k a b c) :
    LookupConditions k a c b := by
  refine ⟨h.ha,h.hc,h.hb,h.ac,h.ab,?_,?_⟩
  · rw [Nat.and_comm]; exact h.bc
  · unfold lookupSaturated
    rw [or23 (lookupAdd (lookupDiag k)) (lookupAdd a) (lookupAdd c),or23 (lookupDiag k) a c]
    exact h.sat

theorem LookupResult.swap12 {k a b c : Nat} (h : LookupResult k b a c) :
    LookupResult k a b c := by
  obtain ⟨row,rw,r,col,s,ok⟩ := h
  let e := Equiv.swap (1 : Coord) 2
  refine ⟨row,rw,r,col,e.trans s,?_⟩
  rintro ⟨i,j,z⟩ hp
  have eq : lookupPresent k b a c (i,j,e z) = lookupPresent k a b c (i,j,z) := by
    fin_cases z <;> rfl
  exact ok (i,j,e z) (eq.trans hp)

theorem LookupResult.swap23 {k a b c : Nat} (h : LookupResult k a c b) :
    LookupResult k a b c := by
  obtain ⟨row,rw,r,col,s,ok⟩ := h
  let e := Equiv.swap (2 : Coord) 3
  refine ⟨row,rw,r,col,e.trans s,?_⟩
  rintro ⟨i,j,z⟩ hp
  have eq : lookupPresent k a c b (i,j,e z) = lookupPresent k a b c (i,j,z) := by
    fin_cases z <;> rfl
  exact ok (i,j,e z) (eq.trans hp)

private theorem lookup_sorted {k a b c : Nat} (lim : k ≤ 4) (h : LookupConditions k a b c)
    (ab : a < b) (bc : b < c) : LookupResult k a b c := by
  have cover k {shards : List LookupShard} (ok : shards.all (lookupShardOK k) = true)
      (cov : shards.flatMap Prod.fst = lookupDataOptions k) {a b c} (h : LookupConditions k a b c)
      (ab : a < b) (bc : b < c) : LookupResult k a b c :=
    lookupShard_sound ok cov h.ha h.hb h.hc ab bc h.ab h.ac h.bc h.sat
  have hk : k = 0 ∨ k = 1 ∨ k = 2 ∨ k = 3 ∨ k = 4 := by omega
  rcases hk with rfl | rfl | rfl | rfl | rfl
  · exact cover 0 lookupShards0_ok lookupShards0_covers h ab bc
  · exact cover 1 lookupShards1_ok lookupShards1_covers h ab bc
  · exact cover 2 lookupShards2_ok lookupShards2_covers h ab bc
  · exact cover 3 lookupShards3_ok lookupShards3_covers h ab bc
  · exact cover 4 lookupShards4_ok lookupShards4_covers h ab bc

theorem lookup_cover (k a b c : Nat) (lim : k ≤ 4)
    (ha : a ∈ lookupOptions k) (hb : b ∈ lookupOptions k) (hc : c ∈ lookupOptions k)
    (ab : a &&& b = 0) (ac : a &&& c = 0) (bc : b &&& c = 0)
    (sat : lookupSaturated k a b c = true) : LookupResult k a b c := by
  have neq {x y : Nat} (hx : x ∈ lookupOptions k) (dis : x &&& y = 0) : x ≠ y := by
    intro eq
    subst y
    have x0 : x = 0 := by simpa using dis
    simp [lookupOptions,x0] at hx
  have d1 := neq ha ab
  have d2 := neq ha ac
  have d3 := neq hb bc
  let h : LookupConditions k a b c := ⟨ha,hb,hc,ab,ac,bc,sat⟩
  by_cases e : a < b
  · by_cases f : b < c
    · exact lookup_sorted lim h e f
    · by_cases g : a < c
      · exact LookupResult.swap23 (lookup_sorted lim h.swap23 g (by omega))
      · exact LookupResult.swap23 (LookupResult.swap12
          (lookup_sorted lim h.swap23.swap12 (by omega) e))
  · by_cases f : a < c
    · exact LookupResult.swap12 (lookup_sorted lim h.swap12 (by omega) f)
    · by_cases g : b < c
      · exact LookupResult.swap12 (LookupResult.swap23
          (lookup_sorted lim h.swap12.swap23 g (by omega)))
      · exact LookupResult.swap12 (LookupResult.swap23 (LookupResult.swap12
          (lookup_sorted lim h.swap12.swap23.swap12 (by omega) (by omega))))

end EFLF2Q0
