module
public import EFL13.M33Three.ReciprocalPullPanel
public import EFL13.M33Three.ReciprocalRefinement
@[expose] public section

namespace EFL13M33Three.QuadNine.Walk10
open Outside EFL13Geometry EFL13Completion Finset

def SepEntry (r : Rep) (a b c : ℕ) : Prop :=
  ∀ (T A B C : Family), Stripe3.Listed T r → (∀ M ∈ T, M.card = 3) →
  Row firstTen A → Row firstTen B → Row firstTen C →
  A ⊆ net firstTen T → B ⊆ net firstTen T → C ⊆ net firstTen T →
  Disjoint A B → Disjoint A C → Disjoint B C →
  A.card = a → B.card = b → C.card = c →
  ∃ g, Works firstTen T g ∧ Rain60 g B ∧ Rain60 g C ∧ NineSplit.Separates g A B C

def SepPanel (source : Layer) (a b c : ℕ) : Prop :=
  ∀ r ∈ source, SepEntry r a b c

/-- After reserving one shade outside B and C, two distinct shades still occur in A. -/
theorem SepEntry.ofEntryAtLeastThree {r : Rep} {a b c : ℕ} (h : Entry r a b c)
    (many : 3 ≤ a) (size : b+c ≤ 8) : SepEntry r a b c := by
  intro T A B C listed triples ra rb rc sa sb sc ab ac bc ha hb hc
  obtain ⟨g,w,x,y,z⟩ := h T A B C listed triples ra rb rc sa sb sc ab ac bc ha hb hc
  refine ⟨g,w,y,z,?_⟩
  have bound : ((B ∪ C).image g).card ≤ 8 :=
    card_image_le.trans ((card_union_le B C).trans (by omega))
  obtain ⟨u,_,fresh⟩ := exists_mem_notMem_of_card_lt_card
    (show ((B ∪ C).image g).card < (univ : Finset Shade).card by
      rw [card_univ,Fintype.card_fin]; omega)
  have pick : 1 < ((A.image g).erase u).card := by
    have old : (A.image g).card = A.card := card_image_of_injOn x
    by_cases present : u ∈ A.image g
    · rw [card_erase_of_mem present]
      omega
    rw [erase_eq_of_notMem present]
    omega
  obtain ⟨i,hi,j,hj,diff⟩ := one_lt_card.mp pick
  obtain ⟨ni,ii⟩ := mem_erase.mp hi
  obtain ⟨nj,jj⟩ := mem_erase.mp hj
  obtain ⟨L,l,rfl⟩ := mem_image.mp ii
  obtain ⟨M,m,rfl⟩ := mem_image.mp jj
  exact ⟨L,l,M,m,diff,u,fresh,ni,nj⟩

theorem SepEntry.ofEntry {r : Rep} {b c : ℕ} (h : Entry r 4 b c) (size : b+c ≤ 8) :
    SepEntry r 4 b c :=
  SepEntry.ofEntryAtLeastThree h (by decide) size

theorem pullSeparates {g : Line → Shade} {σ : P ↪ P} {A B C : Family}
    (h : NineSplit.Separates g (send σ A) (send σ B) (send σ C)) :
    NineSplit.Separates (fun M => g (M.map σ)) A B C := by
  obtain ⟨L,l,M,m,ne,u,fresh,nu,mu⟩ := h
  obtain ⟨X,x,rfl⟩ := mem_image.mp l
  obtain ⟨Y,y,rfl⟩ := mem_image.mp m
  refine ⟨X,x,Y,y,ne,u,?_,nu,mu⟩
  intro hit
  obtain ⟨N,n,rfl⟩ := mem_image.mp hit
  apply fresh
  apply mem_image_of_mem
  rcases mem_union.mp n with b | c
  · exact mem_union_left _ (mem_image_of_mem (fun T : Line => T.map σ) b)
  exact mem_union_right _ (mem_image_of_mem (fun T : Line => T.map σ) c)

theorem pullSep {Y : Line} {D A B C : Family} {source : Layer} {s a b c : ℕ}
    (st : Stage s source) (p : SepPanel source a b c) (ten : Y.card = 10)
    (lin : Linear D) (tri : ∀ M ∈ D, M ⊆ Y ∧ M.card = 3)
    (ra : Row Y A) (rb : Row Y B) (rc : Row Y C)
    (sa : A ⊆ net Y D) (sb : B ⊆ net Y D) (sc : C ⊆ net Y D)
    (ab : Disjoint A B) (ac : Disjoint A C) (bc : Disjoint B C)
    (hs : D.card = s) (ha : A.card = a) (hb : B.card = b) (hc : C.card = c) :
    ∃ g, Works Y D g ∧ Rain60 g B ∧ Rain60 g C ∧ NineSplit.Separates g A B C := by
  obtain ⟨r,m,σ,y,rep⟩ := st Y D ten lin tri hs
  have ls : Stripe3.Listed (send σ D) r := by
    unfold Stripe3.Listed send
    rw [image_image]
    exact rep
  have triples (M) (i : M ∈ send σ D) : M.card = 3 := by
    obtain ⟨N,n,rfl⟩ := mem_image.mp i
    rw [card_map,(tri _ n).2]
  have sub {X : Family} (v : X ⊆ net Y D) : send σ X ⊆ net (Y.map σ) (send σ D) := by
    intro N n
    obtain ⟨M,h,rfl⟩ := mem_image.mp n
    exact inNet_send σ (v h)
  have f := p r m
  unfold SepEntry at f
  rw [← y] at f
  obtain ⟨g,w,x,z,u⟩ := f _ _ _ _ ls triples (ra.sendTo σ) (rb.sendTo σ) (rc.sendTo σ)
    (sub sa) (sub sb) (sub sc) (send_apart σ ab) (send_apart σ ac) (send_apart σ bc)
    ((send_size σ A).trans ha) ((send_size σ B).trans hb) ((send_size σ C).trans hc)
  exact ⟨_,pullWorks w,pullRain x,pullRain z,pullSeparates u⟩

end EFL13M33Three.QuadNine.Walk10
