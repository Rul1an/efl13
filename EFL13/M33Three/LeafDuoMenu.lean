module
public import EFL13.M33Three.LeafDuoFacts
@[expose] public section
namespace EFL13M33Three.Outside.Regular.Leaf.Duo
open EFL13Geometry EFL13Completion EFLFan Finset Walk Five

set_option maxHeartbeats 2400000 in
theorem menu (Q : Family) (lin : Linear Q) (cov : Covers Q) (cap : ∀ T ∈ Q, T.card ≤ 3)
    (x y a b c d : P)
    (one : degree Q x = 1) (other : degree Q y = 1) (da : degree Q a = 2)
    (db : degree Q b = 2) (dc : degree Q c = 2) (dd : degree Q d = 2)
    (dif : distinct x y a b c d) (edge : link Q x y) :
    Menu Q {x,y} {a,b,c,d} := by
  by_contra no
  obtain ⟨xy,xa,xb,xc,xd,ya,yb,yc,yd,ab,ac,ad,bc,bd,cd⟩ := dif
  have size : ({x,y,a,b,c,d} : Line).card = 6 := by simp [xy,xa,xb,xc,xd,ya,yb,yc,yd,ab,ac,ad,bc,bd,cd]
  have yx : ({x,y} : Line) = {y,x} := pair_comm _ _
  have eabdc : ({a,b,c,d} : Line) = {a,b,d,c} := by
    ext i; simp only [mem_insert,mem_singleton]; grind only
  have eacbd : ({a,b,c,d} : Line) = {a,c,b,d} := by
    ext i; simp only [mem_insert,mem_singleton]; grind only
  have eacdb : ({a,b,c,d} : Line) = {a,c,d,b} := by
    ext i; simp only [mem_insert,mem_singleton]; grind only
  have eadbc : ({a,b,c,d} : Line) = {a,d,b,c} := by
    ext i; simp only [mem_insert,mem_singleton]; grind only
  have eadcb : ({a,b,c,d} : Line) = {a,d,c,b} := by
    ext i; simp only [mem_insert,mem_singleton]; grind only
  have ebacd : ({a,b,c,d} : Line) = {b,a,c,d} := by
    ext i; simp only [mem_insert,mem_singleton]; grind only
  have ebadc : ({a,b,c,d} : Line) = {b,a,d,c} := by
    ext i; simp only [mem_insert,mem_singleton]; grind only
  have ebcad : ({a,b,c,d} : Line) = {b,c,a,d} := by
    ext i; simp only [mem_insert,mem_singleton]; grind only
  have ebcda : ({a,b,c,d} : Line) = {b,c,d,a} := by
    ext i; simp only [mem_insert,mem_singleton]; grind only
  have ebdac : ({a,b,c,d} : Line) = {b,d,a,c} := by
    ext i; simp only [mem_insert,mem_singleton]; grind only
  have ebdca : ({a,b,c,d} : Line) = {b,d,c,a} := by
    ext i; simp only [mem_insert,mem_singleton]; grind only
  have ecabd : ({a,b,c,d} : Line) = {c,a,b,d} := by
    ext i; simp only [mem_insert,mem_singleton]; grind only
  have ecadb : ({a,b,c,d} : Line) = {c,a,d,b} := by
    ext i; simp only [mem_insert,mem_singleton]; grind only
  have ecbad : ({a,b,c,d} : Line) = {c,b,a,d} := by
    ext i; simp only [mem_insert,mem_singleton]; grind only
  have ecbda : ({a,b,c,d} : Line) = {c,b,d,a} := by
    ext i; simp only [mem_insert,mem_singleton]; grind only
  have ecdab : ({a,b,c,d} : Line) = {c,d,a,b} := by
    ext i; simp only [mem_insert,mem_singleton]; grind only
  have ecdba : ({a,b,c,d} : Line) = {c,d,b,a} := by
    ext i; simp only [mem_insert,mem_singleton]; grind only
  have edabc : ({a,b,c,d} : Line) = {d,a,b,c} := by
    ext i; simp only [mem_insert,mem_singleton]; grind only
  have edacb : ({a,b,c,d} : Line) = {d,a,c,b} := by
    ext i; simp only [mem_insert,mem_singleton]; grind only
  have edbac : ({a,b,c,d} : Line) = {d,b,a,c} := by
    ext i; simp only [mem_insert,mem_singleton]; grind only
  have edbca : ({a,b,c,d} : Line) = {d,b,c,a} := by
    ext i; simp only [mem_insert,mem_singleton]; grind only
  have edcab : ({a,b,c,d} : Line) = {d,c,a,b} := by
    ext i; simp only [mem_insert,mem_singleton]; grind only
  have edcba : ({a,b,c,d} : Line) = {d,c,b,a} := by
    ext i; simp only [mem_insert,mem_singleton]; grind only
  apply fourForms (link Q x a) (link Q x b) (link Q x c) (link Q x d) (link Q y a) (link Q y b) (link Q y c) (link Q y d) (link Q a b) (link Q a c) (link Q a d) (link Q b c) (link Q b d) (link Q c d)
  · exact badFour lin cov cap ab ac ad bc bd cd da db dc dd
  · exact three lin cov cap one xa xb xc ab ac bc
  · exact three lin cov cap one xa xb xd ab ad bd
  · exact three lin cov cap one xa xc xd ac ad cd
  · exact three lin cov cap one xb xc xd bc bd cd
  · exact three lin cov cap other ya yb yc ab ac bc
  · exact three lin cov cap other ya yb yd ab ad bd
  · exact three lin cov cap other ya yc yd ac ad cd
  · exact three lin cov cap other yb yc yd bc bd cd
  · intro nxa nya nab nac nad
    apply badSix lin cov cap size da
    intro p hp
    simp only [mem_insert,mem_singleton] at hp
    rcases hp with h|h|h|h|h|h <;> subst p
    · exact rev nxa
    · exact rev nya
    · exact loop _
    · exact nab
    · exact nac
    · exact nad
  · intro nxb nyb nab nbc nbd
    apply badSix lin cov cap size db
    intro p hp
    simp only [mem_insert,mem_singleton] at hp
    rcases hp with h|h|h|h|h|h <;> subst p
    · exact rev nxb
    · exact rev nyb
    · exact rev nab
    · exact loop _
    · exact nbc
    · exact nbd
  · intro nxc nyc nac nbc ncd
    apply badSix lin cov cap size dc
    intro p hp
    simp only [mem_insert,mem_singleton] at hp
    rcases hp with h|h|h|h|h|h <;> subst p
    · exact rev nxc
    · exact rev nyc
    · exact rev nac
    · exact rev nbc
    · exact loop _
    · exact ncd
  · intro nxd nyd nad nbd ncd
    apply badSix lin cov cap size dd
    intro p hp
    simp only [mem_insert,mem_singleton] at hp
    rcases hp with h|h|h|h|h|h <;> subst p
    · exact rev nxd
    · exact rev nyd
    · exact rev nad
    · exact rev nbd
    · exact rev ncd
    · exact loop _
  · exact noTwin lin cov cap one other da db xy ab
  · exact noTwin lin cov cap one other da dc xy ac
  · exact noTwin lin cov cap one other da dd xy ad
  · exact noTwin lin cov cap one other db dc xy bc
  · exact noTwin lin cov cap one other db dd xy bd
  · exact noTwin lin cov cap one other dc dd xy cd
  · exact noPair lin cov cap one da db ab
  · exact noPair lin cov cap one da dc ac
  · exact noPair lin cov cap one da dd ad
  · exact noPair lin cov cap one db dc bc
  · exact noPair lin cov cap one db dd bd
  · exact noPair lin cov cap one dc dd cd
  · exact noPair lin cov cap other da db ab
  · exact noPair lin cov cap other da dc ac
  · exact noPair lin cov cap other da dd ad
  · exact noPair lin cov cap other db dc bc
  · exact noPair lin cov cap other db dd bd
  · exact noPair lin cov cap other dc dd cd
  · intro hab hyc hya hxa hxd hbc hbd hxb
    exact no ⟨x,y,a,b,c,d,rfl,rfl,⟨edge,hab,hya,hxd,Or.inl ⟨hyc,hxa,hbc,hbd,hxb⟩⟩⟩
  · intro hab hyd hya hxa hxc hbd hbc hxb
    exact no ⟨x,y,a,b,d,c,rfl,eabdc,⟨edge,hab,hya,hxc,Or.inl ⟨hyd,hxa,hbd,hbc,hxb⟩⟩⟩
  · intro hac hyb hya hxa hxd hbc hcd hxc
    exact no ⟨x,y,a,c,b,d,rfl,eacbd,⟨edge,hac,hya,hxd,Or.inl ⟨hyb,hxa,(rev hbc),hcd,hxc⟩⟩⟩
  · intro hac hyd hya hxa hxb hcd hbc hxc
    exact no ⟨x,y,a,c,d,b,rfl,eacdb,⟨edge,hac,hya,hxb,Or.inl ⟨hyd,hxa,hcd,(rev hbc),hxc⟩⟩⟩
  · intro had hyb hya hxa hxc hbd hcd hxd
    exact no ⟨x,y,a,d,b,c,rfl,eadbc,⟨edge,had,hya,hxc,Or.inl ⟨hyb,hxa,(rev hbd),(rev hcd),hxd⟩⟩⟩
  · intro had hyc hya hxa hxb hcd hbd hxd
    exact no ⟨x,y,a,d,c,b,rfl,eadcb,⟨edge,had,hya,hxb,Or.inl ⟨hyc,hxa,(rev hcd),(rev hbd),hxd⟩⟩⟩
  · intro hab hyc hyb hxb hxd hac had hxa
    exact no ⟨x,y,b,a,c,d,rfl,ebacd,⟨edge,(Five.flip hab),hyb,hxd,Or.inl ⟨hyc,hxb,hac,had,hxa⟩⟩⟩
  · intro hab hyd hyb hxb hxc had hac hxa
    exact no ⟨x,y,b,a,d,c,rfl,ebadc,⟨edge,(Five.flip hab),hyb,hxc,Or.inl ⟨hyd,hxb,had,hac,hxa⟩⟩⟩
  · intro hbc hya hyb hxb hxd hac hcd hxc
    exact no ⟨x,y,b,c,a,d,rfl,ebcad,⟨edge,hbc,hyb,hxd,Or.inl ⟨hya,hxb,(rev hac),hcd,hxc⟩⟩⟩
  · intro hbc hyd hyb hxb hxa hcd hac hxc
    exact no ⟨x,y,b,c,d,a,rfl,ebcda,⟨edge,hbc,hyb,hxa,Or.inl ⟨hyd,hxb,hcd,(rev hac),hxc⟩⟩⟩
  · intro hbd hya hyb hxb hxc had hcd hxd
    exact no ⟨x,y,b,d,a,c,rfl,ebdac,⟨edge,hbd,hyb,hxc,Or.inl ⟨hya,hxb,(rev had),(rev hcd),hxd⟩⟩⟩
  · intro hbd hyc hyb hxb hxa hcd had hxd
    exact no ⟨x,y,b,d,c,a,rfl,ebdca,⟨edge,hbd,hyb,hxa,Or.inl ⟨hyc,hxb,(rev hcd),(rev had),hxd⟩⟩⟩
  · intro hac hyb hyc hxc hxd hab had hxa
    exact no ⟨x,y,c,a,b,d,rfl,ecabd,⟨edge,(Five.flip hac),hyc,hxd,Or.inl ⟨hyb,hxc,hab,had,hxa⟩⟩⟩
  · intro hac hyd hyc hxc hxb had hab hxa
    exact no ⟨x,y,c,a,d,b,rfl,ecadb,⟨edge,(Five.flip hac),hyc,hxb,Or.inl ⟨hyd,hxc,had,hab,hxa⟩⟩⟩
  · intro hbc hya hyc hxc hxd hab hbd hxb
    exact no ⟨x,y,c,b,a,d,rfl,ecbad,⟨edge,(Five.flip hbc),hyc,hxd,Or.inl ⟨hya,hxc,(rev hab),hbd,hxb⟩⟩⟩
  · intro hbc hyd hyc hxc hxa hbd hab hxb
    exact no ⟨x,y,c,b,d,a,rfl,ecbda,⟨edge,(Five.flip hbc),hyc,hxa,Or.inl ⟨hyd,hxc,hbd,(rev hab),hxb⟩⟩⟩
  · intro hcd hya hyc hxc hxb had hbd hxd
    exact no ⟨x,y,c,d,a,b,rfl,ecdab,⟨edge,hcd,hyc,hxb,Or.inl ⟨hya,hxc,(rev had),(rev hbd),hxd⟩⟩⟩
  · intro hcd hyb hyc hxc hxa hbd had hxd
    exact no ⟨x,y,c,d,b,a,rfl,ecdba,⟨edge,hcd,hyc,hxa,Or.inl ⟨hyb,hxc,(rev hbd),(rev had),hxd⟩⟩⟩
  · intro had hyb hyd hxd hxc hab hac hxa
    exact no ⟨x,y,d,a,b,c,rfl,edabc,⟨edge,(Five.flip had),hyd,hxc,Or.inl ⟨hyb,hxd,hab,hac,hxa⟩⟩⟩
  · intro had hyc hyd hxd hxb hac hab hxa
    exact no ⟨x,y,d,a,c,b,rfl,edacb,⟨edge,(Five.flip had),hyd,hxb,Or.inl ⟨hyc,hxd,hac,hab,hxa⟩⟩⟩
  · intro hbd hya hyd hxd hxc hab hbc hxb
    exact no ⟨x,y,d,b,a,c,rfl,edbac,⟨edge,(Five.flip hbd),hyd,hxc,Or.inl ⟨hya,hxd,(rev hab),hbc,hxb⟩⟩⟩
  · intro hbd hyc hyd hxd hxa hbc hab hxb
    exact no ⟨x,y,d,b,c,a,rfl,edbca,⟨edge,(Five.flip hbd),hyd,hxa,Or.inl ⟨hyc,hxd,hbc,(rev hab),hxb⟩⟩⟩
  · intro hcd hya hyd hxd hxb hac hbc hxc
    exact no ⟨x,y,d,c,a,b,rfl,edcab,⟨edge,(Five.flip hcd),hyd,hxb,Or.inl ⟨hya,hxd,(rev hac),(rev hbc),hxc⟩⟩⟩
  · intro hcd hyb hyd hxd hxa hbc hac hxc
    exact no ⟨x,y,d,c,b,a,rfl,edcba,⟨edge,(Five.flip hcd),hyd,hxa,Or.inl ⟨hyb,hxd,(rev hbc),(rev hac),hxc⟩⟩⟩
  · intro hab hxc hxa hya hyd hbc hbd hyb
    exact no ⟨y,x,a,b,c,d,yx,rfl,⟨(Five.flip edge),hab,hxa,hyd,Or.inl ⟨hxc,hya,hbc,hbd,hyb⟩⟩⟩
  · intro hab hxd hxa hya hyc hbd hbc hyb
    exact no ⟨y,x,a,b,d,c,yx,eabdc,⟨(Five.flip edge),hab,hxa,hyc,Or.inl ⟨hxd,hya,hbd,hbc,hyb⟩⟩⟩
  · intro hac hxb hxa hya hyd hbc hcd hyc
    exact no ⟨y,x,a,c,b,d,yx,eacbd,⟨(Five.flip edge),hac,hxa,hyd,Or.inl ⟨hxb,hya,(rev hbc),hcd,hyc⟩⟩⟩
  · intro hac hxd hxa hya hyb hcd hbc hyc
    exact no ⟨y,x,a,c,d,b,yx,eacdb,⟨(Five.flip edge),hac,hxa,hyb,Or.inl ⟨hxd,hya,hcd,(rev hbc),hyc⟩⟩⟩
  · intro had hxb hxa hya hyc hbd hcd hyd
    exact no ⟨y,x,a,d,b,c,yx,eadbc,⟨(Five.flip edge),had,hxa,hyc,Or.inl ⟨hxb,hya,(rev hbd),(rev hcd),hyd⟩⟩⟩
  · intro had hxc hxa hya hyb hcd hbd hyd
    exact no ⟨y,x,a,d,c,b,yx,eadcb,⟨(Five.flip edge),had,hxa,hyb,Or.inl ⟨hxc,hya,(rev hcd),(rev hbd),hyd⟩⟩⟩
  · intro hab hxd hxb hyb hyc had hac hya
    exact no ⟨y,x,b,a,d,c,yx,ebadc,⟨(Five.flip edge),(Five.flip hab),hxb,hyc,Or.inl ⟨hxd,hyb,had,hac,hya⟩⟩⟩
  · intro hbc hxd hxb hyb hya hcd hac hyc
    exact no ⟨y,x,b,c,d,a,yx,ebcda,⟨(Five.flip edge),hbc,hxb,hya,Or.inl ⟨hxd,hyb,hcd,(rev hac),hyc⟩⟩⟩
  · intro hbd hxa hxb hyb hyc had hcd hyd
    exact no ⟨y,x,b,d,a,c,yx,ebdac,⟨(Five.flip edge),hbd,hxb,hyc,Or.inl ⟨hxa,hyb,(rev had),(rev hcd),hyd⟩⟩⟩
  · intro hbd hxc hxb hyb hya hcd had hyd
    exact no ⟨y,x,b,d,c,a,yx,ebdca,⟨(Five.flip edge),hbd,hxb,hya,Or.inl ⟨hxc,hyb,(rev hcd),(rev had),hyd⟩⟩⟩
  · intro hac hxb hxc hyc hyd hab had hya
    exact no ⟨y,x,c,a,b,d,yx,ecabd,⟨(Five.flip edge),(Five.flip hac),hxc,hyd,Or.inl ⟨hxb,hyc,hab,had,hya⟩⟩⟩
  · intro hac hxd hxc hyc hyb had hab hya
    exact no ⟨y,x,c,a,d,b,yx,ecadb,⟨(Five.flip edge),(Five.flip hac),hxc,hyb,Or.inl ⟨hxd,hyc,had,hab,hya⟩⟩⟩
  · intro hbc hxa hxc hyc hyd hab hbd hyb
    exact no ⟨y,x,c,b,a,d,yx,ecbad,⟨(Five.flip edge),(Five.flip hbc),hxc,hyd,Or.inl ⟨hxa,hyc,(rev hab),hbd,hyb⟩⟩⟩
  · intro hbc hxd hxc hyc hya hbd hab hyb
    exact no ⟨y,x,c,b,d,a,yx,ecbda,⟨(Five.flip edge),(Five.flip hbc),hxc,hya,Or.inl ⟨hxd,hyc,hbd,(rev hab),hyb⟩⟩⟩
  · intro hcd hxa hxc hyc hyb had hbd hyd
    exact no ⟨y,x,c,d,a,b,yx,ecdab,⟨(Five.flip edge),hcd,hxc,hyb,Or.inl ⟨hxa,hyc,(rev had),(rev hbd),hyd⟩⟩⟩
  · intro hcd hxb hxc hyc hya hbd had hyd
    exact no ⟨y,x,c,d,b,a,yx,ecdba,⟨(Five.flip edge),hcd,hxc,hya,Or.inl ⟨hxb,hyc,(rev hbd),(rev had),hyd⟩⟩⟩
  · intro had hxb hxd hyd hyc hab hac hya
    exact no ⟨y,x,d,a,b,c,yx,edabc,⟨(Five.flip edge),(Five.flip had),hxd,hyc,Or.inl ⟨hxb,hyd,hab,hac,hya⟩⟩⟩
  · intro hbd hxa hxd hyd hyc hab hbc hyb
    exact no ⟨y,x,d,b,a,c,yx,edbac,⟨(Five.flip edge),(Five.flip hbd),hxd,hyc,Or.inl ⟨hxa,hyd,(rev hab),hbc,hyb⟩⟩⟩
  · intro hbd hxc hxd hyd hya hbc hab hyb
    exact no ⟨y,x,d,b,c,a,yx,edbca,⟨(Five.flip edge),(Five.flip hbd),hxd,hya,Or.inl ⟨hxc,hyd,hbc,(rev hab),hyb⟩⟩⟩
  · intro hcd hxb hxd hyd hya hbc hac hyc
    exact no ⟨y,x,d,c,b,a,yx,edcba,⟨(Five.flip edge),(Five.flip hcd),hxd,hya,Or.inl ⟨hxb,hyd,(rev hbc),(rev hac),hyc⟩⟩⟩
  · intro hab hyc hya hxb hxd
    exact no ⟨x,y,a,b,c,d,rfl,rfl,⟨edge,hab,hya,hxd,Or.inr (Or.inl ⟨hyc,hxb⟩)⟩⟩
  · intro hab hyd hya hxb hxc
    exact no ⟨x,y,a,b,d,c,rfl,eabdc,⟨edge,hab,hya,hxc,Or.inr (Or.inl ⟨hyd,hxb⟩)⟩⟩
  · intro hac hyb hya hxc hxd
    exact no ⟨x,y,a,c,b,d,rfl,eacbd,⟨edge,hac,hya,hxd,Or.inr (Or.inl ⟨hyb,hxc⟩)⟩⟩
  · intro hac hyd hya hxc hxb
    exact no ⟨x,y,a,c,d,b,rfl,eacdb,⟨edge,hac,hya,hxb,Or.inr (Or.inl ⟨hyd,hxc⟩)⟩⟩
  · intro had hyb hya hxd hxc
    exact no ⟨x,y,a,d,b,c,rfl,eadbc,⟨edge,had,hya,hxc,Or.inr (Or.inl ⟨hyb,hxd⟩)⟩⟩
  · intro had hyc hya hxd hxb
    exact no ⟨x,y,a,d,c,b,rfl,eadcb,⟨edge,had,hya,hxb,Or.inr (Or.inl ⟨hyc,hxd⟩)⟩⟩
  · intro hab hyc hyb hxa hxd
    exact no ⟨x,y,b,a,c,d,rfl,ebacd,⟨edge,(Five.flip hab),hyb,hxd,Or.inr (Or.inl ⟨hyc,hxa⟩)⟩⟩
  · intro hab hyd hyb hxa hxc
    exact no ⟨x,y,b,a,d,c,rfl,ebadc,⟨edge,(Five.flip hab),hyb,hxc,Or.inr (Or.inl ⟨hyd,hxa⟩)⟩⟩
  · intro hbc hya hyb hxc hxd
    exact no ⟨x,y,b,c,a,d,rfl,ebcad,⟨edge,hbc,hyb,hxd,Or.inr (Or.inl ⟨hya,hxc⟩)⟩⟩
  · intro hbc hyd hyb hxc hxa
    exact no ⟨x,y,b,c,d,a,rfl,ebcda,⟨edge,hbc,hyb,hxa,Or.inr (Or.inl ⟨hyd,hxc⟩)⟩⟩
  · intro hbd hya hyb hxd hxc
    exact no ⟨x,y,b,d,a,c,rfl,ebdac,⟨edge,hbd,hyb,hxc,Or.inr (Or.inl ⟨hya,hxd⟩)⟩⟩
  · intro hbd hyc hyb hxd hxa
    exact no ⟨x,y,b,d,c,a,rfl,ebdca,⟨edge,hbd,hyb,hxa,Or.inr (Or.inl ⟨hyc,hxd⟩)⟩⟩
  · intro hac hyb hyc hxa hxd
    exact no ⟨x,y,c,a,b,d,rfl,ecabd,⟨edge,(Five.flip hac),hyc,hxd,Or.inr (Or.inl ⟨hyb,hxa⟩)⟩⟩
  · intro hac hyd hyc hxa hxb
    exact no ⟨x,y,c,a,d,b,rfl,ecadb,⟨edge,(Five.flip hac),hyc,hxb,Or.inr (Or.inl ⟨hyd,hxa⟩)⟩⟩
  · intro hbc hya hyc hxb hxd
    exact no ⟨x,y,c,b,a,d,rfl,ecbad,⟨edge,(Five.flip hbc),hyc,hxd,Or.inr (Or.inl ⟨hya,hxb⟩)⟩⟩
  · intro hbc hyd hyc hxb hxa
    exact no ⟨x,y,c,b,d,a,rfl,ecbda,⟨edge,(Five.flip hbc),hyc,hxa,Or.inr (Or.inl ⟨hyd,hxb⟩)⟩⟩
  · intro hcd hya hyc hxd hxb
    exact no ⟨x,y,c,d,a,b,rfl,ecdab,⟨edge,hcd,hyc,hxb,Or.inr (Or.inl ⟨hya,hxd⟩)⟩⟩
  · intro hcd hyb hyc hxd hxa
    exact no ⟨x,y,c,d,b,a,rfl,ecdba,⟨edge,hcd,hyc,hxa,Or.inr (Or.inl ⟨hyb,hxd⟩)⟩⟩
  · intro had hyb hyd hxa hxc
    exact no ⟨x,y,d,a,b,c,rfl,edabc,⟨edge,(Five.flip had),hyd,hxc,Or.inr (Or.inl ⟨hyb,hxa⟩)⟩⟩
  · intro had hyc hyd hxa hxb
    exact no ⟨x,y,d,a,c,b,rfl,edacb,⟨edge,(Five.flip had),hyd,hxb,Or.inr (Or.inl ⟨hyc,hxa⟩)⟩⟩
  · intro hbd hya hyd hxb hxc
    exact no ⟨x,y,d,b,a,c,rfl,edbac,⟨edge,(Five.flip hbd),hyd,hxc,Or.inr (Or.inl ⟨hya,hxb⟩)⟩⟩
  · intro hbd hyc hyd hxb hxa
    exact no ⟨x,y,d,b,c,a,rfl,edbca,⟨edge,(Five.flip hbd),hyd,hxa,Or.inr (Or.inl ⟨hyc,hxb⟩)⟩⟩
  · intro hcd hya hyd hxc hxb
    exact no ⟨x,y,d,c,a,b,rfl,edcab,⟨edge,(Five.flip hcd),hyd,hxb,Or.inr (Or.inl ⟨hya,hxc⟩)⟩⟩
  · intro hcd hyb hyd hxc hxa
    exact no ⟨x,y,d,c,b,a,rfl,edcba,⟨edge,(Five.flip hcd),hyd,hxa,Or.inr (Or.inl ⟨hyb,hxc⟩)⟩⟩
  · intro hab hyc hyb hxc hxd hya
    exact no ⟨x,y,b,a,c,d,rfl,ebacd,⟨edge,(Five.flip hab),hyb,hxd,Or.inr (Or.inr (Or.inl ⟨hyc,hxc,hya⟩))⟩⟩
  · intro hbc hya hyb hxa hxd hyc
    exact no ⟨x,y,b,c,a,d,rfl,ebcad,⟨edge,hbc,hyb,hxd,Or.inr (Or.inr (Or.inl ⟨hya,hxa,hyc⟩))⟩⟩
  · intro hbc hyd hyb hxd hxa hyc
    exact no ⟨x,y,b,c,d,a,rfl,ebcda,⟨edge,hbc,hyb,hxa,Or.inr (Or.inr (Or.inl ⟨hyd,hxd,hyc⟩))⟩⟩
  · intro hbd hya hyb hxa hxc hyd
    exact no ⟨x,y,b,d,a,c,rfl,ebdac,⟨edge,hbd,hyb,hxc,Or.inr (Or.inr (Or.inl ⟨hya,hxa,hyd⟩))⟩⟩
  · intro hbd hyc hyb hxc hxa hyd
    exact no ⟨x,y,b,d,c,a,rfl,ebdca,⟨edge,hbd,hyb,hxa,Or.inr (Or.inr (Or.inl ⟨hyc,hxc,hyd⟩))⟩⟩
  · intro hbc hya hyc hxa hxd hyb
    exact no ⟨x,y,c,b,a,d,rfl,ecbad,⟨edge,(Five.flip hbc),hyc,hxd,Or.inr (Or.inr (Or.inl ⟨hya,hxa,hyb⟩))⟩⟩
  · intro hcd hya hyc hxa hxb hyd
    exact no ⟨x,y,c,d,a,b,rfl,ecdab,⟨edge,hcd,hyc,hxb,Or.inr (Or.inr (Or.inl ⟨hya,hxa,hyd⟩))⟩⟩
  · intro had hyb hyd hxb hxc hya
    exact no ⟨x,y,d,a,b,c,rfl,edabc,⟨edge,(Five.flip had),hyd,hxc,Or.inr (Or.inr (Or.inl ⟨hyb,hxb,hya⟩))⟩⟩
  · intro had hyc hyd hxc hxb hya
    exact no ⟨x,y,d,a,c,b,rfl,edacb,⟨edge,(Five.flip had),hyd,hxb,Or.inr (Or.inr (Or.inl ⟨hyc,hxc,hya⟩))⟩⟩
  · intro hbd hya hyd hxa hxc hyb
    exact no ⟨x,y,d,b,a,c,rfl,edbac,⟨edge,(Five.flip hbd),hyd,hxc,Or.inr (Or.inr (Or.inl ⟨hya,hxa,hyb⟩))⟩⟩
  · intro hbd hyc hyd hxc hxa hyb
    exact no ⟨x,y,d,b,c,a,rfl,edbca,⟨edge,(Five.flip hbd),hyd,hxa,Or.inr (Or.inr (Or.inl ⟨hyc,hxc,hyb⟩))⟩⟩
  · intro hcd hya hyd hxa hxb hyc
    exact no ⟨x,y,d,c,a,b,rfl,edcab,⟨edge,(Five.flip hcd),hyd,hxb,Or.inr (Or.inr (Or.inl ⟨hya,hxa,hyc⟩))⟩⟩
  · intro hab hxc hxa hyc hyd hxb
    exact no ⟨y,x,a,b,c,d,yx,rfl,⟨(Five.flip edge),hab,hxa,hyd,Or.inr (Or.inr (Or.inl ⟨hxc,hyc,hxb⟩))⟩⟩
  · intro hab hxd hxa hyd hyc hxb
    exact no ⟨y,x,a,b,d,c,yx,eabdc,⟨(Five.flip edge),hab,hxa,hyc,Or.inr (Or.inr (Or.inl ⟨hxd,hyd,hxb⟩))⟩⟩
  · intro hac hxb hxa hyb hyd hxc
    exact no ⟨y,x,a,c,b,d,yx,eacbd,⟨(Five.flip edge),hac,hxa,hyd,Or.inr (Or.inr (Or.inl ⟨hxb,hyb,hxc⟩))⟩⟩
  · intro had hxb hxa hyb hyc hxd
    exact no ⟨y,x,a,d,b,c,yx,eadbc,⟨(Five.flip edge),had,hxa,hyc,Or.inr (Or.inr (Or.inl ⟨hxb,hyb,hxd⟩))⟩⟩
  · intro hac hxb hxc hyb hyd hxa
    exact no ⟨y,x,c,a,b,d,yx,ecabd,⟨(Five.flip edge),(Five.flip hac),hxc,hyd,Or.inr (Or.inr (Or.inl ⟨hxb,hyb,hxa⟩))⟩⟩
  · intro hcd hxa hxc hya hyb hxd
    exact no ⟨y,x,c,d,a,b,yx,ecdab,⟨(Five.flip edge),hcd,hxc,hyb,Or.inr (Or.inr (Or.inl ⟨hxa,hya,hxd⟩))⟩⟩
  · intro hcd hxb hxc hyb hya hxd
    exact no ⟨y,x,c,d,b,a,yx,ecdba,⟨(Five.flip edge),hcd,hxc,hya,Or.inr (Or.inr (Or.inl ⟨hxb,hyb,hxd⟩))⟩⟩
  · intro had hxb hxd hyb hyc hxa
    exact no ⟨y,x,d,a,b,c,yx,edabc,⟨(Five.flip edge),(Five.flip had),hxd,hyc,Or.inr (Or.inr (Or.inl ⟨hxb,hyb,hxa⟩))⟩⟩
  · intro had hxc hxd hyc hyb hxa
    exact no ⟨y,x,d,a,c,b,yx,edacb,⟨(Five.flip edge),(Five.flip had),hxd,hyb,Or.inr (Or.inr (Or.inl ⟨hxc,hyc,hxa⟩))⟩⟩
  · intro hbd hxc hxd hyc hya hxb
    exact no ⟨y,x,d,b,c,a,yx,edbca,⟨(Five.flip edge),(Five.flip hbd),hxd,hya,Or.inr (Or.inr (Or.inl ⟨hxc,hyc,hxb⟩))⟩⟩
  · intro hcd hxa hxd hya hyb hxc
    exact no ⟨y,x,d,c,a,b,yx,edcab,⟨(Five.flip edge),(Five.flip hcd),hxd,hyb,Or.inr (Or.inr (Or.inl ⟨hxa,hya,hxc⟩))⟩⟩
  · intro hcd hxb hxd hyb hya hxc
    exact no ⟨y,x,d,c,b,a,yx,edcba,⟨(Five.flip edge),(Five.flip hcd),hxd,hya,Or.inr (Or.inr (Or.inl ⟨hxb,hyb,hxc⟩))⟩⟩
  · intro hab hyb hya hxc hxd hyc
    exact no ⟨x,y,a,b,c,d,rfl,rfl,⟨edge,hab,hya,hxd,Or.inr (Or.inr (Or.inr (⟨hyb,hxc,hyc⟩)))⟩⟩
  · intro hac hyc hya hxb hxd hyb
    exact no ⟨x,y,a,c,b,d,rfl,eacbd,⟨edge,hac,hya,hxd,Or.inr (Or.inr (Or.inr (⟨hyc,hxb,hyb⟩)))⟩⟩
  · intro had hyd hya hxb hxc hyb
    exact no ⟨x,y,a,d,b,c,rfl,eadbc,⟨edge,had,hya,hxc,Or.inr (Or.inr (Or.inr (⟨hyd,hxb,hyb⟩)))⟩⟩
  · intro hbc hyc hyb hxa hxd hya
    exact no ⟨x,y,b,c,a,d,rfl,ebcad,⟨edge,hbc,hyb,hxd,Or.inr (Or.inr (Or.inr (⟨hyc,hxa,hya⟩)))⟩⟩
  · intro hbd hyd hyb hxa hxc hya
    exact no ⟨x,y,b,d,a,c,rfl,ebdac,⟨edge,hbd,hyb,hxc,Or.inr (Or.inr (Or.inr (⟨hyd,hxa,hya⟩)))⟩⟩
  · intro hcd hyd hyc hxa hxb hya
    exact no ⟨x,y,c,d,a,b,rfl,ecdab,⟨edge,hcd,hyc,hxb,Or.inr (Or.inr (Or.inr (⟨hyd,hxa,hya⟩)))⟩⟩
  · intro hab hxb hxa hyc hyd hxc
    exact no ⟨y,x,a,b,c,d,yx,rfl,⟨(Five.flip edge),hab,hxa,hyd,Or.inr (Or.inr (Or.inr (⟨hxb,hyc,hxc⟩)))⟩⟩
  · intro hac hxc hxa hyb hyd hxb
    exact no ⟨y,x,a,c,b,d,yx,eacbd,⟨(Five.flip edge),hac,hxa,hyd,Or.inr (Or.inr (Or.inr (⟨hxc,hyb,hxb⟩)))⟩⟩
  · intro had hxd hxa hyb hyc hxb
    exact no ⟨y,x,a,d,b,c,yx,eadbc,⟨(Five.flip edge),had,hxa,hyc,Or.inr (Or.inr (Or.inr (⟨hxd,hyb,hxb⟩)))⟩⟩
  · intro hbc hxc hxb hya hyd hxa
    exact no ⟨y,x,b,c,a,d,yx,ebcad,⟨(Five.flip edge),hbc,hxb,hyd,Or.inr (Or.inr (Or.inr (⟨hxc,hya,hxa⟩)))⟩⟩
  · intro hbd hxd hxb hya hyc hxa
    exact no ⟨y,x,b,d,a,c,yx,ebdac,⟨(Five.flip edge),hbd,hxb,hyc,Or.inr (Or.inr (Or.inr (⟨hxd,hya,hxa⟩)))⟩⟩
  · intro hcd hxd hxc hya hyb hxa
    exact no ⟨y,x,c,d,a,b,yx,ecdab,⟨(Five.flip edge),hcd,hxc,hyb,Or.inr (Or.inr (Or.inr (⟨hxd,hya,hxa⟩)))⟩⟩
end EFL13M33Three.Outside.Regular.Leaf.Duo
