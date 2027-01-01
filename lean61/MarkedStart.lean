import ContactFrame

/-! Two initial conditions. For 16, no bound on the receiver's degree
in the colour of arrival is imposed. For 15 we can choose to place
the full receiver chart first. -/
namespace Schur.Join.Marked
open Sixteen Fourteen
variable {G : F59} {s c r i j k n : Nat}

def Source (G : F59) (n : Nat) :=
  ∃ s c r i j k, G.Triple c i j k ∧ s ∈ G.V ∧ G.d s c = n ∧ r ∈ G.N s c ∧
   15 ≤ G.d r i ∧ 15 ≤ G.d r j ∧ (n=16 ∨ (n=15 ∧ G.d r i=16 ∧ G.d r c ≤ 14))

theorem align (cp : c ∈ G.P) (ip : i ∈ G.P) (jp : j ∈ G.P)
    (ci : c ≠ i) (cj : c ≠ j) (ij : i ≠ j) : ∃ k, G.Triple c i j k := by
  obtain ⟨a,b,h⟩ := G.chosenTriple cp ip (Ne.symm ci)
  rcases h.covers j jp with e|e|e|e
  · exact (cj e.symm).elim
  · exact (ij e.symm).elim
  · exact ⟨b,e.symm ▸ h⟩
  exact ⟨a,e.symm ▸ Contact.flipNames h⟩

theorem noMark (ex : ∀ G : F59, ¬Source G 16) : NoMark 59 16 := by
  intro E V P h hp len s sv c cp sc r rn mark
  obtain ⟨i,ip,j,jp,ci,cj,ij,hi,hj⟩ := mark
  let F : F59 := ⟨E,V,P,h,len,hp⟩
  obtain ⟨k,col⟩ := align (G:=F) cp ip jp ci cj ij
  exact ex F ⟨s,c,r,i,j,k,col,sv,Nat.le_antisymm (F.cap sv cp) sc,rn,hi,hj,.inl rfl⟩

theorem rich (h : G.CrossAt 15 G.Rich) : Source G 15 := by
  obtain ⟨s,sv,c,cp,sc,r,rn,lo,i,ip,hi,j,jp,ji,hj⟩ := h
  have ci : c ≠ i := by intro e; rw [e] at lo;omega
  have cj : c ≠ j := by intro e; rw [e] at lo;unfold F59.Meets at hj;omega
  obtain ⟨k,col⟩ := align cp ip jp ci cj (Ne.symm ji)
  exact ⟨s,c,r,i,j,k,col,sv,sc,rn,hi.symm ▸ (by decide : 15 ≤ 16),hj,.inr ⟨rfl,hi,lo⟩⟩

theorem send (col : G.Triple c i j k) (sv : s ∈ G.V) (rn : r ∈ G.N s c)
    (sc : G.d s c = n) (dn : n=16 ∨ n=15) :
    ∃ t w a, (t=U ∨ t=T) ∧ Placed G.E (G.N s c) i j t n w ∧ a < n ∧
      w a = r ∧ (n=16 → a=0) := by
  have p : (G.P.erase c).length = 3 := by rw [List.length_erase_of_mem col.cp,G.p]
  have z := G.good.neighbors sv c
  have len : (G.N s c).length = n := (degree_list G.good c s sv).symm.trans sc
  rcases dn with rfl|rfl
  · obtain ⟨t,w,ht,pl,eq⟩ := chart16 z p len col.ip col.jp col.ij rn
    exact ⟨t,w,0,ht,pl,by decide,eq,fun _ => rfl⟩
  obtain ⟨t,w,ht,pl⟩ := chart15 z p len col.ip col.jp col.ij
  obtain ⟨a,h,e⟩ := pl.covers r rn
  exact ⟨t,w,a,ht,pl,h,e,by omega⟩

def Family (n : Nat) (m : Tables) :=
  15 ≤ m.nx ∧ 15 ≤ m.ny ∧ m.nt=n ∧ ((n=16 ∧ m.root=0) ∨ (n=15 ∧ m.nx=16))

theorem start (h : Source G n) :
    ∃ s c r i j k m f g w, Family n m ∧ Present G s c r i j k m f g w ∧
      (n=15 → G.d r c ≤ 14) := by
  obtain ⟨s,c,r,i,j,k,col,sv,sc,rn,hi,hj,which⟩ := h
  have dn : n=16 ∨ n=15 := by omega
  obtain ⟨t,w,a,ht,pl,slt,eq,zero⟩ := send col sv rn sc dn
  obtain ⟨m,f,g,w',old⟩ := charts col sv rn (by omega) (by omega) (by omega)
  have xl := old.sizes.1
  have yl := old.sizes.2.1
  refine ⟨s,c,r,i,j,k,⟨m.nx,m.ny,n,m.X,m.Y,t,a⟩,f,g,w,
    ⟨xl ▸ hi,yl ▸ hj,rfl,?_⟩,
    ⟨col,sv,old.rv,⟨old.shapes.1,old.shapes.2.1,.inr ⟨dn.symm,ht⟩⟩,
    ⟨xl,yl,sc⟩,old.rows,old.columns,pl,slt,eq⟩,by omega⟩
  change n=16 ∧ a=0 ∨ n=15 ∧ m.nx=16
  omega
end Schur.Join.Marked
