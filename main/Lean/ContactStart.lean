import JoinFinal

/-! A sender with sixteen neighbours and a solo receiver. First fix the
receiver at 0 on the sender's chart. Then put slot 1 of that chart at
0 in the full chart of the receiver. Both choices precede the reduction
of the third chart or the choice of its palette. -/
namespace Schur.Join.Contact
open Sixteen Fourteen TriangleTree Walk
variable {G : F59} {s c r i j k x t y : Nat} {f w : Nat → Nat}

def L : List Nat := [1,2,3,4,5]

theorem leftList (ht : t = U ∨ t = T) :
    sectionOf 16 t 0 0 = L ∧ order t 16 0 0 = L := by
  rcases ht with rfl|rfl <;> decide +kernel

structure Both (G : F59) (s c r i j k x t : Nat) (f w : Nat → Nat) : Prop where
  colors : G.Triple c i j k
  sv : s ∈ G.V
  rv : r ∈ G.V
  solo : G.Solo r i
  full : G.d s c = 16
  ux : x=U ∨ x=T
  ut : t=U ∨ t=T
  rows : Placed G.E (G.N r i) j c x 16 f
  mark : Placed G.E (G.N s c) i j t 16 w
  root : w 0 = r

theorem onLeft (colors : G.Triple c i j k) (sv : s ∈ G.V) (ht : t=U ∨ t=T)
    (mark : Placed G.E (G.N s c) i j t 16 w) (root : w 0 = r) : w 1 ∈ G.N r i := by
  have h : 1 ∈ sectionOf 16 t 0 0 := (leftList ht).1.symm ▸ (by decide : 1 ∈ L)
  have eq : G.E (w 0) (w 1) = i :=
    (entry (G.good.neighbors sv c) (by rw [List.length_erase_of_mem colors.cp,G.p])
      colors.ip colors.jp colors.ij colors.ip mark (by decide) (by decide) (by decide)).mpr
        (by simpa [relabel] using (memSection.mp h).2.2)
  rw [← root]
  exact (nbr_mem G.good).mpr ⟨((nbr_mem G.good).mp (mark.member 1 (by decide))).1,
    mark.distinct _ _ (by decide) (by decide) (by decide),eq⟩

theorem anchored (cross : G.CrossAt 16 G.One) :
    ∃ s c r i j k x t f w, Both G s c r i j k x t f w ∧ f 0 = w 1 := by
  obtain ⟨s,sv,c,cp,sc,r,rn,low,i,ip,solo⟩ := cross
  have rv := ((nbr_mem G.good).mp rn).1
  have ic : i ≠ c := by
    intro e
    have z := solo.1
    rw [e] at z
    omega
  obtain ⟨j,k,col⟩ := G.chosenTriple cp ip ic
  have len : (G.N s c).length = 16 := (degree_list G.good c s sv).symm.trans sc
  obtain ⟨t,w,ht,mark,root⟩ := chart16 (G.good.neighbors sv c)
    (by rw [List.length_erase_of_mem cp,G.p]) len col.ip col.jp col.ij rn
  have inner := onLeft col sv ht mark root
  have len' : (G.N r i).length = 16 := (degree_list G.good i r rv).symm.trans solo.1
  obtain ⟨x,f,hx,rows,first⟩ := chart16 (G.good.neighbors rv i)
    (by rw [List.length_erase_of_mem ip,G.p]) len'
    ((List.mem_erase_of_ne (Ne.symm col.ij)).mpr (List.mem_of_mem_erase col.jp))
    ((List.mem_erase_of_ne col.ci).mpr cp) (Ne.symm col.rotate.ci) inner
  exact ⟨s,c,r,i,j,k,x,t,f,w,⟨col,sv,rv,solo,sc,hx,ht,rows,mark,root⟩,first⟩

def sheets (x y t : Nat) : Tables := ⟨16,14,16,x,y,t,0⟩

theorem Both.addY (h : Both G s c r i j k x t f w) :
    ∃ y g, y < 651 ∧ Present G s c r i j k (sheets x (named y) t) f g w := by
  have col := h.colors
  have jp := List.mem_of_mem_erase col.jp
  have size := h.solo.2 j jp (Ne.symm col.ij)
  obtain ⟨y,g,hy,pl⟩ := atFourteen G.good G.p h.rv jp size
    ((List.mem_erase_of_ne col.ij).mpr (List.mem_of_mem_erase col.ip))
    ((List.mem_erase_of_ne col.rotate.ci).mpr col.cp) (Ne.symm col.ci)
  exact ⟨y,g,hy,col,h.sv,h.rv,⟨.inr ⟨.inr rfl,h.ux⟩,.inl ⟨rfl,y,hy,rfl⟩,
    .inr ⟨.inr rfl,h.ut⟩⟩,⟨h.solo.1,size,h.full⟩,h.rows,pl,h.mark,by change 0 < 16; decide,h.root⟩

theorem Both.word (h : Both G s c r i j k x t f w) (first : f 0 = w 1) :
    ∃ u, FixedOn L 16 u ∧ (L.map u).map f = L.map w ∧ u 1 = 0 ∧
      shape x 0 (L.map u) := by
  obtain ⟨y,g,_,p⟩ := h.addY
  obtain ⟨u,v,hu,hv,eu,ev⟩ := p.projections
  have tr := transport (x:=x) (n:=16) (j:=0) (r:=0) (u:=u) h.ut (.inr rfl)
    (by decide) (by decide) (p.overlap hu hv eu ev).agreeX
  rw [(leftList h.ut).2] at tr
  change FixedOn (sectionOf 16 t 0 0) 16 u at hu
  change ∀ a ∈ sectionOf 16 t 0 0, f (u a) = w a at eu
  rw [(leftList h.ut).1] at hu eu
  refine ⟨u,hu,?_,?_,tr⟩
  · rw [List.map_map]
    exact List.map_congr_left eu
  apply Classical.byContradiction
  intro ne
  exact h.rows.distinct _ _ (hu.1 1 (by decide)) (by decide) ne ((eu 1 (by decide)).trans first.symm)
end Schur.Join.Contact
