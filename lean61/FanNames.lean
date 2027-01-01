import FanDegree

/-! Select two colours, translate to 0 and 1 and pull back the witnesses. -/
namespace Schur.Fan
open Wing Span PentStar DoubleHit
variable {E F : Edges} {V P : List Nat} {z r x y i j a b : Nat}

structure Dyes (E F : Edges) (V P : List Nat) (i j : Nat) : Prop extends Names E F V P i j where
  old : Good E V P
  pre : ∀ a ∈ colours, ∃ b ∈ P, ∀ x ∈ V, ∀ y ∈ V, x≠y → (F x y=a ↔ E x y=b)

theorem normal (g : Good E V P) (p : P.length=4) (ip : i ∈ P) (jp : j ∈ P) (ij : i≠j) :
    ∃ F, Dyes E F V P i j := by
  obtain ⟨k,l,u⟩ := getOrder g p jp ((List.mem_erase_of_ne ij).mpr ip)
  have m := u.good g p jp
  obtain ⟨di,dj,dk,dl⟩ := u.dyes g.colors
  refine ⟨changed E j i l,⟨⟨m,?_,?_⟩,g,?_⟩⟩
  · exact fun _ av _ bv ab => u.link g p jp ip di av bv ab
  · exact fun _ av _ bv ab => u.link g p jp jp dj av bv ab
  intro a ha
  have t : ∃ b ∈ P, dye j i l b=a := by
    have := List.mem_range.mp ha
    have t : a=0 ∨ a=1 ∨ a=2 ∨ a=3 := by omega
    rcases t with rfl|rfl|rfl|rfl
    · exact ⟨i,ip,di⟩
    · exact ⟨j,jp,dj⟩
    · exact ⟨l,List.mem_of_mem_erase u.lp,dl⟩
    exact ⟨k,List.mem_of_mem_erase u.kp,dk⟩
  obtain ⟨b,bp,db⟩ := t
  exact ⟨b,bp,fun _ xv _ yv ne => u.link g p jp bp db xv yv ne⟩

namespace Dyes
variable (d : Dyes E F V P i j)
include d

theorem zero (xv : x ∈ V) : deg F V 0 x=deg E V i x :=
  sameDegree d.old d.good xv (d.first _ xv)
theorem one (xv : x ∈ V) : deg F V 1 x=deg E V j x :=
  sameDegree d.old d.good xv (d.second _ xv)

theorem pullMix (h : SomeMix F V colours) : SomeMix E V P := by
  obtain ⟨u,v,b,a,uv,bp,ap,ab,ud,va,vd⟩ := h
  have vv := vertices d.good u b va
  obtain ⟨r,rp,er⟩ := d.pre _ bp
  obtain ⟨s,sp,es⟩ := d.pre _ ap
  have ne : s≠r := by
    intro eq
    obtain ⟨_,vu,bc⟩ := (nbr_mem d.good).mp va
    exact ab (((es _ uv _ vv (Ne.symm vu)).mpr
      (((er _ uv _ vv (Ne.symm vu)).mp bc).trans eq.symm)).symm.trans bc)
  rw [sameDegree d.old d.good uv (er _ uv)] at ud
  rw [sameDegree d.old d.good vv (es _ vv)] at vd
  exact ⟨u,v,r,s,uv,rp,sp,ne,ud,(sameNbr d.old d.good uv (er _ uv)).mem_iff.mp va,vd⟩

theorem pullMark (p : P.length=4) (n : V.length=61) (xv : x ∈ V)
    (h : Mark F V colours x) : Mark E V P x := by
  obtain ⟨a,ap,b,bp,ab,al,bl⟩ := h
  obtain ⟨u,up,eu⟩ := d.pre _ ap
  obtain ⟨v,vp,ev⟩ := d.pre _ bp
  rw [sameDegree d.old d.good xv (eu _ xv)] at al
  rw [sameDegree d.old d.good xv (ev _ xv)] at bl
  refine ⟨u,up,v,vp,?_,al,bl⟩
  intro eq
  have pos : 0<deg E V u x := by
    have all := sum_degrees d.old _ xv
    rw [total_erase up,n] at all
    have cap : total (P.erase u) (fun k => deg E V k x) ≤
        total (P.erase u) (fun _ => 16) := total_le fun _ kp =>
      deg_le16 d.old p (List.mem_of_mem_erase kp) xv
    rw [total_const,List.length_erase_of_mem up,p] at cap
    omega
  rw [degree_list d.old _ _ xv] at pos
  obtain ⟨y,hy⟩ := List.length_pos_iff_exists_mem.mp pos
  obtain ⟨yv,yx,col⟩ := (nbr_mem d.old).mp hy
  exact ab (((eu _ xv _ yv (Ne.symm yx)).mpr col).symm.trans
    ((ev _ xv _ yv (Ne.symm yx)).mpr (col.trans eq)))

theorem pullHit (p : P.length=4) (n : V.length=61) (zv : z ∈ V) (rv : r ∈ V)
    (h : Hit F V colours z r 1 0) : Hit E V P z r j i := by
  rcases h with ⟨x,ha,xr,m,d1,dc⟩|⟨x,hb,m,di,lj⟩
  · have xv := vertices d.good _ _ ha
    obtain ⟨c,_,ec⟩ := d.pre _ (d.good.uses _ rv _ xv (Ne.symm xr))
    have e := (ec _ rv _ xv (Ne.symm xr)).mp rfl
    rw [d.one xv] at d1
    rw [sameDegree d.old d.good xv (ec _ xv),←e] at dc
    exact .inl ⟨x,(sameNbr d.old d.good zv (d.second _ zv)).mem_iff.mp ha,
      xr,d.pullMark p n xv m,d1,dc⟩
  have xv := vertices d.good _ _ hb
  rw [d.zero xv] at di
  rw [d.one xv] at lj
  exact .inr ⟨x,(sameNbr d.old d.good rv (d.first _ rv)).mem_iff.mp hb,
    d.pullMark p n xv m,di,lj⟩

end Dyes
end Schur.Fan
