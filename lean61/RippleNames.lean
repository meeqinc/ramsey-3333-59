import RippleDegree

/-! The count and the marked degrees are invariant under recolouring.
Both directions are used, since the count is compared with a threshold. -/
namespace Schur.Ripple
open Wing Span Fan PentStar DoubleHit
variable {E F : Edges} {V P : List Nat} {z r x y i j k u v : Nat}
  (d : Dyes E F V P i j) (p : P.length=4) (n : V.length=61)

include d p n

theorem renameMark (xv : x ∈ V) (hx : Mark E V P x) : Mark F V colours x := by
  obtain ⟨a,ap,b,bp,ab,al,bl⟩ := hx
  obtain ⟨s,sv,xs,sa⟩ := posDegree d.old p n xv ap
  obtain ⟨t,tv,xt,tb⟩ := posDegree d.old p n xv bp
  have fs := d.good.uses x xv s sv xs
  have ft := d.good.uses x xv t tv xt
  obtain ⟨u,_,eu⟩ := d.pre _ fs
  obtain ⟨v,_,ev⟩ := d.pre _ ft
  have au : a=u := sa.symm.trans ((eu _ xv _ sv xs).mp rfl)
  have bv : b=v := tb.symm.trans ((ev _ xv _ tv xt).mp rfl)
  rw [au,←sameDegree d.old d.good xv (eu _ xv)] at al
  rw [bv,←sameDegree d.old d.good xv (ev _ xv)] at bl
  refine ⟨_,fs,_,ft,?_,al,bl⟩
  intro e
  have av : a=v := sa.symm.trans ((ev _ xv _ sv xs).mp e)
  exact ab (av.trans bv.symm)

theorem renameDrop (bad : Drop F V colours) : Drop E V P := by
  obtain ⟨a,av,c,cp,b,bc,da,hb,lo⟩ := bad
  obtain ⟨t,tp,et⟩ := d.pre _ cp
  have bv := vertices d.good _ _ bc
  rw [sameDegree d.old d.good av (et _ av)] at da
  rw [sameDegree d.old d.good bv (et _ bv)] at lo
  exact ⟨a,av,t,tp,b,(sameNbr d.old d.good av (et _ av)).mem_iff.mp bc,
    da,d.pullMark p n bv hb,lo⟩

theorem renamePair (e : EdgePair E V P z r j i) : EdgePair F V colours z r 1 0 := by
  have rv := vertices d.old _ _ e.ra
  have a := (d.zero rv).trans e.rd
  exact ⟨⟨e.zv,by decide,by decide,by decide,(d.one e.zv).trans e.zd,
    (sameNbr d.old d.good e.zv (d.second _ e.zv)).mem_iff.mpr e.ra,a⟩,
    renameMark d p n e.zv e.atZ,renameMark d p n rv e.atR.1,(d.one rv).trans e.atR.2.1,a⟩

theorem renameCountOf {a b : Nat}
    (eu : ∀ x ∈ V, ∀ y ∈ V, x≠y → (F x y=a ↔ E x y=u))
    (ev : ∀ x ∈ V, ∀ y ∈ V, x≠y → (F x y=b ↔ E x y=v))
    (zv : z ∈ V) (rv : r ∈ V) :
    tally F V colours z r b a = tally E V P z r v u := by
  have one := fun {x} (xv : x ∈ V) => sameDegree d.old d.good xv (ev _ xv)
  have zero := fun {x} (xv : x ∈ V) => sameDegree d.old d.good xv (eu _ xv)
  have old := d.old.neighbors zv v
  have mapped := d.good.neighbors zv b
  have eq := sameNbr d.old d.good zv (ev _ zv)
  have nd : (fiber (tag F V colours b a) 1 (hit F a r (nbr F V z b))).Nodup :=
    List.filter_sublist.nodup (List.filter_sublist.nodup mapped.vertices)
  have nd' : (fiber (tag E V P v u) 1 (hit E u r (nbr E V z v))).Nodup :=
    List.filter_sublist.nodup (List.filter_sublist.nodup old.vertices)
  apply List.Perm.length_eq
  apply (List.perm_ext_iff_of_nodup nd nd').mpr
  intro x
  simp only [inFiber,mem_hit,tagged,Shared]
  constructor
  · rintro ⟨⟨h,t,c⟩,f,v,w⟩
    have xv := vertices d.good _ _ h
    exact ⟨⟨eq.mem_iff.mp h,t,(eu _ rv _ xv t).mp c⟩,d.pullMark p n xv f,
      (one xv).symm.trans v,(zero xv).symm.trans w⟩
  rintro ⟨⟨h,t,c⟩,f,v,w⟩
  have xv := vertices d.old _ _ h
  exact ⟨⟨eq.mem_iff.mpr h,t,(eu _ rv _ xv t).mpr c⟩,renameMark d p n xv f,
    (one xv).trans v,(zero xv).trans w⟩

theorem renameLower {m : Nat} (low : Lower E V P m) :
    Lower F V colours m := by
  intro a b t s h
  obtain ⟨u,up,eu⟩ := d.pre s h.ip
  obtain ⟨v,vp,ev⟩ := d.pre t h.jp
  have bv := vertices d.good _ _ h.ra
  have uv : u≠v := by
    intro same
    obtain ⟨_,ba,col⟩ := (nbr_mem d.good).mp h.ra
    have link := (ev a h.zv b bv (Ne.symm ba)).mp col
    exact h.ij (((eu a h.zv b bv (Ne.symm ba)).mpr (link.trans same.symm)).symm.trans col)
  have f1 := fun {x} (xv : x ∈ V) => sameDegree d.old d.good xv (ev _ xv)
  have f0 := fun {x} (xv : x ∈ V) => sameDegree d.old d.good xv (eu _ xv)
  have da : deg E V v a=16 := (f1 h.zv).symm.trans h.zd
  have db : deg E V u b=16 := (f0 bv).symm.trans h.rd
  have pair : EdgePair E V P a b v u :=
    ⟨⟨h.zv,vp,up,uv,da,(sameNbr d.old d.good h.zv (ev _ h.zv)).mem_iff.mp h.ra,db⟩,
     d.pullMark p n h.zv h.atZ,d.pullMark p n bv h.atR.1,(f1 bv).symm.trans h.atR.2.1,db⟩
  rw [renameCountOf d p n eu ev h.zv bv]
  exact low _ _ _ _ pair
end Schur.Ripple
