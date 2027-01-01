import LacePins
import EchoCover
import EchoFinish

/-! A direct route to the sixty-vertex theorem. Only the 88 exclusions
in Echo, the 66 in Pear and the local Lace theorem are needed. -/
namespace Schur.Lace
variable {G : Four} {z r i j : Nat}

theorem canChoose (G : Four) (jp : j∈G.P) (z : Nat) :
    Available G.E G.V G.P (G.N z j) j := by
  intro x hx
  obtain ⟨i,ip,ij,h⟩ := G.second (G.m hx).1 jp
  exact ⟨i,(List.mem_erase_of_ne ij).mpr ip,h⟩

theorem alsoHigh (d : Selected G.E G.V G.P (G.N z j) j i) (ip : i∈G.P.erase j)
    (hr : r∈G.N z j) : 15≤G.d r j := by
  obtain ⟨k,kp,ki,m⟩ := G.second (G.m hr).1 (List.mem_of_mem_erase ip)
  have h : k=j := Classical.byContradiction fun ne => ki ((d _ hr).2 _ kp ne m)
  exact h ▸ m

theorem forced (check : Checks) (zv : z∈G.V) (jp : j∈G.P) (n : G.d z j=16)
    (hr : r∈G.N z j) : G.d r j=16 := by
  obtain ⟨i,ip,d,exit⟩ := eachExit check G.good G.p jp zv n (canChoose G jp z)
  have ji : j≠i := fun e => G.good.colors.not_mem_erase (e.symm ▸ ip)
  have p := List.mem_of_mem_erase ip
  have rv := (G.m hr).1
  have lo : ∀ k∈G.P, k≠j → k≠i → G.d r k≤14 := by
    intro k kp kj ki
    have e : ¬15≤G.d r k := fun u => ki ((d _ hr).2 _ kp kj u)
    omega
  have sum := G.sum59 rv jp p ji lo
  have cap := G.cap rv jp
  have cap' := G.cap rv p
  by_cases full : G.d r i=16
  · obtain ⟨b,bp,f⟩ := atFull check G.good G.p p rv full (canChoose G p r)
    obtain ⟨x,hx⟩ := List.length_pos_iff_exists_mem.mp
      (show 0<(nbr G.E (G.N z j) r i).length by rw [commonFive G.good G.p jp ip zv n hr];decide)
    obtain ⟨xa,xr,c⟩ := (nbr_mem (G.good.neighbors zv j)).mp hx
    have xb : x∈G.N r i := (nbr_mem G.good).mpr ⟨(G.m xa).1,xr,c⟩
    have eq := (f x xb).2 j jp ji (alsoHigh d ip xa)
    obtain ⟨y,hy,small⟩ := exit r hr
    have big := (f y hy).1
    rw [←eq] at big
    omega
  omega

theorem shortStop (check : Checks) (G : Four) : False := by
  obtain ⟨z,zv,j,jp,n⟩ := Echo.full Echo.complete G.good G.p G.n
  obtain ⟨i,ip,d,exit⟩ := eachExit check G.good G.p jp zv n (canChoose G jp z)
  obtain ⟨r,hr⟩ := List.length_pos_iff_exists_mem.mp
    (show 0<(G.N z j).length by rw [G.size zv j,show G.d z j=16 from n];decide)
  obtain ⟨y,hy,small⟩ := exit r hr
  have yv := (G.m hy).1
  have out : y∉G.N z j := fun e => Nat.not_lt.mpr small (alsoHigh d ip e)
  obtain ⟨a,ha,edge⟩ := saturation G.good G.p zv jp yv n out
  have ya : y∈G.N a j := (nbr_mem G.good).mpr ⟨yv,fun e => out (e.symm ▸ ha),edge⟩
  have ys := forced check (G.m ha).1 jp (forced check zv jp n ha) ya
  change G.d y j≤14 at small
  omega

theorem shortBound (check : Checks) : Bound 4 59 := by
  intro E V P g four
  by_cases small : V.length≤59
  · exact small
  let V' := V.take 60
  have len : V'.length=60 := by simp only [V',List.length_take];omega
  have sub : V'⊆V := List.take_subset _ _
  have good : Good E V' P :=
    ⟨g.vertices.sublist (List.take_sublist _ _),g.colors,
     fun x a y b => g.symm x (sub a) y (sub b),
     fun x a y b => g.uses x (sub a) y (sub b),
     fun x a y b z c => g.triangle x (sub a) y (sub b) z (sub c)⟩
  exact (shortStop check ⟨E,V',P,good,len,four⟩).elim

end Schur.Lace
