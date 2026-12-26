import Bridge.ChainFanOrder
import ConvexUnfolding.Nets.Tables.RootFixedStrain

namespace Bridge.Chain.Cuts.FanPath
open ConvexUnfolding MaskAdapter TriangleSemantics PlaneRigidity RationalTreeDevelopment
open SectionI SectionI.TheoremT SectionI.Fib SectionI.Fib.CT SectionI.Fib.Hol
open SectionH.CountingExterior.ExteriorMesh SectionK.RootHelpers
open SectionC.FixedGuardConstruction (sourceShift)
open SectionJ.Development
open SingleCut

noncomputable section
set_option maxHeartbeats 700000
variable {ι : Type} {d : Problem ι} {x y z w c p q L : Nat} {D : BinaryTarget.Data} {M : Mesh}
    {mask : List Bool} {H : Nat → Rat} {V : Nat → Fin 3 → Point Rat}
    {X Lay : Nat → Triangle Rat} {s B : Rat}

theorem unshift (i : Nat) : sourceShift 0 i = i := by simp [sourceShift]

theorem plain (i : Nat) (k : Fin 3) : upperLabel 0 i k = SectionJ.Labels.labelAt (F0 i) k := by
  rw [upperLabel,unshift]
  rcases CP.fin3 k with rfl|rfl|rfl <;> rfl

theorem footprint_zero : Ext.FootprintAt G4.pt 0 := by
  intro i _
  rw [unshift]
  rfl

def high (d : Problem ι) (p q : Nat) (H : Nat → Rat) (x : Nat) :=
  (points d p q H (fixed d x)).z

variable (reg : RegisteredPatch.Body D M (Sequence.flags d) id)
    (route : RouteValid M mask (traversal M mask))
    (frame : InFrame d D M mask p q H X Lay V s B)
    (up : Upper reg mask p q H Lay)

def speed (mask : List Bool) (V : Nat → Fin 3 → Point Rat) (i x : Nat) :=
  uOf (labs D M mask) V (outerAddr reg mask i) (fixed d x)

include reg route frame up

theorem strain : UpperStrain 0 G4.pt (high d p q H) (speed reg mask V) := by
  intro i hi a b
  obtain ⟨o,_,name⟩ := outer_order reg route i (by omega)
  let j := outerAddr reg mask i
  let P := points d p q H
  have bound : j < trF M mask := outer_bound reg route i (by omega)
  have read (k : Fin 3) : labs D M mask j (o k) = fixed d (upperLabel 0 i k) := by
    rw [plain]; exact name k
  have lay (k : Fin 3) : corner (Lay j) (o k) = G4.pt (upperLabel 0 i k) := by
    rw [up i hi (o k),read,fixed_xy]
  have ht (k : Fin 3) : GuardTree.height D M mask P j (o k) = high d p q H (upperLabel 0 i k) :=
    congrArg (fun x => (P x).z) (read k)
  have val (k : Fin 3) : speed reg mask V i (upperLabel 0 i k) = V j (o k) := by
    rw [speed,← read]
    exact uOf_corner _ _ _ (distinct_corners reg.mesh route _ bound) _
  have eq := frame.field.2 j bound (o a) (o b)
  rw [Rat.zero_mul,Rat.add_zero,lay,lay,ht,ht] at eq
  rw [val,val]
  exact eq

theorem edge_equation (a : 10 ≤ x) (b : x < 217) (hy : y ∈ DF.nbF x)
    (i : Nat) (hi : i = DF.lfE x y ∨ i = DF.lfE y x) :
    sq (sub (G4.pt y) (G4.pt x)) ≠ 0 ∧
    2*dot (sub (G4.pt y) (G4.pt x))
      (sub (speed reg mask V i y) (speed reg mask V i x)) =
      (high d p q H y-high d p q H x)*(high d p q H y-high d p q H x) := by
  obtain ⟨bound,k,l,ne,hk,hl⟩ := fixed_incident_corners 0 x a b y hy i hi
  have e := strain reg route frame up i bound k l
  rw [hk,hl] at e
  refine ⟨?_,e⟩
  have nd := upper_nondegenerate 0 G4.pt footprint_zero i bound
  have nonzero := Holonomy.corner_length
    (fun v => ⟨(G4.pt v).1,(G4.pt v).2,0⟩) (upperLabel 0) i nd k l ne
  rw [hk,hl] at nonzero
  exact nonzero

theorem compatible (a : 10 ≤ x) (b : x < 217) (hy : y ∈ DF.nbF x) :
    let t := fan reg mask H V
    EdgeCompat (Holonomy.pos (points d p q H)) (vel D M mask t) (lf d D M mask t)
      (fixed d x) (fixed d y) := by
  intro t
  obtain ⟨len,l⟩ := edge_equation reg route frame up a b hy _ (.inl rfl)
  have r := (edge_equation reg route frame up a b hy _ (.inr rfl)).2
  unfold EdgeCompat
  rw [fixed_xy,fixed_xy,at_helper reg (.inl ⟨a,b⟩),at_helper reg (.inr ⟨a,b⟩)]
  refine ⟨len,?_⟩
  have e := l.trans r.symm
  have cancel {m n : Rat} (eq : 2*m = 2*n) : m = n := by grind only
  exact cancel e

theorem internal (hc : c < 3) (hx : node c x) (hy : node c y)
    (mem : y ∈ outerNb x) :
    let t := fan reg mask H V
    EdgeCompat (Holonomy.pos (points d p q H)) (vel D M mask t) (lf d D M mask t)
      (fixed d x) (fixed d y) := by
  have back := symmetric hc hx hy mem
  intro t
  rcases hx with rfl|⟨a,b⟩
  · rcases hy with rfl|⟨u,v⟩
    · rw [outerNb,ite_eq_left hc] at mem
      exact False.elim ((above hc).2.1 mem)
    rw [outerNb,ite_eq_right (by omega : ¬ y < 3)] at back
    obtain ⟨l,r⟩ := compatible reg route frame up u v back
    constructor
    · unfold sq dot sub at l ⊢; grind only
    · unfold dot sub at r ⊢; grind only
  · rw [outerNb,ite_eq_right (by omega : ¬ x < 3)] at mem
    exact compatible reg route frame up a b mem

end
end Bridge.Chain.Cuts.FanPath
