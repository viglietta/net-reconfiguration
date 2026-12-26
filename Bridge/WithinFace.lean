import Bridge.WithinTables
import Bridge.EmitStrain

namespace Bridge.Forward.Within
open ConvexUnfolding TriangleSemantics PlaneRigidity MaskAdapter MaskPermutation
open SectionI SectionI.PropW SectionI.PropW.Rows SectionI.PropW.FlatBind
open SectionI.PropW.FlatSep SectionJ.Canonical
open SectionH.CountingExterior.ExteriorMesh

open SectionI.PropW.IdentCore SectionI.Interface
open SingleCut SectionJ.TheoremT.SourcePhase
noncomputable section
set_option maxRecDepth 22000
set_option maxHeartbeats 1800000

open Chain
open Chain.Cuts hiding Table
open RationalTreeDevelopment SectionI.Fib
variable {n : Nat} {D : BinaryTarget.Data} {M : Mesh} {I : Instance n}
    (reg : RegisteredPatch.Body D M (Sequence.flags I.problem) id)
    {p q H C A k f : Nat} {mask : List Bool}

def cap (u : Nat) : Column.Triangle := if u = 0 then (2,0,3) else (1,2,3)

def face (u : Nat) :=
  if u < 2 then RegisteredPatch.num D id (cap u) else reg.join.face (u-3)

theorem exterior (i : Nat) : face reg (i+3) = reg.join.face i := by
  rw [face,ite_eq_right (by omega : ¬ i+3 < 2),Nat.add_sub_cancel]

def vertex (I : Instance n) (v : Nat) := if v = 901 then 3 else fixed I.problem v

theorem xy (I : Instance n) (p q H v : Nat) (hv : v ≤ 901) :
    Holonomy.pos (GuardReady.chart I p q H) (vertex I v) = wNominalPoint v := by
  rw [vertex,wNominalPoint]
  split
  · let t : Chain.Cuts.Table :=
      ⟨footprint I.problem (fixedHeights (Padded.count I.problem) H I), fun _ => [],
        fun _ _ => 0,fun _ _ => (0,0)⟩
    exact first_projection I.problem p q t
  · rw [GuardReady.chart,fixed_xy,SectionJ.TheoremT.footTable_fpPt v (by omega)]
    rfl

def altitude (I : Instance n) (p q H v : Nat) :=
  if v = 901 then (Chain.Patch.point I.problem p q .first).z
  else fixedHeights (Padded.count I.problem) H I v

theorem high (I : Instance n) (p q H v : Nat) (hv : v ≤ 901) :
    (GuardReady.chart I p q H (vertex I v)).z = altitude I p q H v := by
  rw [vertex,altitude]
  split
  · rw [← Sequence.first I.problem,GuardReady.chart,points,Chain.Patch.physical]
  · exact (Chain.Cuts.reference p q (Padded.count I.problem) H I v (by omega)).2

theorem cap_mem (fs : List Bool) (u : Nat) :
    (Column.build fs).faces (cap u) := by
  rw [← ColumnFaces.face_iff,cap]
  split <;> simp [ColumnFaces.faces]

theorem address {u : Nat} (h : u < 2 ∨ 3 ≤ u ∧ u < 1800) :
    face reg u < M.faces.length ∧
    ∃ o : Order, ∀ a, GuardOrder.label D (face reg u) (o.index a) =
      vertex I (SectionJ.Labels.labelAt (labels u) a) := by
  rw [face]
  rcases h with h|⟨lo,hi⟩
  · rw [ite_eq_left h]
    obtain ⟨o,digits⟩ := reorders reg
    obtain ⟨lim,read⟩ := digits _ (cap_mem _ u)
    refine ⟨lim,o (cap u),fun a => ?_⟩
    rw [read]
    rcases (show u = 0 ∨ u = 1 by omega) with rfl|rfl <;>
      rcases fin3_cases a with rfl|rfl|rfl <;> rfl
  · rw [ite_eq_right (by omega : ¬ u < 2)]
    have b : u - 3 < 1797 := by omega
    refine ⟨ExteriorRoute.face_bound reg.join reg.attachment _ b,order reg (u-3),fun a => ?_⟩
    rw [order_label _ _ b,labels,ite_eq_right (by omega : u ≠ 0),ite_eq_right (by omega : u ≠ 1)]
    have bound : SectionJ.Labels.labelAt (F0 (u-3)) a < 901 := by
      have ok := Ext.faceOK_at (u-3) b
      change Ext.faceOK _ (F0 (u-3)) = true at ok
      unfold Ext.faceOK at ok
      simp only [Bool.and_eq_true,decide_eq_true_eq] at ok
      rcases fin3_cases a with rfl|rfl|rfl
      · exact ok.1.1.1
      · exact ok.1.1.2
      · exact ok.1.2
    rw [vertex,ite_eq_right (Nat.ne_of_lt bound)]

variable (w : Table)

theorem realize (g : Nat) (hg : g < w.n) :
    ∃ o : Order, ∀ a, GuardOrder.label D (face reg (w.loc g)) (o.index a) =
      vertex I (mark w.fc g a) := by
  obtain ⟨h,⟨r,hr⟩,_⟩ := w.record g hg
  obtain ⟨_,o,ho⟩ := address reg h
  refine ⟨SectionJ.Labels.composeOrder o r,fun a => ?_⟩
  rw [SectionJ.Labels.composeOrder_index,ho,hr]

def rot (g : Nat) : Order :=
  if h : g < w.n then (realize reg w g h).choose else .abc

theorem read {g : Nat} (hg : g < w.n) (a : Fin 3) :
    GuardOrder.label D (face reg (w.loc g)) ((rot reg w g).index a) =
      vertex I (mark w.fc g a) := by
  rw [rot,dite_eq_left hg]
  exact (realize reg w g hg).choose_spec a

theorem limit {g : Nat} (hg : g < w.n) : face reg (w.loc g) < M.faces.length :=
  (address reg (w.record g hg).1).1

def pull (X : Nat → Triangle Rat) (i : Nat) :=
  permute (rot reg w i) (X (face reg (w.loc i)))

def velocity (U : Nat → Fin 3 → Point Rat) (i : Nat) (a : Fin 3) :=
  U (face reg (w.loc i)) ((rot reg w i).index a)

variable {reg} (z : Scene I reg p q H C A k f mask)

theorem metric (i : Nat) (hi : i < w.n) (a b : Fin 3) :
    sq (sub (corner (pull reg w z.reference i) b) (corner (pull reg w z.reference i) a)) =
      sq (sub (corner (wPhysicalTriangle w.fc i) b) (corner (wPhysicalTriangle w.fc i) a)) := by
  obtain ⟨j,fixedAt⟩ := (w.record i hi).2.2.2
  have metricAt (r : Fin 3) :
      corner (wPhysicalTriangle w.fc i) r = pieceMap j
        (Holonomy.pos (GuardReady.chart I p q H)
          (GuardOrder.label D (face reg (w.loc i)) ((rot reg w i).index r))) := by
    rw [w_phys_corner,read reg w hi,xy _ _ _ _ _ ((w.record i hi).2.2.1 r)]
    exact fixedAt r
  have m := limit reg w hi
  rw [metricAt,metricAt,w_piece_metric,← GuardTree.name reg.mesh z.route _ m,
    ← GuardTree.name reg.mesh z.route _ m]
  simp only [pull,Scene.reference,originalLayout,corner_permute]
  exact z.frame.reference.2.1 _ (GuardTree.limit z.route _ m) _ _

end
end Bridge.Forward.Within
