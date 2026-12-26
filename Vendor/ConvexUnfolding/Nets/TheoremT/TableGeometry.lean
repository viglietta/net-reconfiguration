module

public import ConvexUnfolding.Nets.TheoremT.ReferenceFaces
public import ConvexUnfolding.Nets.TheoremT.ContactRows
public import ConvexUnfolding.Nets.Heights.Nondegenerate
public import ConvexUnfolding.Nets.Assembly.X1Hinge
public import ConvexUnfolding.Nets.Body.Closed

/-!
Copyright (c) 2026 Robert D. Barish.
Released under Apache-2.0.

# Actual reference heights and metrics in the exterior table layout
Every reflected table corner retains its original label and height. Its
squared distances agree with the actual reference footprint. This proves
the literal per-face correspondence; alignment of distinct exterior
components and their source phases is a separate global obligation.
-/

@[expose] public section
namespace ConvexUnfolding.SectionJ.TheoremT

open Lean.Grind Std ConvexUnfolding.TriangleSemantics ConvexUnfolding.PlaneRigidity
  ConvexUnfolding.RationalTreeDevelopment ConvexUnfolding.MaskAdapter ConvexUnfolding.MaskPermutation
  ConvexUnfolding.SectionH.CountingExterior.ExteriorMesh
  ConvexUnfolding.SectionI ConvexUnfolding.SectionI.Interface
  ConvexUnfolding.SectionI.PropW ConvexUnfolding.SectionI.TheoremT

noncomputable section

theorem footTable_fpPt (w : Nat) (hw : w<901) : Con.RefSem.footTable w=Ext.fpPt w := by
  have hl : w<SectionH.FixedSupport.Cert.vtab.length := by rw [Con.RefSem.vtab_length]; exact hw
  unfold Con.RefSem.footTable Ext.fpPt Ext.fpX Ext.fpY
  rw [List.getElem?_eq_getElem hl]
  simp only [List.getD_eq_getElem?_getD,List.getElem?_eq_getElem hl,Option.getD_some,
    Rat.div_def,Rat.one_mul]

/-- The final reference discharges the exterior model's footprint premise. -/
theorem actual_footprint (H : W → Nat) (x : W) (src : BinarySource.Source)
    (hx : BinarySource.parse x=some src) (o : SectionD.BinarySourceAssembly.Output)
    (hr : Con.reference H x=some o) : Ext.FootprintAt (Ext.refP o) (srcN x) := by
  intro w hw
  rw [Con.RefSem.footprint_reference H x src hx o hr _ (Ext.notSrc_shift _ _),
    Con.RefSem.unshift_shift]
  exact footTable_fpPt w hw

def tableCorner (P : Nat → Ext.Q2) (N : Nat) (e : W) (q : Nat) (k : Fin 3) : Point Rat :=
  let L := Ext.layoutOf P N e
  Ext.lP P N L (Labels.labelAt (Ext.lface L q) k)

def tableHeight (P : Nat → Ext.Q2) (H : Nat → Rat) (N : Nat) (e : W) (q : Nat) (k : Fin 3) : Rat :=
  let L := Ext.layoutOf P N e
  Ext.lH H N L (Labels.labelAt (Ext.lface L q) k)

theorem labelAt_mem (t : Tri) (k : Fin 3) : Labels.labelAt t k∈Ext.triList t := by
  rcases Fib.CP.fin3 k with rfl|rfl|rfl <;> simp [Labels.labelAt,Ext.triList]

/-- The table reflection changes a corner index, but preserves its original label. -/
theorem table_corner_origin (P : Nat → Ext.Q2) (N : Nat) (e : W) (q : Nat) (hq : q<1797) (k : Fin 3) :
    Ext.lorig N (Ext.layoutOf P N e) (Labels.labelAt (Ext.lface (Ext.layoutOf P N e) q) k)=
      Labels.labelAt ((extFaces N).getD q (0,0,0)) k := by
  by_cases h : ∃ part, part∈Ext.lowerParts N e ∧ q∈part
  · obtain ⟨part,hp,hq'⟩ := h
    have he := Ext.lower_face_orig P N e part hp q hq'
    have hk := congrArg (fun l : List Nat => l.getD k.val 0) he
    rcases Fib.CP.fin3 k with rfl|rfl|rfl <;>
      simpa [Ext.triList,Labels.labelAt] using hk
  · have he := Ext.upper_face_layout P N e q (fun part hp hq' => h ⟨part,hp,hq'⟩)
    rw [he]
    have hv := Ext.X1H.orig_lt N q hq _ (labelAt_mem ((extFaces N).getD q (0,0,0)) k)
    unfold Ext.lorig
    simp only [hv,ite_true]

theorem table_height_original (P : Nat → Ext.Q2) (H : Nat → Rat) (N : Nat) (e : W)
    (q : Nat) (hq : q<1797) (k : Fin 3) :
    tableHeight P H N e q k=H (Labels.labelAt ((extFaces N).getD q (0,0,0)) k) := by
  change H (Ext.lorig N (Ext.layoutOf P N e) (Labels.labelAt (Ext.lface (Ext.layoutOf P N e) q) k))=_
  rw [table_corner_origin P N e q hq k]

/-- The literal rim reflection preserves squared distances. -/
theorem reflect_squared_distance (o d p q : Ext.Q2) (hd : Ext.dot2 d d≠0) :
    sq (sub (Ext.reflectPt o d p) (Ext.reflectPt o d q))=sq (sub p q) := by
  let a := 2*Ext.dot2 (Ext.sub2 p o) d/Ext.dot2 d d
  let b := 2*Ext.dot2 (Ext.sub2 q o) d/Ext.dot2 d d
  have ha : a*sq d=2*Ext.dot2 (Ext.sub2 p o) d := Rat.div_mul_cancel hd
  have hb : b*sq d=2*Ext.dot2 (Ext.sub2 q o) d := Rat.div_mul_cancel hd
  have hab : (a-b)*sq d=2*dot (sub p q) d := by
    unfold Ext.dot2 Ext.sub2 at ha hb
    unfold dot sub
    grind
  have he : sub (Ext.reflectPt o d p) (Ext.reflectPt o d q)=sub (smul (a-b) d) (sub p q) := by
    unfold Ext.reflectPt a b
    unfold Ext.add2 Ext.sub2 Ext.scale2 sub smul
    apply Prod.ext <;> simp only [] <;> grind
  rw [he]
  have hs : sq (sub (smul (a-b) d) (sub p q))=
      sq (sub p q)+(a-b)*((a-b)*sq d-2*dot (sub p q) d) := by
    unfold sq dot sub smul
    grind
  rw [hs,hab]
  grind

theorem lower_table_corner (P : Nat → Ext.Q2) (N : Nat) (e : W) (part : List Nat)
    (hp : part∈Ext.lowerParts N e) (q : Nat) (hq : q∈part) (k : Fin 3) :
    tableCorner P N e q k=Ext.reflectPt (P (Ext.partRim N part).1)
      (Ext.sub2 (P (Ext.partRim N part).2) (P (Ext.partRim N part).1))
      (P (Labels.labelAt ((extFaces N).getD q (0,0,0)) k)) := by
  have he := Ext.lower_face_layout P N e part hp q hq
  have hk := congrArg (fun l : List Ext.Q2 => l.getD k.val (0,0)) he
  rcases Fib.CP.fin3 k with rfl|rfl|rfl <;>
    simpa [tableCorner,Ext.lP,Ext.triList,Labels.labelAt] using hk

/-- Intrinsic metrics of every exterior table face equal its actual footprint metrics. -/
theorem table_corner_metric (P : Nat → Ext.Q2) (N : Nat) (e : W) (hP : Ext.FootprintAt P N)
    (q : Nat) (hq : q<1797) (k l : Fin 3) :
    sq (sub (tableCorner P N e q k) (tableCorner P N e q l))=
      sq (sub (P (Labels.labelAt ((extFaces N).getD q (0,0,0)) k))
        (P (Labels.labelAt ((extFaces N).getD q (0,0,0)) l))) := by
  by_cases h : ∃ part, part∈Ext.lowerParts N e ∧ q∈part
  · obtain ⟨part,hp,hq'⟩ := h
    rw [lower_table_corner P N e part hp q hq' k,lower_table_corner P N e part hp q hq' l]
    exact reflect_squared_distance _ _ _ _ (Ext.rim_dot_ne P N hP part)
  · have he := Ext.upper_face_layout P N e q (fun part hp hq' => h ⟨part,hp,hq'⟩)
    have hc : ∀ j : Fin 3, tableCorner P N e q j=P (Labels.labelAt ((extFaces N).getD q (0,0,0)) j) := by
      intro j
      change Ext.lP P N (Ext.layoutOf P N e) (Labels.labelAt (Ext.lface (Ext.layoutOf P N e) q) j)=_
      rw [he]
      have hv := Ext.X1H.orig_lt N q hq _ (labelAt_mem ((extFaces N).getD q (0,0,0)) j)
      unfold Ext.lP Ext.lpt
      simp only [hv,ite_true]
    rw [hc k,hc l]

/-- The same actual record corner order identifies table heights and developed edge metrics. -/
theorem actual_exterior_table_metric (x : W) (src : BinarySource.Source)
    (hx : BinarySource.parse x=some src) (o : SectionD.BinarySourceAssembly.Output)
    (ho : Con.reference Ext.coeffHeight x=some o) (mask e : W)
    (hr : RouteValid (Labels.mesh x) mask (traversal (Labels.mesh x) mask))
    (Lay : Nat → Triangle Rat)
    (hgeom : Fib.RefTreeGeometry (Labels.recordInput x mask) (Labels.recordPoint x o mask) Lay)
    (q : Nat) (hq : q<1797) :
    ∃ p : Order,
      (∀ k : Fin 3, Labels.recordHeight x o mask (exteriorTreeFace x mask q) k=
        tableHeight (Ext.refP o) (Ext.refH o) (srcN x) e q (p.index k)) ∧
      (∀ k l : Fin 3,
        sq (sub (corner (Lay (exteriorTreeFace x mask q)) k) (corner (Lay (exteriorTreeFace x mask q)) l))=
          sq (sub (tableCorner (Ext.refP o) (srcN x) e q (p.index k))
            (tableCorner (Ext.refP o) (srcN x) e q (p.index l)))) := by
  obtain ⟨p,hp⟩ := exterior_record_reference x src hx o mask hr q hq
  refine ⟨p,?_,?_⟩
  · intro k
    rw [table_height_original _ _ _ _ _ hq]
    exact (hp k).2.2
  · intro k l
    rw [hgeom.2.1 _ (exterior_tree_lt x src hx mask hr q hq) l k,(hp k).2.1,(hp l).2.1,
      table_corner_metric _ _ _ (actual_footprint Ext.coeffHeight x src hx o ho) q hq]

#print axioms actual_footprint
#print axioms table_corner_origin
#print axioms table_corner_metric
#print axioms actual_exterior_table_metric
end
end ConvexUnfolding.SectionJ.TheoremT
