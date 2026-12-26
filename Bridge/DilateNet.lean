import Bridge.Net

namespace Bridge.Dilate
open ConvexUnfolding MaskAdapter RationalArea TriangleSemantics
open PlaneRigidity RationalTreeDevelopment SpatialDevelopmentCertificate
open RationalTriangleTransfer SectionI.Strong ClosedContact
open SingleCut

def pt (d : Rat) (p : Point Rat) : Point Rat := (d*p.1,d*p.2)
def tri (d : Rat) (q : Triangle Rat) : Triangle Rat := ⟨pt d q.a,pt d q.b,pt d q.c⟩
def spatial (d : Rat) (s : SpatialTriangle) : SpatialTriangle :=
  ⟨scale3 d s.a,scale3 d s.b,scale3 d s.c⟩
def facet (d : Rat) (f : Face) : Face := ⟨spatial d f.triangle,d*d*f.area⟩
def mesh (d : Rat) (M : Mesh) : Mesh := ⟨M.faces.map (facet d),M.edges⟩

variable {d : Rat} (hd : d ≠ 0)

theorem pt_cancel (p : Point Rat) (h : d ≠ 0) : pt d⁻¹ (pt d p) = p := by
  apply Prod.ext <;> simp only [pt,← Rat.mul_assoc,Rat.inv_mul_cancel d h,Rat.one_mul]

theorem tri_cancel (q : Triangle Rat) (h : d ≠ 0) : tri d⁻¹ (tri d q) = q := by
  simp only [tri,pt_cancel _ h]

theorem scale_cancel (x : Q3) (h : d ≠ 0) : scale3 d⁻¹ (scale3 d x) = x := by
  simp only [scale3,← Rat.mul_assoc,Rat.inv_mul_cancel d h,Rat.one_mul]

theorem mesh_cancel (M : Mesh) (h : d ≠ 0) : mesh d⁻¹ (mesh d M) = M := by
  have e : facet d⁻¹ ∘ facet d = id := by
    funext x
    have ed : d⁻¹*d⁻¹*(d*d*x.area) = x.area := by
      rw [show d⁻¹*d⁻¹*(d*d*x.area) = (d⁻¹*d)*(d⁻¹*d)*x.area by grind,
        Rat.inv_mul_cancel d h,Rat.one_mul,Rat.one_mul]
    simp only [Function.comp_def,facet,spatial,scale_cancel _ h,ed,id]
  simp [mesh,List.map_map,e]

theorem sub_scaled (d : Rat) (p q : Q3) :
    sub3 (scale3 d p) (scale3 d q) = scale3 d (sub3 p q) := by
  simp only [sub3,scale3]
  congr 1 <;> grind

theorem square_scaled (d : Rat) (p : Q3) :
    sq3 (scale3 d p) = d*d*sq3 p := by
  unfold sq3 dot3 scale3
  grind

theorem distance_scaled (d : Rat) (p q : Point Rat) :
    sq (sub (pt d p) (pt d q)) = d*d*sq (sub p q) := by
  unfold sq dot sub pt
  grind

theorem develops (d : Rat) {q : Triangle Rat} {s : SpatialTriangle} (h : Develops q s) :
    Develops (tri d q) (spatial d s) := by
  simp only [Develops,tri,distance_scaled,spatial,sideU,sideV,sub_scaled,square_scaled,
    embed_self] at h ⊢
  exact ⟨congrArg (d*d*·) h.1,congrArg (d*d*·) h.2.1,congrArg (d*d*·) h.2.2⟩

theorem corner_pt (d : Rat) (q : Triangle Rat) (k : Fin 3) :
    corner (tri d q) k = pt d (corner q k) := by
  simp only [corner,tri]
  split <;> try split <;> rfl
  rfl

theorem bary (d : Rat) (s : Triangle Rat) (a b c : Rat) :
    combination (tri d s) a b c = pt d (combination s a b c) := by
  apply Prod.ext <;> simp only [combination,tri,pt] <;> grind

include hd in
theorem back {p : Point Rat} {s : Triangle Rat} (h : Interior (tri d s) p) :
    Interior s (pt d⁻¹ p) := by
  obtain ⟨a,b,c,ha,hb,hc,e,rfl⟩ := h
  exact ⟨a,b,c,ha,hb,hc,e,by rw [bary,pt_cancel _ hd]⟩

include hd in
theorem disjoint {n : Nat} {q : Nat → Triangle Rat} (h : PairwiseDisjoint n q) :
    PairwiseDisjoint n (fun i => tri d (q i)) := by
  intro i j hi hj ne p common
  exact h i j hi hj ne _ ⟨back hd common.1,back hd common.2⟩

include hd in
theorem contact {s t : Triangle Rat} {g : Fin 3 → Bool}
    (h : ContactGlued (tri d s) (tri d t) g) : ContactGlued s t g := by
  have move (q : Triangle Rat) (p : Point Rat) (ok : Closed q p) : Closed (tri d q) (pt d p) := by
    obtain ⟨a,b,c,ha,hb,hc,e,rfl⟩ := ok
    exact ⟨a,b,c,ha,hb,hc,e,(bary ..).symm⟩
  intro p hs ht
  obtain ⟨a,b,c,ha,hb,hc,e,eq,weights⟩ := h _ (move s p hs) (move t p ht)
  rw [bary] at eq
  have eq' := congrArg (pt d⁻¹) eq
  rw [pt_cancel _ hd,pt_cancel _ hd] at eq'
  exact ⟨a,b,c,ha,hb,hc,e,eq',weights⟩

theorem faceAt_eq (d : Rat) (M : Mesh) (i : Nat) :
    faceAt (mesh d M) i = facet d (faceAt M i) := by
  simp only [faceAt,mesh,List.getD,List.getElem?_map]
  cases M.faces[i]? with
  | none => simp [defaultFace,DeterministicTreeChecker.defaultRecord,facet,spatial,scale3]
  | some a => rfl

include hd in
theorem geometric {M : Mesh} {mask : List Bool} (h : Geometric (K:=Rat) M mask) :
    Geometric (K:=Rat) (mesh d M) mask := by
  obtain ⟨q,g,u,p⟩ := h
  refine ⟨fun i => tri d (q i),?_,?_,by simpa only [mesh,List.length_map] using disjoint hd p⟩
  · intro e he yes
    have eq := g e he yes
    simp only [corner_pt]
    exact ⟨congrArg (pt d) eq.1,congrArg (pt d) eq.2⟩
  · intro i hi
    rw [faceAt_eq]
    exact develops d (u i (by simpa [mesh] using hi))

theorem traverse (d : Rat) (M : Mesh) (mask : List Bool) :
    traversal (mesh d M) mask = traversal M mask := by
  have step (n i : Nat) (r : List Visit) :
      bfsSteps (mesh d M) mask n i r = bfsSteps M mask n i r := by
    induction n generalizing i r with
    | zero => rfl
    | succ n ih => rw [bfsSteps,bfsSteps,ih]; rfl
  have he : (mesh d M).faces.isEmpty = M.faces.isEmpty := by simp [mesh]
  have hl : (mesh d M).faces.length = M.faces.length := by simp [mesh]
  simp only [traversal,step,he,hl]

open DeterministicTreeChecker StrongTreeChecker

def item (d : Rat) (r : FaceRecord) : FaceRecord :=
  ⟨spatial d r.triangle,d*d*r.area,r.parent,r.left,r.right⟩

theorem record_eq (d : Rat) (M : Mesh) (r : List Visit) :
    records (mesh d M) r = (records M r).map (item d) := by
  rw [records,records,List.map_map]
  apply List.map_congr_left
  intro v _
  simp only [orderedRecord,Function.comp_def,item,faceAt_eq,facet]
  cases v.order <;> rfl

theorem entry_eq (d : Rat) (R : Input) (i : Nat) :
    record (R.map (item d)) i = item d (record R i) := by
  simp only [record,List.getD,List.getElem?_map]
  cases R[i]? with
  | none => simp [defaultRecord,item,spatial,scale3]
  | some a => rfl

theorem climb_eq (d : Rat) (R : Input) (n : Nat) (s : Nat × Nat) :
    climb (R.map (item d)) n s = climb R n s := by
  induction n generalizing s with
  | zero => rfl
  | succ n ih =>
    simp only [climb,ih,climbStep,parent,left,right,entry_eq,item]

theorem glue_eq (d : Rat) (R : Input) (i j : Nat) :
    glueMask (R.map (item d)) i j = glueMask R i j := by
  funext k
  simp only [glueMask,top,climb_eq,List.length_map]
  rfl

include hd in
theorem strictBack {M : Mesh} {mask : List Bool}
    (h : StrongTarget.StrongDevelopment (K:=Rat) (mesh d M) mask) :
    StrongTarget.StrongDevelopment (K:=Rat) M mask := by
  unfold StrongTarget.StrongDevelopment at *
  rw [traverse,record_eq] at h
  intro q glued dev dis
  let R := records M (traversal M mask)
  have cg : StrongContact (R.map (item d)) (fun i => tri d (q i)) := by
    apply h
    · simp only [TreeGlued,List.length_map,parent,left,right,entry_eq,item,corner_pt]
      intro i pos hi
      obtain ⟨e,a,b⟩ := glued i pos hi
      exact ⟨e,congrArg (pt d) a,congrArg (pt d) b⟩
    · simp only [List.length_map,face,entry_eq,item]
      exact fun i hi => develops d (dev i hi)
    · rw [List.length_map]
      exact disjoint hd dis
  intro i j hi hj ne
  have c := cg i j (by rw [List.length_map]; exact hi) (by rw [List.length_map]; exact hj) ne
  rw [glue_eq] at c
  exact contact hd c

include hd in
theorem valid_eq {w u : Complexity.Word} {M : Mesh}
    (p : BinaryTarget.parseMesh w = some M)
    (q : BinaryTarget.parseMesh u = some (mesh d M)) (m : Nat) (r : Rule) :
    @valid m r w = @valid m r u := by
  have nz : d⁻¹ ≠ 0 := by
    intro h
    have t := Rat.inv_mul_cancel d hd
    rw [h,Rat.zero_mul] at t
    contradiction
  funext a
  have ge : Geometric (K:=Rat) M (hinges a) ↔ Geometric (K:=Rat) (mesh d M) (hinges a) := by
    refine ⟨geometric hd, fun h => ?_⟩
    have h' := geometric nz h
    rw [mesh_cancel _ hd] at h'
    exact h'
  have st : StrongTarget.StrongDevelopment (K:=Rat) M (hinges a) ↔
      StrongTarget.StrongDevelopment (K:=Rat) (mesh d M) (hinges a) := by
    refine ⟨fun h => strictBack nz ?_,strictBack hd⟩
    rw [mesh_cancel _ hd]
    exact h
  apply Bool.eq_iff_iff.mpr
  simp only [net_iff Rat,Net,p,q,Option.some.injEq,exists_eq_left',ge,st]
  simp only [mesh,MaskConnected,List.length_map]
  rfl

end Bridge.Dilate
