import Bridge.ChainReference

namespace Bridge.Chain.Cuts
open ConvexUnfolding MaskAdapter MaskPermutation TriangleSemantics PlaneRigidity
open RationalTreeDevelopment CanonicalTreeUnfolding
open SectionI SectionI.H1Cert SectionJ.TheoremT.SourcePhase SectionJ.Development
open BinaryTarget (Data faceLabels)
open Patch ColumnFaces SingleCut
noncomputable section

variable {ι : Type} {d : Problem ι} {p q L : Nat} {D : Data} {M : Mesh}
  {mask flags : List Bool}

def sketch (d : Problem ι) (p q : Nat) (f : Column.Triangle) : Triangle Rat :=
  ⟨Faces.xy (vertex d p q f.1), Faces.xy (vertex d p q f.2.1), Faces.xy (vertex d p q f.2.2)⟩

theorem sketch_ccw (fine : Precision d p q L) {f : Column.Triangle}
    (hf : (Column.build (Sequence.flags d)).faces f) :
    let t := sketch d p q f
    0 < orient t.a t.b t.c :=
  all_patch fine f ((face_iff _ _).mpr hf)

theorem sketch_at (d : Problem ι) (p q : Nat) (f : Column.Triangle) (k : Fin 3) :
    corner (sketch d p q f) k = Faces.xy (vertex d p q (ids f k)) := by
  rcases fin3_cases k with rfl | rfl | rfl <;> rfl

theorem inside (d : Problem ι) (p q : Nat) (H : Nat → Rat) {f : Column.Triangle}
    (hf : (Column.build (Sequence.flags d)).faces f) (k : Fin 3) :
    GuardTransfer.xy (points d p q H) (ids f k) = corner (sketch d p q f) k := by
  have mem : Column.corner f (ids f k) := by
    rcases fin3_cases k with rfl|rfl|rfl
    · exact .inl rfl
    · exact .inr (.inl rfl)
    · exact .inr (.inr rfl)
  have h := (coherent _).below f hf _ mem
  rw [Column.size] at h
  have count := Sequence.flags_count d
  have lt : ids f k < 3 + Padded.count d := by omega
  rw [sketch_at,GuardTransfer.xy,points,positions,ite_eq_left lt]
  rfl

private theorem locate {f : Column.Triangle} {x : Nat} (mem : Column.corner f x) :
    ∃ k, ids f k = x := by
  rcases mem with rfl|rfl|rfl
  · exact ⟨0,rfl⟩
  · exact ⟨1,rfl⟩
  · exact ⟨2,rfl⟩

private theorem direction (f : Column.Triangle) (a b : Fin 3) (h : cornerSense a b = true) :
    dart f (ids f a) (ids f b) := by
  rcases fin3_cases a with rfl|rfl|rfl <;> rcases fin3_cases b with rfl|rfl|rfl
  all_goals first | contradiction | exact .inl ⟨rfl,rfl⟩ | exact .inr (.inl ⟨rfl,rfl⟩) | exact .inr (.inr ⟨rfl,rfl⟩)

private theorem different {f g : Column.Triangle} (hf : (Column.build flags).faces f)
    (hg : (Column.build flags).faces g) (ne : f ≠ g) {a b c e : Fin 3} (ab : a ≠ b)
    (ce : c ≠ e) (ac : ids f a = ids g c) (be : ids f b = ids g e) :
    cornerSense a b ≠ cornerSense c e := by
  intro same
  cases s : cornerSense c e with
  | true =>
    have x := direction f a b (same.trans s)
    rw [ac,be] at x
    exact ne ((coherent _).uniq f g hf hg _ _ x (direction g c e s))
  | false =>
    have x := direction f b a (by rw [cornerSense_reverse _ _ ab,same,s]; rfl)
    rw [ac,be] at x
    exact ne ((coherent _).uniq f g hf hg _ _ x (direction g e c (by
      rw [cornerSense_reverse _ _ ce,s]; rfl)))

theorem sketch_hinge (fine : Precision d p q L) {kept : Nat → Nat → Prop}
    {f g : Column.Triangle}
    (edge : Dual.Adj Column.corner kept (Column.build (Sequence.flags d)).faces f g) :
    let r := sketch d p q
    ∃ a b c e : Fin 3, a ≠ b ∧ c ≠ e ∧ ids f a = ids g c ∧ ids f b = ids g e ∧
      corner (r f) a = corner (r g) c ∧ corner (r f) b = corner (r g) e ∧
      Opposite (corner (r g) c) (corner (r g) e)
        (corner (r f) (remaining a b)) (corner (r g) (remaining c e)) := by
  intro r
  obtain ⟨hf,hg,ne,x,y,xy,fx,fy,gx,gy,_⟩ := edge
  obtain ⟨a,ha⟩ := locate fx
  obtain ⟨b,hb⟩ := locate fy
  obtain ⟨c,hc⟩ := locate gx
  obtain ⟨e,he⟩ := locate gy
  have ab : a ≠ b := fun eq => xy (ha.symm.trans ((congrArg _ eq).trans hb))
  have ce : c ≠ e := fun eq => xy (hc.symm.trans ((congrArg _ eq).trans he))
  have ac := ha.trans hc.symm
  have be := hb.trans he.symm
  have u : corner (r f) a = corner (r g) c := by rw [sketch_at,sketch_at,ac]
  have v : corner (r f) b = corner (r g) e := by rw [sketch_at,sketch_at,be]
  refine ⟨a,b,c,e,ab,ce,ac,be,u,v,?_⟩
  have diff := different hf hg ne ab ce ac be
  have left : 0 < orient (r f).a (r f).b (r f).c := sketch_ccw fine hf
  have right : 0 < orient (r g).a (r g).b (r g).c := sketch_ccw fine hg
  have eq := orient_cornerSign (r f) a b ab
  rw [u,v] at eq
  unfold Opposite
  rw [eq,orient_cornerSign _ _ _ ce]
  cases s : cornerSense a b <;> cases t : cornerSense c e
  all_goals simp only [cornerSign,s,t,Bool.false_eq_true,↓reduceIte] at diff ⊢
  all_goals grind only

variable (reg : RegisteredPatch.Body D M flags id)
include reg

theorem mesh_hinge {f g : Column.Triangle}
    (edge : Dual.Adj Column.corner (reg.full.kept mask) (Column.build flags).faces f g) :
    Adjacent M mask (RegisteredPatch.num D id f) (RegisteredPatch.num D id g) := by
  obtain ⟨hf,hg,ne,x,y,xy,fx,fy,gx,gy,live⟩ := edge
  obtain ⟨e,hit,_,pair⟩ := (reg.full.index mask).label f g x y hf hg ne xy fx fy gx gy live
  obtain ⟨mem,bit⟩ := List.mem_filter.mp hit
  have bound : e < M.edges.length := by
    obtain ⟨r,hr,rfl⟩ := List.mem_map.mp mem
    exact HullRows.index_bound reg.mesh (reg.marked hr).2
  change Hinge.Pair (edgeAt M e).face0 (edgeAt M e).face1
      (RegisteredPatch.num D id f) (RegisteredPatch.num D id g) at pair
  exact ⟨e,bound,bit,pair.imp id And.symm⟩

theorem reorders :
    ∃ o : Column.Triangle → Order, ∀ f, (Column.build flags).faces f →
      RegisteredPatch.num D id f < M.faces.length ∧ ∀ k,
      GuardOrder.label D (RegisteredPatch.num D id f) ((o f).index k) = ids f k := by
  have each (f : Column.Triangle) : ∃ o : Order, (Column.build flags).faces f →
      RegisteredPatch.num D id f < M.faces.length ∧ ∀ k,
      GuardOrder.label D (RegisteredPatch.num D id f) (o.index k) = ids f k := by
    obtain ⟨u,eq⟩ := SectionJ.Labels.sort_order f
    refine ⟨u.inverse,fun h => ?_⟩
    have hit := reg.labelled h
    have bound := List.idxOf_lt_length_of_mem hit
    constructor
    · rw [(HullEdgeIncidence.meshFromData_decomposition _ _ reg.mesh).2.1]
      simpa only [RegisteredPatch.num,HullRows.number,List.length_map,faceLabels] using bound
    · intro k
      rw [GuardOrder.label,RegisteredPatch.num,HullRows.number,List.getD_eq_getElem?_getD,
        List.getElem?_eq_getElem bound,List.getElem_idxOf]
      change Strong.BodyFacets.labAt (SectionI.Con.sortLabel f) _ = _
      rw [eq,inverse_index]
      rcases fin3_cases k with rfl|rfl|rfl <;> rfl
  exact ⟨fun f => (each f).choose,fun f => (each f).choose_spec⟩

end
end Bridge.Chain.Cuts
