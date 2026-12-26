import Bridge.HullRows

namespace Bridge.RegisteredPatch
open Column ConvexUnfolding MaskAdapter Regions HullRows
open ConvexUnfolding.BinaryTarget (Data FacetLabel faceLabels edgeLabels)
open ConvexUnfolding.SectionI.PropW.BodyView (facets_nodup)
open ConvexUnfolding.SectionH.CountingExterior.ExteriorMesh (F0)
set_option maxRecDepth 15000
set_option maxHeartbeats 1000000

def fixed (flags : List Bool) (ρ : Nat → Nat) (u : Nat) : Nat :=
  ρ (if u < 3 then u else u + ColumnFaces.number flags)

def exteriorLabel (flags : List Bool) (ρ : Nat → Nat) (i : Nat) :=
  stamp (fixed flags ρ) (F0 i)

def allLabels (flags : List Bool) (ρ : Nat → Nat) : List FacetLabel :=
  (ColumnFaces.faces flags).map (stamp ρ) ++
  (List.range 1797).map (exteriorLabel flags ρ)

structure Body (d : Data) (M : Mesh) (flags : List Bool) (ρ : Nat → Nat) : Prop where
  mesh : BinaryTarget.meshFromData d = some M
  inj : Injective ρ
  labels : (faceLabels d).Perm (allLabels flags ρ)

def num (d : Data) (ρ : Nat → Nat) (t : Triangle) := number d (stamp ρ t)
def addr (d : Data) (ρ : Nat → Nat) (e : Nat × Nat) := index d (side ρ e)

def patch (d : Data) (flags : List Bool) (ρ : Nat → Nat) : Block :=
  ⟨(ColumnFaces.faces flags).map (num d ρ),(InsertedEdges.edges flags).map (addr d ρ)⟩

def endpoints (d : Data) (flags : List Bool) (ρ : Nat → Nat) (i : Nat) :=
  (InsertedEdges.edges flags).getD ((patch d flags ρ).edges.idxOf i) (0,0)

namespace Body
variable {d : Data} {M : Mesh} {flags : List Bool} {ρ : Nat → Nat}
    (p : Body d M flags ρ)
include p

theorem distinct : (allLabels flags ρ).Nodup :=
  p.labels.nodup (facets_nodup d M p.mesh)

theorem labelled {t : Triangle} (ht : (build flags).faces t) :
    stamp ρ t ∈ faceLabels d :=
  p.labels.symm.subset (List.mem_append.mpr (.inl (List.mem_map_of_mem (ColumnFaces.listed ht))))

theorem stamp_inj {t u : Triangle} (ht : (build flags).faces t)
    (hu : (build flags).faces u) (eq : stamp ρ t = stamp ρ u) : t = u :=
  map_inj (List.nodup_append.mp p.distinct).1 (ColumnFaces.listed ht) (ColumnFaces.listed hu) eq

theorem num_inj {t u : Triangle} (ht : (build flags).faces t) (hu : (build flags).faces u)
    (eq : num d ρ t = num d ρ u) : t = u :=
  p.stamp_inj ht hu (idx_inj (p.labelled ht) (p.labelled hu) eq)

theorem numbered : (patch d flags ρ).faces.Nodup :=
  map_nodup (ColumnFaces.distinct flags) (fun t ht u hu =>
    p.num_inj ((ColumnFaces.face_iff flags t).mp ht) ((ColumnFaces.face_iff flags u).mp hu))

theorem boundary : M.faces.length = (patch d flags ρ).faces.length + 1797 := by
  have len := p.labels.length_eq
  simp only [allLabels,faceLabels,List.length_append,List.length_map,List.length_range] at len
  rw [(HullEdgeIncidence.meshFromData_decomposition _ _ p.mesh).2.1]
  simpa only [patch,List.length_map] using len

theorem marked {e : Nat × Nat} (he : e ∈ InsertedEdges.edges flags) :
    e.1 < e.2 ∧ side ρ e ∈ edgeLabels (faceLabels d) := by
  obtain ⟨x,y⟩ := e
  obtain ⟨lt,_,f,_,hf,_,_,fx,fy,_⟩ := (InsertedEdges.edge_iff flags x y).mp he
  exact ⟨lt,side_mem p.mesh (p.labelled hf) (sorted p.inj lt fx fy)⟩

theorem addr_inj {e f : Nat × Nat} (he : e ∈ InsertedEdges.edges flags)
    (hf : f ∈ InsertedEdges.edges flags) (eq : addr d ρ e = addr d ρ f) : e = f :=
  side_inj p.inj (p.marked he).1 (p.marked hf).1
    (idx_inj (p.marked he).2 (p.marked hf).2 eq)

theorem edge_unique : (patch d flags ρ).edges.Nodup :=
  map_nodup (InsertedEdges.distinct flags) (fun _ he _ hf => p.addr_inj he hf)

theorem lookup {e : Nat × Nat} (he : e ∈ InsertedEdges.edges flags) :
    endpoints d flags ρ (addr d ρ e) = e := by
  obtain ⟨i,hi,eq⟩ := List.mem_iff_getElem.mp he
  have b : i < ((InsertedEdges.edges flags).map (addr d ρ)).length := by simpa using hi
  have ix := p.edge_unique.idxOf_getElem i b
  change ((InsertedEdges.edges flags).map (addr d ρ)).idxOf
    (((InsertedEdges.edges flags).map (addr d ρ))[i]'b) = i at ix
  rw [List.getElem_map,eq] at ix
  unfold endpoints
  change (InsertedEdges.edges flags).getD
    (((InsertedEdges.edges flags).map (addr d ρ)).idxOf (addr d ρ e)) (0,0) = e
  rw [ix,List.getD_eq_getElem?_getD,List.getElem?_eq_getElem hi]
  exact eq

theorem common {x y : Nat} {t u : Triangle}
    (ht : (build flags).faces t) (hu : (build flags).faces u) (diff : t ≠ u)
    (lt : x < y) (tx : corner t x) (ty : corner t y) (ux : corner u x) (uy : corner u y) :
    Hinge.Pair (Regions.first M (addr d ρ (x,y))) (second M (addr d ρ (x,y)))
      (num d ρ t) (num d ρ u) :=
  pair p.mesh (p.labelled ht) (p.labelled hu) (fun eq => diff (p.stamp_inj ht hu eq))
    (sorted p.inj lt tx ty) (sorted p.inj lt ux uy)

theorem row {e : Nat} (he : e ∈ (patch d flags ρ).edges) :
    ∃ f g, (build flags).faces f ∧ (build flags).faces g ∧ f ≠ g ∧
      num d ρ f = Regions.first M e ∧ num d ρ g = second M e ∧
      let a := endpoints d flags ρ e
      a.1 ≠ a.2 ∧ corner f a.1 ∧ corner f a.2 ∧ corner g a.1 ∧ corner g a.2 := by
  obtain ⟨⟨x,y⟩,mem,rfl⟩ := List.mem_map.mp he
  obtain ⟨lt,ne,f,g,hf,hg,diff,fx,fy,gx,gy⟩ := (InsertedEdges.edge_iff flags x y).mp mem
  rw [p.lookup mem]
  rcases p.common hf hg diff lt fx fy gx gy with ⟨a,b⟩|⟨a,b⟩
  · exact ⟨f,g,hf,hg,diff,a.symm,b.symm,ne,fx,fy,gx,gy⟩
  · exact ⟨g,f,hg,hf,Ne.symm diff,a.symm,b.symm,ne,gx,gy,fx,fy⟩

def full :
    Hinge.Full (build flags).faces (patch d flags ρ).faces
      (Regions.first M) (second M) (patch d flags ρ).edges where
  num := num d ρ
  cover := by
    intro i
    simp only [patch,List.mem_map,ColumnFaces.face_iff]
  inj := fun _ _ hf hg => p.num_inj hf hg
  left := fun e => (endpoints d flags ρ e).1
  right := fun e => (endpoints d flags ρ e).2
  row := fun _ he => p.row he
  label := by
    intro f g x y hf hg diff ne fx fy gx gy
    rcases Nat.lt_or_gt_of_ne ne with lt|lt
    · have mem := (InsertedEdges.edge_iff flags x y).mpr ⟨lt,ne,f,g,hf,hg,diff,fx,fy,gx,gy⟩
      refine ⟨addr d ρ (x,y),List.mem_map_of_mem mem,?_,p.common hf hg diff lt fx fy gx gy⟩
      rw [p.lookup mem]
      exact .inl ⟨rfl,rfl⟩
    · have mem := (InsertedEdges.edge_iff flags y x).mpr
        ⟨lt,Ne.symm ne,f,g,hf,hg,diff,fy,fx,gy,gx⟩
      refine ⟨addr d ρ (y,x),List.mem_map_of_mem mem,?_,p.common hf hg diff lt fy fx gy gx⟩
      rw [p.lookup mem]
      exact .inr ⟨rfl,rfl⟩
  unique := by
    intro i hi j hj eq
    obtain ⟨a,ha,rfl⟩ := List.mem_map.mp hi
    obtain ⟨b,hb,rfl⟩ := List.mem_map.mp hj
    rw [p.lookup ha,p.lookup hb] at eq
    have sa := (p.marked ha).1
    have sb := (p.marked hb).1
    rcases eq with ⟨x,y⟩|⟨x,y⟩
    · exact congrArg (addr d ρ) (Prod.ext x y)
    · omega

end Body
end Bridge.RegisteredPatch
