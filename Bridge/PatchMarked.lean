import Bridge.PatchDirections

namespace Bridge.Forward.Fan
open ConvexUnfolding MaskAdapter MaskPermutation TriangleSemantics
open SectionI SectionI.Strong MeshGlue GuardOrder
open SingleCut Chain.Cuts ColumnFaces
noncomputable section
set_option maxRecDepth 14000
set_option maxHeartbeats 450000

variable {D : BinaryTarget.Data} {M : Mesh} {mask fs : List Bool}
    {x y z : Column.Triangle} {v w : Nat}

abbrev index (D : BinaryTarget.Data) := RegisteredPatch.num D id

def home (D : BinaryTarget.Data) (i v : Nat) : Fin 3 :=
  if label D i 0 = v then 0 else if label D i 1 = v then 1 else 2

theorem home_read {i : Nat} (parsed : BinaryTarget.meshFromData D = some M)
    (hi : i < M.faces.length) {a : Fin 3} (eq : label D i a = v) : home D i v = a := by
  unfold home
  split
  · exact GuardHinge.injective parsed _ hi _ _ ((by assumption : label D i 0 = v).trans eq.symm)
  split
  · exact GuardHinge.injective parsed _ hi _ _ ((by assumption : label D i 1 = v).trans eq.symm)
  rcases fin3_cases a with rfl|rfl|rfl <;> first | rfl | contradiction

def Same (D : BinaryTarget.Data) (M : Mesh) (mask : List Bool) (v : Nat)
    (x y : Column.Triangle) :=
  MeshIdentified M mask (index D x,(home D (index D x) v).val)
    (index D y,(home D (index D y) v).val)

theorem Same.refl (x : Column.Triangle) : Same D M mask v x x := MeshIdentified.refl _
theorem Same.symm (h : Same D M mask v x y) : Same D M mask v y x := MeshIdentified.symm h
theorem Same.trans (h : Same D M mask v x y) (u : Same D M mask v y z) :
    Same D M mask v x z := MeshIdentified.trans h u

theorem valid (reg : RegisteredPatch.Body D M fs id) : MeshValid M :=
  (HullEdgeIncidence.meshFromData_decomposition D M reg.mesh).2.2.2

theorem bound (reg : RegisteredPatch.Body D M fs id)
    (hx : x ∈ faces fs) : index D x < M.faces.length :=
  ((reorders reg).choose_spec _ ((face_iff _ _).mp hx)).1

theorem read (reg : RegisteredPatch.Body D M fs id) (hx : x ∈ faces fs)
    (cx : Column.corner x v) : label D (index D x) (home D (index D x) v) = v := by
  obtain ⟨o,ord⟩ := reorders reg
  obtain ⟨hi,eq⟩ := ord x ((face_iff _ _).mp hx)
  obtain ⟨a,ha⟩ : ∃ a, label D (index D x) a = v := by
    rcases cx with rfl|rfl|rfl
    · exact ⟨_,eq 0⟩
    · exact ⟨_,eq 1⟩
    · exact ⟨_,eq 2⟩
  rw [home_read reg.mesh hi ha,ha]

theorem Same.impossible (reg : RegisteredPatch.Body D M fs id) (hx : x ∈ faces fs)
    (hy : y ∈ faces fs) (u : PairClasses.Unglued M mask (index D x) (index D y))
    (h : Same D M mask v x y) : False := by
  have yes := (GluedPart.meshGlueB_iff M mask (valid reg) _ _ _
    (bound reg hx) (bound reg hy) (home D (index D x) v).isLt).mpr
    ⟨_,(home D (index D y) v).isLt,h⟩
  exact Bool.noConfusion (yes.symm.trans (u.2 _))

theorem step (reg : RegisteredPatch.Body D M fs id)
    (hx : x ∈ faces fs) (hy : y ∈ faces fs) (ne : v ≠ w) (live : reg.full.kept mask v w)
    (cx : Column.corner x v) (dx : Column.corner x w)
    (cy : Column.corner y v) (dy : Column.corner y w) : Same D M mask v x y := by
  by_cases e : x = y
  · subst y; exact .refl _
  obtain ⟨i,hi,bit,ends⟩ := mesh_hinge reg (f:=x) (g:=y)
    ⟨(face_iff _ _).mp hx,(face_iff _ _).mp hy,e,v,w,ne,cx,dx,cy,dy,live⟩
  have eq := (read reg hx cx).trans (read reg hy cy).symm
  unfold Same index at *
  rcases ends with ⟨s,t⟩|⟨s,t⟩
  · rw [← s,← t] at eq ⊢
    rcases GuardHinge.endpoint reg.mesh (valid reg) hi eq with ⟨a,b⟩|⟨a,b⟩
    · rw [a,b]; exact .left i hi bit
    · rw [a,b]; exact .right i hi bit
  · rw [← s,← t] at eq ⊢
    rcases GuardHinge.endpoint reg.mesh (valid reg) hi eq.symm with ⟨a,b⟩|⟨a,b⟩
    · rw [a,b]; exact .symm (.left i hi bit)
    · rw [a,b]; exact .symm (.right i hi bit)

variable {n : Nat} {I : Instance n}
    {reg : RegisteredPatch.Body D M (Sequence.flags I.problem) id}
    {p q H C A k f : Nat} (s : Scene I reg p q H C A k f mask)

abbrev velocity (x : Column.Triangle) (v : Nat) :=
  s.speed (index D x) (home D (index D x) v)

theorem Same.velocity_eq (e : Same D M mask v x y) : velocity s x v = velocity s y v := by
  have glue := GuardTree.pull_glue s.route
    (fun i hi hi' => (s.frame.reference.1 i hi hi').1) s.frame.field.1
  have all : ∀ {c d}, MeshIdentified M mask c d →
      s.speed c.1 (fin3 c.2) = s.speed d.1 (fin3 d.2) := by
    intro c d h
    induction h with
    | refl => rfl
    | left i hi bit => simpa only [fin3_val] using (glue i hi bit).1
    | right i hi bit => simpa only [fin3_val] using (glue i hi bit).2
    | symm _ ih => exact ih.symm
    | trans _ _ ih jk => exact ih.trans jk
  simpa only [fin3_val] using all e

end
end Bridge.Forward.Fan
