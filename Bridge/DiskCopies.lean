import Bridge.DiskPhysical
import Bridge.ExteriorFaces
import Bridge.Installed

namespace Bridge.DiskPhysical
open ConvexUnfolding MaskAdapter MaskPermutation
open ConvexUnfolding.SectionI.H1Cert
open ConvexUnfolding.SectionK.Saturation
open Regions ExteriorFrame ExteriorRoute DiskPairs Disk
variable {M : Mesh} {flags : List Bool} (p : Join M flags) (a : Attach p)
  (w : Nat × Nat) (hw : w ∈ guardWindows)

theorem limits : ∀ z ∈ guardWindows, z.1 + 137 ≤ 1797 := by decide +kernel

include hw in
theorem cover (i : Nat) :
    i ∈ (disk p w).faces ↔ ∃ f, f ∈ templateFaces ∧ num p w f = i := by
  change i ∈ (List.range' w.1 w.2).map p.face ↔ _
  rw [guard_size w hw]
  constructor
  · intro m
    obtain ⟨k,h,rfl⟩ := List.mem_map.mp m
    obtain ⟨j,hj,rfl⟩ := List.mem_range'.mp h
    obtain ⟨mem,eq⟩ := pick hj
    exact ⟨_,mem,by rw [num,eq,Nat.one_mul]⟩
  · rintro ⟨f,hf,rfl⟩
    apply List.mem_map_of_mem
    exact List.mem_range'.mpr ⟨_,(recover hf).1,by rw [Nat.one_mul]⟩

include a hw in
theorem bounds (i : Nat) (h : i ∈ (disk p w).faces) : i < M.faces.length := by
  obtain ⟨f,hf,rfl⟩ := (cover p w hw _).mp h
  exact face_bound p a _ (Nat.lt_of_lt_of_le
    (Nat.add_lt_add_left (recover hf).1 w.1) (limits w hw))

def copy : Obstruction.Copy M (disk p w) where
  num := num p w
  cover := cover p w hw
  inj := by
    intro f g hf hg h
    obtain ⟨i,fi⟩ := recover hf
    obtain ⟨j,gj⟩ := recover hg
    have same := face_inj p a
      (Nat.lt_of_lt_of_le (Nat.add_lt_add_left i w.1) (limits w hw))
      (Nat.lt_of_lt_of_le (Nat.add_lt_add_left j w.1) (limits w hw)) h
    exact fi.symm.trans ((congrArg tri (Nat.add_left_cancel same)).trans gj)
  left e := (ends p w e).1
  right e := (ends p w e).2
  row := by
    intro e he
    obtain ⟨f,g,hf,hg,d,u,v,lt,mem⟩ := row p w hw e he
    exact ⟨f,g,hf,hg,d,u,v,Nat.ne_of_lt lt,mem⟩
  label := fun _ _ _ _ => label p w hw
  unique := fun _ he _ hj => inj p w hw he hj

variable {n : Nat} (I : SingleCut.Instance n)

def Angles : Prop :=
  ∀ w, ∀ hw : w ∈ guardWindows,
    let c := copy p a w hw
    ∃ t : Table (frame p).N (Padded.T I.problem),
      ∀ h, MeshValid M → RouteValid M h (traversal M h) → (disk p w).Joined M h →
        ∃ (k : Corners M h) (ord : Nat → Order),
          LinearData t.model c h (ordered c ord k.L) (orderedV c ord k.U) ∧
          digits (2*Padded.count I.problem) ≤ k.d

theorem disks (angles : Angles p a I) : Installed.LocalDisks I (frame p) := by
  intro b hb
  obtain ⟨w,hw,rfl⟩ := List.mem_map.mp hb
  obtain ⟨t,ok⟩ := angles w hw
  exact ⟨copy p a w hw,t,bounds p a w hw,ok⟩

end Bridge.DiskPhysical
