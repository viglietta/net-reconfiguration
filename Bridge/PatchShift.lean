import Bridge.PatchCrossing
import Bridge.ChainFanMembers

namespace Bridge.Forward.Fan
open ConvexUnfolding MaskAdapter MaskPermutation TriangleSemantics PlaneRigidity
open SectionI SectionI.TheoremT SectionI.Fib.CT SectionI.Fib.Hol
open SingleCut Chain Chain.Cuts ColumnFaces
open Chain.Patch (dart)
noncomputable section
set_option maxRecDepth 14000
set_option maxHeartbeats 700000

variable {ι : Type}
def position (d : Problem ι) (p q i : Nat) := Faces.xy (Patch.vertex d p q i)

def charge (d : Problem ι) (p q i : Nat) : Rat := by
  classical
  exact if h : Here d i then κ d p q h.choose else 0

theorem charge_at {d : Problem ι} {v : Padded.Point d} {i : Nat}
    (m : v ∈ Sequence.order d) (e : Sequence.num d v = i) (p q : Nat) :
    charge d p q i = κ d p q v := by
  classical
  have h : Here d i := ⟨v,m,e⟩
  rw [charge,dite_eq_left h,Sequence.inject d (h.choose_spec.2.trans e.symm)]

def Boundary (K : Nat → Nat → Prop) (fs : List Bool) (S : List Nat) (v w : Nat) :=
  ∀ a ∈ S, ∀ x ∈ faces fs, Column.corner x a → ∀ b, Column.corner x b →
    a ≠ b → b ∉ S → ¬ (a = v ∧ b = w) → K a b

variable {n : Nat} {I : Instance n} {D : BinaryTarget.Data} {M : Mesh}
    {reg : RegisteredPatch.Body D M (Sequence.flags I.problem) id}
    {p q L H C A k f : Nat} {mask : List Bool}
    (s : Scene I reg p q H C A k f mask)
    {x y : Column.Triangle} {v w : Nat}

abbrev data := table I.problem (fixedHeights (Padded.count I.problem) H I) s.V
  (fun _ => []) (fun _ _ => 0)
abbrev point := Holonomy.pos (pt I.problem p q (data s))
abbrev list := ns I.problem p q (data s)
abbrev vector := vel D M mask (data s)
abbrev lookup := lf I.problem D M mask (data s)

theorem recover (hx : x ∈ faces (Sequence.flags I.problem)) (cx : Column.corner x v) :
    vector s (addr D M mask x) v = velocity s x v := by
  let a := home D (index D x) v
  let i := addr D M mask x
  let j := (visitAt (traversal M mask) i).order.inverse.index a
  have eq : labs D M mask i j = v :=
    (GuardTree.name reg.mesh s.route _ (bound reg hx) a).trans (read reg hx cx)
  have hd := distinct_corners reg.mesh s.route i (Registered.source reg s.route x hx).1
  change uOf (labs D M mask) s.V i v = s.V i j
  rw [← eq,uOf_corner _ _ _ hd]

theorem restore (hx : x ∈ faces (Sequence.flags I.problem)) (cx : Column.corner x v) :
    point s v = position I.problem p q v := by
  have lim := (Patch.coherent _).below x ((face_iff _ _).mp hx) v cx
  rw [Column.size] at lim
  have h : v < 3 + Padded.count I.problem := by
    have := Sequence.flags_count I.problem
    omega
  rw [point,Holonomy.pos,pt,Patch.positions,ite_eq_left h]
  rfl

theorem physical (fine : Precision I.problem p q L) (h : Here I.problem v) :
    (list s v).Nodup ∧ Cyclic (lookup s) v (list s v) ∧
    kap (point s) (vector s) (lookup s) v (list s v) = charge I.problem p q v ∧
    point s v = position I.problem p q v := by
  obtain ⟨u,mem,rfl⟩ := h
  have field : Local I.problem D M mask p q (data s) := s.frame.strain _ _
  have hit := Patch.read_all (labs D M mask) (data s).fallback I.problem (data s).outside
    (Registered.distinct reg s.route) fine (data s).external _ (from_tree reg s.route field) u mem
  rw [charge_at mem rfl]
  refine ⟨hit.1,hit.2.1,hit.2.2.1,?_⟩
  rw [point,Holonomy.pos,pt,Patch.physical,position,Patch.decode]

theorem hinge (fine : Precision I.problem p q L) (hv : Here I.problem v)
    (hw : w ∈ list s v) (live : reg.full.kept mask v w) :
    vector s (lookup s v w) v = vector s (lookup s w v) v ∧
    vector s (lookup s v w) w = vector s (lookup s w v) w := by
  obtain ⟨ne,x,hx,y,hy,_,e,g,_⟩ := Cuts.link fine hv hw
  obtain ⟨a,b⟩ := endpoints e
  obtain ⟨c,d⟩ := endpoints g
  have left := step reg hx hy ne live a b d c
  have right := step reg hx hy ne.symm (reg.full.sym _ _ _ live) b a c d
  rw [lookup,lf,Patch.lookup_face _ _ _ _ hx _ _ e,Patch.lookup_face _ _ _ _ hy _ _ g]
  rw [recover s hx a,recover s hy d,recover s hx b,recover s hy c]
  exact ⟨left.velocity_eq s,right.velocity_eq s⟩

theorem jump (fine : Precision I.problem p q L) (S : List Nat) (simple : S.Nodup)
    (inside : ∀ z ∈ S, Here I.problem z) (hv : v ∈ S) (hw : w ∉ S)
    (boundary : Boundary (reg.full.kept mask) (Sequence.flags I.problem) S v w)
    (hx : x ∈ faces (Sequence.flags I.problem)) (e : dart x v w)
    (hy : y ∈ faces (Sequence.flags I.problem)) (g : dart y w v)
    (E : Point Rat) :
    let P := position I.problem p q
    det E (sub (velocity s x w) (velocity s y w)) =
      lsum S (fun z => charge I.problem p q z * dot E (sub (P w) (P z))) := by
  intro P
  have field : Local I.problem D M mask p q (data s) := s.frame.strain _ _
  have vw : w ∈ list s v :=
    FanPath.incident fine (inside _ hv) (fun eq => hw (eq.symm ▸ hv)) hy g
  have sum := cut_holonomy (point s) (vector s) (lookup s) S simple (list s)
    (fun z h => (physical s fine (inside _ h)).1)
    (fun z h => (physical s fine (inside _ h)).2.1)
    (fun z hz u hu adj => reciprocal fine (inside z hz) (inside u hu) adj)
    v w hv hw vw
    (fun z hz u h out diff => hinge s fine (inside _ hz) h (by
      obtain ⟨ne,j,hj,_,_,_,dr,_⟩ := Cuts.link fine (inside _ hz) h
      obtain ⟨a,b⟩ := endpoints dr
      exact boundary _ hz _ hj a _ b ne out diff))
    (fun z hz _ h _ => compatible reg s.route fine field (inside _ hz) h) E (point s w)
  have anti := pair_antisymm (point s) (vector s) (lookup s) E (point s w) v w
    (compatible reg s.route fine field (inside _ hv) vw)
  have score : qS (point s) (vector s) (lookup s) (list s) S E (point s w) =
      lsum S (fun z => charge I.problem p q z * dot E (sub (P w) (P z))) := by
    apply lsum_congr
    intro z hz
    obtain ⟨kz,pz⟩ := (physical s fine (inside _ hz)).2.2
    rw [kz,pz,restore s hx (endpoints e).2]
  rw [sum,score] at anti
  have ex : lookup s v w = addr D M mask x := Patch.lookup_face _ _ _ _ hx _ _ e
  have ey : lookup s w v = addr D M mask y := Patch.lookup_face _ _ _ _ hy _ _ g
  have zero : dot E (sub (point s w) (point s w)) = 0 := by unfold dot sub; grind only
  rw [Phi,sigS,sigS,zero,ex,ey,recover s hx (endpoints e).2,recover s hy (endpoints g).1] at anti
  simp only [det,sub] at anti ⊢
  grind only

end
end Bridge.Forward.Fan
