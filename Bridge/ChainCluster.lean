import Bridge.ChainDeterminants

namespace Bridge.Chain.Cuts
open ConvexUnfolding MaskAdapter TriangleSemantics PlaneRigidity
open RationalTreeDevelopment SectionI SectionI.Fib SectionI.Fib.Hol SectionI.Fib.CT
open SectionI.H1Cert SectionC.DyadicBounds
open Patch ColumnFaces SingleCut RootCut

noncomputable section
set_option maxHeartbeats 300000
variable {ι : Type} {d : Problem ι} {m : Nat} {D : BinaryTarget.Data} {M : Mesh}
    {p q L : Nat} {mask : List Bool} {H : Nat → Rat}
    {X Lay : Nat → Triangle Rat} {V : Nat → Fin 3 → Point Rat} {s B : Rat}
    {external : Nat → List Nat} {fallback : Nat → Nat → Nat}
    {outer : List Nat} {c y : Nat}

def Glue (u : Nat → Nat → Point Rat) (ℓ : Nat → Nat → Nat) (a b : Nat) :=
  u (ℓ a b) a = u (ℓ b a) a ∧ u (ℓ a b) b = u (ℓ b a) b

structure Rim (d : Problem ι) (pos : Nat → Point Rat) (u : Nat → Nat → Point Rat)
    (ℓ : Nat → Nat → Nat) (nb : Nat → List Nat) (outer : List Nat) (c y : Nat) : Prop where
  root : c ∈ outer
  end_off : y ∉ outer
  end_adj : y ∈ nb c
  simple : outer.Nodup
  outside : ∀ v ∈ outer, v = c ∨ 3+Padded.count d ≤ v
  ordered : ∀ v ∈ outer, (nb v).Nodup ∧ Cyclic ℓ v (nb v)
  symmetric : ∀ v ∈ outer, ∀ w ∈ outer, w ∈ nb v → v ∈ nb w
  mixed : ∀ v ∈ outer, ∀ w, Here d w → (w ∈ nb v ↔ v ∈ nb w)
  free : ∀ v ∈ outer, ∀ w ∈ nb v, ¬ Here d w → w ∉ outer → ¬ (v = c ∧ w = y) → Glue u ℓ v w
  internal : ∀ v ∈ outer, ∀ w ∈ nb v, w ∈ outer → EdgeCompat pos u ℓ v w

private theorem flip {P : Nat → Point Rat} {U : Nat → Nat → Point Rat}
    {ℓ : Nat → Nat → Nat} {a b : Nat} (h : EdgeCompat P U ℓ a b) :
    EdgeCompat P U ℓ b a := by
  obtain ⟨x,y⟩ := h
  constructor
  · unfold sq dot sub at x ⊢; grind only
  · unfold dot sub at y ⊢; grind only

private theorem circular (reg : RegisteredPatch.Body D M (Sequence.flags d) id)
    (route : RouteValid M mask (traversal M mask)) (fine : Precision d p q L)
    {t : Table} (a : Local d D M mask p q t) {v} (hv : Here d v) :
    (ns d p q t v).Nodup ∧ Cyclic (lf d D M mask t) v (ns d p q t v) := by
  obtain ⟨z,mem,rfl⟩ := hv
  have out := read_all (labs D M mask) t.fallback d t.outside (Registered.distinct reg route)
    fine t.external (vel D M mask t) (from_tree reg route a) z mem
  exact ⟨out.1,out.2.1⟩

theorem cluster (reg : RegisteredPatch.Body D M (Sequence.flags d) id)
    (route : RouteValid M mask (traversal M mask)) (fine : Precision d p q L)
    (locked : (frameOf reg).Locked mask)
    (frame : InFrame d D M mask p q H X Lay V s B)
    (rows : Padded.Labels d m) (test : Masks.Mask m → Bool)
    (hc : c < 3)
    (rim : let t := table d H V external fallback
      Rim d (Holonomy.pos (points d p q H)) (vel D M mask t) (lf d D M mask t)
        (ns d p q t) outer c (fixed d y)) :
    let t := table d H V external fallback
    let S := outer ++ branch reg rows test mask c
    let nb := ns d p q t
    let ℓ := lf d D M mask t
    let u := vel D M mask t
    S.Nodup ∧ (∀ z ∈ S, (nb z).Nodup) ∧ (∀ z ∈ S, Cyclic ℓ z (nb z)) ∧
      (∀ z ∈ S, ∀ w ∈ S, w ∈ nb z → z ∈ nb w) ∧ c ∈ S ∧ fixed d y ∉ S ∧ fixed d y ∈ nb c ∧
      (∀ z ∈ S, ∀ w ∈ nb z, w ∉ S → ¬(z = c ∧ w = fixed d y) → Glue u ℓ z w) ∧
      (∀ z ∈ S, ∀ w ∈ nb z, w ∈ S → EdgeCompat (Holonomy.pos (points d p q H)) u ℓ z w) := by
  intro t S nb ℓ u
  let inner := branch reg rows test mask c
  have here {v} (hv : v ∈ inner) : Here d v := ((branch_mem reg rows test _ _ _).mp hv).1
  have outside {v} (hv : v ∈ outer) : ¬ Here d v := by
    rw [here_iff]
    have := rim.outside _ hv
    omega
  have cyclic (v : Nat) (hv : v ∈ S) : (nb v).Nodup ∧ Cyclic ℓ v (nb v) := by
    rcases List.mem_append.mp hv with h|h
    · exact rim.ordered v h
    exact circular (t:=t) reg route fine (frame.strain external fallback) (here h)
  refine ⟨List.nodup_append.mpr ⟨rim.simple,branch_simple reg rows test mask c,?_⟩,
    fun v h => (cyclic v h).1,fun v h => (cyclic v h).2,?_,
    List.mem_append_left _ rim.root,?_,rim.end_adj,?_,?_⟩
  · rintro v h w hw rfl
    exact outside h (here hw)
  · intro v hv w hw side
    rcases List.mem_append.mp hv with a|a <;> rcases List.mem_append.mp hw with b|b
    · exact rim.symmetric _ a _ b side
    · exact (rim.mixed _ a _ (here b)).mp side
    · exact (rim.mixed _ b _ (here a)).mpr side
    · exact reciprocal (t:=t) fine (here a) (here b) side
  · intro hit
    exact (List.mem_append.mp hit).elim rim.end_off (fun h => fixed_outside d y (here h))
  · intro v hv w side off diff
    have no : w ∉ outer := fun hw => off (List.mem_append_left _ hw)
    have no' : w ∉ inner := fun hw => off (List.mem_append_right _ hw)
    rcases List.mem_append.mp hv with a|a
    · by_cases h : Here d w
      · have rev := (rim.mixed _ a _ h).mp side
        obtain ⟨ne,f,hf,g,hg,diff',b,b',_⟩ := link (t:=t) fine h rev
        obtain ⟨x,y₁⟩ := endpoints b
        obtain ⟨y₂,x'⟩ := endpoints b'
        have upper := (coherent _).below f ((face_iff _ _).mp hf) v y₁
        rw [Column.size] at upper
        have root : v = c := by have := rim.outside _ a; have := Sequence.flags_count d; omega
        have kept : reg.full.kept mask w v := by
          apply Classical.byContradiction
          intro cut
          have edge : forest reg mask w v :=
            ⟨⟨ne,f,g,(face_iff _ _).mp hf,(face_iff _ _).mp hg,diff',x,y₁,x',y₂⟩,cut⟩
          rw [root] at edge
          exact no' ((branch_mem reg rows test _ _ _).mpr ⟨h,.single edge⟩)
        obtain ⟨first,second⟩ := route_glued (fallback:=fallback) (external:=external)
          reg route frame fine h rev kept
        exact ⟨second.symm,first.symm⟩
      exact rim.free _ a _ side h no diff
    · have kept := kept_at_boundary (t:=t) reg rows test fine a side no'
        (fun eq => no (eq.symm ▸ rim.root)) hc locked
      exact route_glued (fallback:=fallback) (external:=external) reg route frame fine (here a) side kept
  · intro v hv w side hw
    rcases List.mem_append.mp hv with a|a
    · rcases List.mem_append.mp hw with b|b
      · exact rim.internal _ a _ side b
      · exact flip (compatible reg route fine (frame.strain external fallback) (here b)
          ((rim.mixed _ a _ (here b)).mp side))
    · exact compatible reg route fine (frame.strain external fallback) (here a) side

end
end Bridge.Chain.Cuts
