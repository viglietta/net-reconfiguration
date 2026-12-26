import Bridge.ChainFanFixed

namespace Bridge.Chain.Cuts.FanPath
open ConvexUnfolding MaskAdapter SectionI SectionI.Fib SectionI.Fib.Hol
open Patch ColumnFaces SingleCut

noncomputable section
set_option maxHeartbeats 600000
variable {ι : Type} {d : Problem ι} {x y z w c p q L : Nat} {D : BinaryTarget.Data} {M : Mesh}
    {mask : List Bool} {H : Nat → Rat} {V : Nat → Fin 3 → TriangleSemantics.Point Rat}

def fixedOnly (c : Nat) := start c :: finish c :: back c
def outerNb (x : Nat) := if x < 3 then fixedOnly x else DF.nbF x
def links (d : Problem ι) (i : Nat) :=
  if i < 3 then rootList d i else (DF.nbF (unfix d i)).map (fixed d)
def node (c x : Nat) := x = c ∨ (10 ≤ x ∧ x < 217)

theorem fixed_injective (d : Problem ι) {x y : Nat} (h : fixed d x = fixed d y) : x = y :=
  (unfix_fixed d x).symm.trans ((congrArg (unfix d) h).trans (unfix_fixed d y))

theorem fixed_mem (d : Problem ι) (x : Nat) (l : List Nat) :
    fixed d x ∈ l.map (fixed d) ↔ x ∈ l := by
  constructor
  · intro h
    obtain ⟨i,hi,e⟩ := List.mem_map.mp h
    exact fixed_injective d e ▸ hi
  · exact List.mem_map_of_mem

theorem fixed_nodup (d : Problem ι) {l : List Nat} (nd : l.Nodup) : (l.map (fixed d)).Nodup := by
  induction l with
  | nil => simp
  | cons i l ih =>
    rw [List.map_cons,List.nodup_cons,fixed_mem]
    exact ⟨(List.nodup_cons.mp nd).1,ih (List.nodup_cons.mp nd).2⟩

theorem above (hc : c < 3) : (fixedOnly c).Nodup ∧ c ∉ fixedOnly c ∧
    (∀ z ∈ fixedOnly c, z < 217) ∧
    (∀ z ∈ ST.nbR 1 c, z = 285 ∨ z ∈ fixedOnly c) := by
  let ok (i : Nat) := decide ((fixedOnly i).Nodup ∧ i ∉ fixedOnly i) &&
    (fixedOnly i).all (fun v => decide (v < 217)) &&
    (ST.nbR 1 i).all (fun v => decide (v = 285 ∨ v ∈ fixedOnly i))
  have h : ok c = true := by
    have cs : c = 0 ∨ c = 1 ∨ c = 2 := by omega
    rcases cs with rfl|rfl|rfl <;> unfold ok <;> decide +kernel
  simp only [ok,Bool.and_eq_true,List.all_eq_true,decide_eq_true_eq] at h
  exact ⟨h.1.1.1,h.1.1.2,h.1.2,h.2⟩

theorem root_perm (d : Problem ι) (hc : c < 3) :
    (rootList d c).Perm ((source (Sequence.flags d) c) ++ (fixedOnly c).map (fixed d)) := by
  rw [rootList,fixedOnly,List.map_cons,List.map_cons,
    fixed_small d (ends hc).1,fixed_small d (ends hc).2.1]
  exact List.perm_middle.symm

theorem root_simple (d : Problem ι) (hc : c < 3) : (rootList d c).Nodup := by
  apply (root_perm d hc).symm.nodup
  refine List.nodup_append.mpr ⟨(source_simple _ _).1,fixed_nodup d (above hc).1,?_⟩
  rintro a ha b hb rfl
  obtain ⟨i,_,rfl⟩ := List.mem_map.mp hb
  exact fixed_outside d i (subset d hc ha)

theorem symmetric (hc : c < 3) (hx : node c x) (hy : node c y)
    (e : y ∈ outerNb x) : x ∈ outerNb y := by
  rcases hx with rfl|⟨a,b⟩ <;> rcases hy with rfl|⟨u,v⟩
  · exact e
  · rw [outerNb,ite_eq_left hc,fixedOnly] at e
    rw [outerNb,ite_eq_right (by omega : ¬ y < 3)]
    have off := ends hc
    exact (back_data hc).2.2.2 y ((List.mem_cons.mp ((List.mem_cons.mp e).resolve_left
      (by omega))).resolve_left (by omega)) u
  · rw [outerNb,ite_eq_right (by omega : ¬ x < 3)] at e
    rw [outerNb,ite_eq_left hc]
    exact ((above hc).2.2.2 _ (ST.fixed_to_root 1 x _ a b e hc)).resolve_left (by omega)
  · rw [outerNb,ite_eq_right (by omega : ¬ x < 3)] at e
    rw [outerNb,ite_eq_right (by omega : ¬ y < 3)]
    exact (DF.fixed_disk x a b).2.2.2.1 y e u v

variable (reg : RegisteredPatch.Body D M (Sequence.flags d) id)
abbrev fan (mask : List Bool) (H : Nat → Rat) (V : Nat → Fin 3 → TriangleSemantics.Point Rat) :=
  data reg mask H V (links d)

theorem neighbors (i : Nat) :
    ns d p q (fan reg mask H V) (fixed d i) =
      if i < 3 then rootList d i else (DF.nbF i).map (fixed d) := by
  rw [outside_neighbors (fixed_outside d i)]
  change links d (fixed d i) = _
  rw [links,unfix_fixed]
  by_cases low : i < 3
  · rw [fixed_small d low]
  · have off : ¬ fixed d i < 3 := by rw [fixed_value,ite_eq_right low]; omega
    rw [ite_eq_right low,ite_eq_right off]

theorem same (x y : Nat) :
    fixed d y ∈ ns d p q (fan reg mask H V) (fixed d x) ↔ y ∈ outerNb x := by
  rw [neighbors,outerNb]
  split
  · next h =>
    rw [(root_perm d h).mem_iff,List.mem_append,fixed_mem]
    exact or_iff_right (fun m => fixed_outside d y (subset d h m))
  · exact fixed_mem _ _ _

theorem mixed (fine : Precision d p q L) (hc : c < 3) (hx : node c x) (hw : Here d w) :
    w ∈ ns d p q (fan reg mask H V) (fixed d x) ↔
    fixed d x ∈ ns d p q (fan reg mask H V) w := by
  rw [neighbors]
  rcases hx with rfl|⟨a,b⟩
  · rw [ite_eq_left hc,(root_perm d hc).mem_iff,List.mem_append,fixed_small d hc]
    have off : w ∉ (fixedOnly x).map (fixed d) := by
      intro h
      obtain ⟨v,_,rfl⟩ := List.mem_map.mp h
      exact fixed_outside d _ hw
    rw [or_iff_left off]
    exact matches_source fine hc hw
  · rw [ite_eq_right (by omega : ¬ x < 3)]
    constructor
    · intro h
      obtain ⟨v,_,rfl⟩ := List.mem_map.mp h
      exact False.elim (fixed_outside d _ hw)
    · intro h
      obtain ⟨_,f,hf,_,_,_,e,_⟩ := link fine hw h
      have q := (coherent _).below _ ((face_iff _ _).mp hf) _ (endpoints e).2
      rw [Column.size,fixed_value,ite_eq_right (by omega : ¬ x < 3)] at q
      have := Sequence.flags_count d
      omega

end
end Bridge.Chain.Cuts.FanPath
