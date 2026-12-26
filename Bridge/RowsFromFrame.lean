import Bridge.RowIncidence
import Bridge.Installed

namespace Bridge.RowsFromFrame
open SingleCut Spokes Plan RowSchedule FlagEdges
open ConvexUnfolding.MaskAdapter (Mesh)
noncomputable section
variable {ι : Type} (d : Problem ι) {M : Mesh} (F : Frame M)
    (outside : Fin M.edges.length → Bool)

def classify (e : Fin M.edges.length) : Entry d :=
  if e.val ∈ F.patch.edges then
    ((rows d).find? (fun r => key d r == endpoints F e.val)).getD (.outside false)
  else .outside (outside e)

theorem exterior {e : Fin M.edges.length} (h : e.val ∉ F.patch.edges) :
    classify d F outside e = .outside (outside e) := by
  simp [classify,h]

private theorem inject_keys {X Y : Type} (f : X → Y) {xs : List X}
    (good : (xs.map f).Nodup) {a b : X} (ha : a ∈ xs) (hb : b ∈ xs) (eq : f a = f b) :
    a = b := by
  induction xs with
  | nil => contradiction
  | cons x xs ih =>
    obtain ⟨fresh,nd⟩ := List.nodup_cons.mp good
    rcases List.mem_cons.mp ha with rfl|ha' <;> rcases List.mem_cons.mp hb with rfl|hb'
    · rfl
    · exact False.elim (fresh (List.mem_map.mpr ⟨_,hb',eq.symm⟩))
    · exact False.elim (fresh (List.mem_map.mpr ⟨_,ha',eq⟩))
    · exact ih nd ha' hb'

variable (shape : F.flags = Sequence.flags d)

include shape in
theorem permutation : (F.patch.edges.map (endpoints F)).Perm ((rows d).map (key d)) := by
  rw [keys,← shape]
  exact FlagEdges.permutation F

include shape in
theorem internal {e : Fin M.edges.length} (mem : e.val ∈ F.patch.edges) :
    classify d F outside e ∈ rows d ∧
      key d (classify d F outside e) = endpoints F e.val := by
  have matchKey := (permutation d F shape).subset (List.mem_map_of_mem mem)
  obtain ⟨r,hr,eq⟩ := List.mem_map.mp matchKey
  have hit : ((rows d).find? (fun a => key d a == endpoints F e.val)).isSome = true :=
    List.find?_isSome.mpr ⟨r,hr,beq_iff_eq.mpr eq⟩
  obtain ⟨a,p⟩ := Option.isSome_iff_exists.mp hit
  have right := List.find?_some p
  simp only [classify,ite_eq_left mem,p,Option.getD_some]
  exact ⟨List.mem_of_find?_eq_some p,eq_of_beq right⟩

include shape in
theorem placed {r : Entry d} (h : r ∈ rows d) :
    ∃ e : Fin M.edges.length, e.val ∈ F.patch.edges ∧ classify d F outside e = r := by
  have matchKey := (permutation d F shape).symm.subset (List.mem_map_of_mem h)
  obtain ⟨x,inside,eq⟩ := List.mem_map.mp matchKey
  let e : Fin M.edges.length := ⟨x,F.label (F.patch_sub.subset inside)⟩
  obtain ⟨sched,keyEq⟩ := internal d F outside shape (e := e) inside
  exact ⟨e,inside,inject_keys _ (unique_keys d) sched h (keyEq.trans eq)⟩

include shape in
theorem unique {e f : Fin M.edges.length}
    (good : (classify d F outside e).inside) (eq : classify d F outside e = classify d F outside f) :
    e = f := by
  have he : e.val ∈ F.patch.edges := by
    apply Classical.byContradiction
    intro h
    rw [exterior d F outside h] at good
    exact good
  have hf : f.val ∈ F.patch.edges := by
    apply Classical.byContradiction
    intro h
    rw [eq,exterior d F outside h] at good
    exact good
  have first := (internal d F outside shape he).2
  have last := (internal d F outside shape hf).2
  rw [eq] at first
  exact Fin.ext (FlagEdges.unique F he hf (first.symm.trans last))

include shape in
theorem once [DecidableEq ι] (z : Site ι (Slots.Item d.cnf)) (b : Bool) :
    (List.ofFn (classify d F outside)).countP (fun r => r.hit z b) = 1 := by
  obtain ⟨i,_,eq⟩ := placed d F outside shape (pick d z b)
  have single (j : Fin M.edges.length) : (classify d F outside j).hit z b = true ↔ j = i := by
    rw [Row.hit_iff]
    constructor
    · intro yes
      apply unique d F outside shape _ (yes.trans eq.symm)
      rw [yes]
      trivial
    · rintro rfl
      exact eq
  have list : List.ofFn (classify d F outside) =
      (List.finRange _).map (classify d F outside) := by
    apply List.ext_getElem <;> simp
  rw [list,List.countP_map,List.countP_eq_length_filter]
  have nd := (List.nodup_finRange M.edges.length).filter
    ((fun r : Entry d => r.hit z b) ∘ classify d F outside)
  have perm := (List.perm_ext_iff_of_nodup nd (show [i].Nodup by simp)).mpr
    (fun j => by simp [single])
  exact perm.length_eq

include shape in
theorem start : Row.start ∈ List.ofFn (classify d F outside) := by
  obtain ⟨e,_,h⟩ := placed d F outside shape (r := .start) (List.mem_cons_self ..)
  exact List.mem_ofFn.mpr ⟨_,h⟩

variable {n : Nat} (I : Instance n)
def generate (shape : F.flags = Sequence.flags I.problem) :
    Installed.Rows I M.edges.length where
  row := classify I.problem F outside
  start := start I.problem F outside shape
  once := once I.problem F outside shape

theorem atEdges (shape : F.flags = Sequence.flags I.problem) :
    Sequence.AtEdges I.problem (Installed.table I (generate F outside I shape)) F := by
  intro e
  let r := classify I.problem F outside e
  by_cases mem : e.val ∈ F.patch.edges
  · have keyEq : key I.problem r = endpoints F e.val :=
      (internal I.problem F outside shape mem).2
    by_cases inside : r.inside
    · rw [key_inside _ inside] at keyEq
      exact Or.inl ⟨inside,mem,pair_iff.mpr keyEq.symm⟩
    · rw [key_outside _ inside] at keyEq
      have eq : Hinge.Pair (F.index.left e.val) (F.index.right e.val) 2 3 :=
        pair_iff.mpr (keyEq.symm.trans (sorted_eq (by decide)).symm)
      exact Or.inr ⟨inside,Or.inr (eq.elim (fun p => Or.inl p.1) (fun p => Or.inr p.2))⟩
  · have h : ¬ r.inside := by
      unfold r
      rw [exterior _ _ _ mem]
      exact fun p => p
    exact Or.inr ⟨h,Or.inl mem⟩

end
end Bridge.RowsFromFrame
