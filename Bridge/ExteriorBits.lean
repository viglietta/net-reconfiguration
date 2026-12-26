import Bridge.RowRoute
import Bridge.ExteriorFrame

namespace Bridge.ExteriorRoute
open ConvexUnfolding MaskAdapter ExteriorFrame Regions
set_option maxRecDepth 15000
set_option maxHeartbeats 1200000

variable {M : Mesh} {flags : List Bool} (p : Join M flags)

def labels := (List.range 2697).map p.edge

theorem permutation : (RowRoute.outer (frame p)).Perm (labels p) := by
  simpa only [RowRoute.outer,frame,labels,List.append_assoc] using covered p.face p.edge

theorem unique : (labels p).Nodup :=
  (List.nodup_append.mp (p.partition.symm.nodup List.nodup_range)).2.1

theorem outer (i : Nat) (hi : i < 2697) :
    p.edge i ∈ RowRoute.outer (frame p) :=
  (permutation p).symm.subset (List.mem_map.mpr ⟨i,List.mem_range.mpr hi,rfl⟩)

theorem bound (i : Nat) (hi : i < 2697) : p.edge i < M.edges.length :=
  (RowRoute.external (frame p) (outer p i hi)).1

private theorem index_map (n : Nat) (f : Nat → Nat) (h : ((List.range n).map f).Nodup)
    (i : Nat) (hi : i < n) : ((List.range n).map f).idxOf (f i) = i := by
  have eq := List.Nodup.idxOf_getElem h i (by simpa using hi)
  rw [List.getElem_map,List.getElem_range] at eq
  exact eq

def cuts (w : List Bool) (e : Fin M.edges.length) : Bool :=
  !(w.getD ((labels p).idxOf e.val) false)

theorem read (w : List Bool) (i : Nat) (hi : i < 2697) :
    (hinges (cuts p w)).getD (p.edge i) false = w.getD i false := by
  let e : Fin M.edges.length := ⟨p.edge i,bound p i hi⟩
  change (hinges (cuts p w)).getD e.val false = _
  rw [List.getD_eq_getElem?_getD,hingeAt]
  change (!(!(w.getD ((labels p).idxOf (p.edge i)) false))) = _
  rw [Bool.not_not,labels,index_map _ _ (unique p) i hi]

theorem present (w : List Bool) (i : Nat) (hi : i < 2697) (bit : w.getD i false = true) :
    p.edge i ∈ RowRoute.retained (frame p) (cuts p w) :=
  List.mem_filter.mpr ⟨outer p i hi,(read p w i hi).trans bit⟩

private theorem count_range (w : List Bool) :
    (live w (List.range w.length)).length = w.count true := by
  have fill : (List.range w.length).map (fun i => w.getD i false) = w := by
    apply List.ext_getElem (by simp)
    intro i _ hi
    simp [List.getD_eq_getElem?_getD,List.getElem?_eq_getElem hi]
  rw [List.count_eq_length_filter]
  conv => rhs; arg 1; arg 2; rw [← fill]
  rw [List.filter_map,List.length_map]
  simp [Function.comp_def,live]

theorem count (w : List Bool) (len : w.length = 2697) :
    (RowRoute.retained (frame p) (cuts p w)).length = w.count true := by
  let f : Nat → Bool := fun j => (hinges (cuts p w)).getD j false
  rw [RowRoute.retained,live,((permutation p).filter f).length_eq,
    labels,List.filter_map,List.length_map,← count_range,len]
  exact congrArg List.length (List.filter_congr (fun i hi => read p w i (List.mem_range.mp hi)))

theorem read_word (w : List Bool) {n : Nat} (I : SingleCut.Instance n)
    (shape : flags = Sequence.flags I.problem)
    (seats : SingleCut.Column.Seats (Sum (Fin n) Bool))
    (switches : SingleCut.Column.Switches (SingleCut.Slots.Item I.problem.cnf))
    (i : Nat) (hi : i < 2697) :
    (RowConnectivity.word (frame p) (cuts p w) I shape seats switches).getD
        (p.edge i) false = w.getD i false :=
  (RowRoute.fixed (frame p) (cuts p w) I shape seats switches (outer p i hi)).trans
    (read p w i hi)

end Bridge.ExteriorRoute
