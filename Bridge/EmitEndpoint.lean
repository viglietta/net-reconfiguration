import Bridge.EmitSwitch
import Bridge.Installed

namespace Bridge.Emit
open Complexity SingleCut SingleCut.Marked ConvexUnfolding GateInit
open SectionE.RegisteredPairMaps SingleCut.Spokes
open SectionF.RegisteredListFold (encodeList)
variable {n m s : Nat} {F : CNF (Var n)}

def tag (r : Plan.Row (Var n) (Slots.Item F) s) : Word :=
  match r.index with
  | none => [false,!r.mark]
  | some (.pair l p,b) => true :: (if p = .P then b else !b) :: false :: lit l
  | some (.ordinary j,b) => true :: b :: true :: slot j.val

def retain (t : Bool) (z : Word) : Word :=
  let x := secondWord z
  let b := x.tail.headD false
  let q := pairWords (firstWord z) x.tail.tail.tail
  let v := if x.tail.tail.headD false then slotBit t q else selected t q
  if x.headD false then [!(v == b)] else [b]

theorem retain_poly (t : Bool) : PolyTime (retain t) := by
  have b := tail_poly secondWord_polyTime
  have k := tail_poly b
  have q := pair_poly firstWord_polyTime (tail_poly k)
  have v := cond_poly k
    (polyTime_comp (g:=fun z => [slotBit t z]) (slotBit_poly t) q)
    (polyTime_comp (g:=fun z => [selected t z]) (selected_poly t) q)
  refine polyTime_congr (fun z => ?_) (cond_poly secondWord_polyTime
    (bool_poly (fun x y => !(x == y)) v b) (head_poly b))
  unfold retain
  dsimp only
  cases (secondWord z).tail.tail.headD false <;> rfl

theorem retain_spec (I : Instance n) (t : Bool)
    (r : Plan.Row (Var n) (Slots.Item I.problem.cnf) s) :
    retain t (pairWords (NCLWord.encode I) (tag r)) =
      [!(r.selected (Column.choose (assignment I t)) (I.problem.switches (assignment I t)))] := by
  cases r with
  | pick z b =>
    cases z with
    | ordinary j =>
      simp only [tag,Plan.Row.index,retain,secondWord_pair,firstWord_pair,
        List.tail_cons,List.headD_cons,ite_true,slotBit_spec,Plan.Row.selected,Spokes.bit]
    | pair l p =>
      cases p <;> cases b <;> by_cases q : assignment I t l.1 = l.2 <;>
        simp [tag,Plan.Row.index,retain,selected_spec,Plan.Row.selected,Spokes.bit,
          Column.choose,Spokes.setting,q]
  | _ => simp only [tag,Plan.Row.index,retain,secondWord_pair,List.headD_cons,List.tail_cons,
      Bool.false_eq_true,ite_false,Plan.Row.selected]

noncomputable def tags (I : Instance n) (a : Installed.Rows I m) :=
  encodeList ((List.ofFn a.row).map tag)

def realBits (t : Bool) := concat (retain t) firstWord secondWord

theorem realBits_poly (t : Bool) : PolyTime (realBits t) :=
  concat_poly (retain_poly t) firstWord_polyTime secondWord_polyTime

theorem realBits_spec (I : Instance n) (t : Bool) (bits : Word) (a : Installed.Rows I m) :
    realBits t (pairWords (NCLWord.encode I) (tags I a)) =
      hinges ((Installed.model I bits a).endpoint (assignment I t)) := by
  rw [realBits,tags,concat_spec _ _ _ _ _ (secondWord_pair ..),firstWord_pair,List.flatMap_map]
  have singleton {α : Type} (f : α → Bool) (xs : List α) :
      xs.flatMap (fun x => [f x]) = xs.map f := by
    induction xs with
    | nil => rfl
    | cons a xs ih => rw [List.flatMap_cons,ih]; rfl
  simp only [retain_spec,singleton,List.map_ofFn]
  rfl

def padded (bits raw : Word) :=
  raw ++ List.replicate (((bits ++ bits ++ bits).drop raw.length).length) false

theorem padded_poly {f g : Word → Word} (hf : PolyTime f) (hg : PolyTime g) :
    PolyTime (fun z => padded (f z) (g z)) :=
  cat_poly hg (repeat_poly false (drop_poly (cat_poly (cat_poly hf hf) hf) hg))

theorem padded_spec (bits : Word) (a : Masks.Mask m) (bound : m ≤ Wire.Width bits) :
    padded bits (hinges a) = Binary.endpoint bits a := by
  rw [Binary.endpoint,Wire.packed bound]
  unfold padded
  rw [List.length_drop,List.length_append,List.length_append,
    show bits.length+bits.length+bits.length = Wire.Width bits by unfold Wire.Width; omega]
  rfl

def assemble (mesh info : Word → Word) (z : Word) : Word :=
  let frame := pairWords z (info z)
  Binary.encode (mesh z) (padded (mesh z) (realBits false frame))
    (padded (mesh z) (realBits true frame))

theorem assemble_poly {mesh info : Word → Word} (hm : PolyTime mesh) (hi : PolyTime info) :
    PolyTime (assemble mesh info) := by
  have input := pair_poly polyTime_id hi
  exact Binary.assemble _ _ _ hm
    (padded_poly hm (polyTime_comp (g:=realBits false) (realBits_poly false) input))
    (padded_poly hm (polyTime_comp (g:=realBits true) (realBits_poly true) input))

theorem assemble_spec (mesh info : Word → Word) (I : Instance n) (bits : Word)
    (a : Installed.Rows I m) (hm : mesh (NCLWord.encode I) = bits)
    (hi : info (NCLWord.encode I) = tags I a) (bound : m ≤ Wire.Width bits) :
    assemble mesh info (NCLWord.encode I) = Installed.pair I bits a := by
  simp only [assemble,hm,hi,realBits_spec I _ bits a,padded_spec bits _ bound]
  rfl

end Bridge.Emit
