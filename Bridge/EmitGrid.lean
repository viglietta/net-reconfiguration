import Bridge.EmitRat

namespace Bridge.Emit
open Complexity SingleCut ConvexUnfolding GateInit TargetRuntime.BinaryArithmetic
open SectionC.DyadicBounds SectionC.SourcePlacement SectionC.SourceReferenceGradients
open SectionE.RegisteredPairMaps
open SectionF.RegisteredListFold (encodeList)
open SectionI.Reg (ratWord mapWith_spec lenW lenW_value lenW_polyTime rangeW rangeW_polyTime)
open SectionI.Reg4 (zipW zipW_spec zipW_polyTime pairPr)
variable {n : Nat}

def unit (z : Word) := Q.div (ratWord (radius 600)) (Q.cast (center z))

theorem unit_poly : PolyTime unit :=
  Q.div_poly (const_poly _) (polyTime_comp (g:=Q.cast) Q.cast_poly center_poly)

theorem unit_spec (I : Instance n) :
    unit (NCLWord.encode I) = ratWord (Chain.unit I.problem) := by
  rw [unit,Q.cast_spec,center_spec,Q.div_spec]
  rfl

def massAt (z : Word) := Q.div (Q.mul (Q.cast (secondWord z)) (firstWord z)) (ratWord 2)

theorem massAt_poly : PolyTime massAt :=
  Q.div_poly (Q.mul_poly (polyTime_comp (g:=Q.cast) Q.cast_poly secondWord_polyTime)
    firstWord_polyTime) (const_poly _)

def targetMass := across massAt unit (ordered true)

theorem targetMass_poly : PolyTime targetMass := across_poly massAt_poly unit_poly (ordered_poly true)

theorem targetMass_spec (I : Instance n) :
    targetMass (NCLWord.encode I) =
      encodeList (((Chain.column I.problem).map (Chain.targetMass I.problem)).map ratWord) := by
  rw [targetMass,across,ordered_spec,mapWith_spec,unit_spec]
  simp only [massAt,secondWord_pair,firstWord_pair,Q.cast_spec,Q.mul_spec,Q.div_spec]
  have eq := congrArg (fun xs => xs.map (fun k : Nat =>
    ratWord ((k : Rat) * Chain.unit I.problem / 2))) (column_weights I)
  simp only [List.map_map,Function.comp_def] at eq
  rw [eq]
  simp only [List.map_map,Function.comp_def,Chain.targetMass]

def sample (x : Sample) := pairWords (ratWord x.1) (ratWord x.2)
def samples (xs : List Sample) := encodeList (xs.map sample)

def ordinate (z : Word) :=
  Q.sub (ratWord centerY) (Q.mul (Q.cast (lenW (secondWord z))) (Q.dyadic (firstWord z)))

theorem ordinate_poly : PolyTime ordinate :=
  Q.sub_poly (const_poly _) (Q.mul_poly (polyTime_comp (g:=Q.cast) Q.cast_poly
    (polyTime_comp (g:=lenW) lenW_polyTime secondWord_polyTime))
      (polyTime_comp (g:=Q.dyadic) Q.dyadic_poly firstWord_polyTime))

theorem ordinate_spec (p : Word) (i : Nat) :
    ordinate (pairWords p (ones i)) = ratWord (centerY - (i:Rat)*radius p.length) := by
  rw [ordinate,secondWord_pair,firstWord_pair,Q.cast_spec,lenW_value,ones_length,Q.dyadic_spec,
    Q.mul_spec,Q.sub_spec]

def indices (w : Word) := rangeW (size w)

theorem indices_poly : PolyTime indices := polyTime_comp (g:=rangeW) rangeW_polyTime size_poly

theorem indices_spec (xs : List Word) :
    indices (encodeList xs) = encodeList ((List.range xs.length).map ones) := by
  rw [indices,size_spec,range_spec]

def grid (w : Word) :=
  let ys := across ordinate firstWord (fun x => indices (secondWord x)) w
  zipW (pairWords ys (secondWord w))

theorem grid_poly : PolyTime grid :=
  polyTime_comp (g:=zipW) zipW_polyTime (pair_poly (across_poly ordinate_poly firstWord_polyTime
    (polyTime_comp (g:=indices) indices_poly secondWord_polyTime)) secondWord_polyTime)

theorem zipped (ks : List Rat) (y : Rat) (p : Nat) :
    ((((List.range ks.length).map (fun i : Nat => ratWord (y - (i:Rat)*radius p))).zip
      (ks.map ratWord)).map pairPr) = (Chain.grid p y ks).map sample := by
  induction ks generalizing y with
  | nil => rfl
  | cons k ks ih =>
    have eq (i : Nat) :
        y - ((i+1:Nat):Rat)*radius p = y - radius p - (i:Rat)*radius p := by
      rw [Rat.natCast_add,Rat.natCast_ofNat]
      grind
    rw [List.length_cons,List.range_succ_eq_map,List.map_cons,List.map_map,List.map_cons,
      List.zip_cons_cons,List.map_cons,Chain.grid,List.map_cons]
    simp only [Function.comp_def,eq,ih]
    rw [show y - ((0:Nat):Rat)*radius p = y by rw [Rat.natCast_ofNat]; grind]
    rfl

theorem grid_spec (p : Word) (ks : List Rat) :
    grid (pairWords p (encodeList (ks.map ratWord))) = samples (Chain.grid p.length centerY ks) := by
  simp only [grid,across,firstWord_pair,secondWord_pair,indices_spec,List.length_map,mapWith_spec,
    List.map_map,Function.comp_def,ordinate_spec,zipW_spec,zipped]
  rfl

def provisional (prec : Word → Word) (z : Word) := grid (pairWords (prec z) (targetMass z))

theorem provisional_poly {prec : Word → Word} (hp : PolyTime prec) : PolyTime (provisional prec) :=
  polyTime_comp (g:=grid) grid_poly (pair_poly hp targetMass_poly)

theorem provisional_spec (I : Instance n) (prec : Word → Word) :
    provisional prec (NCLWord.encode I) =
      samples (Chain.provisional I.problem (prec (NCLWord.encode I)).length) := by
  rw [provisional,targetMass_spec,grid_spec]
  rfl

end Bridge.Emit
