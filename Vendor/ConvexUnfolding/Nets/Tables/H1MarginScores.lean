module

public import ConvexUnfolding.Nets.Tables.H1CurvatureData

/-!
Copyright (c) 2026 Robert D. Barish. Released under Apache-2.0.

Integer support bounds for the nominal H1 edge and hub scores. The metric
entries are certified against the three macro corners for every guard.
-/

@[expose] public section
namespace ConvexUnfolding.SectionJ.Registered

open ConvexUnfolding.SectionI.H1Cert (guardSpec edgeTags hubTags)
open ConvexUnfolding.SectionH.FixedSupport

/-- Entries of the footprint Gram matrix divided by the absolute determinant,
represented over a positive common denominator. -/
structure H1Gram where
  xx : Int
  xy : Int
  yy : Int
  den : Int
  deriving Inhabited

def h1Grams : List H1Gram := [
  ⟨1, 0, 1, 1⟩,
  ⟨858099707516326214372737599885174154740928059292128128502751720681201644709146577482006454435535751163035231266509419046220498480156222502727309852487450625, 645561853865380328750242101140751404809792874107901278087077730517532568103037612075295719510833942638787037556348289025, 858099707516326214372737599885174153449804351561367471002267518399698836060893422706524060194373658568761058125480633769366551447484860033345586908339634177, 858099707516326214372737599885174154095366205426747799752509619540450239899353703374105176348458020645502663163471806970924778969322279863940272296139161600⟩,
  ⟨883423532389192164791648750371459259242969944222725351964610160926654465, 1329227995784915872903807060280344577, 883423532389192164791648750371459259242969944222725351964610160926654465, 883423532389192164791648750371459259242969944222725351964610160926654464⟩,
  ⟨883423532389192164791648750371459260572197940007641224868417221206999042, 664613997892457936451903530140172289, 883423532389192164791648750371459259242969944222725351964610160926654465, 883423532389192164791648750371459259907583942115183288416513691066826753⟩,
  ⟨883423532389192164791648750371459259242969944222725351964610160926654465, 664613997892457936451903530140172289, 883423532389192164791648750371459260572197940007641224868417221206999042, 883423532389192164791648750371459259907583942115183288416513691066826753⟩,
  ⟨1766847064778384329583297500742918515827483896875618958121606201292619777, 1329227995784915872903807060280344577, 1766847064778384329583297500742918518485939888445450703929220321853308929, 1766847064778384329583297500742918517156711892660534831025413261572964352⟩,
  ⟨1766847064778384329583297500742918518485939888445450703929220321853308929, -1329227995784915872903807060280344577, 1766847064778384329583297500742918515827483896875618958121606201292619777, 1766847064778384329583297500742918517156711892660534831025413261572964352⟩]

def h1GramIds : List Nat := [0, 0, 1, 1, 0, 2, 3, 0, 4, 5, 6, 1, 1]

def h1GramAt (j : Nat) : H1Gram := h1Grams.getD (h1GramIds.getD j 0) default

/-- The literal two column vectors of the embedding before the common XY
denominator is divided out. This denominator cancels from the normalized Gram matrix. -/
def h1GramCheck (j : Nat) : Bool :=
  let g := guardSpec j
  let a := h1FixedRecord g.corners.1
  let b := h1FixedRecord g.corners.2.1
  let c := h1FixedRecord g.corners.2.2
  let ux := b.x.val - a.x.val
  let uy := b.y.val - a.y.val
  let vx := c.x.val - a.x.val
  let vy := c.y.val - a.y.val
  let d : Int := (ux*vy - uy*vx).natAbs
  let m := h1GramAt j
  decide (0 < d) && decide (0 < m.den) &&
    (m.den * (ux*ux + uy*uy) == m.xx*d) &&
    (m.den * (ux*vx + uy*vy) == m.xy*d) &&
    (m.den * (vx*vx + vy*vy) == m.yy*d)

set_option maxRecDepth 20000 in
theorem h1GramChecks : (List.range 13).all h1GramCheck = true := by decide +kernel

/-- Negative of the hub score, or the positive edge score. Both obligations
therefore require a strictly negative *upper* bound. The sign of an edge row
is +1. A sector-1 hub has sign -1 and a sector-2 hub has sign +1. -/
def h1DotNumerator (m : H1Gram) (x y z : Nat) (sgn : Int) : Int :=
  let p := h1TemplateRow x
  let q := h1TemplateRow y
  let r := h1TemplateRow z
  let ex := q.1-p.1
  let ey := q.2.1-p.2.1
  let dx := p.1-r.1
  let dy := p.2.1-r.2.1
  sgn * ((m.xx*ex+m.xy*ey)*dx + (m.xy*ex+m.yy*ey)*dy)

/-- Upper bound in the common units of the score numerator. Multiplication
by a negative projection takes the lower curvature endpoint. -/
def h1ContributionCap (v n : Int) : Int :=
  if 0 < v then v * (n+1) else v*n

/-- An unspecified vertex may be present or absent. For an upper bound choose
the larger contribution. At the origin the projection vanishes identically. -/
def h1SupportCap (origin inside outside z : Nat) (cap : Int) : Int :=
  if z == origin || outside.testBit z then 0
  else if inside.testBit z then cap
  else max 0 cap

def h1RowCap (m : H1Gram) (x y inside outside : Nat) (sgn : Int) : Int :=
  ((List.range' 3 68).map (fun z =>
    h1SupportCap x inside outside z
      (h1ContributionCap (h1DotNumerator m x y z sgn) (h1CurvNumerator z)))).sum

/-- In the integer units used here a physical unit is
`m.den * 2^(168+168+1024)`, after normalizing out the common squared relief.
Consequently a reserve of `2^(-435)` has numerator `m.den * 2^925`. -/
def h1RowPass (m : H1Gram) (x y inside outside : Nat) (sgn : Int) : Bool :=
  decide (h1RowCap m x y inside outside sgn < -(m.den * 2^925))

def h1EdgePass (t : Nat × Nat × Nat × Nat) : Bool :=
  h1Grams.all (fun m => h1RowPass m t.1 t.2.1 t.2.2.1 t.2.2.2 1)

def h1HubPass (t : Nat × Nat × Nat) : Bool :=
  h1Grams.all (fun m =>
    let sgn : Int := if t.1 == 1 then -1 else 1
    h1RowPass m 3 4 t.2.1 t.2.2 sgn && h1RowPass m 3 14 t.2.1 t.2.2 sgn)

end ConvexUnfolding.SectionJ.Registered
