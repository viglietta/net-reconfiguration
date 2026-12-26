import Bridge.EmitGridMargin
import ConvexUnfolding.Nets.TheoremT.MixedPairRecords

private def sourceAttribution : String :=
  "Copyright (c) 2026 Robert D. Barish. Apache-2.0. Modified for single-cut exchanges. See LICENSE-Barish."

namespace Bridge.Forward.Mixed
open ConvexUnfolding MaskAdapter MaskPermutation TriangleSemantics PlaneRigidity
open RationalTreeDevelopment SectionI SectionI.Fib SectionI.Ext SectionI.TheoremT SectionI.PropW
open SectionC.DyadicBounds SectionC.SourcePlacement SectionK.ExteriorGrid SectionK.MixedFaces
open SectionH.CountingExterior.ExteriorMesh SectionJ.Registered SectionJ.TheoremT.SourcePhase
open SingleCut Chain.Cuts
noncomputable section
set_option maxHeartbeats 700000
set_option maxRecDepth 16000

def limit (v : Nat) : Point Rat :=
  if v = 0 then (0,0) else if v = 1 then (1,0)
  else if v = 2 then (1/2,rootY) else (1/2,centerY)

def sample (a : Nat) (r : Fin 3) := limit (at3 (shape a) r.val)
def succ (r : Fin 3) : Fin 3 := ⟨(r.val+1)%3,Nat.mod_lt _ (by decide)⟩

theorem at_limit (v : Nat) : point (site v) 1 1 = limit v := by
  obtain ⟨a,b,c,d,e,g⟩ := site_points 1 1
  have eq : centerY-centerY/1000000+(centerY/1000000)*1 = centerY := by grind only
  rw [eq] at e g
  rcases v with _|_|_|_|_|_
  · exact a
  · exact b
  · exact c
  · exact d
  · exact e
  · exact g

theorem grid_limit (v : Nat) : Grid baseDen (limit v) := by
  apply checked_grid
  unfold limit
  split <;> first | decide +kernel | split <;> first | decide +kernel | split <;> decide +kernel

theorem grid_ideal (j : Nat) (hj : j < 1797) (r : Fin 3) :
    Grid baseDen (corner (ideal j) r) := by
  simpa only [baseDen,Rat.natCast_ofNat,Rat.mul_comm latticeDen] using
    grid_scale 3125 (ideal_grid j hj r)

theorem inside_limit (a : Nat) (ha : a < 5) (r s : Fin 3) :
    0 ≤ orient (sample a r) (sample a (succ r)) (sample a s) := by
  have h : ∀ a : Fin 5, ∀ r s : Fin 3,
      0 ≤ orient (sample a.val r) (sample a.val (succ r)) (sample a.val s) := by
    decide +kernel
  exact h ⟨a,ha⟩ r s

theorem edge_limit (a : Nat) (ha : a < 5) (r s : Fin 3) :
    n1 (sub (sample a r) (sample a s)) ≤ 16 := by
  have h : ∀ a : Fin 5, ∀ r s : Fin 3, n1 (sub (sample a.val r) (sample a.val s)) ≤ 16 := by
    decide +kernel
  exact h ⟨a,ha⟩ r s

abbrev Row := Fin 3 → Point Rat

def Strict (A B : Row) :=
  ∃ r, ∀ s, orient (A r) (A (succ r)) (B s) < 0

private theorem row_strict (A B : Row) (a b : Nat → SectionK.MixedFaces.Column)
    (ha : ∀ r, A r = point (a r.val) 1 1) (hb : ∀ r, B r = point (b r.val) 1 1)
    (code : Nat) (check : edgeCheck code a b = true) : Strict A B := by
  let r : Fin 3 := ⟨code%3,Nat.mod_lt _ (by decide)⟩
  refine ⟨r,fun s => ?_⟩
  have mem : s.val ∈ [0,1,2] := by rcases fin3_cases s with rfl|rfl|rfl <;> decide
  have h := comparison_positive false _ _ _ _ (List.all_eq_true.mp check s.val mem)
    1 1 (by decide) (by decide)
  rw [ha r,ha (succ r),hb s]
  change 0 < (-1:Rat)*orient (point (a r.val) 1 1) (point (a (succ r).val) 1 1)
    (point (b s.val) 1 1) at h
  grind only

private theorem choose (S E : Row) (a b : Nat → SectionK.MixedFaces.Column)
    (ha : ∀ r, S r = point (a r.val) 1 1) (hb : ∀ r, E r = point (b r.val) 1 1)
    (code : Nat) (h : code ≠ 15)
    (check : (if code=15 then false else decide (code<6) &&
      edgeCheck code (if code<3 then b else a) (if code<3 then a else b))=true) :
    Strict S E ∨ Strict E S := by
  rw [ite_eq_right h] at check
  have c := (Bool.and_eq_true_iff.mp check).2
  by_cases lo : code < 3
  · simp only [ite_eq_left lo] at c
    exact .inr (row_strict E S b a hb ha _ c)
  · simp only [ite_eq_right lo] at c
    exact .inl (row_strict S E a b ha hb _ c)

theorem lookup (a j : Nat) (ha : a < 5) (hj : j < 1797)
    (apart : commonRoot (shape a) (F0 j) = false) :
    Strict (sample a) (corner (ideal j)) ∨ Strict (corner (ideal j)) (sample a) := by
  obtain ⟨l,hl,_,he⟩ :=
    SectionK.ExteriorAtlas.table_corner_placement _ _ _ canonical_footprint CanB.decode_e0 j hj
  let row := encodeRow l.val j
  obtain ⟨hr,t⟩ := encode_row_bound _ _ l.isLt hj hl
  have tab : tabLabels j=F0 j := lkF j
  let A := fun k => site (at3 (shape a) k)
  let E := fun k => extPt l.val (at3 (F0 j) k)
  have heq (r : Fin 3) : corner (ideal j) r = point (E r.val) 1 1 := by
    rw [ideal,nominal_corner_table,show E r.val = extPt l.val (at3 (F0 j) r.val) from rfl,
      exterior_points]
    exact (he r).2
  have c := mixed_row_checked row a hr ha
  simp only [oneCheck,show exteriorRow row = (l.val,j) from t,tab,apart] at c
  have ne : axisCode row a ≠ 15 := by
    intro eq
    simp only [eq,ite_true,Bool.false_eq_true] at c
  exact choose _ _ A E (fun _ => (at_limit _).symm) heq _ ne c

end
end Bridge.Forward.Mixed
