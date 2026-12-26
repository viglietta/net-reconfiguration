module

public import ConvexUnfolding.Nets.TheoremT.ExteriorAtlasData
public import ConvexUnfolding.Nets.TheoremT.ExteriorAtlasCoordinates
public import ConvexUnfolding.Nets.Exterior.ExteriorMesh

/-!
Copyright (c) 2026 Robert D. Barish. Released under Apache-2.0.

# Checks for the exterior incidence table

Rank checks certify the order of exact integral positions. The modular
test visits precisely the open rank interval between an edge's endpoints.
-/

@[expose] public section
namespace ConvexUnfolding.SectionK.ExteriorAtlas

open ConvexUnfolding.SectionH.CountingExterior.ExteriorMesh

def rankPoint (i : Nat) : Zi :=
  let k := representative i
  footprintI (k/901) (k%901)

def beforeI (a b : Zi) : Prop := a.1<b.1 ∨ a.1=b.1 ∧ a.2<b.2
instance (a b : Zi) : Decidable (beforeI a b) := by unfold beforeI; infer_instance

def pointCheck (i : Nat) : Bool :=
  residues i == residue 1048573 (rankPoint i) &&
    (i+1 == 4004 || decide (beforeI (rankPoint i) (rankPoint (i+1))))

def lowerLabel (w : Nat) : Bool := decide (3≤w ∧ w<9) || decide (285≤w ∧ w<901)
def slotValid (j w : Nat) : Bool := if j=6 then w<285 else (j<6) && lowerLabel w

def slotCheck (k : Nat) : Bool :=
  let j := k / 901
  let w := k % 901
  let i := rankAt j w
  if slotValid j w then decide (i<4004) && (representative i == k || rankPoint i == footprintI j w)
  else true

def faceLabelsCheck (q : Nat) : Bool :=
  let t := lk 64 CF (0,0,0) q
  let ok := if q<561 then fun w => decide (w<285) else lowerLabel
  ok t.1 && ok t.2.1 && ok t.2.2

def segmentCheck (a b : Nat) : Bool :=
  let lo := min a b
  let hi := max a b
  let u := residues lo
  let v := residues hi
  (List.range' (lo+1) (hi-lo-1)).all (fun i => areaI u v (residues i) % 1048573 != 0)

def edgeCheck (j z : Nat) : Bool :=
  let e := lk 64 CE (0,0) z
  if slotValid j e.1 && slotValid j e.2 && !(j==5 && e==(7,8)) then
    segmentCheck (rankAt j e.1) (rankAt j e.2)
  else true

def partCheck (f : Nat → Bool) (start len : Nat) : Bool := (List.range' start len).all f

theorem partCheck_at (f : Nat → Bool) (start len : Nat) (h : partCheck f start len=true)
    (i : Nat) (hlo : start≤i) (hhi : i<start+len) : f i=true :=
  List.all_eq_true.mp h i (List.mem_range'_1.mpr ⟨hlo,hhi⟩)

theorem segmentCheck_spec {a b i : Nat} (hc : segmentCheck a b=true)
    (hl : min a b<i) (hr : i<max a b) :
    areaI (residues (min a b)) (residues (max a b)) (residues i) % 1048573≠0 := by
  have hm : i∈List.range' (min a b+1) (max a b-min a b-1) :=
    List.mem_range'_1.mpr (by omega)
  exact bne_iff_ne.mp (List.all_eq_true.mp hc i hm)

theorem rank_of_checked_slot (j w : Nat) (hw : w<901) (hv : slotValid j w=true)
    (hc : slotCheck (j*901+w)=true) :
    rankAt j w<4004 ∧ rankPoint (rankAt j w)=footprintI j w := by
  have hj : (j*901+w)/901=j := by omega
  have hz : (j*901+w)%901=w := by omega
  simp only [slotCheck,hj,hz,hv,ite_true,Bool.and_eq_true,decide_eq_true_eq,Bool.or_eq_true,
    beq_iff_eq] at hc
  refine ⟨hc.1,?_⟩
  rcases hc.2 with h|h
  · simp only [rankPoint,h,hj,hz]
  · exact h

theorem rank_incidence (a b p : Nat) (hc : segmentCheck a b=true)
    (hA : residues (min a b)=residue 1048573 (rankPoint (min a b)))
    (hB : residues (max a b)=residue 1048573 (rankPoint (max a b)))
    (hP : residues p=residue 1048573 (rankPoint p))
    (hl : min a b<p) (hr : p<max a b) :
    areaI (rankPoint (min a b)) (rankPoint (max a b)) (rankPoint p)≠0 := by
  have h := segmentCheck_spec hc hl hr
  rw [hA,hB,hP,area_mod] at h
  exact fun hz => h (by rw [hz,Int.zero_emod])

#print axioms rank_incidence
end ConvexUnfolding.SectionK.ExteriorAtlas
