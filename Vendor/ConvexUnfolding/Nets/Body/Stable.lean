module

public import ConvexUnfolding.Nets.Body.RefPoint
public import ConvexUnfolding.Nets.Heights.Congruence

/-!
Copyright (c) 2026 Robert D. Barish.
Released under Apache-2.0.

# `PointsStable` and `HeightsSelected` (HGT's CON facts) for every `H` and every word

Module `ConvexUnfolding.Nets.Body.Stable`, namespace `ConvexUnfolding.SectionI.Con.RefSem`.

Proved, with HGT's exact definitions (`ConvexUnfolding.Nets.Heights.Congruence` §8):

* **`pointsStable : ∀ H x, Ext.PointsStable H x`**: at every non-source label the final reference
  `Con.reference H x` has the footprint of the preliminary reference `Con.preliminary x`;
* **`heightsSelected : ∀ H x, Ext.HeightsSelected H x`**: at every non-source label the final
  reference height is `Ext.heightsAt (refH o) (Con.relief N T (reliefParameter (H x)))`, i.e. the
  preliminary heights with the 136 active birth heights recomputed (`Σ β h_parent + relief`) at
  the selected reliefs; every other height is unchanged.

Ingredients:
* `fixedPt_xy`: the footprints of the label replay do not depend on the relief function;
* `z_ptRun`, `heightsAt_eq`: the heights of the label replay, and HGT's `heightsAt`, are the
  same fold `hrun` of HGT's `birthStep`;
* `hrun_outside`, `hrun_agree` (a fold reads only the labels it has not yet overwritten);
* four kernel checks on the inherited plan labels (`decide +kernel`, Nat comparisons only):
  the active births read only macro or earlier active labels, the 751 later births never read
  an active label, the two vertex sets are disjoint, and all active labels are `< 285`;
* `relief_late`: `Con.relief N T ξ k` does not depend on `ξ` for `k ≥ 136` (`boxRelief_decomp`);
* **`heights_core`**: `(fixedPt r' w).z = heightsAt (fun u => (fixedPt r u).z) r' w` for all `w`
  whenever `r k = r' k` for `k ≥ 136`.

-/

@[expose] public section
namespace ConvexUnfolding.SectionI.Con.RefSem

open ConvexUnfolding.SectionH.FixedSupport
open ConvexUnfolding.SectionI.FixedSupportCompletion
open ConvexUnfolding.SectionC
open ConvexUnfolding.SectionC.HistoryPlan
open ConvexUnfolding.SectionC.FixedGuardData
open ConvexUnfolding.SectionC.FixedGuardConstruction (sourceShift)
open ConvexUnfolding.SectionI.Interface (W srcN srcT)
open ConvexUnfolding.SectionI.ReliefSelection (reliefParameter)
open ConvexUnfolding.SectionD.BinarySourceAssembly (Output)

/-! ## 1. Footprints do not depend on the reliefs -/

theorem ptRun_xy (rr rr' : Nat → Rat) : ∀ (k : Nat) (rs : List Recipe) (P P' : Nat → RPt Rat),
    (∀ w, (P w).x=(P' w).x ∧ (P w).y=(P' w).y) →
    ∀ w, (ptRun ratAp rr k rs P w).x=(ptRun ratAp rr' k rs P' w).x ∧
      (ptRun ratAp rr k rs P w).y=(ptRun ratAp rr' k rs P' w).y
  | _,[],_,_,h => h
  | k,rc::rcs,P,P',h => by
    rw [ptRun_cons,ptRun_cons]
    apply ptRun_xy rr rr' (k+1) rcs
    intro w
    unfold ptStep
    by_cases hw : w=rc.address.vertex
    · simp only [hw,↓reduceIte,rapex,facetOf,itemOf]
      rw [(h rc.address.parent.1).1,(h rc.address.parent.2.1).1,(h rc.address.parent.2.2).1,
        (h rc.address.parent.1).2,(h rc.address.parent.2.1).2,(h rc.address.parent.2.2).2]
      exact ⟨rfl,rfl⟩
    · simp only [hw,↓reduceIte]
      exact h w

/-- **The footprints of the fixed label replay are relief-independent.** -/
theorem fixedPt_xy (r r' : Nat → Rat) (w : Nat) :
    (fixedPt r w).x=(fixedPt r' w).x ∧ (fixedPt r w).y=(fixedPt r' w).y :=
  ptRun_xy r r' 0 plan macroPt macroPt (fun _ => ⟨rfl,rfl⟩) w

/-! ## 2. Heights as a fold of HGT's `birthStep` -/

/-- HGT's birth record `(vertex, parents, β)` of a recipe (as in `Ext.activeBirths`). -/
def bOf (rc : Recipe) : Nat × (Nat × Nat × Nat) × (Rat × Rat × Rat) :=
  let c := coefficientAt coefficients rc.coefficient rc.swap
  (rc.address.vertex,rc.address.parent,(c.b0,c.b1,c.b2))

/-- Birth records with their height increments `rr k`. -/
def zItems (rr : Nat → Rat) : Nat → List Recipe → List ((Nat × (Nat × Nat × Nat) × (Rat × Rat × Rat)) × Rat)
  | _,[] => []
  | k,rc::rcs => (bOf rc,rr k)::zItems rr (k+1) rcs

/-- The height fold of HGT's `birthStep`. -/
def hrun (H : Nat → Rat) (bs : List ((Nat × (Nat × Nat × Nat) × (Rat × Rat × Rat)) × Rat)) : Nat → Rat :=
  bs.foldl (fun H p => Ext.birthStep H p.1 p.2) H

/-- Heights of a label function. -/
def zOf (P : Nat → RPt Rat) : Nat → Rat := fun w => (P w).z

theorem hrun_nil (H : Nat → Rat) : hrun H []=H := rfl

theorem hrun_cons (H : Nat → Rat) (p : (Nat × (Nat × Nat × Nat) × (Rat × Rat × Rat)) × Rat)
    (bs : List ((Nat × (Nat × Nat × Nat) × (Rat × Rat × Rat)) × Rat)) :
    hrun H (p::bs)=hrun (Ext.birthStep H p.1 p.2) bs := rfl

theorem hrun_append (H : Nat → Rat) (as bs : List ((Nat × (Nat × Nat × Nat) × (Rat × Rat × Rat)) × Rat)) :
    hrun H (as++bs)=hrun (hrun H as) bs := by
  unfold hrun
  rw [List.foldl_append]

theorem birthStep_apply (H : Nat → Rat) (b : Nat × (Nat × Nat × Nat) × (Rat × Rat × Rat)) (r : Rat)
    (w : Nat) : Ext.birthStep H b r w=
      if w=b.1 then b.2.2.1*H b.2.1.1+b.2.2.2.1*H b.2.1.2.1+b.2.2.2.2*H b.2.1.2.2+r else H w := rfl

theorem z_ptStep (P : Nat → RPt Rat) (rc : Recipe) (r : Rat) :
    zOf (ptStep ratAp P rc r)=Ext.birthStep (zOf P) (bOf rc) r := by
  funext w
  rw [birthStep_apply]
  unfold zOf ptStep
  by_cases hw : w=rc.address.vertex
  · simp only [hw,↓reduceIte,bOf,rapex,facetOf,itemOf,ratAp]
  · simp only [hw,bOf,↓reduceIte]

theorem z_ptRun (rr : Nat → Rat) : ∀ (k : Nat) (rs : List Recipe) (P : Nat → RPt Rat),
    zOf (ptRun ratAp rr k rs P)=hrun (zOf P) (zItems rr k rs)
  | _,[],_ => rfl
  | k,rc::rcs,P => by
    rw [ptRun_cons,z_ptRun rr (k+1) rcs,z_ptStep]
    rfl

theorem zItems_append (rr : Nat → Rat) : ∀ (k : Nat) (as bs : List Recipe),
    zItems rr k (as++bs)=zItems rr k as++zItems rr (k+as.length) bs
  | k,[],bs => by simp only [List.nil_append,List.length_nil,Nat.add_zero]; rfl
  | k,a::as,bs => by
    simp only [List.cons_append,zItems,List.length_cons]
    rw [zItems_append rr (k+1) as bs,show k+1+as.length=k+(as.length+1) by omega]

theorem zItems_congr (rr rr' : Nat → Rat) : ∀ (k : Nat) (rs : List Recipe),
    (∀ j, k≤j → rr j=rr' j) → zItems rr k rs=zItems rr' k rs
  | _,[],_ => rfl
  | k,rc::rcs,h => by
    simp only [zItems]
    rw [h k (Nat.le_refl k),zItems_congr rr rr' (k+1) rcs (fun j hj => h j (by omega))]

theorem zItems_verts (rr : Nat → Rat) : ∀ (k : Nat) (rs : List Recipe),
    (zItems rr k rs).map (fun p => p.1.1)=rs.map (fun rc => rc.address.vertex)
  | _,[] => rfl
  | k,rc::rcs => by simp only [zItems,List.map_cons,zItems_verts rr (k+1) rcs]; rfl

/-- Vertex and parent labels of birth records. -/
def labs (bs : List ((Nat × (Nat × Nat × Nat) × (Rat × Rat × Rat)) × Rat)) : List (Nat × Labels) :=
  bs.map (fun p => (p.1.1,p.1.2.1))

theorem zItems_labs (rr : Nat → Rat) : ∀ (k : Nat) (rs : List Recipe),
    labs (zItems rr k rs)=rs.map (fun rc => (rc.address.vertex,rc.address.parent))
  | _,[] => rfl
  | k,rc::rcs => by
    have h := zItems_labs rr (k+1) rcs
    unfold labs at h ⊢
    simp only [zItems,List.map_cons,h]
    rfl

theorem foldl_zipIdx (R : Nat → Rat) : ∀ (l : List Recipe) (k : Nat) (H : Nat → Rat),
    ((l.map bOf).zipIdx k).foldl (fun H p => Ext.birthStep H p.1 (R p.2)) H=hrun H (zItems R k l)
  | [],_,_ => rfl
  | rc::rcs,k,H => by
    rw [List.map_cons,List.zipIdx_cons,List.foldl_cons,foldl_zipIdx R rcs (k+1)]
    rfl

/-- HGT's `heightsAt` is the fold over the first 136 births. -/
theorem heightsAt_eq (Hh R : Nat → Rat) : Ext.heightsAt Hh R=hrun Hh (zItems R 0 (plan.take 136)) := by
  have ha : Ext.activeBirths=(plan.take 136).map bOf := rfl
  unfold Ext.heightsAt
  rw [ha]
  exact foldl_zipIdx R (plan.take 136) 0 Hh

/-! ## 3. Locality of the fold -/

theorem hrun_outside : ∀ (bs : List ((Nat × (Nat × Nat × Nat) × (Rat × Rat × Rat)) × Rat))
    (H : Nat → Rat) (w : Nat), w∉bs.map (fun p => p.1.1) → hrun H bs w=H w
  | [],_,_,_ => rfl
  | p::bs,H,w,hw => by
    simp only [List.map_cons,List.mem_cons,not_or] at hw
    rw [hrun_cons,hrun_outside bs _ w hw.2,birthStep_apply]
    simp only [hw.1,↓reduceIte]

/-- Every birth reads only labels that are outside `S` or already born (`seen`). -/
def fillAcc (S : Nat → Bool) (seen : List Nat) : List (Nat × Labels) → Bool
  | [] => true
  | (v,p)::rest => (!S p.1 || seen.contains p.1) && (!S p.2.1 || seen.contains p.2.1) &&
      (!S p.2.2 || seen.contains p.2.2) && fillAcc S (v::seen) rest

theorem pending_of_ok (S : Nat → Bool) (seen : List Nat) (q : Nat) (h : (!S q || seen.contains q)=true) :
    (S q && !seen.contains q)=false := by
  cases hs : S q <;> cases hc : seen.contains q <;> simp_all

/-- **A fold reads only labels it has not overwritten**: two height functions agreeing
outside the pending set (`S` minus `seen`) give the same fold outside it and at every born label. -/
theorem hrun_agree : ∀ (bs : List ((Nat × (Nat × Nat × Nat) × (Rat × Rat × Rat)) × Rat))
    (S : Nat → Bool) (seen : List Nat) (H H' : Nat → Rat), fillAcc S seen (labs bs)=true →
    (∀ w, (S w && !seen.contains w)=false → H w=H' w) →
    ∀ w, ((S w && !seen.contains w)=false ∨ w∈bs.map (fun p => p.1.1)) → hrun H bs w=hrun H' bs w
  | [],_,_,_,_,_,hH,w,hw => by
    rcases hw with hw|hw
    · exact hH w hw
    · simp at hw
  | p::bs,S,seen,H,H',hf,hH,w,hw => by
    simp only [labs,List.map_cons,fillAcc,Bool.and_eq_true] at hf
    obtain ⟨⟨⟨h0,h1⟩,h2⟩,hrest⟩ := hf
    rw [hrun_cons,hrun_cons]
    have hne : ∀ u, u≠p.1.1 → (p.1.1::seen).contains u=seen.contains u := by
      intro u hu; simp [hu]
    have hself : (p.1.1::seen).contains p.1.1=true := by simp
    have hmono : ∀ u, seen.contains u=true → (p.1.1::seen).contains u=true := by
      intro u hu; simp only [List.contains_iff_mem] at hu ⊢; exact List.mem_cons_of_mem _ hu
    apply hrun_agree bs S (p.1.1::seen) _ _ hrest
    · intro u hu
      rw [birthStep_apply,birthStep_apply]
      by_cases hup : u=p.1.1
      · simp only [hup,↓reduceIte]
        rw [hH _ (pending_of_ok S seen _ h0),hH _ (pending_of_ok S seen _ h1),
          hH _ (pending_of_ok S seen _ h2)]
      · simp only [hup,↓reduceIte]
        apply hH u
        rw [hne u hup] at hu
        exact hu
    · simp only [List.map_cons,List.mem_cons] at hw
      rcases hw with hw|hw|hw
      · left
        cases hs : S w
        · rfl
        · rw [hs] at hw
          cases hc : seen.contains w
          · rw [hc] at hw; cases hw
          · rw [hmono w hc]; rfl
      · left; rw [hw,hself]; simp
      · right; exact hw

/-! ## 4. Kernel checks on the plan labels -/

/-- Active and later birth labels. -/
def activeLabs : List (Nat × Labels) :=
  (plan.take 136).map (fun rc => (rc.address.vertex,rc.address.parent))
def lateLabs : List (Nat × Labels) :=
  (plan.drop 136).map (fun rc => (rc.address.vertex,rc.address.parent))
def activeVerts : List Nat := (plan.take 136).map (fun rc => rc.address.vertex)
def lateVerts : List Nat := (plan.drop 136).map (fun rc => rc.address.vertex)

/-- The active vertex labels are `10…77` and `80…147` (inherited allocation). -/
def inActive (u : Nat) : Bool := decide ((10≤u ∧ u≤77) ∨ (80≤u ∧ u≤147))
/-- The later vertex labels lie in `78, 79, 148…284, 289…900`. -/
def inLate (u : Nat) : Bool := decide (u=78 ∨ u=79 ∨ (148≤u ∧ u≤284) ∨ (289≤u ∧ u≤900))

theorem active_verts_in : activeVerts.all inActive=true := by decide +kernel
theorem late_verts_in : lateVerts.all inLate=true := by decide +kernel

theorem inActive_not_inLate (u : Nat) (h : inActive u=true) : inLate u=false := by
  unfold inActive at h; unfold inLate
  simp only [decide_eq_true_eq] at h
  simp only [decide_eq_false_iff_not]
  omega

/-- The active births read only macro labels or earlier active labels (never a later label). -/
theorem active_fill : fillAcc (fun u => inActive u || inLate u) [] activeLabs=true := by
  decide +kernel

/-- The later births never read an active label. -/
theorem late_fill : fillAcc inActive [] lateLabs=true := by
  decide +kernel

/-- All active labels (vertices and parents) are below `285` (unchanged by `sourceShift`). -/
theorem active_small :
    activeLabs.all (fun q => decide (q.1<285 ∧ q.2.1<285 ∧ q.2.2.1<285 ∧ q.2.2.2<285))=true := by
  decide +kernel

theorem active_fill_bound : fillAcc (fun u => decide (901≤u)) [] activeLabs=true := by
  decide +kernel

theorem plan_take_length : (plan.take 136).length=136 := by
  rw [List.length_take,plan_birth_count]; rfl

theorem not_active_of (u : Nat) (h : inActive u=false) : u∉activeVerts := by
  intro hm
  have := List.all_eq_true.mp active_verts_in u hm
  rw [h] at this; cases this

theorem not_late_of (u : Nat) (h : inLate u=false) : u∉lateVerts := by
  intro hm
  have := List.all_eq_true.mp late_verts_in u hm
  rw [h] at this; cases this

/-! ## 5. The core height identity (unshifted labels) -/

/-- **Core identity.** If two relief functions agree on the births `k ≥ 136`, the heights of the
second label replay are HGT's `heightsAt` of the first replay's heights at the second reliefs. -/
theorem heights_core (r r' : Nat → Rat) (hr : ∀ k, 136≤k → r k=r' k) (w : Nat) :
    (fixedPt r' w).z=Ext.heightsAt (zOf (fixedPt r)) r' w := by
  have hsplit : plan=plan.take 136++plan.drop 136 := (List.take_append_drop 136 plan).symm
  have hz : ∀ rr : Nat → Rat, zOf (fixedPt rr)=
      hrun (hrun (zOf macroPt) (zItems rr 0 (plan.take 136))) (zItems rr 136 (plan.drop 136)) := by
    intro rr
    unfold fixedPt
    rw [z_ptRun,hsplit,zItems_append,plan_take_length,← hrun_append]
    rfl
  have hB : zItems r 136 (plan.drop 136)=zItems r' 136 (plan.drop 136) :=
    zItems_congr r r' 136 _ (fun j hj => hr j hj)
  have hvA : ∀ rr : Nat → Rat, (zItems rr 0 (plan.take 136)).map (fun p => p.1.1)=activeVerts :=
    fun rr => zItems_verts rr 0 _
  have hvB : ∀ rr : Nat → Rat, (zItems rr 136 (plan.drop 136)).map (fun p => p.1.1)=lateVerts :=
    fun rr => zItems_verts rr 136 _
  have hlA : ∀ rr : Nat → Rat, labs (zItems rr 0 (plan.take 136))=activeLabs :=
    fun rr => zItems_labs rr 0 _
  have hlB : ∀ rr : Nat → Rat, labs (zItems rr 136 (plan.drop 136))=lateLabs :=
    fun rr => zItems_labs rr 136 _
  show zOf (fixedPt r') w=_
  rw [heightsAt_eq,hz r',hz r,hB]
  -- notation
  generalize hG : zOf macroPt = G0
  generalize hIA : zItems r 0 (plan.take 136) = IA
  generalize hIA' : zItems r' 0 (plan.take 136) = IA'
  generalize hIB : zItems r' 136 (plan.drop 136) = IB
  have vA : IA.map (fun p => p.1.1)=activeVerts := by rw [← hIA]; exact hvA r
  have vA' : IA'.map (fun p => p.1.1)=activeVerts := by rw [← hIA']; exact hvA r'
  have vB : IB.map (fun p => p.1.1)=lateVerts := by rw [← hIB]; exact hvB r'
  have lA' : labs IA'=activeLabs := by rw [← hIA']; exact hlA r'
  have lB : labs IB=lateLabs := by rw [← hIB]; exact hlB r'
  by_cases hw : w∈activeVerts
  · -- an active label: computed from macro and earlier active labels only
    have hwB : w∉lateVerts :=
      not_late_of w (inActive_not_inLate w (List.all_eq_true.mp active_verts_in w hw))
    rw [hrun_outside IB _ w (by rw [vB]; exact hwB)]
    symm
    apply hrun_agree IA' (fun u => inActive u || inLate u) [] _ _
      (by rw [lA']; exact active_fill)
    · intro u hu
      simp only [List.contains_nil,Bool.not_false,Bool.and_true,Bool.or_eq_false_iff] at hu
      rw [hrun_outside IB _ u (by rw [vB]; exact not_late_of u hu.2),
        hrun_outside IA _ u (by rw [vA]; exact not_active_of u hu.1)]
    · right; rw [vA']; exact hw
  · rw [hrun_outside IA' _ w (by rw [vA']; exact hw)]
    by_cases hwl : w∈lateVerts
    · -- a later label: the later births read no active label
      apply hrun_agree IB inActive [] _ _ (by rw [lB]; exact late_fill)
      · intro u hu
        simp only [List.contains_nil,Bool.not_false,Bool.and_true] at hu
        have huA := not_active_of u hu
        rw [hrun_outside IA' _ u (by rw [vA']; exact huA),hrun_outside IA _ u (by rw [vA]; exact huA)]
      · right; rw [vB]; exact hwl
    · -- an untouched label
      rw [hrun_outside IB _ w (by rw [vB]; exact hwl),hrun_outside IB _ w (by rw [vB]; exact hwl),
        hrun_outside IA' _ w (by rw [vA']; exact hw),hrun_outside IA _ w (by rw [vA]; exact hw)]

/-! ## 6. Reliefs, shift, and the two CON facts -/

/-- `Con.relief N T ξ k` does not depend on `ξ` for the births `k ≥ 136`. -/
theorem relief_late (N T : Nat) (xi : Rat) (k : Nat) (hk : 136≤k) :
    relief N T xi k=relief N T 0 k := by
  rw [relief_box N T xi,relief_box N T 0,boxRelief_decomp,boxRelief_decomp]
  have hp : ∀ z : Rat, pertUnit z k=0 := by
    intro z
    unfold pertUnit
    have h2 : ¬k/68<2 := by omega
    simp only [h2,↓reduceIte,ite_self]
  rw [hp xi,hp 0]

theorem hrun_shift (N : Nat) : ∀ (bs : List ((Nat × (Nat × Nat × Nat) × (Rat × Rat × Rat)) × Rat))
    (H : Nat → Rat), (∀ q, q∈labs bs → q.1<285 ∧ q.2.1<285 ∧ q.2.2.1<285 ∧ q.2.2.2<285) →
    ∀ w, hrun H bs (sourceShift N w)=hrun (fun u => H (sourceShift N u)) bs w
  | [],_,_,_ => rfl
  | p::bs,H,hb,w => by
    have hp := hb (p.1.1,p.1.2.1) (by simp [labs])
    have hrest : ∀ q, q∈labs bs → q.1<285 ∧ q.2.1<285 ∧ q.2.2.1<285 ∧ q.2.2.2<285 :=
      fun q hq => hb q (by simp only [labs,List.map_cons,List.mem_cons] at hq ⊢; exact Or.inr hq)
    rw [hrun_cons,hrun_cons,hrun_shift N bs _ hrest w]
    congr 1
    funext u
    rw [birthStep_apply,birthStep_apply]
    have s0 : sourceShift N p.1.2.1.1=p.1.2.1.1 := by unfold sourceShift; simp [hp.2.1]
    have s1 : sourceShift N p.1.2.1.2.1=p.1.2.1.2.1 := by unfold sourceShift; simp [hp.2.2.1]
    have s2 : sourceShift N p.1.2.1.2.2=p.1.2.1.2.2 := by unfold sourceShift; simp [hp.2.2.2]
    have hiff : sourceShift N u=p.1.1 ↔ u=p.1.1 := by
      unfold sourceShift
      constructor
      · intro h; split at h <;> omega
      · intro h; subst h; simp [hp.1]
    have s3 : sourceShift N p.1.1=p.1.1 := by unfold sourceShift; simp [hp.1]
    by_cases hu : u=p.1.1
    · subst hu
      simp only [s3,↓reduceIte]
      rw [s0,s1,s2]
    · simp only [hu,mt hiff.mp hu,↓reduceIte]

theorem active_labs_small (rr : Nat → Rat) :
    ∀ q, q∈labs (zItems rr 0 (plan.take 136)) → q.1<285 ∧ q.2.1<285 ∧ q.2.2.1<285 ∧ q.2.2.2<285 := by
  intro q hq
  rw [zItems_labs] at hq
  exact of_decide_eq_true (List.all_eq_true.mp active_small q hq)

theorem output_parse {x : W} {L : Nat} {xi : Rat} {o : Output}
    (h : Interface.referenceOf relief x L xi=some o) : ∃ src, BinarySource.parse x=some src := by
  cases hp : BinarySource.parse x with
  | none =>
    have h' : SectionD.BinarySourceAssembly.construct x L (relief (srcN x) (srcT x) xi)=some o := h
    rw [SectionD.BinarySourceAssembly.malformed_rejected x L _ hp] at h'
    cases h'
  | some src => exact ⟨src,rfl⟩

/-- **HGT's `PointsStable`, for every `H` and every word.** -/
theorem pointsStable (H : W → Nat) (x : W) : Ext.PointsStable H x := by
  intro o o' ho ho' v hv
  obtain ⟨src,hx⟩ := output_parse ho
  have hv' : v<285 ∨ 285+srcN x≤v := hv
  unfold Ext.refP
  by_cases hlt : v<901+srcN x
  · obtain ⟨j,hj,rfl⟩ := notSrc_shift (srcN x) v hv' hlt
    rw [refPoint_label x src hx _ _ o' ho' j hj,refPoint_label x src hx _ _ o ho j hj]
    obtain ⟨ex,ey⟩ := fixedPt_xy (relief (srcN x) (srcT x) (1/DyadicBounds.power
      (SectionB.FiniteSchedule.reliefExponent (H x)))) (relief (srcN x) (srcT x) 0) j
    rw [toQ3_x,toQ3_x,toQ3_y,toQ3_y,ex,ey]
  · rw [refPoint_outside x src hx _ _ o' ho' v (by omega),refPoint_outside x src hx _ _ o ho v (by omega)]

/-- **HGT's `HeightsSelected`, for every `H` and every word.** -/
theorem heightsSelected (H : W → Nat) (x : W) : Ext.HeightsSelected H x := by
  intro o o' ho ho' v hv
  obtain ⟨src,hx⟩ := output_parse ho
  have hv' : v<285 ∨ 285+srcN x≤v := hv
  have ho0 : Interface.referenceOf relief x 0 0=some o := ho
  have ho1 : Interface.referenceOf relief x (SectionB.FiniteSchedule.compressionBits (H x))
      (reliefParameter (H x))=some o' := ho'
  generalize hr : relief (srcN x) (srcT x) 0 = r
  generalize hr' : relief (srcN x) (srcT x) (reliefParameter (H x)) = r'
  have hlate : ∀ k, 136≤k → r k=r' k := by
    intro k hk; rw [← hr,← hr']; exact (relief_late _ _ (reliefParameter (H x)) k hk).symm
  rw [heightsAt_eq]
  by_cases hlt : v<901+srcN x
  · obtain ⟨j,hj,rfl⟩ := notSrc_shift (srcN x) v hv' hlt
    have hl' := refPoint_label x src hx _ _ o' ho1 j hj
    rw [hr'] at hl'
    have hlhs : Ext.refH o' (sourceShift (srcN x) j)=(fixedPt r' j).z := by
      unfold Ext.refH; rw [hl',toQ3_z]
    rw [hlhs,hrun_shift (srcN x) _ _ (active_labs_small r') j]
    have hagree : hrun (fun u => Ext.refH o (sourceShift (srcN x) u)) (zItems r' 0 (plan.take 136)) j=
        hrun (zOf (fixedPt r)) (zItems r' 0 (plan.take 136)) j := by
      apply hrun_agree _ (fun u => decide (901≤u)) [] _ _
        (by rw [zItems_labs]; exact active_fill_bound)
      · intro u hu
        have hu' : u<901 := by
          simp only [List.contains_nil,Bool.not_false,Bool.and_true,decide_eq_false_iff_not] at hu
          omega
        have hl := refPoint_label x src hx _ _ o ho0 u hu'
        rw [hr] at hl
        unfold Ext.refH zOf
        rw [hl,toQ3_z]
      · left; simp only [List.contains_nil,Bool.not_false,Bool.and_true,decide_eq_false_iff_not]; omega
    rw [hagree,← heightsAt_eq]
    exact heights_core r r' hlate j
  · have hz' : Ext.refH o' v=0 := by
      unfold Ext.refH; rw [refPoint_outside x src hx _ _ o' ho1 v (by omega)]
    have hz : Ext.refH o v=0 := by
      unfold Ext.refH; rw [refPoint_outside x src hx _ _ o ho0 v (by omega)]
    have hnot : v∉(zItems r' 0 (plan.take 136)).map (fun p => p.1.1) := by
      rw [zItems_verts]
      intro hm
      obtain ⟨rc,hrc,he⟩ := List.mem_map.mp hm
      have h := of_decide_eq_true (List.all_eq_true.mp active_small (rc.address.vertex,rc.address.parent)
        (List.mem_map.mpr ⟨rc,hrc,rfl⟩))
      simp only at h
      omega
    rw [hz',hrun_outside _ _ v hnot,hz]

end ConvexUnfolding.SectionI.Con.RefSem
