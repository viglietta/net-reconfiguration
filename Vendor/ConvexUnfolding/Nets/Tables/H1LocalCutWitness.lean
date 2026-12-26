module

public import ConvexUnfolding.Nets.Tables.H1LocalCommon

/-!
Copyright (c) 2026 Robert D. Barish. Released under Apache-2.0.

A fired cut gives a common interior point of its two developed faces.
-/
@[expose] public section
namespace ConvexUnfolding.SectionJ.Registered
open ConvexUnfolding.TriangleSemantics ConvexUnfolding.PlaneRigidity
open ConvexUnfolding.RationalTreeDevelopment ConvexUnfolding.AffineNormalization ConvexUnfolding.MaskPermutation
open ConvexUnfolding.SectionI ConvexUnfolding.SectionI.Ext ConvexUnfolding.SectionI.H1Cert
open ConvexUnfolding.SectionI.TheoremT ConvexUnfolding.SectionI.Fib ConvexUnfolding.SectionI.Fib.CP
open ConvexUnfolding.SectionJ.Development ConvexUnfolding.SectionC.DyadicBounds
open ConvexUnfolding.SectionI.Interface (W)

theorem h1_local_edge_overlap (input : W) (Y : Nat → Triangle Rat) (p : Nat → Point Rat)
    (u : Nat → Nat → Point Rat) (eps C Γ : Rat)
    (hT : CorTF templateFaces.length Y (fun f => mapTriangle (h1Signed eps) (h1FaceTriangle p f))
      (fun f k => h1Signed eps (u f (HGT.corner (h1FaceAt f) k.val))) (AdmW 4) C Γ)
    (hA : ∀ f∈templateFaces, 1/power 338≤orient (h1Signed eps (p f.1))
      (h1Signed eps (p f.2.1)) (h1Signed eps (p f.2.2)))
    (hC : C<TheoremT.sideGap input) (x y : Nat) (hx : IsHelper x) (hy : y∈h1Neighbours x)
    (hrow : Γ<eps*det (sub (p y) (p x))
      (sub (Hol.ept (u (h1LeftFace y x) x) (u (h1LeftFace y x) y) h1EdgeLambda)
        (Hol.ept (u (h1LeftFace x y) x) (u (h1LeftFace x y) y) h1EdgeLambda))) :
    OverlapWitness templateFaces.length Y := by
  let L := h1LeftFace x y
  let R := h1LeftFace y x
  let pos := fun z => h1Signed eps (p z)
  let U := fun f z => h1Signed eps (u f z)
  let Lay := fun f => mapTriangle (h1Signed eps) (h1FaceTriangle p f)
  let V := fun f (k : Fin 3) => U f (HGT.corner (h1FaceAt f) k.val)
  let lam := h1EdgeLambda
  have hl := (h1_spoke_face x hx y hy L (Or.inl rfl)).1
  have hr := (h1_spoke_face x hx y hy R (Or.inr rfl)).1
  have hn : L≠R := h1_local_faces_distinct x hx y hy
  obtain ⟨a,ha,ha0,ha1⟩ := h1_local_directed_order _ x y (h1_left_directed x y hl)
  obtain ⟨b,hb,hb0,hb1⟩ := h1_local_directed_order _ y x (h1_left_directed y x hr)
  let s := SourceCut.cornerOrder .abc a
  let t := SourceCut.cornerOrder .abc b
  have hs : Perm3 s := SourceCut.cornerOrder_perm _ _
  have ht : Perm3 t := SourceCut.cornerOrder_perm _ _
  let sig := sig2 L R s t
  have hp := sig2_perm L R s t hs ht
  have sL : sig L=s := sig2_L .. 
  have sR : sig R=t := sig2_R _ _ _ _ hn
  let Q := pX sig Lay
  let W0 := pV sig V
  have label (f : Nat) (k : Fin 3) : HGT.corner (h1FaceAt f) k.val=Labels.labelAt (h1FaceAt f) k := by
    rcases fin3 k with rfl|rfl|rfl <;> rfl
  have corners (f : Nat) (k : Fin 3) :
      corner (Lay f) k=pos (Labels.labelAt (h1FaceAt f) k) ∧ V f k=U f (Labels.labelAt (h1FaceAt f) k) := by
    change corner (mapTriangle (h1Signed eps) (h1FaceTriangle p f)) k=_ ∧ _ 
    rw [corner_map,h1_face_triangle_corner,label]; exact ⟨rfl,by simp only [V,label]⟩
  have A := corners L a.first
  have B := corners L a.second
  have D := corners R b.first
  have E := corners R b.second
  rw [ha0] at A
  rw [ha1] at B
  rw [hb0] at D
  rw [hb1] at E
  have aid (i : Fin 3) : Order.abc.index i=i := by rcases fin3 i with rfl|rfl|rfl <;> rfl
  have af : s.1=a.first := aid _
  have as1 : s.2.1=a.second := aid _
  have bf : t.1=b.first := aid _
  have bs : t.2.1=b.second := aid _
  have eL : Q L=pt (Lay L) s := by change pt _ (sig L)=_; rw [sL]
  have eR : Q R=pt (Lay R) t := by change pt _ (sig R)=_; rw [sR]
  have la : (Q L).a=pos x := by rw [eL]; change corner _ s.1=_; rw [af]; exact A.1
  have lb : (Q L).b=pos y := by rw [eL]; change corner _ s.2.1=_; rw [as1]; exact B.1
  have ra : (Q R).a=pos y := by rw [eR]; change corner _ t.1=_; rw [bf]; exact D.1
  have rb : (Q R).b=pos x := by rw [eR]; change corner _ t.2.1=_; rw [bs]; exact E.1
  have lv0 : W0 L 0=U L x := by change V L (sel (sig L) 0)=_; rw [sL]; change V L s.1=_; rw [af]; exact A.2
  have lv1 : W0 L 1=U L y := by change V L (sel (sig L) 1)=_; rw [sL]; change V L s.2.1=_; rw [as1]; exact B.2
  have rv0 : W0 R 0=U R y := by change V R (sel (sig R) 0)=_; rw [sR]; change V R t.1=_; rw [bf]; exact D.2
  have rv1 : W0 R 1=U R x := by change V R (sel (sig R) 1)=_; rw [sR]; change V R t.2.1=_; rw [bs]; exact E.2
  have val (o : Order) (h : SourceCut.cyclicOrder o) (f : Nat) (hf : f<templateFaces.length) :
      let T := pt (Lay f) (SourceCut.cornerOrder .abc o)
      C<orient T.a T.b T.c ∧ C<lam*orient T.a T.b T.c ∧ C<(1-lam)*orient T.a T.b T.c := by
    dsimp only
    rw [SourceCut.cornerOrder_area _ _ _ h]
    apply h1_local_area input _ _ C hC
    apply hA
    rw [h1FaceAt,List.getD_eq_getElem?_getD,List.getElem?_eq_getElem hf,Option.getD_some]
    exact List.getElem_mem hf
  have left := val a ha L hl
  have right := val b hb R hr
  have hab : (pt (Lay L) s).a=(pt (Lay R) t).b := by simpa only [eL,eR] using la.trans rb.symm
  have hba : (pt (Lay L) s).b=(pt (Lay R) t).a := by simpa only [eL,eR] using lb.trans ra.symm
  have lr := SourceCut.cut_two_sides Lay L R s t hs ht hab hba lam (1-lam) C (by grind) left.2.2 left.2.1
  have rl := SourceCut.cut_two_sides Lay R L t s ht hs hba.symm hab.symm (1-lam) lam C (by grind) right.2.1 right.2.2
  have cutval : Γ<det (sub (pos y) (pos x))
      (sub (Hol.ept (U R x) (U R y) lam) (Hol.ept (U L x) (U L y) lam)) := by
    simpa only [pos,U,h1_signed_ept,h1_signed_sub,h1_signed_det] using hrow
  have d1 := Hol.d1_cut_L pos U Q W0 L R x y la lb ra rb lv0 lv1 rv0 rv1 lam
  have d2 := Hol.d1_cut_R pos U Q W0 L R x y la lb ra rb lv0 lv1 rv0 rv1 lam
  have cl : Γ<D1val Lay V L R (place s H2W.e0) (place s H2W.e1) (place t (lam,1-lam,0)) := by
    have hh : Γ<D1val Q W0 L R H2W.e0 H2W.e1 (lam,1-lam,0) := by rw [d1]; exact cutval
    change Γ<D1val (pX sig Lay) (pV sig V) L R _ _ _ at hh
    rw [D1val_pt sig Lay V L R (hp L) (hp R),sL,sR] at hh
    exact hh
  have cr : Γ<D1val Lay V R L (place t H2W.e0) (place t H2W.e1) (place s (1-lam,lam,0)) := by
    have hh : Γ<D1val Q W0 R L H2W.e0 H2W.e1 (1-lam,lam,0) := by rw [d2]; exact cutval
    change Γ<D1val (pX sig Lay) (pV sig V) R L _ _ _ at hh
    rw [D1val_pt sig Lay V R L (hp R) (hp L),sR,sL] at hh
    exact hh
  obtain ⟨e0,e1,e2⟩ := CT.admW_e 4 (by decide)
  have hLam := h1_edge_lambda_unit
  have ea := CT.admW_edge 4 lam (by decide) (Rat.le_of_lt hLam.1) (Rat.le_of_lt hLam.2)
  have eb := CT.admW_edge 4 (1-lam) (by decide) (by change 0≤1-h1EdgeLambda; grind only) (by change 1-h1EdgeLambda≤1; grind only)
  rw [show 1-(1-lam)=lam by grind] at eb
  exact cut_witness_perm _ Y Lay V _ C Γ hT (admW_place 4) L R hl hr hn s t hs ht lam hLam.1 hLam.2
    e0 e1 e2 eb ea ⟨hba.symm,hab.symm⟩
    (SectionK.RootCutGeometry.body_oriented_of_area _ Y Lay V C Γ hT L hl s hs left.1)
    (SectionK.RootCutGeometry.body_oriented_of_area _ Y Lay V C Γ hT R hr t ht right.1)
    cl cr lr.1 lr.2 rl.1 rl.2


end ConvexUnfolding.SectionJ.Registered
#print axioms ConvexUnfolding.SectionJ.Registered.h1_local_edge_overlap
