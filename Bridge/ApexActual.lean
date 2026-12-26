import Bridge.SplitPlane
import Bridge.SplitFan
import Bridge.ProjectionClose

namespace Bridge.Correct
open ConvexUnfolding RationalArea SpatialDevelopmentCertificate
open BinaryTarget SectionI Val SectionC DyadicBounds CircuitBounds
open SingleCut Padded Chain Chain.Patch Lean.Grind GuardErrors
open SourceReferenceGradients SourceCurvatureCycle
set_option maxHeartbeats 650000
noncomputable section
variable {ι : Type} (d : Problem ι) {p q L k A : Nat}

theorem apex_margins (fine : Precision d p q L)
    (a : 2*count d+606 ≤ A) (u : 2*count d+605 ≤ 2*k)
    (dev : deviation A k ≤ radius (p+4)) (kk : 2*p+16 ≤ k) (l : ι × Bool) :
    let s := Con.squeezeOf k
    let D := apex d p q s l
    Margins D.parent.b D.parent.c (squeeze s (Chain.Patch.point d p q (.Y l)))
      D.area s (radius p) := by
  intro s D
  obtain ⟨g,x,z,h,cs,e,f,hx,hz,_⟩ := group d fine l
  let b := spine d p q s (.Q l)
  let c := spine d p q s (.P l)
  have sx : source d p q (.P l) = x := by rw [source,e]; rfl
  have sz : source d p q (.Q l) = z := by rw [source,f]; rfl
  have ⟨hp,hq⟩ := Roof.pair_listed d l
  have j := joint_bound d fine hp e
  have m : Small (through x z) := j.right
  have eq1 : b = (through x z).atY s b.y := by unfold b; rw [spine,f]; rfl
  have eq2 : c = (through x z).atY s c.y := by unfold c; rw [spine,e]; exact j.meets u
  have ⟨pos,cert,ord⟩ := split_fan d fine a u dev l
  have plane : FacePlane b c (through x z) k D.area := by
    refine ⟨m,eq1,eq2,ord,?_,pos,cert⟩
    unfold D apex
    rw [sx,sz]
    rfl
  have gap : x.1-z.1 = radius p := by rw [hx,hz,split_gap]
  have inc := incidence x z (by have := radius_pos p; grind only)
  have zx := Roof.column_zone d fine hp
  have zz := Roof.column_zone d fine hq
  rw [sx] at zx
  rw [sz] at zz
  have lim : deviation A k ≤ radius p / 16 := by
    rw [radius_plus,show radius 4 = 1/16 by decide +kernel] at dev
    grind only
  have site : Site x z b c (radius p) (rise d p q l) := by
    refine ⟨zx,zz,radius_pos p,radius_le_one p,gap,congrArg Q3.x eq2,congrArg Q3.x eq1,?_,?_,?_⟩
    · rw [hx]
      exact bounded_mono _ _ _ (ordinate_error d fine a u hp) lim
    · rw [hz]
      exact bounded_mono _ _ _ (ordinate_error d fine a u hq) lim
    · have upper := Roof.lifted (p:=p) (split_gap d l) (by have := fine.fine; omega)
        ⟨unit_pos d,unit_le d⟩ (Roof.compression d fine)
      exact ⟨(Roof.tilt_size d fine l).1,Rat.le_trans upper.2 (radius_le_one _)⟩
  have goal : Margins b c (raised s x z (rise d p q l)) D.area s (radius p) :=
    ⟨squeezeOf_pos k,radius_le_one k,radius_pos p,schedule_tiny kk,
      m.thin eq1 site.ordinates.1,m.thin eq2 site.ordinates.2,site.thin_raised (squeezeOf_pos k),
      pos,cert,plane.upward,plane.lift_bounds site inc.1 inc.2,site.planar s⟩
  rw [Chain.Patch.point,sx,sz]
  exact goal

theorem apex_actual (fine : Precision d p q L)
    (a : 2*count d+606 ≤ A) (u : 2*count d+605 ≤ 2*k)
    (dev : deviation A k ≤ radius (p+4)) (aa : 8*p+80 ≤ A)
    (kk : 2*p+16 ≤ k) (l : ι × Bool) :
    let D := apex d p q (Con.squeezeOf k) l
    D.Ready ∧ VBounded (sub3 (Concrete.unscale k D.tip)
      (Chain.Patch.point d p q (.Y l))) (deviation A k) := by
  intro D
  have m := apex_margins d fine a u dev kk l
  have close := m.close aa
  have eq (v : Q3) : Concrete.unscale k (squeeze (Con.squeezeOf k) v) = v :=
    Concrete.unscale_scale k v
  rw [eq] at close
  exact ⟨m.ready,close⟩

end
end Bridge.Correct
