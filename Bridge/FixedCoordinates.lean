import Bridge.GuardReady
import Bridge.ReferenceUpper
import ConvexUnfolding.Nets.Validation.RefRows

namespace Bridge.Chart
open ConvexUnfolding SectionC SectionD RationalArea
open SectionH.FixedSupport SectionH.FixedSupport.Cert
open SectionI SectionI.Con.RefSem SectionI.FixedSupportCompletion SectionI.Val
open SectionC.HistoryPlan SectionC.FixedGuardData LiteralStellarBirth
open SourceReferenceGradients SourceCurvatureCycle SourceFanReferenceSupport
open PointwiseStellarAlgebra SingleCut Padded GuardReady Lean.Grind
set_option maxRecDepth 15000
set_option maxHeartbeats 730000
noncomputable section
variable {n : Nat} (I : Instance n) (p q H : Nat)

abbrev atFixed (i : Nat) := chart I p q H (HullLabels.shift (Sequence.flags I.problem) i)
abbrev profile := FixedReference.shape (count I.problem) (FixedReference.J I)
  (T I.problem) H

def toQ (u : RPt Rat) : Q3 := ⟨u.x,u.y,u.z⟩

theorem fixed_value {i : Nat} (hi : i < 901) : atFixed I p q H i = toQ (profile I H i) := by
  have hj : 1 ≤ FixedReference.J I := LoadScale.J_positive _ _ _
  have le : FixedReference.J I ≤ T I.problem := LoadScale.J_le _ _ _
  obtain ⟨_,_,_,_,_,_,eq,_⟩ := FixedReference.fixed (count I.problem) _ _ H hj le
  obtain ⟨lookup,_⟩ := FixedReference.record H i hi
  obtain ⟨pos,z⟩ := Chain.Cuts.reference p q (count I.problem) H I i hi
  have x := congrArg Prod.fst pos
  have y := congrArg Prod.snd pos
  dsimp only [GuardTransfer.xy] at x y
  change (atFixed I p q H i).x = _ at x
  change (atFixed I p q H i).y = _ at y
  change (atFixed I p q H i).z = _ at z
  have t : atFixed I p q H i =
      ⟨(atFixed I p q H i).x,(atFixed I p q H i).y,(atFixed I p q H i).z⟩ := rfl
  rw [t,x,y,z,profile,eq i hi]
  simp only [toQ,FixedReference.point,VRec.pt,Ext.fpPt,Ext.fpX,Ext.fpY,
    List.getD_eq_getElem?_getD,lookup,Option.getD_some,Rat.div_def,Rat.one_mul]

variable {out : List EFacet}

def labelled (out : List EFacet) := LabelFn (out.map refFacet) labels14 (profile I H)

theorem face_value (lab : labelled I H out) {i : Nat} {f : EFacet} {u : Labels}
    (atF : out[i]? = some f) (atL : labels14[i]? = some u) :
    (f.value 0).p0 = toQ (profile I H u.1) ∧
    (f.value 0).p1 = toQ (profile I H u.2.1) ∧
    (f.value 0).p2 = toQ (profile I H u.2.2) := by
  have mapped : (out.map refFacet)[i]? = some (refFacet f) := by
    rw [List.getElem?_map,atF]; rfl
  obtain ⟨x,y,z⟩ := rel2_getElem _ _ _ _ _ _ lab mapped atL
  obtain ⟨a,b,c⟩ := value_corners f
  rw [a,b,c,x,y,z]
  exact ⟨rfl,rfl,rfl⟩

theorem exposed (lab : labelled I H out) {j : Nat} (hj : j < 901) :
    ∃ (i : Nat) (f : EFacet) (t : Labels), out[i]? = some f ∧ labels14[i]? = some t ∧
      ECornerAt f t j (atFixed I p q H j) := by
  obtain ⟨i,t,ht,c⟩ := labels14_cover j hj
  obtain ⟨g,hg,_⟩ := rel2_get _ _ _ _ _ lab ht
  rw [List.getElem?_map] at hg
  obtain ⟨f,hf,_⟩ := Option.map_eq_some_iff.mp hg
  obtain ⟨a,b,e⟩ := face_value I H lab hf ht
  refine ⟨i,f,t,hf,ht,?_⟩
  rw [fixed_value I p q H hj]
  rcases c with rfl|rfl|rfl
  · exact .inl ⟨rfl,a⟩
  · exact .inr (.inl ⟨rfl,b⟩)
  · exact .inr (.inr ⟨rfl,e⟩)

theorem exterior_mem (lab : labelled I H out) {j : Nat} (hj : j < 901) :
    atFixed I p q H j ∈ fixedPoints out := by
  obtain ⟨i,f,t,hf,_,c⟩ := exposed I p q H lab hj
  obtain ⟨a,b,e⟩ := corners_mem out i f hf
  rcases c with ⟨_,k⟩ | ⟨_,k⟩ | ⟨_,k⟩
  · exact k ▸ a
  · exact k ▸ b
  · exact k ▸ e

theorem exterior_inj (support : FixedSupports out) (lab : labelled I H out)
    {i j : Nat} (hi : i < 901) (hj : j < 901)
    (e : atFixed I p q H i = atFixed I p q H j) : i = j := by
  obtain ⟨k,f,t,hf,ht,c⟩ := exposed I p q H lab hi
  obtain ⟨l,g,u,hg,hu,b⟩ := exposed I p q H lab hj
  exact (support.2.2.2.2.2.2.2.2 k l f g t u hf hg ht hu i j _ _ c b).mp e

end
end Bridge.Chart
