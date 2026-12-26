import Bridge.Refinements
import Blooming.BitMachineBoolean

namespace NetSpace.Triangle
open Bridge SingleCut Complexity ConvexUnfolding
open ConvexUnfolding.SectionI.Strong
open Bloom.Search.Binary.Turn Bloom.Search.Binary.Gen

set_option maxRecDepth 18000
set_option maxHeartbeats 1400000

structure Input where
  bits : Word
  data : BinaryTarget.Data
  mesh : MaskAdapter.Mesh
  parsed : BinaryTarget.parse bits = some data
  good : BinaryTarget.meshFromData data = some mesh
  a : Masks.Mask mesh.edges.length
  b : Masks.Mask mesh.edges.length

namespace Input

abbrev Cut (x : Input) := Masks.Mask x.mesh.edges.length

def fullWord (x : Input) := Binary.instanceWord x.bits x.a x.b

theorem parsed_mesh (x : Input) : BinaryTarget.parseMesh x.bits = some x.mesh := by
  rw [BinaryTarget.parseMesh,x.parsed]
  exact x.good

def net (x : Input) (r : Rule) (a : x.Cut) :=
  (hinges a).count true + 1 = x.mesh.faces.length ∧
  MaskAdapter.MaskConnected x.mesh (hinges a) ∧
  MaskAdapter.Geometric (K := ℝ) x.mesh (hinges a) ∧
  (r = .strict → StrongTarget.StrongDevelopment (K := ℝ) x.mesh (hinges a))

def exchange (x : Input) (r : Rule) (a b : x.Cut) :=
  x.net r a ∧ x.net r b ∧
  ∃ i j, a i = true ∧ b i = false ∧ a j = false ∧ b j = true ∧
    ∀ k, k ≠ i → k ≠ j → a k = b k

def allowedPivot (x : Input) (cap : Bool) (a b : x.Cut) :=
  ∃ v, (cap = true → Pivot.small x.mesh.edges.length x.data v) ∧
    ∃ i j, i ≠ j ∧ Leaf.Sole (Pivot.actual x.data) v a i ∧ Leaf.Sole (Pivot.actual x.data) v b j

def step (x : Input) (r : Rule) : Option Bool → x.Cut → x.Cut → Prop
  | none => x.exchange r
  | some cap => fun a b => x.exchange r a b ∧ x.allowedPivot cap a b

def problem (x : Input) (r : Rule) (how : Option Bool) :=
  x.net r x.a ∧ x.net r x.b ∧ Reach (x.step r how) x.a x.b

def close (x : Input) :=
  Integral.Lattice x.data ∧
  Bridge.Metric.Adjust.Two x.a x.b ∧ Bridge.Metric.Adjust.Two x.b x.a ∧
  x.net .strict x.a ∧ x.net .strict x.b

theorem net_eq (x : Input) (r : Rule) (a : x.Cut) :
    Net ℝ r x.bits a ↔ x.net r a := by
  constructor
  · rintro ⟨M,p,_,h⟩
    have e := Option.some.inj (p.symm.trans x.parsed_mesh)
    subst M
    exact h
  · exact fun h => ⟨x.mesh,x.parsed_mesh,rfl,h⟩

theorem strict_to_rule (x : Input) (r : Rule) (a : x.Cut) :
    x.net .strict a → x.net r a := by
  intro h
  exact ⟨h.1,h.2.1,h.2.2.1,fun _ => h.2.2.2 rfl⟩

theorem exchange_eq (x : Input) (r : Rule) :
    x.exchange r = Masks.Step (valid r x.bits) := by
  funext a b
  exact propext (by simp only [exchange,Masks.Step,net_iff ℝ,x.net_eq])

theorem step_some (x : Input) (r : Rule) (cap : Bool) :
    x.step r (some cap) = Pivot.PivotStep cap r x.bits x.data := by
  funext a b
  apply propext
  simp only [step,exchange_eq,Pivot.PivotStep,Leaf.Step,allowedPivot]
  apply and_congr_right
  intro _
  constructor
  · rintro ⟨v,small,i,j,ne,l,q⟩
    have eq (e : Fin x.mesh.edges.length) :
        Pivot.Scan.eligible cap x.data v e ↔ Pivot.actual x.data v e :=
      ⟨fun h => h.2,fun h => ⟨small,h⟩⟩
    refine ⟨v,i,j,ne,?_,?_⟩
    · intro e
      rw [eq,l]
    · intro e
      rw [eq,q]
  · rintro ⟨v,i,j,ne,l,q⟩
    have small := ((l i).mpr rfl).1.1
    have eq (e : Fin x.mesh.edges.length) :
        Pivot.actual x.data v e ↔ Pivot.Scan.eligible cap x.data v e :=
      ⟨fun h => ⟨small,h⟩,fun h => h.2⟩
    refine ⟨v,small,i,j,ne,?_,?_⟩
    · intro e
      rw [eq,l]
    · intro e
      rw [eq,q]

end Input

def target (r : Rule) : Option Bool → Language
  | none => Binary.language r
  | some cap => Pivot.language cap r

theorem target_member (r : Rule) (how : Option Bool) : TapeSpace.InPSPACE (target r how) := by
  cases how with
  | none => exact Bridge.membership r
  | some cap => exact Pivot.membership cap r

theorem target_iff (x : Input) (r : Rule) (how : Option Bool) :
    target r how x.fullWord ↔ x.problem r how := by
  cases how with
  | none =>
    rw [target,Input.fullWord,Binary.on_mesh r x.parsed_mesh rfl,correct ℝ,
      x.net_eq,x.net_eq,Input.problem,Input.step,x.exchange_eq]
  | some cap =>
    rw [target,Input.fullWord,Pivot.on_mesh cap r x.parsed x.good rfl,
      ← same_nets ℝ,← same_nets ℝ,x.net_eq,x.net_eq,Input.problem,x.step_some]

theorem fullHardness (A : Language) (h : TapeSpace.InPSPACE A) :
    ∃ f : Word → Word, PolyTime f ∧ ∀ w, ∃ x : Input,
      f w = x.fullWord ∧ x.close ∧ ∀ r how, A w ↔ x.problem r how := by
  obtain ⟨f,t,all⟩ := Refinements.reduction A h
  refine ⟨f,t,?_⟩
  intro w
  obtain ⟨out,answer⟩ := all w
  obtain ⟨m,bits,a,b,eq,⟨data,mesh,parsed,good,lat⟩,l,r,start,finish⟩ := out
  have sz : m = mesh.edges.length := by
    obtain ⟨M,p,size,_⟩ := start
    rw [BinaryTarget.parseMesh,parsed] at p
    have e : mesh = M := Option.some.inj (good.symm.trans p)
    rw [e]
    exact size
  subst m
  let x : Input := ⟨bits,data,mesh,parsed,good,a,b⟩
  have output : f w = x.fullWord := eq
  refine ⟨x,output,⟨lat,l,r,(x.net_eq _ _).mp ((same_nets ℝ _ _ _).mpr start),
    (x.net_eq _ _).mp ((same_nets ℝ _ _ _).mpr finish)⟩,?_⟩
  intro rule how
  rw [← target_iff,← output]
  cases how with
  | none => exact (answer rule).1
  | some cap => exact (answer rule).2 cap

end NetSpace.Triangle
