import Bridge.Refinements

namespace Bridge.Geometric
open Complexity ConvexUnfolding SingleCut Lean.Grind Std
variable (K : Type) [Field K] [LE K] [LT K] [LawfulOrderLT K] [IsLinearOrder K] [OrderedRing K]
variable {m : Nat}

def Exchange (r : Rule) (bits : Word) (a b : Masks.Mask m) : Prop :=
  Net K r bits a ∧ Net K r bits b ∧
    ∃ i j, a i = true ∧ b i = false ∧ a j = false ∧ b j = true ∧
      ∀ k, k ≠ i → k ≠ j → a k = b k

def language (r : Rule) : Language := fun w =>
  ∃ (bits : Word) (M : MaskAdapter.Mesh) (a z : Masks.Mask M.edges.length),
    BinaryTarget.parseMesh bits = some M ∧ w = Binary.instanceWord bits a z ∧
    Net K r bits a ∧ Net K r bits z ∧ Reach (Exchange K r bits) a z

theorem exchange_eq (r : Rule) (bits : Word) :
    Exchange (m:=m) K r bits = Masks.Step (valid r bits) := by
  funext a b
  exact propext (by simp only [Exchange,Masks.Step,net_iff K])

theorem language_eq (r : Rule) : language K r = Binary.language r := by
  funext w
  apply propext
  simp only [language,Binary.exact,correct K,exchange_eq]

theorem complete (r : Rule) : Complete (language K r) := by
  rw [language_eq]
  refine ⟨membership r, ?_⟩
  intro A h
  obtain ⟨f,fast,all⟩ := Refinements.reduction A h
  exact ⟨f,fast,fun w => ((all w).2 r).1⟩

theorem reduction (A : Language) (h : TapeSpace.InPSPACE A) :
    ∃ f : Word → Word, PolyTime f ∧ ∀ w, ∃ (k : Nat) (mesh : Word) (a z : Masks.Mask k),
      f w = Binary.instanceWord mesh a z ∧ Integral.IntegerMesh mesh ∧
      Metric.Adjust.Two a z ∧ Metric.Adjust.Two z a ∧ Net K .strict mesh a ∧ Net K .strict mesh z ∧
      ∀ r : Rule, A w ↔ Reach (Exchange K r mesh) a z := by
  obtain ⟨f,fast,all⟩ := Refinements.reduction A h
  refine ⟨f,fast,?_⟩
  intro w
  obtain ⟨⟨k,bits,a,z,e,grid,az,za,first,last⟩,ok⟩ := all w
  refine ⟨k,bits,a,z,e,grid,az,za,(same_nets K _ _ _).mpr first,(same_nets K _ _ _).mpr last,?_⟩
  intro r
  have strict := first
  obtain ⟨M,parse,size,_⟩ := first
  rw [(ok r).1,e,Binary.on_mesh r parse size,correct K,exchange_eq]
  exact ⟨fun path => path.2.2,fun path =>
    ⟨(net_iff K r bits a).mp ((conditions Rat r).2 strict),
     (net_iff K r bits z).mp ((conditions Rat r).2 last),path⟩⟩

end Bridge.Geometric
