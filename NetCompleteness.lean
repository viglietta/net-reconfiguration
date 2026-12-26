import UniformInteger

namespace NetSpace
open Bridge Complexity

theorem uniform_membership (r : Rule) (k : Moves) :
    ∃ L : Language, TapeSpace.InPSPACE L ∧
      ∀ x : Instance, L x.word ↔ x.system.connects r k := by
  obtain ⟨L,l,u⟩ := membership (mode r) k.cap
  exact ⟨L,l,fun x => (u x).trans (x.rules r k).symm⟩

theorem simultaneous_reduction {A : Language} (s : TapeSpace.InPSPACE A) :
    ∃ f : Word → Word, PolyTime f ∧ ∀ w, ∃ x : Instance,
      f w = x.word ∧ x.integerTriangles ∧ x.system.strictEndpoints ∧
        x.system.twoDifferences ∧ ∀ r k, A w ↔ x.system.connects r k := by
  obtain ⟨f,p,h⟩ := Triangle.hardness A s
  obtain ⟨g,t,q⟩ := Triangle.Input.expand_poly
  refine ⟨_,t.comp p,?_⟩
  intro w
  obtain ⟨u,e,⟨lat,a,b,y,z⟩,answer⟩ := h w
  refine ⟨u.expand,(congrArg g e).trans (q u),u.integral lat,?_,?_,?_⟩
  · rw [u.graph_eq]
    exact ⟨y,z⟩
  · rw [u.graph_eq]
    exact ⟨a,b⟩
  · exact fun r k => (answer r k.cap).trans (u.same_answer r k).symm

theorem net_reconfiguration_pspace_complete (r : Rule) (k : Moves) :
    ∃ L : Language, TapeSpace.InPSPACE L ∧
      (∀ x : Instance, L x.word ↔ x.system.connects r k) ∧
      ∀ A : Language, TapeSpace.InPSPACE A →
        ∃ f : Word → Word, PolyTime f ∧ ∀ w,
          (∃ x : Instance, f w = x.word ∧ x.integerTriangles ∧
            x.system.strictEndpoints ∧ x.system.twoDifferences) ∧
          (A w ↔ L (f w)) := by
  obtain ⟨L,s,ok⟩ := uniform_membership r k
  refine ⟨L,s,ok,?_⟩
  intro A h
  obtain ⟨f,t,p⟩ := simultaneous_reduction h
  refine ⟨f,t,?_⟩
  intro w
  obtain ⟨x,e,l,b,m,q⟩ := p w
  refine ⟨⟨x,e,l,b,m⟩,?_⟩
  rw [e]
  exact (q r k).trans (ok x).symm

theorem every_decider_is_pspace_hard (r : Rule) (k : Moves) (L : Language)
    (h : ∀ x : Instance, x.integerTriangles → x.system.strictEndpoints →
      x.system.twoDifferences → (L x.word ↔ x.system.connects r k)) :
    ∀ A : Language, TapeSpace.InPSPACE A →
      ∃ f : Word → Word, PolyTime f ∧ ∀ w, A w ↔ L (f w) := by
  intro A s
  obtain ⟨f,p,q⟩ := simultaneous_reduction s
  refine ⟨f,p,?_⟩
  intro w
  obtain ⟨x,e,a,b,c,t⟩ := q w
  rw [e]
  exact (t r k).trans (h x a b c).symm

theorem complete (r : Rule) (k : Moves) :
    ∃ L : Language, Bridge.Complete L ∧
      ∀ x : Instance, L x.word ↔ x.system.connects r k := by
  obtain ⟨L,s,ok⟩ := uniform_membership r k
  exact ⟨L,⟨s,every_decider_is_pspace_hard r k L (fun x _ _ _ => ok x)⟩,ok⟩

end NetSpace
