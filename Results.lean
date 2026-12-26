import DistanceTransfer
import TotalLanguage

namespace NetSpace.Results
open Bridge SingleCut Complexity ConvexUnfolding
open Bridge.NetReconfiguration (shortest)
open NCLGraph
set_option maxRecDepth 18000
set_option maxHeartbeats 1100000

theorem theorem_one :
    Bridge.Complete (netLanguage .weak .exchange) ∧
    Bridge.Complete (netLanguage .strict .exchange) ∧
    Bridge.Complete (netLanguage .weak .leafPivot) ∧
    Bridge.Complete (netLanguage .strict .leafPivot) ∧
    Bridge.Complete (netLanguage .weak .leafPivotAtDegreeAtMostFive) ∧
    Bridge.Complete (netLanguage .strict .leafPivotAtDegreeAtMostFive) ∧
    (∀ r k w, netLanguage r k w ↔
      ∃ x : Instance, w = x.word ∧ x.system.isNet r x.start ∧ x.system.isNet r x.goal ∧
        Reach (x.system.step r k) x.start x.goal) ∧
    (∀ r k w, (¬∃ x : Instance, w = x.word ∧ x.system.isNet r x.start ∧ x.system.isNet r x.goal) →
      ¬netLanguage r k w) ∧
    (∀ r k (x : Instance), netLanguage r k x.word ↔ x.system.connects r k) ∧
    ∀ A : Language, TapeSpace.InPSPACE A →
      ∃ f : Word → Word, PolyTime f ∧ ∀ w, ∃ x : Instance,
        f w = x.word ∧ x.integerTriangles ∧ x.system.strictEndpoints ∧
        x.system.twoDifferences ∧ ∀ r k, (A w ↔ netLanguage r k (f w)) ∧
          (A w ↔ x.system.connects r k) := by
  have h (r k) : Bridge.Complete (netLanguage r k) :=
    ⟨total_membership r k,
      every_decider_is_pspace_hard r k _ (fun x _ _ _ => netLanguage_iff r k x)⟩
  refine ⟨h _ _,h _ _,h _ _,h _ _,h _ _,h _ _,fun _ _ _ => Iff.rfl,?_,netLanguage_iff,?_⟩
  · rintro r k w bad ⟨x,e,u,v,_⟩
    exact bad ⟨x,e,u,v⟩
  intro A s
  obtain ⟨f,t,p⟩ := simultaneous_reduction s
  refine ⟨f,t,?_⟩
  intro w
  obtain ⟨x,e,i,u,b,q⟩ := p w
  refine ⟨x,e,i,u,b,fun r k => ⟨?_,q r k⟩⟩
  rw [e]
  exact (q r k).trans (netLanguage_iff r k x).symm

theorem theorem_two {n : Nat} (positive : 0 < n) :
    ∃ x : Instance, x.integerTriangles ∧ x.n + 1 ≤ 62110 + 156*n + 72*(n*(26*n+7)) ∧
      x.system.strictEndpoints ∧ x.system.twoDifferences ∧
      x.system.sameMinimum x.start x.goal ((24*n+18)*2^n + 28) := by
  obtain ⟨_,_,_,_,_,p,g,f,u,v,l,r,q⟩ := NetReconfiguration.theorem_two positive
  obtain ⟨x,i,e,h,t,d⟩ := Triangle.Input.pair_of_nets p g u v l r
  exact ⟨x,i,e.trans_le f,h,t,(d _).mp q⟩

theorem theorem_three (G : Graph) :
    ∃ (x : Instance) (N : GraphPairs.Orientation G → x.system.Cuts),
      x.integerTriangles ∧ x.n + 1 ≤ 62188 + 414*G.edges ∧
      ∀ b c, Marked.valid G.I.nodes b → Marked.valid G.I.nodes c →
        x.system.isNet .strict (N b) ∧ x.system.isNet .strict (N c) ∧
        (N b = N c → b = c) ∧
        (∀ d, shortest G.move b c d → x.system.sameMinimum (N b) (N c) (10*d)) ∧
        (¬Reach G.move b c → ∀ r k, ¬Reach (x.system.step r k) (N b) (N c)) := by
  obtain ⟨m,w,D,N,p,g,f,q⟩ := NetReconfiguration.theorem_three G
  have start := (q _ _ G.I.legal G.I.legal).1
  obtain ⟨M,r,lat,rfl⟩ := Triangle.Input.data_of_net p g start
  let x : Triangle.Input := ⟨w,D,M,p,r,N G.I.start,N G.I.start⟩
  refine ⟨x.expand,N,x.integral lat,x.count_faces.trans_le f,?_⟩
  intro b c u v
  obtain ⟨first,last,inj,cost,apart⟩ := q b c u v
  refine ⟨(x.original_net _ _).mpr first,(x.original_net _ _).mpr last,inj,
    fun d h => (x.distances _ _ _).mpr (cost d h),?_⟩
  intro no rule k path
  have e := x.expand.system.forget rule k path
  rw [x.original_steps] at e
  exact apart no rule e

theorem marked_edge (G : Graph) :
    ∃ x : Instance, x.integerTriangles ∧ x.n + 1 ≤ max 5038 (1948 + 144*G.edges) ∧
      x.system.strictEndpoints ∧ x.system.twoDifferences ∧
      ∀ d, (∃ y, Leaf.Path G.move G.I.start y d ∧ y G.I.marked ≠ G.I.start G.I.marked) →
        (∀ y k, Leaf.Path G.move G.I.start y k → y G.I.marked ≠ G.I.start G.I.marked → d ≤ k) →
        x.system.sameMinimum x.start x.goal (20*d+28) := by
  obtain ⟨_,_,_,_,_,p,g,f,u,v,l,r,q⟩ := NetReconfiguration.marked_edge G
  obtain ⟨x,i,e,h,t,z⟩ := Triangle.Input.pair_of_nets p g u v l r
  exact ⟨x,i,e.trans_le f,h,t,fun d a b => (z _).mp (q d a b)⟩

theorem no_polynomial_bound (C degree : Nat) :
    ∃ (x : Instance) (d : Nat), x.integerTriangles ∧ x.system.strictEndpoints ∧
      x.system.twoDifferences ∧ x.system.sameMinimum x.start x.goal d ∧
      C * ((x.n + 1) + 1)^degree < d := by
  obtain ⟨_,_,_,_,_,d,p,g,u,v,l,r,q,lo⟩ := NetReconfiguration.no_polynomial_bound C degree
  obtain ⟨x,i,e,h,t,z⟩ := Triangle.Input.pair_of_nets p g u v l r
  exact ⟨x,d,i,h,t,(z d).mp q,by rwa [e]⟩

theorem one_missing_cut_each_way (x : Instance) (r : Rule)
    (u : x.system.isNet r x.start) (v : x.system.isNet r x.goal)
    (left : ∃ i, ∀ k, x.start k = true ∧ x.goal k = false ↔ k = i)
    (right : ∃ j, ∀ k, x.goal k = true ∧ x.start k = false ↔ k = j) :
    x.system.step r .exchange x.start x.goal := by
  obtain ⟨i,p⟩ := left
  obtain ⟨j,q⟩ := right
  obtain ⟨s,t⟩ := (p i).mpr rfl
  obtain ⟨a,b⟩ := (q j).mpr rfl
  refine ⟨u,v,⟨i,j,s,t,b,a,?_⟩,trivial⟩
  intro k h g
  cases l : x.start k <;> cases m : x.goal k
  · rfl
  · exact (g ((q k).mp ⟨m,l⟩)).elim
  · exact (h ((p k).mp ⟨l,m⟩)).elim
  · rfl

theorem disconnected :
    ∃ x : Instance, x.integerTriangles ∧ x.system.strictEndpoints ∧
      x.system.twoDifferences ∧ ∀ r k, ¬Reach (x.system.step r k) x.start x.goal := by
  obtain ⟨_,⟨m,w,b,c,rfl,g,l,r,u,v⟩,no⟩ := NetReconfiguration.disconnected
  obtain ⟨D,M,p,h,lat⟩ := g
  have sz : m = M.edges.length := by
    obtain ⟨N,s,eq,_⟩ := u
    rw [BinaryTarget.parseMesh,p] at s
    have e : N = M := Option.some.inj (s.symm.trans h)
    exact eq.trans (by rw [e])
  subst m
  let x : Triangle.Input := ⟨w,D,M,p,h,b,c⟩
  refine ⟨x.expand,x.integral lat,⟨(x.original_net _ _).mpr u,
    (x.original_net _ _).mpr v⟩,⟨l,r⟩,?_⟩
  intro rule k path
  have e := x.expand.system.forget rule k path
  rw [x.original_steps] at e
  exact no rule ⟨w,M,b,c,x.parsed_mesh,rfl,
    (net_iff Rat rule _ _).mp ((conditions Rat rule).2 u),
    (net_iff Rat rule _ _).mp ((conditions Rat rule).2 v),e⟩

theorem many_common_cuts (k : Nat) :
    ∃ x : Instance, x.integerTriangles ∧ x.system.strictEndpoints ∧
      x.system.twoDifferences ∧
      Reach (x.system.step .strict .leafPivotAtDegreeAtMostFive) x.start x.goal ∧
      ¬Reach (fun b c => x.system.step .weak .exchange b c ∧
        x.system.missingCommon b ≤ k) x.start x.goal := by
  obtain ⟨m,w,D,b,c,p,g,l,r,u,v,existsPath,no⟩ := NetReconfiguration.many_common_cuts k
  obtain ⟨M,h,lat,rfl⟩ := Triangle.Input.data_of_net p g u
  let x : Triangle.Input := ⟨w,D,M,p,h,b,c⟩
  refine ⟨x.expand,x.integral lat,⟨(x.original_net _ _).mpr u,
    (x.original_net _ _).mpr v⟩,⟨l,r⟩,?_,?_⟩
  · rw [x.original_steps]
    exact existsPath
  · rw [x.original_steps]
    exact no

end NetSpace.Results
