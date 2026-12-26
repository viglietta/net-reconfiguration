import Bridge.EmitUnary

namespace Bridge.Emit.Fixed
open Complexity ConvexUnfolding GuardErrors
noncomputable section

def budgetA (I : Input) (H a : Nat) :=
  max (Concrete.certificate I.2 H).error (max (2*N I+606) a)

def budgetK (I : Input) (p q H A f k : Nat) :=
  let width := GuardBudget.bits (GuardErrors.precision (Concrete.faces I.2) (Concrete.bits I.2 p q H) A)
  let guard := Disk.digits (2*N I)
  let root := Chain.Cuts.digits (N I) (Chain.Cuts.fractionBits (N I) f + 150)
  max (max (Concrete.certificate I.2 H).domain k)
    (max (2*N I+605) (width+width+max guard root+10))

variable {p q H : Word → Word} {a k f A : Input → Nat}

def emitA (hp : PolyTime H) (aa : Unary a) :
    Unary (fun i => budgetA i (lengthOf H i) (a i)) :=
  (error hp).max ((((Unary.times 2 Unary.count).add (Unary.known 606))).max aa)

def emitK (pp : PolyTime p) (pq : PolyTime q) (hp : PolyTime H)
    (fine : ∀ i, ∃ L, Chain.Precision i.2.problem (lengthOf p i) (lengthOf q i) L)
    (ap : Unary A) (fp : Unary f) (kp : Unary k) :
    Unary (fun i => budgetK i (lengthOf p i) (lengthOf q i) (lengthOf H i) (A i) (f i) (k i)) :=
  let width := Unary.frame (Unary.chartBits pp pq hp fine) ap
  let digits := Unary.side.max (Unary.root fp)
  let schedule := ((width.add width).add digits).add (Unary.known 10)
  ((domain hp).max kp).max (((Unary.times 2 Unary.count).add (Unary.known 605)).max schedule)

structure Bounds (I : Input) (p q H A f k : Nat) : Prop where
  error : (Concrete.certificate I.2 H).error ≤ A
  domain : (Concrete.certificate I.2 H).domain ≤ 2*k
  joint : 2*N I+606 ≤ A
  jointK : 2*N I+605 ≤ 2*k
  side : Enough (Concrete.faces I.2) (Concrete.bits I.2 p q H) A k (Disk.digits (2*N I))
  root : Enough (Concrete.faces I.2) (Concrete.bits I.2 p q H) A k
    (Chain.Cuts.digits (N I) (Chain.Cuts.fractionBits (N I) f + 150))

private theorem arithmetic (d k n w g r : Nat) :
    let y := max (max d k) (max (2*n+605) (w+w+max g r+10))
    k ≤ y ∧ d ≤ 2*y ∧ 2*n+605 ≤ 2*y ∧ w+w+g+10 ≤ 2*y ∧ w+w+r+10 ≤ 2*y := by
  dsimp only
  omega

theorem chosen (I : Input) (p q H f a k : Nat) :
    let A := budgetA I H a
    let K := budgetK I p q H A f k
    a ≤ A ∧ k ≤ K ∧ Bounds I p q H A f K := by
  intro A K
  have scale : (Concrete.certificate I.2 H).error ≤ A ∧ 2*N I+606 ≤ A ∧ a ≤ A := by
    unfold A budgetA
    omega
  obtain ⟨hk,hd,hj,hg,hr⟩ := arithmetic (Concrete.certificate I.2 H).domain k (N I)
    (GuardBudget.bits (GuardErrors.precision (Concrete.faces I.2) (Concrete.bits I.2 p q H) A))
    (Disk.digits (2*N I)) (Chain.Cuts.digits (N I) (Chain.Cuts.fractionBits (N I) f+150))
  exact ⟨scale.2.2,hk,⟨scale.1,hd,scale.2.1,hj,hg,hr⟩⟩

end
end Bridge.Emit.Fixed
