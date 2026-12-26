import Bridge.EmitCert
import Bridge.ChainDeterminants

namespace Bridge.Emit.Fixed
open Complexity ConvexUnfolding GateInit
noncomputable section

namespace Unary
variable {f g : Input → Nat}

def known (n : Nat) : Unary (fun _ => n) :=
  ⟨fun _ => ones n,const_poly _,fun _ => ones_length n⟩

def supplied {h : Word → Word} (p : PolyTime h) : Unary (lengthOf h) :=
  ⟨h,p,fun _ => rfl⟩

def add (a : Unary f) (b : Unary g) : Unary (fun i => f i + g i) where
  run w := a.run w ++ b.run w
  poly := cat_poly a.poly b.poly
  spec i := by
    rw [← a.spec i,← b.spec i]
    exact List.length_append

def max (a : Unary f) (b : Unary g) : Unary (fun i => Max.max (f i) (g i)) where
  run w := a.run w ++ (b.run w).drop (a.run w).length
  poly := cat_poly a.poly (drop_poly b.poly a.poly)
  spec i := by
    rw [← a.spec i,← b.spec i]
    simp only [lengthOf,List.length_append,List.length_drop]
    omega

def times (n : Nat) (a : Unary f) : Unary (fun i => n*f i) := by
  induction n with
  | zero => simp only [Nat.zero_mul]; exact known 0
  | succ n ih => simp only [Nat.succ_mul]; exact add ih a

def count : Unary N :=
  ⟨nTotal,nTotal_poly,fun i => nTotal_spec i.2⟩

def faces : Unary (fun i => Concrete.faces i.2) :=
  ((times 2 count).add (known 1)).add (known 1797)

def chartBits {p q H : Word → Word} (pp : PolyTime p) (pq : PolyTime q) (hp : PolyTime H)
    (fine : ∀ i, ∃ L, Chain.Precision i.2.problem (lengthOf p i) (lengthOf q i) L) :
    Unary (fun i => Concrete.bits i.2 (lengthOf p i) (lengthOf q i) (lengthOf H i)) where
  run := chart p q hp
  poly := chart_poly pp pq hp
  spec i := by
    obtain ⟨_,ok⟩ := fine i
    rw [lengthOf,chart_spec p q hp i ok]
    rfl

def frame {c a : Input → Nat} (C : Unary c) (A : Unary a) :
    Unary (fun i => GuardBudget.bits (GuardErrors.precision (Concrete.faces i.2) (c i) (a i))) :=
  let prec := ((faces.add (times 44 C)).add A).add (known 40)
  (times 9 prec).add (known 10)

def side : Unary (fun i => Disk.digits (2*N i)) :=
  let n := times 2 count
  (known Disk.sideBits).max ((n.add n).add (known 2036))

def root (F : Unary f) :
    Unary (fun i => Chain.Cuts.digits (N i) (Chain.Cuts.fractionBits (N i) (f i) + 150)) :=
  let n := times 2 count
  let bits := (((n.add (known 600)).add (known 17)).add F).add (known 150)
  ((n.add (known 607)).max bits).add (known 4)

end Unary
end
end Bridge.Emit.Fixed
