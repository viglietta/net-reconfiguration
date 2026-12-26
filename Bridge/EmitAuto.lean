import Bridge.EmitPlan
import Bridge.EmitWhole

namespace Bridge.Emit.Fixed.Tuning
open Complexity ConvexUnfolding
noncomputable section
variable (s : Tuning)

def qProgram : Unary s.q :=
  ((Unary.supplied s.lp).add (Unary.known 26)).add (Unary.times 2 Unary.count)

def pProgram : Unary s.p :=
  (s.qProgram.add (Unary.known 1000)).add (Unary.times 2 Unary.count)

theorem generated (I : Input) :
    Chain.Precision I.2.problem (lengthOf s.pProgram.run I) (lengthOf s.qProgram.run I) (s.L I) := by
  rw [s.pProgram.spec,s.qProgram.spec]
  exact s.fine I

def cProgram : Unary s.C where
  run := chart s.pProgram.run s.qProgram.run s.hp
  poly := chart_poly s.pProgram.poly s.qProgram.poly s.hp
  spec i := by
    rw [lengthOf,chart_spec _ _ s.hp i (s.generated i),s.pProgram.spec,s.qProgram.spec]
    rfl

def aProgram : Unary s.A :=
  emitA s.hp (((Unary.times 8 s.pProgram).add (Unary.known 80)).add (Unary.supplied s.ap))

def fProgram : Unary s.f :=
  let vertices := (Unary.known 901).add Unary.count
  let base := (Unary.times 2 vertices).add (Unary.times 8 s.cProgram)
  let frame := Unary.frame s.cProgram s.aProgram
  ((base.add frame).add (Unary.known 16)).add (Unary.supplied s.fp)

def lower : Unary s.needK :=
  let a := (Unary.times 2 s.pProgram).add (Unary.known 16)
  let b := (s.aProgram.add s.pProgram).add (Unary.known 4)
  (a.max b).add (Unary.supplied s.kp)

def kProgram : Unary s.k := by
  let output := emitK s.pProgram.poly s.qProgram.poly s.hp
    (fun i => ⟨_,s.generated i⟩) s.aProgram s.fProgram s.lower
  refine ⟨output.run,output.poly,?_⟩
  intro i
  rw [output.spec,s.pProgram.spec,s.qProgram.spec]
  rfl

def constructor := print s.pProgram.run s.qProgram.run s.hp s.kProgram.poly

theorem constructor_poly : PolyTime s.constructor :=
  print_poly s.pProgram.poly s.qProgram.poly s.hp s.kProgram.poly

theorem constructor_spec (I : Input) :
    s.constructor (word I) = points (Concrete.physical I.2 (s.p I) (s.q I) (s.k I)
      (Concrete.tail I.2 (s.H I) (s.k I))) := by
  rw [constructor,print_spec _ _ _ _ _ (s.generated I),s.pProgram.spec,s.qProgram.spec,s.kProgram.spec]
  rfl

end
end Bridge.Emit.Fixed.Tuning
