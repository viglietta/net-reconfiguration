import Bridge.CertifiedReverse
import Bridge.ClearancePlan
import Bridge.EmitInfo

namespace Bridge.Emit.Fixed
open SingleCut Complexity
noncomputable section
set_option maxRecDepth 16000
set_option maxHeartbeats 1100000

theorem Tuning.compiled_data (s : Tuning) (I : Input) (draw : s.Forward I) :
    Nonempty (Assembled.Data I.2 (s.writeMesh (word I))) :=
  Assembled.from_points I.2 (s.physical I ⟨s.metric I, s.movingArea I,
    s.fixedArea I, s.areas I, s.roots_of_windows I (s.reverse I), draw⟩)

def compile : Word → Word := Emit.emit standard.writeMesh

theorem compile_poly : PolyTime compile := Emit.emit_poly standard.writeMesh_poly

end
end Bridge.Emit.Fixed
