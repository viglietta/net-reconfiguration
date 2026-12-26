import ValidationIncidence
import ValidationPoints
import GeoValid

namespace NetSpace.Validation
open Bloom Spatial Search.Binary Search.Binary.Gen Search.Binary.Turn Plan.EmitPlane
open Mesh Geometry
open Complexity (pairWords)
open ConvexUnfolding.SectionI.Reg (rep)
open ConvexUnfolding.SectionF.RegisteredListFold (encodeList)
noncomputable section
set_option maxHeartbeats 1200000
set_option maxRecDepth 8000

variable {X Y : Type} {w : X → Word} {v : Y → Word} {n e : X → Nat}
  {a : ∀ x, Mesh.Data (n x) (e x)}

theorem Table.check (h : Table w a) : Can w (fun x => Valid (a x)) := by
  refine (h.volume.and (h.facets.and (h.extreme.and (h.high.and (h.low.and h.incidence))))).change ?_
  intro x
  constructor
  · rintro ⟨v,f,r,u,l,d,c,i,t,p,q,b,m⟩
    exact ⟨v,f,d,c,r,u,l,i,t,p,q,b,m⟩
  · intro z
    exact ⟨z.volume,z.facets,z.extreme,z.high,z.low,z.distinct,z.contained,z.index,
      z.ends,z.pin,z.pair,z.corners,z.complete⟩

theorem check_record : Can Record.word (fun x => Valid x.mesh) :=
  Table.check (a:=Record.mesh) (Mesh.front (Fast.self Record.word))

end
end NetSpace.Validation
