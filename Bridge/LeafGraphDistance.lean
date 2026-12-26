import Bridge.LeafGraph
import Bridge.MetricPadding

namespace Bridge.Leaf
open SingleCut NCLGraph
open Emit.Fixed (word)
open Metric.Adjust (pad pad_length padded_four)
variable (G : Graph)

def paddedGraph : NCLWord.Input := pad ⟨G.edges,G.I⟩ 4

theorem padded_size :
    (paddedGraph G).2.nodes.length ≤ 7 * G.I.nodes.length := by
  have h : (paddedGraph G).2.nodes.length ≤ G.I.nodes.length + G.edges * 4 :=
    pad_length ⟨G.edges,G.I⟩ 4
  have := G.handshake
  omega

theorem graph_distance :
    Metric.Adjust.Printed (Integral.Adjust.compile (word (paddedGraph G))) (fun b =>
      ∃ y k, Path G.move G.I.start y k ∧
        y G.I.marked ≠ G.I.start G.I.marked ∧ 20*k + 28 ≤ b) := by
  have rel : G.move = Flip (Marked.valid G.I.nodes) :=
    funext fun _ => funext fun _ => propext Graph.move_iff.symm
  rw [rel]
  exact padded_four ⟨G.edges,G.I⟩ (graph_four G)

end Bridge.Leaf
