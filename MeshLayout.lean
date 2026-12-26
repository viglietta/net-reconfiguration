import MeshCorrect
import MeshTime
import ReachMask

namespace Mesh
open Bloom Bloom.Search Bloom.Search.Binary Bloom.Search.Binary.Gen Bloom.Search.Binary.Turn
open ConvexUnfolding.SectionE.RegisteredPairMaps
open Complexity (pairWords)
variable {X : Type} {w : X → Word} {n e : X → Nat}

theorem can_test (a : ∀ x, Data (n x) (e x)) (cut : ∀ x, Fin (e x) → Bool)
    (b : ∀ x, Grid (n x)) (h : Fast w (fun x => (a x).word)) (hc : Mask w cut)
    (hb : Mask w b) (P : Word → Prop) (hs : Bridge.TapeSpace.InPSPACE P) :
    Can w (fun x => Good (a x) (cut x) (rank (b x)) ∧
      P ((a x).output (cut x) (rank (b x)))) := by
  have valid : Can w (fun x => Good (a x) (cut x) (rank (b x))) :=
    (Can.bit (good_time h hc hb)).change fun _ => by
      simp only [Bool.and_eq_true,decide_eq_true_eq,Good,and_assoc]
  exact valid.and (Can.map hs (output_time h hc hb) fun _ => Iff.rfl)

theorem can_layout (a : ∀ x, Data (n x) (e x)) (cut : ∀ x, Fin (e x) → Bool)
    (h : Fast w (fun x => (a x).word)) (hc : Fast w (fun x => Bridge.hinges (cut x)))
    (P : Word → Prop) (hs : Bridge.TapeSpace.InPSPACE P) :
    Can w (fun x => ∃ p, Layout (a x) (cut x) p ∧ P (Target.code p (a x).vertices)) := by
  let Y := (x : X) × Grid (n x)
  let v (y : Y) := pairWords (w y.1) (Bridge.hinges y.2)
  have f : Fast v (fun y => w y.1) := front (Fast.self v)
  have r : Fast v (fun y => Bridge.hinges y.2) := back (Fast.self v)
  have t := can_test (w:=v) (fun y => a y.1) (fun y => cut y.1) (fun y => y.2)
    (h.via Sigma.fst f) (hc.via Sigma.fst f) r P hs
  have k := Len.mul ((n_time h).add (Len.const 1)) (n_time h)
  exact (Can.exists_mask (P:=fun x b => Good (a x) (cut x) (rank b) ∧
      P ((a x).output (cut x) (rank b))) k t).change fun _ => checker_iff P

end Mesh
