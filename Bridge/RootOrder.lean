import Bridge.PatchRadial
import Bridge.ForwardContacts

namespace Bridge.Forward.Fan.Root
open ConvexUnfolding MaskAdapter MaskPermutation TriangleSemantics PlaneRigidity
open SectionI SectionI.PropW SectionI.Strong SectionI.TheoremT
open SectionC.DyadicBounds SectionC.CircuitBounds RationalArea
open SingleCut Chain Chain.Cuts ColumnFaces
open Chain.Patch (dart)
noncomputable section
set_option maxRecDepth 15000
set_option maxHeartbeats 650000
open FanPath
variable {fs : List Bool} {x y z : Column.Triangle} {c a b u v : Nat}

inductive Pass (fs : List Bool) (c : Nat) : Column.Triangle → Column.Triangle → Prop where
  | one {x y : Column.Triangle} {v : Nat} : v ∈ source fs c → x ∈ faces fs → dart x v c →
      y ∈ faces fs → dart y c v → Pass fs c x y
  | trans {x y z : Column.Triangle} : Pass fs c x y → Pass fs c y z → Pass fs c x z

private theorem unique (hx : x ∈ faces fs) (hy : y ∈ faces fs)
    (p : dart x c a) (q : dart y c a) : x = y :=
  (Patch.coherent fs).uniq _ _ ((face_iff _ _).mp hx) ((face_iff _ _).mp hy) _ _ p q

private theorem advance {xs : List Nat} (path : via (arc fs c) a xs b)
    (subpath : xs ⊆ source fs c) (hx : x ∈ faces fs) (p : dart x c a)
    (hy : y ∈ faces fs) (q : dart y c v) (hv : v ∈ xs) : Pass fs c x y := by
  induction xs generalizing a x with
  | nil => contradiction
  | cons w ws ih =>
    obtain ⟨r,hr,left,right⟩ := path.1
    have e := unique hx hr p left
    subst r
    have node := subpath List.mem_cons_self
    rcases List.mem_cons.mp hv with rfl|mem
    · exact .one node hx right hy q
    obtain ⟨t,ht,g⟩ : ∃ t ∈ faces fs, dart t c w := by
      have h : ∃ u, arc fs c w u := by
        cases ws with
        | nil => exact ⟨_,path.2⟩
        | cons j js => exact ⟨_,path.2.1⟩
      obtain ⟨_,t,ht,g,_⟩ := h
      exact ⟨t,ht,g⟩
    exact .trans (.one node hx right ht g)
      (ih path.2 (fun _ m => subpath (List.mem_cons_of_mem _ m)) ht g mem)

private theorem compare {xs : List Nat} (path : via (arc fs c) a xs b)
    (subpath : xs ⊆ source fs c) (hx : x ∈ faces fs) (p : dart x c u)
    (hy : y ∈ faces fs) (q : dart y c v) (ne : x ≠ y)
    (hu : u = a ∨ u ∈ xs) (hv : v = a ∨ v ∈ xs) :
    Pass fs c x y ∨ Pass fs c y x := by
  induction xs generalizing a with
  | nil =>
    have eu : u = a := hu.resolve_right (by simp)
    have ev : v = a := hv.resolve_right (by simp)
    rw [ev,← eu] at q
    exact False.elim (ne (unique hx hy p q))
  | cons w ws ih =>
    rcases hu with rfl|h
    · rcases hv with rfl|k
      · exact False.elim (ne (unique hx hy p q))
      · exact .inl (advance path subpath hx p hy q k)
    rcases hv with rfl|k
    · exact .inr (advance path subpath hy q hx p h)
    exact ih path.2 (fun _ m => subpath (List.mem_cons_of_mem _ m))
      (List.mem_cons.mp h) (List.mem_cons.mp k)

theorem ordered (hc : c < 3) (hx : x ∈ faces fs) (cx : Column.corner x c)
    (hy : y ∈ faces fs) (cy : Column.corner y c) (ne : x ≠ y) :
    Pass fs c x y ∨ Pass fs c y x := by
  have outgoing (r : Column.Triangle) (m : Column.corner r c) : ∃ i, dart r c i := by
    rcases m with h|h|h
    · exact ⟨_,.inl ⟨h,rfl⟩⟩
    · exact ⟨_,.inr (.inl ⟨h,rfl⟩)⟩
    · exact ⟨_,.inr (.inr ⟨h,rfl⟩)⟩
  obtain ⟨_,p⟩ := outgoing _ cx
  obtain ⟨_,q⟩ := outgoing _ cy
  exact compare (run fs hc) (fun _ h => h) hx p hy q ne (locate fs hc hx p) (locate fs hc hy q)

end
end Bridge.Forward.Fan.Root
