import Bridge.InsertedEdges
import Bridge.Obstruction

namespace Bridge.FlagEdges
open ConvexUnfolding.MaskAdapter (Mesh)
open ConvexUnfolding.SectionI.H1Cert
open Bridge.InsertedEdges Bridge.Column

def sorted (x y : Nat) : Edge := (min x y,max x y)

theorem pair_iff {x y a b : Nat} :
    Hinge.Pair x y a b ↔ sorted x y = sorted a b := by
  simp only [Hinge.Pair,sorted,Prod.mk.injEq]
  omega

theorem sorted_eq {x y : Nat} (h : x < y) : sorted x y = (x,y) := by
  unfold sorted
  rw [Nat.min_eq_left (Nat.le_of_lt h),Nat.max_eq_right (Nat.le_of_lt h)]

variable {M : Mesh} (F : Frame M)
def endpoints (e : Nat) := sorted (F.index.left e) (F.index.right e)

theorem label {x y : Nat} :
    Dual.IntEdge corner (build F.flags).faces x y ↔
      ∃ e ∈ F.patch.edges, endpoints F e = sorted x y := by
  constructor
  · rintro ⟨ne,f,g,hf,hg,fg,fx,fy,gx,gy⟩
    obtain ⟨e,mem,p,_⟩ := F.index.label f g x y hf hg fg ne fx fy gx gy
    exact ⟨e,mem,pair_iff.mp p⟩
  · rintro ⟨e,mem,p⟩
    obtain ⟨f,g,hf,hg,fg,_,_,ne,fx,fy,gx,gy⟩ := F.index.row e mem
    change sorted _ _ = _ at p
    rcases pair_iff.mpr p with ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩
    · exact ⟨ne,f,g,hf,hg,fg,fx,fy,gx,gy⟩
    · exact ⟨Ne.symm ne,f,g,hf,hg,fg,fy,fx,gy,gx⟩

theorem unique {e f : Nat} (he : e ∈ F.patch.edges) (hf : f ∈ F.patch.edges)
    (same : endpoints F e = endpoints F f) : e = f :=
  F.index.unique e he f hf (pair_iff.mpr same)

private theorem injective {es : List Nat} (sub : es ⊆ F.patch.edges) (nd : es.Nodup) :
    (es.map (endpoints F)).Nodup := by
  induction es with
  | nil => simp
  | cons a es ih =>
    have au := sub (List.mem_cons_self ..)
    have tail : es ⊆ F.patch.edges := fun _ h => sub (List.mem_cons_of_mem _ h)
    obtain ⟨no,rest⟩ := List.nodup_cons.mp nd
    refine List.nodup_cons.mpr ⟨?_,ih tail rest⟩
    intro hit
    obtain ⟨e,he,eq⟩ := List.mem_map.mp hit
    exact no (unique F (tail he) au eq ▸ he)

theorem permutation : (F.patch.edges.map (endpoints F)).Perm (edges F.flags) := by
  have nd := F.patch_sub.nodup (F.partition.symm.nodup List.nodup_range)
  have n := injective F (es := F.patch.edges) (fun _ h => h) nd
  apply (List.perm_ext_iff_of_nodup n (distinct F.flags)).mpr
  rintro ⟨x,y⟩
  rw [edge_iff]
  constructor
  · intro mem
    obtain ⟨e,he,eq⟩ := List.mem_map.mp mem
    obtain ⟨_,_,_,_,_,_,_,ne,_⟩ := F.index.row e he
    have lt : x < y := by
      simp only [endpoints,sorted,Prod.mk.injEq] at eq
      omega
    exact ⟨lt,(label F).mpr ⟨e,he,eq.trans (sorted_eq lt).symm⟩⟩
  · rintro ⟨lt,inside⟩
    obtain ⟨e,he,eq⟩ := (label F).mp inside
    exact List.mem_map.mpr ⟨e,he,eq.trans (sorted_eq lt)⟩

theorem count : F.patch.edges.length = 3 * F.N := by
  have eq := (permutation F).length_eq
  rw [List.length_map,InsertedEdges.length] at eq
  exact eq

def find? (x y : Nat) := F.patch.edges.find? (fun e => endpoints F e == sorted x y)

theorem find?_iff {x y e : Nat} :
    find? F x y = some e ↔ e ∈ F.patch.edges ∧
      Hinge.Pair (F.index.left e) (F.index.right e) x y := by
  unfold find?
  rw [pair_iff]
  constructor
  · intro found
    have p := List.find?_some found
    exact ⟨List.mem_of_find?_eq_some found,eq_of_beq p⟩
  · rintro ⟨he,p⟩
    have hit : (F.patch.edges.find? (fun j => endpoints F j == sorted x y)).isSome = true :=
      List.find?_isSome.mpr ⟨e,he,beq_iff_eq.mpr p⟩
    obtain ⟨f,q⟩ := Option.isSome_iff_exists.mp hit
    have hf := List.mem_of_find?_eq_some q
    have atHit := List.find?_some q
    have same : endpoints F f = sorted x y := eq_of_beq atHit
    exact (unique F hf he (same.trans p.symm)) ▸ q

theorem find?_present (x y : Nat) :
    (find? F x y).isSome = true ↔ Dual.IntEdge corner (build F.flags).faces x y := by
  rw [Option.isSome_iff_exists,label]
  exact exists_congr (fun _ => (find?_iff F).trans (and_congr_right fun _ => pair_iff))

theorem lookup {p : Edge} (h : p ∈ edges F.flags) :
    ∃ e : Fin M.edges.length, find? F p.1 p.2 = some e.val := by
  obtain ⟨x,y⟩ := p
  have ok := ((edge_iff F.flags x y).mp h).2
  obtain ⟨e,eq⟩ := Option.isSome_iff_exists.mp ((find?_present F x y).mpr ok)
  have mem := ((find?_iff F).mp eq).1
  exact ⟨⟨e,F.label (F.patch_sub.subset mem)⟩,eq⟩

end Bridge.FlagEdges
