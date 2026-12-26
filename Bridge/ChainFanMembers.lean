import Bridge.ChainFanPath

namespace Bridge.Chain.Cuts.FanPath
open ConvexUnfolding SectionI.Fib
open Patch ColumnFaces SingleCut

variable {w c : Nat}

private theorem distinct (z : Nat) (flags : List Bool) :
    (down z flags).Nodup ∧ (up z flags).Nodup ∧
    (∀ x ∈ down z flags, z ≤ x) ∧ (∀ x ∈ up z flags, z ≤ x) := by
  induction flags generalizing z with
  | nil => simp [down,up]
  | cons b bs ih =>
    obtain ⟨dn,un,dl,ul⟩ := ih (if b then z+2 else z+1)
    rw [down,up]
    refine ⟨List.nodup_append.mpr ⟨dn,?_,?_⟩,List.nodup_cons.mpr ⟨?_,un⟩,?_,?_⟩
    · cases b <;> simp
    · rintro i hi j hj rfl
      have := dl i hi
      cases b <;> simp at hj this <;> omega
    · intro h
      have := ul z h
      split at this <;> omega
    · intro i hi
      rcases List.mem_append.mp hi with h|h
      · have := dl i h
        split at this <;> omega
      · cases b <;> simp at h <;> omega
    · intro i hi
      rcases List.mem_cons.mp hi with rfl|h
      · exact Nat.le_refl _
      · have := ul i h
        split at this <;> omega

theorem source_simple (flags : List Bool) (c : Nat) :
    (source flags c).Nodup ∧ (∀ w ∈ source flags c, 3 ≤ w) := by
  obtain ⟨dn,un,dl,ul⟩ := distinct 4 flags
  unfold source
  split
  · refine ⟨List.nodup_append.mpr ⟨dn,by simp,?_⟩,?_⟩
    · rintro i hi j hj rfl
      have := dl i hi
      simp at hj
      omega
    · intro i hi
      rcases List.mem_append.mp hi with h|h
      · have := dl i h; omega
      · simp at h; omega
  split
  · refine ⟨List.nodup_cons.mpr ⟨fun h => by have := ul 3 h; omega,un⟩,?_⟩
    intro i hi
    rcases List.mem_cons.mp hi with rfl|h
    · exact Nat.le_refl _
    · have := ul i h; omega
  · simp

private theorem scan (bs : List Bool) (last z : Nat) (hl : 3 ≤ last) (hz : 3 ≤ z)
    (f : Column.Triangle) (hf : f ∈ series last z bs) (hc : c < 3) (e : dart f c w) :
    (c = 0 ∧ (w = 1 ∨ w ∈ down z bs)) ∨ (c = 1 ∧ (w = last ∨ w ∈ up z bs)) := by
  induction bs generalizing last z with
  | nil =>
    have : f = (0,1,last) := by simpa [series] using hf
    subst f
    simp only [dart] at e
    grind only
  | cons b bs ih =>
    rw [series,List.mem_append] at hf
    rw [down,up,List.mem_cons,List.mem_append]
    rcases hf with m|m
    · cases b <;> simp only [block,ite_true,Bool.false_eq_true,ite_false,List.mem_cons,
        List.not_mem_nil] at m ⊢ <;> unfold dart at e <;> grind only
    · have t := ih z _ hz (by split <;> omega) m
      grind only

theorem locate (flags : List Bool) (hc : c < 3) {f : Column.Triangle} (hf : f ∈ faces flags)
    (e : dart f c w) : w = start c ∨ w ∈ source flags c := by
  rw [faces,List.mem_append] at hf
  rcases hf with a|b
  · rcases List.mem_cons.mp a with rfl|a
    · simp only [dart] at e
      unfold start source
      grind only [List.mem_append,List.mem_cons]
    · have : f = (2,0,3) := by simpa using a
      subst f
      simp only [dart] at e
      unfold start source
      grind only [List.mem_append,List.mem_cons]
  · rcases scan flags 3 4 (by decide) (by decide) _ b hc e with ⟨rfl,h⟩|⟨rfl,h⟩
    · simp [source,start]; grind only
    · exact .inr (List.mem_cons.mpr h)

variable {ι : Type} {d : Problem ι} {p q L : Nat} {t : Table}

theorem subset (d : Problem ι) (hc : c < 3) {w : Nat} (hw : w ∈ source (Sequence.flags d) c) :
    Here d w := by
  obtain ⟨_,f,hf,u,_⟩ := next (run (Sequence.flags d) hc) hw
  have hi := (coherent _).below f ((face_iff _ _).mp hf) w (endpoints u).2
  rw [Column.size] at hi
  exact here_iff.mpr ⟨(source_simple _ c).2 _ hw,by have := Sequence.flags_count d; omega⟩

private theorem corners {v : Nat} {ts : List Column.Triangle} {xs ys : List Nat}
    (fan : Fan v ts xs ys) (ne : c ≠ v) (f : Column.Triangle) (h : f ∈ ts)
    (u : Column.corner f c) : c ∈ xs ∨ c ∈ ys := by
  induction fan with
  | nil => contradiction
  | @cons x y f ts xs ys s rest ih =>
    rcases List.mem_cons.mp h with rfl|tail
    · rcases s with rfl|rfl|rfl <;> simp only [Column.corner,List.mem_cons] at u ⊢ <;> grind only
    · exact (ih tail).imp (List.mem_cons_of_mem _) (List.mem_cons_of_mem _)

theorem incident (fine : Precision d p q L) (hw : Here d w) (ne : c ≠ w)
    {f : Column.Triangle} (hf : f ∈ faces (Sequence.flags d)) (e : dart f c w) :
    c ∈ ns d p q t w := by
  obtain ⟨v,m,rfl⟩ := hw
  obtain ⟨ts,star,_,fan,_⟩ := neighbors_spec d fine t.external v m
  obtain ⟨a,b⟩ := endpoints e
  have h := corners fan ne _ ((star _).mp ⟨hf,b⟩) a
  have r (xs : List Nat) : c ∈ Stars.rotate xs → c ∈ xs := by
    cases xs <;> simp [Stars.rotate] <;> grind only
  exact h.elim id (r _)

theorem matches_source (fine : Precision d p q L) (hc : c < 3) (hw : Here d w) :
    w ∈ source (Sequence.flags d) c ↔ c ∈ ns d p q t w := by
  have low := (here_iff.mp hw).1
  constructor
  · intro h
    obtain ⟨_,f,hf,u,_⟩ := next (run (Sequence.flags d) hc) h
    exact incident fine hw (by omega) hf u
  · intro h
    obtain ⟨_,_,_,g,hg,_,_,e,_⟩ := link fine hw h
    exact (locate _ hc hg e).resolve_left (by unfold start; grind only)

end Bridge.Chain.Cuts.FanPath
