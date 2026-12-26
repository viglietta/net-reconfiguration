import Bridge.EmitBody

namespace Bridge.Tri
open ConvexUnfolding BinaryTarget SectionI.Interface SectionI.Reg

private theorem payload (w : Word) :
    BinarySource.binaryTail (evalBits 1 w) = w := by
  rw [← List.reverse_reverse w]
  generalize w.reverse = t
  induction t with
  | nil => simp [BinarySource.binaryTail,evalBits]
  | cons b u ih =>
    rw [List.reverse_cons]
    generalize u.reverse = w' at ih ⊢
    have hp := evalBits_pos 1 w' (by decide)
    rw [BinarySource.evalBits_append, evalBits, evalBits]
    rw [BinarySource.binaryTail, ite_eq_right (show ¬ 2 * evalBits 1 w' + bitValue b ≤ 1 by omega)]
    have hd : (2 * evalBits 1 w' + bitValue b) / 2 = evalBits 1 w' := by
      cases b <;> simp [bitValue] <;> omega
    rw [hd, ih]
    cases b <;> simp [bitValue] <;> omega

private theorem canonicalNat {n : Nat} {w z : Word} (h : NatSyntax n w z) :
    w = BinarySource.encodeNat n ++ z := by
  obtain ⟨_, ⟨p, rfl, hp⟩, rfl⟩ := h
  rw [BinarySource.encodeNat, hp, payload]

private theorem canonicalRat {q : RationalCode} {w z : Word} (h : RatSyntax q w z) :
    w = encodeRat q ++ z := by
  obtain ⟨_, _, rfl, hn, hd, _⟩ := h
  rw [canonicalNat hn, canonicalNat hd]
  simp [encodeRat]

private theorem canonicalVertex {v : VertexCode} {w z : Word} (h : VertexSyntax v w z) :
    w = encodeVertex v ++ z := by
  obtain ⟨_, _, hx, hy, hz⟩ := h
  rw [canonicalRat hx, canonicalRat hy, canonicalRat hz]
  simp [encodeVertex]

private theorem canonicalFace {f : FaceCode} {w z : Word} (h : FaceSyntax f w z) :
    w = encodeFace f ++ z := by
  obtain ⟨_, _, _, ha, hb, hc, hq⟩ := h
  rw [canonicalNat ha, canonicalNat hb, canonicalNat hc, canonicalRat hq]
  simp [encodeFace]

private theorem canonicalSeq {α : Type} {p : α → Word → Word → Prop} {f : α → Word}
    (hc : ∀ {a w z}, p a w z → w = f a ++ z)
    {xs : List α} {w z : Word} (h : SequenceSyntax p xs w z) :
    w = xs.flatMap f ++ z := by
  induction h with
  | nil => rfl
  | cons hh _ ih => rw [hc hh, ih, List.flatMap_cons, List.append_assoc]

private theorem seqAll {α : Type} {p : α → Word → Word → Prop} {f : α → Prop}
    (hc : ∀ {a w z}, p a w z → f a)
    {xs : List α} {w z : Word} (h : SequenceSyntax p xs w z) : ∀ x ∈ xs, f x := by
  induction h with
  | nil => simp
  | cons hh _ ih => exact List.forall_mem_cons.mpr ⟨hc hh, ih⟩

theorem canonicalSyntax {mesh : Word} {d : Data} (h : parse mesh = some d) :
    mesh = encodeData d ∧ DataCanonical d := by
  obtain ⟨_, _, _, _, h0, h1, h2, h3, h4⟩ := (parse_iff_syntax _ _).mp h
  constructor
  · rw [h0, canonicalNat h1, canonicalSeq (p:=VertexSyntax) (f:=encodeVertex) canonicalVertex h2, canonicalNat h3,
      canonicalSeq (p:=FaceSyntax) (f:=encodeFace) canonicalFace h4]
    simp [encodeData]
  · constructor
    · refine seqAll (f := fun v : VertexCode => v.x.Canonical ∧ v.y.Canonical ∧ v.z.Canonical) ?_ h2
      rintro v w z ⟨_, _, ⟨_,_,_,_,_,hx⟩, ⟨_,_,_,_,_,hy⟩, ⟨_,_,_,_,_,hz⟩⟩
      exact ⟨hx,hy,hz⟩
    · refine seqAll (f := fun f : FaceCode => f.area.Canonical) ?_ h4
      rintro f w z ⟨_,_,_,_,_,_,⟨_,_,_,_,_,hf⟩⟩
      exact hf

private theorem canonicalValue (q : RationalCode) (h : q.Canonical) :
    ratCode q.value = q := by
  rcases q with ⟨s,n,d⟩
  obtain ⟨hn,hd⟩ := mkRat_num_den n (d+1) (by omega) h.1
  change ratCode (((if s then -(Int.ofNat n) else Int.ofNat n : Int) : Rat) /
    ((↑(d+1) : Int) : Rat)) = _
  rw [Rat.intCast_natCast]
  cases s
  · simp only [Bool.false_eq_true, ite_false, ← Rat.mkRat_eq_div, ratCode, hn, hd]
    simp
  · have pos : 0 < n := Nat.pos_of_ne_zero fun hn => by cases h.2 hn
    rw [ite_eq_left rfl, ← Rat.mkRat_eq_div, ← Rat.neg_mkRat, ratCode,
      Rat.neg_num, Rat.neg_den, hn, hd]
    simp [pos]

def physical (d : Data) : PhysicalBody :=
  ⟨points d, d.faces.map fun f => (f.label, f.area.value)⟩

theorem physical_data {d : Data} (h : DataCanonical d) : (physical d).data = d := by
  unfold physical PhysicalBody.data points
  rw [List.map_map,List.map_map]
  cases d
  simp only [Data.mk.injEq]
  constructor
  · refine List.map_congr_left ?_ |>.trans (List.map_id _)
    intro v hv
    simp only [Function.comp_apply, pointCode, VertexCode.point, canonicalValue _ (h.1 v hv).1,
      canonicalValue _ (h.1 v hv).2.1, canonicalValue _ (h.1 v hv).2.2]
    rfl
  · refine List.map_congr_left ?_ |>.trans (List.map_id _)
    intro f hf
    simp only [Function.comp_apply, FaceCode.label, canonicalValue _ (h.2 f hf)]
    rfl

end Bridge.Tri
