import Bridge.DrawingCone

namespace Bridge.Drawing
open ConvexUnfolding TriangleSemantics PlaneRigidity RationalDevelopmentCertificate
open SectionI.PropW SectionI.Strong MaskPermutation RationalTreeDevelopment
open CanonicalTreeUnfolding
noncomputable section
set_option maxHeartbeats 400000

variable {s t : Triangle Rat} {g : Fin 3 → Bool}

private theorem restore (p q : Order) (h : Opening.PairTest (permute p s) (permute q t)
    (fun i => g (p.index i))) : Opening.PairTest s t g := by
  obtain ⟨E,o,ne,l,r⟩ := h
  refine ⟨E,o,ne,fun i => ?_,fun j => ?_⟩
  · simpa only [corner_permute,inverse_index] using l (p.inverse.index i)
  · have step := r (q.inverse.index j)
    simp only [corner_permute,inverse_index] at step
    rcases step with pos|⟨eq,k,mark,e⟩
    · exact .inl pos
    · exact .inr ⟨eq,p.index k,mark,e⟩

private theorem order (i : Fin 3) : ∃ p : Order, p.first = i := by
  rcases fin3_cases i with rfl|rfl|rfl
  · exact ⟨.abc,rfl⟩
  · exact ⟨.bca,rfl⟩
  · exact ⟨.cab,rfl⟩

private theorem proper (p : Order) (h : Nondegenerate s) : Nondegenerate (permute p s) := by
  cases p <;> simp only [Nondegenerate,permute,Order.first,Order.second,Order.third,corner,orient] at h ⊢ <;>
    grind

theorem single {i j : Fin 3} (ns : Nondegenerate s) (nt : Nondegenerate t)
    (mark : g i = true) (unique : ∀ k, g k = true → k=i)
    (coincide : corner s i = corner t j) (contact : ClosedContact.ContactGlued s t g) :
    Opening.PairTest s t g := by
  obtain ⟨p,hp⟩ := order i
  obtain ⟨q,hq⟩ := order j
  have others : p.second ≠ p.first ∧ p.third ≠ p.first := by cases p <;> decide
  rw [hp] at others
  have no (k : Fin 3) (h : k ≠ i) : g k = false := by
    cases e : g k with
    | false => rfl
    | true => exact False.elim (h (unique k e))
  apply restore p q
  have common : (permute q t).a = (permute p s).a := by
    simp only [permute,hp,hq,coincide]
  exact corner_pair common (proper p ns) (proper q nt)
    (show g p.first = true by rw [hp]; exact mark) (no _ others.1) (no _ others.2)
    ((Restrict.contact_permute p q s t g).mpr contact)

private theorem through {a b c d : Point Rat} (ha : g 0 = true) (hb : g 1 = true)
    (opp : Opposite a b c d) : Opening.PairTest ⟨a,b,c⟩ ⟨a,b,d⟩ g := by
  have valid (E : Point Rat) (za : side E a a = 0) (zb : side E a b = 0)
      (lo : side E a c < 0) (hi : 0 < side E a d) : Opening.PairTest ⟨a,b,c⟩ ⟨a,b,d⟩ g := by
    refine ⟨E,a,?_,fun i => ?_,fun j => ?_⟩
    · intro h; rw [h] at hi
      simp [side,det] at hi
      grind only
    · rcases fin3_cases i with rfl|rfl|rfl
      · exact .inl za
      · exact .inl zb
      · exact .inr (.inl (show 0 < -side E a c by grind only))
    · rcases fin3_cases j with rfl|rfl|rfl
      · exact .inr ⟨za,0,ha,rfl⟩
      · exact .inr ⟨zb,1,hb,rfl⟩
      · exact .inl (.inl hi)
  let E := sub b a
  have za : side E a a = 0 := by unfold side det sub; grind
  have zb : side E a b = 0 := by unfold E side det sub; grind
  rcases opp with ⟨l,r⟩|⟨l,r⟩
  · change 0 < side E a c at l
    change side E a d < 0 at r
    apply valid (-E.1,-E.2) <;> rw [side_neg] <;> grind only
  · exact valid E za zb l r

theorem double {a b c d : Fin 3} (ab : a≠b) (cd : c≠d)
    (marka : g a = true) (markb : g b = true)
    (ac : corner s a = corner t c) (bd : corner s b = corner t d)
    (ns : Nondegenerate s) (nt : Nondegenerate t) (disjoint : InteriorsDisjoint s t) :
    Opening.PairTest s t g := by
  let p := fromPair a b
  let q := fromPair c d
  have e : p.first = a := fromPair_first a b ab
  have f : p.second = b := fromPair_second a b ab
  have h : q.first = c := fromPair_first c d cd
  have k : q.second = d := fromPair_second c d cd
  have vs := proper p ns
  have vt := proper q nt
  have sep := (disjoint_permute p q s t).mpr disjoint
  have first : (fun i => g (p.index i)) 0 = true := by change g p.first = _; rwa [e]
  have second : (fun i => g (p.index i)) 1 = true := by change g p.second = _; rwa [f]
  apply restore p q
  simp only [permute,e,f,h,k,←ac,←bd] at vs vt sep ⊢
  exact through first second (disjoint_shared_edge_opposite _ _ _ _ vs vt sep)

end
end Bridge.Drawing
