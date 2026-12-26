import Bridge.DetourBits
namespace Bridge.Detour
open SingleCut Leaf
variable {n k : Nat} {x y : State n}

theorem rev (p : Path (R n) x y k) : Path (R n) y x k := by
  refine p.reverse ?_ (fun _ _ => rfl)
  rintro a b ⟨ha,hb,i,h,same⟩
  exact ⟨hb,ha,i,h.symm,fun j hj => (same _ hj).symm⟩

theorem first {b : Bool} {v : Bit n} (p : Path (R n) x y k) (a : x v = b) (z : y v ≠ b) :
    ∃ u w s t, Path (R n) x u s ∧ Path (R n) w y t ∧ s+1+t=k ∧
      Legal u ∧ Legal w ∧ u v = b ∧ w v ≠ b ∧ ∀ j, j ≠ v → u j = w j := by
  induction p with
  | refl => contradiction
  | @step x y z' l e tail ih =>
    by_cases c : y v = b
    · obtain ⟨u,w,s,t,left,right,eq,rest⟩ := ih c z
      exact ⟨u,w,_,t,.step e left,right,by unfold unitCost; omega,rest⟩
    · obtain ⟨hx,hy,i,_,same⟩ := e
      have eq : v = i := Classical.byContradiction fun neq => c ((same v neq).symm.trans a)
      subst i
      exact ⟨x,y,0,l,.refl _,tail,rfl,hx,hy,a,c,same⟩

theorem begin_pass (i : Fin n) (p : Path (R n) x y k) (a : x (B i) = false)
    (_z : y (A i) = true) (hitB : y (B i) = true) :
    ∃ u w s t, Path (R n) x u s ∧ Path (R n) w y t ∧ s+1+t=k ∧
      Ready u i ∧ w (A i) = false := by
  have hit : y (B i) ≠ false := by simp [hitB]
  obtain ⟨u,w,s,t,left,right,eq,hu,hw,old,new,same⟩ := first p a hit
  have f : w (A i) = false := by
    rw [← same _ (ab i i)]
    cases h : u (A i)
    · rfl
    · exact ((hu i).1 h).symm.trans old
  refine ⟨_,_,_,_,left,right,eq,?_,f⟩
  intro j h
  rw [same _ (ab j i),same (B j) (by simp; omega)]
  exact (hw i).2 f (by cases g : w (B i) <;> simp_all) j h

theorem finish_pass (i : Fin n) (p : Path (R n) x y k)
    (a : x (A i) = true) (z : y (A i) = false) :
    ∃ u s, Path (R n) x u s ∧ s+1 ≤ k ∧ Ready u i := by
  obtain ⟨u,w,s,t,left,_,eq,hu,hw,old,new,same⟩ := first p a (by simp [z])
  have f : w (B i) = true := (same _ (ba i i)).symm.trans ((hu i).1 old)
  refine ⟨_,_,left,by omega,?_⟩
  intro j h
  rw [same (A j) (by simp; omega),same _ (ba j i)]
  exact (hw i).2 (by cases g : w (A i) <;> simp_all) f j h

theorem lower (i : Fin n) (p : Path (R n) x y k) (a : Off x i.val) (b : Ready y i) :
    2 * 2^i.val ≤ k+2 := by
  generalize e : i.val = m at *
  induction m generalizing i x y k with
  | zero => simp
  | succ l ih =>
    let j : Fin n := ⟨l,by omega⟩
    have v : j.val = l := rfl
    have h := b j (by omega)
    simp [v,e] at h
    obtain ⟨u,w,s,t,left,right,eq,old,post⟩ := begin_pass j p (a j (by omega)).2 h.1 h.2
    obtain ⟨z,r,last,le,final⟩ := finish_pass j (rev right) h.1 post
    have lo := ih j left old v (fun j hj => a j (by omega))
    have hi := ih j last final v (by
      intro d hd
      have z := b d (by omega)
      simpa [show d.val+1 ≠ i.val by omega] using z)
    rw [Nat.pow_succ]
    omega

theorem marked (i : Fin n) (p : Path (R n) x y k) (a : Off x (i.val+1)) (b : y (A i) = true)
    (hb : y (B i) = true) : 2^(i.val+1) ≤ k := by
  obtain ⟨u,w,s,t,left,right,eq,old,post⟩ := begin_pass i p (a i (by omega)).2 b hb
  obtain ⟨_,_,_,le,_⟩ := finish_pass i (rev right) b post
  have lo := lower i left (fun j hj => a j (by omega)) old
  rw [Nat.pow_succ]
  omega

end Bridge.Detour
