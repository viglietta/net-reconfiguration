import Bridge.HullPaths

namespace Bridge.HullLinks
open Column ColumnFaces HullRows RegisteredPatch
open ConvexUnfolding BinaryTarget SectionI Val HullLabels
set_option maxRecDepth 15000
set_option maxHeartbeats 1200000

variable {fs : List Bool} {a b c : Nat}

theorem shifted (fs : List Bool) {t : Triangle} (ht : t ∈ baseFaces)
    (eq : Con.sortLabel t = Con.sortLabel (a,b,c)) :
    Here fs (shift fs a) (shift fs b) (shift fs c) := by
  unfold Here allLabels
  rw [reference,sortLabel_map_mono _ (mono fs),← eq]
  exact List.mem_append.mpr (.inr (List.mem_map_of_mem (List.mem_map_of_mem ht)))

private theorem distinct (fs : List Bool) (xs : List Nat) (nd : xs.Nodup) :
    (xs.map (shift fs)).Nodup :=
  map_nodup nd (fun _ _ _ _ eq => inject fs eq)

private theorem avoids (fs : List Bool) (xs : List Nat) (no : a ∉ xs) :
    shift fs a ∉ xs.map (shift fs) := by
  intro hit
  obtain ⟨v,hv,eq⟩ := List.mem_map.mp hit
  exact no (inject fs eq ▸ hv)

theorem exterior (fs : List Bool) (v : Nat) (lo : 3 ≤ v) (hi : v ≤ 900) :
    Closed fs (shift fs v) := by
  obtain ⟨len,nd,notin,_,cycle⟩ := fixed_cycle v lo hi
  generalize fixedCycles.getD (v-3) [] = xs at len nd notin cycle
  refine ⟨xs.map (shift fs),by simpa using len,distinct fs xs nd,avoids fs xs notin,?_⟩
  intro i h
  rw [List.length_map] at h ⊢
  obtain ⟨t,ht,eq⟩ := cycle i h
  rw [sort3_eq_sortLabel,getD_map' _ _ _ h,getD_map' _ _ _ (nxt_lt _ _ (by omega))]
  exact shifted fs ht eq

private theorem cyclic {fs : List Bool} (a : Nat) (xs : List Nat)
    (len : 3 ≤ xs.length) (nd : xs.Nodup) (off : a ∉ xs)
    (path : ChainR (Here fs a) (xs ++ [xs.getD 0 0])) : Closed fs a := by
  have keep (m : Nat) (hm : m < xs.length) :
      (xs ++ [xs.getD 0 0]).getD m 0 = xs.getD m 0 := by
    rw [getD_eq_getElem' _ _ (by simp; omega),List.getElem_append_left hm,getD_eq_getElem' _ _ hm]
  refine ⟨xs,len,nd,off,?_⟩
  intro i hi
  have link := chainR_get _ _ path i (by simp; omega)
  rw [keep i hi] at link
  rw [sort3_eq_sortLabel,nxt]
  split
  next h =>
    rw [keep _ h] at link
    exact link
  next h =>
    rw [getD_eq_getElem' (xs ++ _) _ (by simp; omega),List.getElem_append_right (by omega)] at link
    simp only [show i + 1 - xs.length = 0 by omega,List.getElem_cons_zero] at link
    exact link

private theorem bridge (r : Nat) (p q : List Nat) (big : 2 ≤ p.length) (more : q ≠ [])
    (nd : (p ++ q).Nodup) (off : r ∉ p ++ q)
    (fromP : ChainR (Here fs r) p)
    (fromQ : ChainR (Here fs r) (p.getD (p.length-1) 0 :: (q ++ [p.getD 0 0]))) :
    Closed fs r := by
  have pos := List.length_pos_iff.mpr more
  apply cyclic r (p ++ q) (by simp; omega) nd off
  have head : (p ++ q).getD 0 0 = p.getD 0 0 := by
    rw [getD_eq_getElem' _ _ (by simp; omega),List.getElem_append_left (by omega),
      getD_eq_getElem' _ _ (by omega)]
  rw [head,List.append_assoc]
  apply chainR_append _ _ _ fromP _ (by intro h; simp [h] at big) (by simp)
  · exact chainR_get _ _ fromQ 0 (by simp)
  · cases q with
    | nil => exact (more rfl).elim
    | cons _ _ => exact fromQ.2

private theorem root_reference (r : Nat) (hr : r ≤ 2) :
    ∃ xs : List Nat, 2 ≤ xs.length ∧ xs.Nodup ∧ r ∉ xs ∧
      xs.getD 0 0 = (if r = 0 then 1 else 0) ∧
      xs.getD (xs.length-1) 0 = (if r = 2 then 1 else 2) ∧
      ∀ m, m + 1 < xs.length → ∃ t, t ∈ baseFaces ∧
        Con.sortLabel t = Con.sortLabel (r,xs.getD m 0,xs.getD (m+1) 0) := by
  let xs := if r=0 then rootPath0 else if r=1 then rootPath1 else rootPath2
  have info : allDistinct xs = true ∧ xs.all (fun w => decide (w < 285)) = true ∧
      xs.contains r = false ∧ xs.getD 0 0 = (if r = 0 then 1 else 0) ∧
      xs.getD (xs.length-1) 0 = (if r = 2 then 1 else 2) ∧ 2 ≤ xs.length := by
    have cases : r = 0 ∨ r = 1 ∨ r = 2 := by omega
    rcases cases with rfl|rfl|rfl
    · exact rp0
    · exact rp1
    · exact rp2
  obtain ⟨d,b,c,start,stop,len⟩ := info
  simp only [List.all_eq_true,decide_eq_true_eq] at b
  exact ⟨xs,len,allDistinct_nodup _ d,not_mem_of_contains c,start,stop,root_path_face r xs hr rfl b⟩

theorem root (fs : List Bool) (r : Nat) (hr : r ≤ 2) : Closed fs r := by
  obtain ⟨xs,len,nd,off,start,stop,path⟩ := root_reference r hr
  obtain ⟨ys,more,unique,range,chain⟩ := root_tails fs r hr
  have low (v : Nat) (hv : v ≤ 2) : shift fs v = v := by simp [shift,fixed,show v < 3 by omega]
  have sr := low r hr
  apply bridge r (xs.map (shift fs)) ys (by simpa using len) more
  · refine List.nodup_append.mpr ⟨distinct fs xs nd,unique,?_⟩
    intro a ha b hb eq
    obtain ⟨x,_,rfl⟩ := List.mem_map.mp ha
    have := outside fs x
    have := range b hb
    omega
  · intro h
    rcases List.mem_append.mp h with hp|hq
    · exact avoids fs xs off (sr.symm ▸ hp)
    · have := range _ hq
      omega
  · apply chainR_of_index
    intro i hi
    rw [List.length_map] at hi
    obtain ⟨t,m,eq⟩ := path i hi
    rw [getD_map' _ _ i (by omega),getD_map' _ _ _ hi]
    have result := shifted fs m eq
    rw [sr] at result
    exact result
  · rw [List.length_map,getD_map' _ _ _ (by omega),getD_map' _ _ _ (by omega),
      start,stop,low _ (by split <;> decide),low _ (by split <;> decide)]
    exact chain

theorem cycles (fs : List Bool) (v : Nat) (hv : v < vertices fs) : Closed fs v := by
  by_cases small : v ≤ 2
  · exact root fs v small
  by_cases mid : v < ColumnFaces.number fs + 3
  · exact interior fs v (by omega) mid
  let k := v - ColumnFaces.number fs
  have low : 3 ≤ k := by unfold k; omega
  have high : k ≤ 900 := by unfold k; unfold vertices at hv; omega
  have eq : shift fs k = v := by simp [shift,fixed,show ¬ k < 3 by omega]; unfold k; omega
  exact eq ▸ exterior fs k low high

end Bridge.HullLinks
