import Bridge.ChainCutSides

namespace Bridge.Chain.Cuts.Deck
open ConvexUnfolding MaskAdapter SectionK.Saturation
open SectionH.CountingExterior.ExteriorMesh SectionH.CountingExterior.ExteriorMeshData
open ExteriorFrame Regions

noncomputable section
set_option maxHeartbeats 900000
set_option maxRecDepth 15000
variable {flags : List Bool} {M : Mesh} (g : Join M flags)

def upperIds := requiredIds.filter (fun i => decide (i < 29 ∨ i = 48 ∨ i = 308))
def upperWindows := guardWindows.take 4
def upperGuards := upperWindows.map (region g.face g.edge)
def connectors := upperIds.map g.edge

def deck : Block where
  faces := g.patch.faces ++ (List.range 561).map g.face
  edges := g.patch.edges ++ connectors g ++ (upperGuards g).flatMap Block.edges ++
    (frame g).bases.flatMap Block.edges

theorem fifteen : upperIds.length = 15 := by decide +kernel

theorem above (z : Nat) (hz : z ∈ upperIds) :
    z < 2697 ∧ (I0 z).1 < 561 ∧ (I0 z).2 < 561 ∧
      (isPortB (E0 z) = false ∨ ∃ c, c < 3 ∧ z = portIdx c) := by
  have ok : upperIds.all (fun j =>
      let r := readPair CILit j
      decide (j < 2697 ∧ r.1 < 561 ∧ r.2 < 561) &&
      (!portLabel (readPair CELit j) || (List.range 3).any (fun c => j == portIdx c))) = true :=
    by decide +kernel
  have info := List.all_eq_true.mp ok z hz
  simp only [Bool.and_eq_true,decide_eq_true_eq,Bool.or_eq_true,Bool.not_eq_true',
    List.any_eq_true,List.mem_range,beq_iff_eq] at info
  rw [← lkI,← lkE]
  exact ⟨info.1.1,info.1.2.1,info.1.2.2,info.2⟩

theorem deck_sub : (deck g).edges.Sublist (frame g).allEdges := by
  have h : (connectors g).Sublist (frame g).other := List.Sublist.map _ List.filter_sublist
  have u : (upperGuards g).flatMap Block.edges |>.Sublist ((frame g).guards.flatMap Block.edges) := by
    have e : (frame g).guards = upperGuards g ++
        (guardWindows.drop 4).map (region g.face g.edge) := by
      change guardWindows.map _ = (guardWindows.take 4).map _ ++ _
      rw [← List.map_append,List.take_append_drop]
    rw [e,List.flatMap_append]
    exact List.sublist_append_left _ _
  exact ((List.Sublist.append (List.Sublist.refl _) h).append u).append (List.Sublist.refl _)

private theorem sum_same {h : List Bool} {rs : List Block} {n : Nat}
    (hsize : ∀ r ∈ rs, Block.size h r = n) : (rs.map (Block.size h)).sum = rs.length * n := by
  induction rs with
  | nil => simp
  | cons r rs ih =>
    rw [List.map_cons,List.sum_cons,List.length_cons,Nat.succ_mul,Nat.add_comm,
      hsize r (by simp),ih (fun t ht => hsize t (by simp [ht]))]

theorem balance {mask : List Bool} (locked : (frame g).Locked mask) :
    (live mask (deck g).edges).length + 1 = (deck g).faces.length := by
  have always : live mask (connectors g) = connectors g :=
    List.filter_eq_self.mpr (fun i hi => locked.exterior i
      ((List.Sublist.map g.edge (show upperIds.Sublist requiredIds from List.filter_sublist)).subset hi))
  have guards : (live mask ((upperGuards g).flatMap Block.edges)).length = 4 * 135 := by
    rw [Block.sum,sum_same (n:=135),show (upperGuards g).length = 4 from rfl]
    intro r hr
    exact locked.guards r ((List.Sublist.map (region g.face g.edge)
      (List.take_sublist 4 guardWindows)).subset hr)
  have bases : (live mask ((frame g).bases.flatMap Block.edges)).length = 3 * 2 := by
    rw [Block.sum,sum_same locked.bases,(frame g).base_count]
  have lo : (live mask g.patch.edges).length = 2*(frame g).N := locked.count
  have hi : g.patch.faces.length = 2*(frame g).N+1 := (frame g).patch_size
  have num : (connectors g).length = 15 := (List.length_map g.edge).trans fifteen
  have distribute (a b : List Nat) : live mask (a++b) = live mask a ++ live mask b :=
    List.filter_append a b
  simp only [deck,distribute,List.length_append,List.length_map,List.length_range,always]
  omega

theorem on_deck (i : Nat) (hi : i < 561) : g.face i ∈ (deck g).faces :=
  List.mem_append.mpr (.inr (List.mem_map.mpr ⟨i,List.mem_range.mpr hi,rfl⟩))

theorem members {w : Nat × Nat} (hw : w ∈ upperWindows ∨ w ∈ baselineWindows) :
    w.1+w.2 ≤ 561 := by
  have all : (upperWindows ++ baselineWindows).all (fun r => decide (r.1+r.2 ≤ 561)) = true :=
    by decide +kernel
  exact of_decide_eq_true (List.all_eq_true.mp all _ (List.mem_append.mpr hw))

theorem internal {w : Nat × Nat} (hw : w ∈ upperWindows ∨ w ∈ baselineWindows)
    {z : Nat} (hz : z ∈ windowIds w) :
    z < 2697 ∧ (I0 z).1 < 561 ∧ (I0 z).2 < 561 ∧ isPortB (E0 z) = false := by
  obtain ⟨h,p⟩ := List.mem_filter.mp hz
  simp only [Bool.and_eq_true,Bool.not_eq_true',inWindow,decide_eq_true_eq] at p
  have b := members hw
  rw [← lkI,← lkE]
  change z < 2697 ∧ (readPair CILit z).1 < 561 ∧ (readPair CILit z).2 < 561 ∧
    portLabel (readPair CELit z) = false
  exact ⟨List.mem_range.mp h,by omega,by omega,p.1.1⟩

theorem types {e : Nat} (he : e ∈ (deck g).edges) : e ∈ g.patch.edges ∨
    ∃ z, e = g.edge z ∧ z < 2697 ∧ (I0 z).1 < 561 ∧ (I0 z).2 < 561 ∧
      (isPortB (E0 z) = false ∨ ∃ c, c < 3 ∧ z = portIdx c) := by
  have blocks (ws : List (Nat × Nat)) (small : ∀ w ∈ ws, w ∈ upperWindows ∨ w ∈ baselineWindows)
      (inset : e ∈ (ws.map (region g.face g.edge)).flatMap Block.edges) :
      ∃ z, e = g.edge z ∧ z < 2697 ∧ (I0 z).1 < 561 ∧ (I0 z).2 < 561 ∧
        (isPortB (E0 z) = false ∨ ∃ c, c < 3 ∧ z = portIdx c) := by
    obtain ⟨r,hr,mem⟩ := List.mem_flatMap.mp inset
    obtain ⟨w,hw,rfl⟩ := List.mem_map.mp hr
    obtain ⟨z,hz,eq⟩ := List.mem_map.mp mem
    obtain ⟨a,b,c,d⟩ := internal (small w hw) hz
    exact ⟨z,eq.symm,a,b,c,.inl d⟩
  simp only [deck,List.mem_append] at he
  rcases he with ((p|c)|u)|b
  · exact .inl p
  · obtain ⟨z,hz,eq⟩ := List.mem_map.mp c
    exact .inr ⟨z,eq.symm,above z hz⟩
  · exact .inr (blocks upperWindows (fun _ h => .inl h) u)
  · exact .inr (blocks baselineWindows (fun _ h => .inr h) b)

theorem inside (ports : ExteriorRoute.Ports g) : (deck g).Inside M := by
  intro e he
  have patch : g.patch.faces ⊆ (deck g).faces := List.subset_append_left _ _
  rcases types g he with m | ⟨z,rfl,hz,b,c,k⟩
  · exact ⟨patch (g.index.inside e m).1,patch (g.index.inside e m).2⟩
  rcases k with ne|⟨i,hi,rfl⟩
  · rcases ExteriorRoute.link g z hz ne with ⟨l,r⟩|⟨l,r⟩ <;> rw [l,r]
    · exact ⟨on_deck _ _ b,on_deck _ _ c⟩
    · exact ⟨on_deck _ _ c,on_deck _ _ b⟩
  · obtain ⟨x,hx,pair⟩ := ports i hi
    rcases pair with ⟨l,r⟩|⟨l,r⟩ <;> rw [l,r]
    · exact ⟨patch hx,on_deck _ _ b⟩
    · exact ⟨on_deck _ _ b,patch hx⟩

end
end Bridge.Chain.Cuts.Deck
