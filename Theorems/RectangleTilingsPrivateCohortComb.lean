import Theorems.RectangleTilingsNetworkGridPlacement

/-!
# Private cohort trees with bounded room and bend count

A cohort with ordered distinct labels uses one terminal column per
label, links in its private plane at the columns' own transverse
coordinates, and a coalesced spine in that plane. The number of rooms
and straight segments depends solely on the number of terminals.
-/

set_option autoImplicit false
noncomputable section

namespace ContinuousRectangleTilings

structure PrivateCohortComb (n : ℕ) where
  label : Fin (n + 1) → ℤ
  height : Fin (n + 1) → ℤ
  lane : Fin (n + 1) → ℤ
  level : ℤ
  spineY : ℤ
  labels_ordered : StrictMono label
  below_level : ∀ j, height j < level
  before_spine : ∀ j, lane j < spineY

namespace PrivateCohortComb

abbrev Room (n : ℕ) := Fin (n + 1) ⊕ (Fin (n + 1) ⊕ Fin (n + 1))
abbrev Link (n : ℕ) := Fin (n + 1) ⊕ (Fin (n + 1) ⊕ Fin n)

variable {n : ℕ} (W : PrivateCohortComb n)

def terminal (j : Fin (n + 1)) : Room n := .inl j
def elbow (j : Fin (n + 1)) : Room n := .inr (.inl j)
def spine (j : Fin (n + 1)) : Room n := .inr (.inr j)

def roomSite : Room n → Site 3
  | .inl j => wireSite (W.label j) (W.lane j) (W.height j)
  | .inr (.inl j) => wireSite (W.label j) (W.lane j) W.level
  | .inr (.inr j) => wireSite (W.label j) W.spineY W.level

def linkAxis : Link n → Fin 3
  | .inl _ => 2
  | .inr (.inl _) => 1
  | .inr (.inr _) => 0

def linkLow : Link n → Room n
  | .inl j => terminal j
  | .inr (.inl j) => elbow j
  | .inr (.inr j) => spine j.castSucc

def linkHigh : Link n → Room n
  | .inl j => elbow j
  | .inr (.inl j) => spine j
  | .inr (.inr j) => spine j.succ

def linkSupport (e : Link n) (u : Site 3) : Prop :=
  GridLinkSupport (W.roomSite (linkLow e)) (W.roomSite (linkHigh e)) (linkAxis e) u

private theorem terminalSupport_iff (j : Fin (n + 1)) (u : Site 3) :
    W.linkSupport (.inl j) u ↔
      u 0 = W.label j ∧ u 1 = W.lane j ∧ W.height j ≤ u 2 ∧ u 2 < W.level := by
  simp only [linkSupport, GridLinkSupport, linkLow, linkHigh, linkAxis, terminal, elbow,
    roomSite, wireSite, Fin.forall_fin_succ, Matrix.cons_val_zero, Matrix.cons_val_succ]
  simp
  tauto

private theorem elbowSupport_iff (j : Fin (n + 1)) (u : Site 3) :
    W.linkSupport (.inr (.inl j)) u ↔
      u 0 = W.label j ∧ W.lane j ≤ u 1 ∧ u 1 < W.spineY ∧ u 2 = W.level := by
  simp [linkSupport, GridLinkSupport, linkLow, linkHigh, linkAxis, elbow, spine,
    roomSite, wireSite, Fin.forall_fin_succ]
  tauto

private theorem spineSupport_iff (j : Fin n) (u : Site 3) :
    W.linkSupport (.inr (.inr j)) u ↔
      W.label j.castSucc ≤ u 0 ∧ u 0 < W.label j.succ ∧ u 1 = W.spineY ∧ u 2 = W.level := by
  simp [linkSupport, GridLinkSupport, linkLow, linkHigh, linkAxis, spine,
    roomSite, wireSite, Fin.forall_fin_succ]

private theorem roomSite_injective : Function.Injective W.roomSite := by
  intro a b h
  have h0 := congrFun h (0 : Fin 3)
  have h1 := congrFun h (1 : Fin 3)
  have h2 := congrFun h (2 : Fin 3)
  rcases a with j | j | j <;> rcases b with k | k | k <;>
    simp only [roomSite, wireSite_x, wireSite_y, wireSite_z] at h0 h1 h2
  · exact congrArg Sum.inl (W.labels_ordered.injective h0)
  · exact False.elim ((W.below_level j).ne h2)
  · exact False.elim ((W.before_spine j).ne h1)
  · exact False.elim ((W.below_level k).ne h2.symm)
  · exact congrArg elbow (W.labels_ordered.injective h0)
  · exact False.elim ((W.before_spine j).ne h1)
  · exact False.elim ((W.before_spine k).ne h1.symm)
  · exact False.elim ((W.before_spine k).ne h1.symm)
  · exact congrArg spine (W.labels_ordered.injective h0)

private theorem ordered (e : Link n) :
    W.roomSite (linkLow e) (linkAxis e) < W.roomSite (linkHigh e) (linkAxis e) := by
  rcases e with j | j | j
  · exact W.below_level j
  · exact W.before_spine j
  · exact W.labels_ordered (show j.castSucc < j.succ by
      change j.val < j.val + 1
      omega)

private theorem aligned (e : Link n) (i : Fin 3) (hi : i ≠ linkAxis e) :
    W.roomSite (linkLow e) i = W.roomSite (linkHigh e) i := by
  rcases e with j | j | j <;> fin_cases i <;>
    simp_all [linkLow, linkHigh, linkAxis, terminal, elbow, spine, roomSite, wireSite]

private theorem index_eq_of_spine_bounds (j : Fin n) (k : Fin (n + 1))
    (hlo : W.label j.castSucc ≤ W.label k) (hhi : W.label k < W.label j.succ) :
    k = j.castSucc := by
  have h₁ := W.labels_ordered.le_iff_le.mp hlo
  have h₂ := W.labels_ordered.lt_iff_lt.mp hhi
  change j.val ≤ k.val at h₁
  change k.val < j.val + 1 at h₂
  apply Fin.ext
  change k.val = j.val
  omega

private theorem room_on_link (e : Link n) (a : Room n) (h : W.linkSupport e (W.roomSite a)) :
    a = linkLow e := by
  rcases e with j | j | j
  · rw [W.terminalSupport_iff] at h
    rcases a with k | k | k <;> simp only [roomSite, wireSite_x, wireSite_y, wireSite_z] at h
    · exact congrArg terminal (W.labels_ordered.injective h.1)
    · omega
    · exact False.elim ((W.before_spine j).ne h.2.1.symm)
  · rw [W.elbowSupport_iff] at h
    rcases a with k | k | k <;> simp only [roomSite, wireSite_x, wireSite_y, wireSite_z] at h
    · have hk := W.below_level k
      omega
    · exact congrArg elbow (W.labels_ordered.injective h.1)
    · omega
  · rw [W.spineSupport_iff] at h
    rcases a with k | k | k <;> simp only [roomSite, wireSite_x, wireSite_y, wireSite_z] at h
    · exact False.elim ((W.before_spine k).ne h.2.2.1)
    · exact False.elim ((W.before_spine k).ne h.2.2.1)
    · exact congrArg spine (W.index_eq_of_spine_bounds j k h.1 h.2.1)

private theorem spineSupports_unique {j k : Fin n} {u : Site 3}
    (hj : W.linkSupport (.inr (.inr j)) u) (hk : W.linkSupport (.inr (.inr k)) u) : j = k := by
  rw [W.spineSupport_iff] at hj hk
  by_contra hne
  have hsep : ∀ a b : Fin n, a < b → W.label a.succ ≤ W.label b.castSucc := by
    intro a b hab
    apply W.labels_ordered.monotone
    change a.val + 1 ≤ b.val
    exact hab
  rcases lt_or_gt_of_ne hne with h | h
  · exact (not_lt_of_ge ((hsep j k h).trans hk.1)) hj.2.1
  · exact (not_lt_of_ge ((hsep k j h).trans hj.1)) hk.2.1

private theorem linkSupports_unique {e f : Link n} {u : Site 3}
    (he : W.linkSupport e u) (hf : W.linkSupport f u) : e = f := by
  rcases e with j | j | j
  · rw [W.terminalSupport_iff] at he
    rcases f with k | k | k
    · rw [W.terminalSupport_iff] at hf
      exact congrArg Sum.inl (W.labels_ordered.injective (he.1.symm.trans hf.1))
    · rw [W.elbowSupport_iff] at hf
      omega
    · rw [W.spineSupport_iff] at hf
      have hLane := W.before_spine j
      omega
  · rw [W.elbowSupport_iff] at he
    rcases f with k | k | k
    · rw [W.terminalSupport_iff] at hf
      omega
    · rw [W.elbowSupport_iff] at hf
      obtain rfl := W.labels_ordered.injective (he.1.symm.trans hf.1)
      rfl
    · rw [W.spineSupport_iff] at hf
      omega
  · rcases f with k | k | k
    · rw [W.spineSupport_iff] at he
      rw [W.terminalSupport_iff] at hf
      have hLane := W.before_spine k
      omega
    · rw [W.spineSupport_iff] at he
      rw [W.elbowSupport_iff] at hf
      omega
    · obtain rfl := W.spineSupports_unique he hf
      rfl

def skeleton : RectilinearNetworkSkeleton (Room n) (Link n) where
  site := W.roomSite
  axis := linkAxis
  left := linkLow
  right := linkHigh
  site_injective := W.roomSite_injective
  ordered := W.ordered
  aligned := W.aligned
  only_endpoint_room := W.room_on_link
  links_meet_only_at_branch _ _ hne _ hu hv := (hne (W.linkSupports_unique hu hv)).elim

def physical (T : ℕ) (hT : 0 < T) : ProtectedNetworkLayout (Room n) (Link n) (T : ℤ) :=
  W.skeleton.place T hT

theorem physical_connected (T : ℕ) (hT : 0 < T) (v : Room n) :
    Relation.ReflTransGen (W.physical T hT).roomAdjacent (spine 0) v := by
  let L := W.physical T hT
  have hspine (j : Fin (n + 1)) : Relation.ReflTransGen L.roomAdjacent (spine 0) (spine j) := by
    induction j using Fin.induction with
    | zero => exact .refl
    | succ k ih => exact ih.tail ⟨Sum.inr (Sum.inr k), Or.inl ⟨rfl, rfl⟩⟩
  have helbow (j : Fin (n + 1)) : Relation.ReflTransGen L.roomAdjacent (spine 0) (elbow j) :=
    (hspine j).tail ⟨Sum.inr (Sum.inl j), Or.inr ⟨rfl, rfl⟩⟩
  rcases v with j | j | j
  · exact (helbow j).tail ⟨Sum.inl j, Or.inr ⟨rfl, rfl⟩⟩
  · exact helbow j
  · exact hspine j

theorem physical_counts (T : ℕ) (hT : 0 < T) :
    Fintype.card (W.physical T hT).ShellSlot ≤ 26 * (3 * n + 3) + 8 * (3 * n + 2) ∧
      Fintype.card (W.physical T hT).InnerSlot ≤ 7 * (3 * n + 3) + (3 * n + 2) := by
  have hg : (0 : ℤ) < T := by exact_mod_cast hT
  have hRoom : Fintype.card (Room n) = 3 * n + 3 := by
    simp
    omega
  have hLink : Fintype.card (Link n) = 3 * n + 2 := by
    simp
    omega
  exact ⟨by simpa only [hRoom, hLink] using (W.physical T hT).shellSlot_card_le hg,
    by simpa only [hRoom, hLink] using (W.physical T hT).innerSlot_card_le⟩

theorem physical_terminal_height (T : ℕ) (hT : 0 < T) (j : Fin (n + 1)) :
    ((W.physical T hT).room (terminal j)).lower 2 =
      W.height j * RectilinearNetworkSkeleton.gridPitch T := rfl

def labels : Finset ℤ := Finset.univ.image W.label

private def branchGridCells (j : Fin (n + 1)) : Finset (Site 3) :=
  (Finset.Icc (W.height j) W.level).image (fun z => wireSite (W.label j) (W.lane j) z) ∪
    (Finset.Ico (W.lane j) W.spineY).image (fun y => wireSite (W.label j) y W.level)

private theorem wireSite_eq_of_coords {x y z : ℤ} {u : Site 3}
    (hx : u 0 = x) (hy : u 1 = y) (hz : u 2 = z) : wireSite x y z = u := by
  funext i
  fin_cases i
  · exact hx.symm
  · exact hy.symm
  · exact hz.symm

private theorem mem_branchGridCells (j : Fin (n + 1)) (u : Site 3) :
    u ∈ W.branchGridCells j ↔
      u 0 = W.label j ∧
      ((u 1 = W.lane j ∧ W.height j ≤ u 2 ∧ u 2 ≤ W.level) ∨
        (W.lane j ≤ u 1 ∧ u 1 < W.spineY ∧ u 2 = W.level)) := by
  simp only [branchGridCells, Finset.mem_union, Finset.mem_image, Finset.mem_Icc, Finset.mem_Ico]
  constructor
  · rintro (⟨z, ⟨hlo, hhi⟩, rfl⟩ | ⟨y, ⟨hlo, hhi⟩, rfl⟩)
    · exact ⟨rfl, Or.inl ⟨rfl, hlo, hhi⟩⟩
    · exact ⟨rfl, Or.inr ⟨hlo, hhi, rfl⟩⟩
  · rintro ⟨hx, ⟨hy, hlo, hhi⟩ | ⟨hlo, hhi, hz⟩⟩
    · exact Or.inl ⟨u 2, ⟨hlo, hhi⟩, wireSite_eq_of_coords hx hy rfl⟩
    · exact Or.inr ⟨u 1, ⟨hlo, hhi⟩, wireSite_eq_of_coords hx rfl hz⟩

def gridCells : Finset (Site 3) :=
  (Finset.univ.biUnion W.branchGridCells) ∪
    (Finset.Icc (W.label 0) (W.label (Fin.last n))).image (fun t => wireSite t W.spineY W.level)

theorem mem_gridCells (u : Site 3) :
    u ∈ W.gridCells ↔
      (∃ j, u 0 = W.label j ∧
        ((u 1 = W.lane j ∧ W.height j ≤ u 2 ∧ u 2 ≤ W.level) ∨
          (W.lane j ≤ u 1 ∧ u 1 < W.spineY ∧ u 2 = W.level))) ∨
      (u 1 = W.spineY ∧ u 2 = W.level ∧ W.label 0 ≤ u 0 ∧ u 0 ≤ W.label (Fin.last n)) := by
  simp only [gridCells, Finset.mem_union, Finset.mem_biUnion, Finset.mem_univ, true_and, W.mem_branchGridCells,
    Finset.mem_image, Finset.mem_Icc]
  apply or_congr_right
  constructor
  · rintro ⟨t, ⟨hlo, hhi⟩, rfl⟩
    exact ⟨rfl, rfl, hlo, hhi⟩
  · rintro ⟨hy, hz, hlo, hhi⟩
    exact ⟨u 0, ⟨hlo, hhi⟩, wireSite_eq_of_coords rfl hy hz⟩

private theorem label_bounds (j : Fin (n + 1)) : W.label 0 ≤ W.label j ∧ W.label j ≤ W.label (Fin.last n) :=
  ⟨W.labels_ordered.monotone (Fin.zero_le j), W.labels_ordered.monotone (Fin.le_last j)⟩

theorem roomSite_mem_gridCells (v : Room n) : W.roomSite v ∈ W.gridCells := by
  apply (W.mem_gridCells _).mpr
  rcases v with j | j | j
  · exact Or.inl ⟨j, rfl, Or.inl ⟨rfl, le_rfl, (W.below_level j).le⟩⟩
  · exact Or.inl ⟨j, rfl, Or.inl ⟨rfl, (W.below_level j).le, le_rfl⟩⟩
  · exact Or.inr ⟨rfl, rfl, W.label_bounds j⟩

theorem linkSupport_subset_gridCells (e : Link n) (u : Site 3)
    (h : W.linkSupport e u) : u ∈ W.gridCells := by
  apply (W.mem_gridCells _).mpr
  rcases e with j | j | j
  · obtain ⟨hx, hy, hlo, hhi⟩ := (W.terminalSupport_iff j u).mp h
    exact Or.inl ⟨j, hx, Or.inl ⟨hy, hlo, hhi.le⟩⟩
  · obtain ⟨hx, hy, hy', hz⟩ := (W.elbowSupport_iff j u).mp h
    exact Or.inl ⟨j, hx, Or.inr ⟨hy, hy', hz⟩⟩
  · obtain ⟨hlo, hhi, hy, hz⟩ := (W.spineSupport_iff j u).mp h
    exact Or.inr ⟨hy, hz, (W.label_bounds j.castSucc).1.trans hlo,
      hhi.le.trans (W.label_bounds j.succ).2⟩

theorem physical_arena_subset (T : ℕ) (hT : 0 < T) :
    (W.physical T hT).arena ⊆
      wireGridLiftCells (fun _ t => t * RectilinearNetworkSkeleton.gridPitch T) W.gridCells :=
  W.skeleton.placed_outer_subset_gridLift T hT W.gridCells W.roomSite_mem_gridCells
    W.linkSupport_subset_gridCells

theorem gridCells_disjoint {m : ℕ} {Z : PrivateCohortComb m}
    (hLabel : Disjoint W.labels Z.labels) (hLevel : W.level ≠ Z.level)
    (hSpine : W.spineY = Z.spineY) :
    Disjoint W.gridCells Z.gridCells := by
  apply Finset.disjoint_left.mpr
  intro u hW hZ
  rcases (W.mem_gridCells u).mp hW with ⟨j, hx, hu⟩ | ⟨hy, hz, _⟩ <;>
    rcases (Z.mem_gridCells u).mp hZ with ⟨k, hx', hu'⟩ | ⟨hy', hz', _⟩
  · exact Finset.disjoint_left.mp hLabel
      (Finset.mem_image.mpr ⟨j, Finset.mem_univ _, hx.symm⟩)
      (Finset.mem_image.mpr ⟨k, Finset.mem_univ _, hx'.symm⟩)
  · have hj := W.before_spine j
    rcases hu with h | h <;> omega
  · have hk := Z.before_spine k
    rcases hu' with h | h <;> omega
  · exact hLevel (hz.symm.trans hz')

theorem physical_arena_disjoint {m : ℕ} {Z : PrivateCohortComb m}
    (hLabel : Disjoint W.labels Z.labels) (hLevel : W.level ≠ Z.level) (hSpine : W.spineY = Z.spineY)
    (T : ℕ) (hT : 0 < T) :
    Disjoint (W.physical T hT).arena (Z.physical T hT).arena := by
  have hT' : (0 : ℤ) < T := by exact_mod_cast hT
  have hp : 0 < RectilinearNetworkSkeleton.gridPitch T := by
    dsimp only [RectilinearNetworkSkeleton.gridPitch]
    omega
  exact (wireGridLiftCells_disjoint (fun _ t => t * RectilinearNetworkSkeleton.gridPitch T)
      (fun _ _ _ h => mul_lt_mul_of_pos_right h hp) (W.gridCells_disjoint hLabel hLevel hSpine)).mono
    (W.physical_arena_subset T hT) (Z.physical_arena_subset T hT)

theorem physical_terminal_lower (T : ℕ) (hT : 0 < T) (j : Fin (n + 1)) (i : Fin 3) :
    ((W.physical T hT).room (terminal j)).lower i =
      wireSite (W.label j) (W.lane j) (W.height j) i * RectilinearNetworkSkeleton.gridPitch T := rfl

end PrivateCohortComb
end ContinuousRectangleTilings

