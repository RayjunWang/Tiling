import Theorems.RectangleTilingsNetworkTree
import Theorems.RectangleTilingsPrivateWires

/-!
# Physical placement of a rectilinear network skeleton

A room occupies three quarters of a grid unit on each axis. Its core
is the middle quarter. Corridors join the matching transverse profile
through the literal gap between their endpoint rooms.
-/

set_option autoImplicit false
noncomputable section

namespace ContinuousRectangleTilings

/-- The logical support stops just before the upper endpoint because
the physical corridor ends at that room's lower plane. -/
def GridLinkSupport (a b : Site 3) (axis : Fin 3) (u : Site 3) : Prop :=
  a axis ≤ u axis ∧ u axis < b axis ∧ ∀ j ≠ axis, u j = a j

structure RectilinearNetworkSkeleton (V E : Type) where
  site : V → Site 3
  axis : E → Fin 3
  left : E → V
  right : E → V
  site_injective : Function.Injective site
  ordered : ∀ e, site (left e) (axis e) < site (right e) (axis e)
  aligned : ∀ e j, j ≠ axis e → site (left e) j = site (right e) j
  only_endpoint_room : ∀ e v, GridLinkSupport (site (left e)) (site (right e)) (axis e) (site v) →
    v = left e
  links_meet_only_at_branch : ∀ e f, e ≠ f → ∀ u,
    GridLinkSupport (site (left e)) (site (right e)) (axis e) u →
    GridLinkSupport (site (left f)) (site (right f)) (axis f) u →
    u = site (left e) ∧ left e = left f ∧ axis e ≠ axis f

namespace RectilinearNetworkSkeleton

variable {V E : Type} (K : RectilinearNetworkSkeleton V E)

def gridPitch (T : ℕ) : ℤ := 4 * (T : ℤ)

def placedGridRoom (T : ℕ) (p : Site 3) : HalfOpenLatticeBox 3 :=
  ⟨fun j => p j * gridPitch T, fun j => p j * gridPitch T + 3 * (T : ℤ)⟩

def placedGridCore (T : ℕ) (p : Site 3) : HalfOpenLatticeBox 3 :=
  ⟨fun j => p j * gridPitch T + (T : ℤ), fun j => p j * gridPitch T + 2 * (T : ℤ)⟩

def placedRoom (T : ℕ) (v : V) : HalfOpenLatticeBox 3 := placedGridRoom T (K.site v)

def placedRoomCore (T : ℕ) (v : V) : HalfOpenLatticeBox 3 := placedGridCore T (K.site v)

def placedLink (T : ℕ) (e : E) : HalfOpenLatticeBox 3 :=
  (K.placedRoom T (K.left e)).axisSlab (K.axis e) ((K.placedRoom T (K.left e)).upper (K.axis e))
    ((K.placedRoom T (K.right e)).lower (K.axis e))

def placedLinkCore (T : ℕ) (e : E) : HalfOpenLatticeBox 3 :=
  (K.placedRoomCore T (K.left e)).axisSlab (K.axis e) ((K.placedRoom T (K.left e)).upper (K.axis e))
    ((K.placedRoom T (K.right e)).lower (K.axis e))

def openArms (v : V) : Finset AnnularRoomIndex := by
  classical
  exact annularRoomArms.filter (fun a => ∃ e,
    (K.left e = v ∧ a = annularArmIndex (K.axis e) true) ∨
    (K.right e = v ∧ a = annularArmIndex (K.axis e) false))

theorem room_margins (T : ℕ) (p : Site 3) :
    AnnularRoomMargins (placedGridRoom T p) (placedGridCore T p) (T : ℤ) := by
  intro j c
  cases c with
  | none => simp only [annularGridInterval, placedGridCore]; omega
  | some b => cases b <;> simp only [annularGridInterval, placedGridRoom, placedGridCore] <;> omega

private theorem roomBlock_index (T : ℕ) (hT : 0 < T) (p u : Site 3)
    (hu : u ∈ (placedGridRoom T p).finsetCells) :
    (fun j => u j / gridPitch T) = p := by
  have hT' : (0 : ℤ) < T := by exact_mod_cast hT
  have hp : 0 < gridPitch T := by dsimp only [gridPitch]; omega
  funext j
  have h := ((placedGridRoom T p).mem_finsetCells_iff u).mp hu j
  change p j * gridPitch T ≤ u j ∧ u j < p j * gridPitch T + 3 * (T : ℤ) at h
  have hl := (Int.le_ediv_iff_mul_le hp).mpr h.1
  have hu' : u j < (p j + 1) * gridPitch T := by
    rw [add_mul, one_mul]
    have hP : gridPitch T = 4 * (T : ℤ) := rfl
    omega
  have hh : ¬ p j + 1 ≤ u j / gridPitch T := by
    intro he
    exact (not_lt_of_ge ((Int.le_ediv_iff_mul_le hp).mp he)) hu'
  omega

private theorem gridLink_index (T : ℕ) (hT : 0 < T) (e : E) (u : Site 3)
    (hu : u ∈ (K.placedLink T e).finsetCells) :
    GridLinkSupport (K.site (K.left e)) (K.site (K.right e)) (K.axis e) (fun j => u j / gridPitch T) := by
  have hT' : (0 : ℤ) < T := by exact_mod_cast hT
  have hp : 0 < gridPitch T := by dsimp only [gridPitch]; omega
  have h := ((K.placedLink T e).mem_finsetCells_iff u).mp hu
  have he := h (K.axis e)
  simp only [placedLink, HalfOpenLatticeBox.axisSlab, Function.update_self,
    placedRoom, placedGridRoom] at he
  refine ⟨(Int.le_ediv_iff_mul_le hp).mpr (by omega), ?_, ?_⟩
  · apply lt_of_not_ge
    intro hh
    exact (not_lt_of_ge ((Int.le_ediv_iff_mul_le hp).mp hh)) he.2
  · intro j hj
    change u j / gridPitch T = K.site (K.left e) j
    have hj' := h j
    simp only [placedLink, HalfOpenLatticeBox.axisSlab, Function.update_of_ne hj, placedRoom, placedGridRoom] at hj'
    have hl := (Int.le_ediv_iff_mul_le hp).mpr hj'.1
    have hu' : u j < (K.site (K.left e) j + 1) * gridPitch T := by
      rw [add_mul, one_mul]
      have hP : gridPitch T = 4 * (T : ℤ) := rfl
      omega
    have hh : ¬ K.site (K.left e) j + 1 ≤ u j / gridPitch T := by
      intro he
      exact (not_lt_of_ge ((Int.le_ediv_iff_mul_le hp).mp he)) hu'
    omega

theorem placed_boxes_pairwiseDisjoint (T : ℕ) (hT : 0 < T) :
    Pairwise fun a b : V ⊕ E =>
      Disjoint ((Sum.elim (K.placedRoom T) (K.placedLink T) a).finsetCells)
        ((Sum.elim (K.placedRoom T) (K.placedLink T) b).finsetCells) := by
  have hRoomLink (v : V) (e : E) : Disjoint (K.placedRoom T v).finsetCells (K.placedLink T e).finsetCells := by
    apply Finset.disjoint_left.mpr
    intro u hv he
    have h := K.gridLink_index T hT e u he
    rw [roomBlock_index T hT (K.site v) u hv] at h
    have hve := K.only_endpoint_room e v h
    have hv' := ((K.placedRoom T v).mem_finsetCells_iff u).mp hv (K.axis e)
    have he' := ((K.placedLink T e).mem_finsetCells_iff u).mp he (K.axis e)
    simp only [placedLink, HalfOpenLatticeBox.axisSlab, Function.update_self] at he'
    exact (not_lt_of_ge he'.1) (hve ▸ hv'.2)
  intro a b hne
  rcases a with v | e <;> rcases b with w | f
  · apply Finset.disjoint_left.mpr
    intro u hu hv
    have h := (roomBlock_index T hT (K.site v) u hu).symm.trans
      (roomBlock_index T hT (K.site w) u hv)
    exact hne (congrArg Sum.inl (K.site_injective h))
  · exact hRoomLink v f
  · exact (hRoomLink w e).symm
  · apply Finset.disjoint_left.mpr
    intro u hu hv
    obtain ⟨_, h, hi⟩ := K.links_meet_only_at_branch e f (fun he => hne (congrArg Sum.inr he)) _
      (K.gridLink_index T hT e u hu) (K.gridLink_index T hT f u hv)
    have he := ((K.placedLink T e).mem_finsetCells_iff u).mp hu (K.axis e)
    have hf := ((K.placedLink T f).mem_finsetCells_iff u).mp hv (K.axis e)
    simp only [placedLink, HalfOpenLatticeBox.axisSlab, Function.update_self] at he
    simp only [placedLink, HalfOpenLatticeBox.axisSlab, Function.update_of_ne hi, ← h] at hf
    exact (not_lt_of_ge he.1) hf.2

private theorem placed_link_spec (T : ℕ) (e : E) :
    StraightCorridorShell (K.placedLink T e) (K.placedLinkCore T e) (K.axis e) (T : ℤ) ∧
      CorridorRoomProfile (K.placedLink T e) (K.placedLinkCore T e)
        (K.placedRoom T (K.left e)) (K.placedRoomCore T (K.left e)) (K.axis e) true ∧
      CorridorRoomProfile (K.placedLink T e) (K.placedLinkCore T e)
        (K.placedRoom T (K.right e)) (K.placedRoomCore T (K.right e)) (K.axis e) false := by
  apply straightCorridor_between_rooms _ _ _ _ _ _ (room_margins T _)
  · have h : K.site (K.left e) (K.axis e) + 1 ≤ K.site (K.right e) (K.axis e) := by
      have he := K.ordered e
      omega
    have hp : 0 ≤ gridPitch T := by dsimp only [gridPitch]; positivity
    have hmul := mul_le_mul_of_nonneg_right h hp
    rw [add_mul, one_mul] at hmul
    change (T : ℤ) ≤ K.site (K.right e) (K.axis e) * gridPitch T -
      (K.site (K.left e) (K.axis e) * gridPitch T + 3 * (T : ℤ))
    have hp' : gridPitch T = 4 * (T : ℤ) := rfl
    omega
  · intro j hj
    simp [placedRoom, placedRoomCore, placedGridRoom, placedGridCore, K.aligned e j hj]

/-- Supply literal periodic profiles for all rooms and corridors at once. -/
def place (T : ℕ) (hT : 0 < T) : ProtectedNetworkLayout V E (T : ℤ) where
  room := K.placedRoom T
  roomCore := K.placedRoomCore T
  arms := K.openArms
  corridor := K.placedLink T
  corridorCore := K.placedLinkCore T
  axis := K.axis
  left := K.left
  right := K.right
  roomMargins v := room_margins T _
  arms_valid v := by
    classical
    exact Finset.filter_subset _ _
  corridorShell e := (K.placed_link_spec T e).1
  leftProfile e := (K.placed_link_spec T e).2.1
  rightProfile e := (K.placed_link_spec T e).2.2
  left_arm e := by
    classical
    apply Finset.mem_filter.mpr
    exact ⟨mem_annularRoomArms.mpr ⟨K.axis e, true, rfl⟩, ⟨e, Or.inl ⟨rfl, rfl⟩⟩⟩
  right_arm e := by
    classical
    apply Finset.mem_filter.mpr
    exact ⟨mem_annularRoomArms.mpr ⟨K.axis e, false, rfl⟩, ⟨e, Or.inr ⟨rfl, rfl⟩⟩⟩
  outer_disjoint := K.placed_boxes_pairwiseDisjoint T hT

theorem placed_roomCore_period (M T : ℕ) (hMT : M ∣ T) (v : V) (j : Fin 3) :
    (M : ℤ) ∣ (K.placedRoomCore T v).upper j - (K.placedRoomCore T v).lower j := by
  have hd : (M : ℤ) ∣ (T : ℤ) := Int.natCast_dvd_natCast.mpr hMT
  convert hd using 1
  simp only [placedRoomCore, placedGridCore]
  ring

theorem placed_linkCore_period (M T : ℕ) (hMT : M ∣ T) (e : E) {j : Fin 3}
    (hj : j ≠ K.axis e) :
    (M : ℤ) ∣ (K.placedLinkCore T e).upper j - (K.placedLinkCore T e).lower j := by
  simpa only [placedLinkCore, HalfOpenLatticeBox.axisSlab, Function.update_of_ne hj] using
    K.placed_roomCore_period M T hMT (K.left e) j

/-- A physical arena cell projects into the designated finite logical support.
The uniform dilation preserves any disjointness already proved there. -/
theorem placed_outer_subset_gridLift [Fintype V] [Fintype E]
    (T : ℕ) (hT : 0 < T) (U : Finset (Site 3))
    (hRoom : ∀ v, K.site v ∈ U)
    (hLink : ∀ e u, GridLinkSupport (K.site (K.left e)) (K.site (K.right e)) (K.axis e) u → u ∈ U) :
    (K.place T hT).arena ⊆ wireGridLiftCells (fun _ t => t * gridPitch T) U := by
  classical
  intro u hu
  let q : Site 3 := fun j => u j / gridPitch T
  have hq : q ∈ U := by
    obtain ⟨c, _, hc⟩ := Finset.mem_biUnion.mp hu
    cases c with
    | inl v =>
      have he : q = K.site v := roomBlock_index T hT _ u hc
      rw [he]
      exact hRoom v
    | inr e => exact hLink e q (K.gridLink_index T hT e u hc)
  apply Finset.mem_biUnion.mpr
  refine ⟨q, hq, ((wireGridBlock _ q).mem_finsetCells_iff u).mpr ?_⟩
  have hT' : (0 : ℤ) < T := by exact_mod_cast hT
  have hp : 0 < gridPitch T := by dsimp only [gridPitch]; omega
  intro j
  change q j * gridPitch T ≤ u j ∧ u j < (q j + 1) * gridPitch T
  refine ⟨(Int.le_ediv_iff_mul_le hp).mp (le_refl _), ?_⟩
  apply lt_of_not_ge
  intro h
  have hc : q j + 1 ≤ q j := (Int.le_ediv_iff_mul_le hp).mpr h
  omega

end RectilinearNetworkSkeleton

end ContinuousRectangleTilings
