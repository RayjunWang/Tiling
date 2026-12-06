import Theorems.RectangleTilingsScheduledOrdinaryCompartments
import Theorems.RectangleTilingsSharedMovieEndpointCarrierGuards
import Theorems.RectangleTilingsArrayMovieReflection

/-! Use the actual shared residue rooms at both ends of the outside movie. -/

set_option autoImplicit false
set_option maxHeartbeats 4200000
noncomputable section

namespace ContinuousRectangleTilings.LiteralCohortTags

open ProjectedArray RectilinearNetworkSkeleton

/-- The exact endpoint tag follows the local event time. At the inward
end it uses the reflected height of the very same physical carrier. -/
def scheduledEventEndpointTag (M : ℕ+) {events : ℕ} (event : Fin events)
    (reverse : Bool) (start : ℤ) (height : ℕ) (cut : ℤ) : MovieEndpointTag M events :=
  let front := (cut - start).toNat
  let literal := if reverse then height - front else front
  (some event, reverse, ⟨literal % (M : ℕ), Nat.mod_lt _ M.pos⟩)

/-- The one preselected machine compartment for each actual local cut
automatically satisfies the room allocator's size test. Cuts at the
same residue can share a compartment. Its allocated cells stay distinct. -/
theorem scheduledEventEndpointCompartment_budgets {ι σ κ : Type} [Fintype σ]
    (M : ℕ+) {events : ℕ} (event : Fin events) (reverse : Bool)
    (B : HalfOpenLatticeBox 3) (J : Finset κ) (obs : κ → HalfOpenLatticeBox 3)
    (side width depth margin outerMargin guard : ℕ)
    (G : SharedMovieEndpointGrid M events B J obs side width depth margin outerMargin guard)
    (S : Finset ι) (level : ι → ℤ) (len : ι → ℕ) (start finish : ℤ) (height : ℕ)
    (mesh fat roomMargin maxPorts stationaryBound rawWidth stationaryWidth : ℕ)
    (hS : S.card ≤ maxPorts) (hStation : Fintype.card σ ≤ stationaryBound) :
    let pitch := gridPitch mesh
    let size := max rawWidth stationaryWidth
    let wide := 2 * (roomMargin : ℤ) +
      (((2 * maxPorts : ℕ) : ℤ) + (((maxPorts + stationaryBound) * size + 2 * maxPorts : ℕ) : ℤ) + 3) * pitch
    let compartment (z : Cut S level len start finish) := G.room (scheduledEventEndpointTag M event reverse start height z.val)
    (fat : ℤ) + pitch ≤ (outerMargin : ℤ) → wide ≤ (side : ℤ) →
    (∀ z j, B.lower j + ((fat : ℤ) + pitch) ≤ (compartment z).lower j ∧
      (compartment z).upper j + ((fat : ℤ) + pitch) ≤ B.upper j) ∧
    (∀ z j, 2 * (roomMargin : ℤ) + ((Fintype.card (Cut S level len start finish) : ℤ) +
      ((Fintype.card ↥S + Fintype.card σ) * size + Fintype.card (Slot S level len start finish) : ℕ) + 3) * pitch ≤
      (compartment z).upper j - (compartment z).lower j) := by
  intro pitch size wide compartment hInset hWidth
  have hz : 0 ≤ pitch := by simp [pitch, gridPitch]
  obtain ⟨hCuts, hSlots⟩ := scheduled_ordinary_compartment_budgets (σ := σ) S level len start finish
    maxPorts stationaryBound rawWidth stationaryWidth hS hStation
  refine ⟨?_, ?_⟩
  · intro z j
    have hRoom := G.roomNested (scheduledEventEndpointTag M event reverse start height z.val) j
    have hWall := G.wall j
    change _ ≤ (compartment z).lower j ∧ _ ∧ (compartment z).upper j ≤ _ at hRoom
    exact ⟨by have h := hRoom.1; omega, by have h := hRoom.2.2; omega⟩
  · intro z j
    have hc := Int.ofNat_le.mpr hCuts
    have hs := Int.ofNat_le.mpr hSlots
    have hr := G.roomWidth (scheduledEventEndpointTag M event reverse start height z.val) j
    change (compartment z).upper j - (compartment z).lower j = _ at hr
    rw [hr]
    refine le_trans ?_ hWidth
    apply add_le_add_right (mul_le_mul_of_nonneg_right _ hz)
    dsimp only [size]
    omega

/-- Read the actual emitted array key into the machine's tagged room.
Later stationary phases may change its height by multiples of M while
leaving the footprint, birth group and room membership literal. -/
theorem actualEventArray_in_sharedRoom
    {P : Finset (Box 4)} {movie : Fin 4} {scale : ℕ} {κ V : Type} [Fintype V]
    {B : HalfOpenLatticeBox 3} {J : Finset κ} {obs : κ → HalfOpenLatticeBox 3}
    {M : ℕ+} {events side width depth margin outerMargin guard : ℕ}
    (G : SharedMovieEndpointGrid M events B J obs side width depth margin outerMargin guard)
    (event : Fin events) (reverse : Bool) (start : ℤ) (height : ℕ) (cut : V → ℤ)
    (localRoom : V → HalfOpenLatticeBox 3)
    (arrays : V → ArrayBoundary P movie scale) (U T : ArrayBoundary P movie scale)
    (hScale : 0 < scale)
    (hKeys : U.carriers = Finset.univ.biUnion (fun q => (arrays q).carriers))
    (hFront : ∀ q p, p ∈ (arrays q).carriers → U.atom p = (arrays q).atom p ∧
      ((arrays q).atom p).height = (cut q - start).toNat)
    (hRoom : ∀ q, (localRoom q).IsNestedIn (G.room (scheduledEventEndpointTag M event reverse start height (cut q))))
    (hPhysical : ∀ q, (arrays q).footprintSupport ⊆ (localRoom q).finsetCells)
    (p : ArrayCarrier P) (hp : p ∈ U.carriers)
    (hAtom : arrayFootprint movie (T.atom p) scale = arrayFootprint movie (U.atom p) scale)
    (hPhase : Nat.ModEq (M : ℕ) (T.height p) (if reverse then height - U.height p else U.height p)) :
    ∃ q : V, p ∈ (arrays q).carriers ∧
      let tag := scheduledEventEndpointTag M event reverse start height (cut q)
      tag.2.1 = reverse ∧ tag.2.2.val = T.height p % (M : ℕ) ∧
      (arrayFootprint movie (T.atom p) scale).IsNestedIn (G.room tag) := by
  rw [hKeys] at hp
  obtain ⟨q, _, hq⟩ := Finset.mem_biUnion.mp hp
  choose hAtomU hTime using hFront q p hq
  have hHeight : U.height p = (cut q - start).toNat :=
    (show U.height p = (U.atom p).height by rfl).trans ((congrArg Atom.height hAtomU).trans hTime)
  have hTag := hPhase.symm
  rw [hHeight] at hTag
  refine ⟨q, hq, rfl, hTag, ?_⟩
  have hIn : (arrayFootprint movie (T.atom p) scale).finsetCells ⊆ (G.room
      (scheduledEventEndpointTag M event reverse start height (cut q))).finsetCells := by
    rw [hAtom, hAtomU]
    exact (fun x hx => (hRoom q).finsetCells_subset (hPhysical q (Finset.mem_biUnion.mpr ⟨p, hq, hx⟩)))
  have hPos (j : Fin 3) : (arrayFootprint movie (T.atom p) scale).lower j <
      (arrayFootprint movie (T.atom p) scale).upper j := by
    apply lt_of_sub_pos
    rw [arrayFootprint_width]
    exact Int.natCast_pos.mpr (Nat.mul_pos hScale ((T.atom p).tile.val (movie.succAbove j)).pos)
  intro j
  exact ⟨(HalfOpenLatticeBox.endpoint_bounds_of_finset_subset hPos hIn j).1, (hPos j).le,
    (HalfOpenLatticeBox.endpoint_bounds_of_finset_subset hPos hIn j).2⟩

end ContinuousRectangleTilings.LiteralCohortTags
