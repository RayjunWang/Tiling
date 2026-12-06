import Theorems.RectangleTilingsGuardedSharedBankCapFar

/-! Read any exact positive outward cap tiling back as the scheduled
inward cap without changing its array or source family. -/

set_option autoImplicit false
set_option maxHeartbeats 11000000
noncomputable section

namespace ContinuousRectangleTilings.ScheduledMovieRealization.UpperCapLookahead

open ProjectedArray
open scoped Classical

variable {ι κ : Type} [DecidableEq ι] {P : Finset (Box 4)} {A : HalfOpenLatticeBox 4}
  {I : Finset ι} {B : ι → HalfOpenLatticeBox 4} {movie : Fin 4} {M : ℕ+}
  {kind : ι → DirectionalHoleKind movie} {bottom top length gap countBound maxWidth expansion a K : ℕ}
  {S : ScheduledDirectionalMovie P A I B movie M kind bottom top length gap countBound maxWidth expansion a K}
  {W : ScheduledMovieRealization S} {pad coarse capWidth : ℕ} {radius space : ℤ}
  {X : UpperCapCollars W pad coarse capWidth radius space} {T : UpperCapRecodingWindow S}
  {regularGuard : ι → HalfOpenLatticeBox 3} {lookWidth lookReach : ℕ}

/-- The new outward construction may use a different positive cap chart.
The resulting inward world still uses the original wrapped physical
inventory, endpoint grid, and actual arrays. -/
theorem machineOutput_of_positiveOutward
    (Y : UpperCapLookahead X T regularGuard lookWidth lookReach)
    {events side width depth margin outerMargin reserveGap : ℕ}
    {J : Finset κ} {obstacle : κ → HalfOpenLatticeBox 3}
    (G : SharedMovieEndpointGrid M events (projectedLatticeBox A movie) J obstacle side width depth margin outerMargin reserveGap)
    {scale aperture arrayGap arrayBound portBound far : ℕ} {guard : ℤ} (D : ArrayBoundary P movie scale)
    {outward : Finset (Site 4)}
    (ports : LiteralMoviePorts M movie (A.upper movie - (top : ℤ) + (top : ℤ))
      (aperture + (M : ℕ)) portBound true outward) :
    let base := projectedLatticeBox A movie
    let physical := Y.owners.biUnion fun q => (Y.footprint q).finsetCells
    let start := A.upper movie - (top : ℤ)
    let tag := upperCapEndpointTag M events top
    let n := Fintype.card (MovieEndpointTag M events)
    let e := (Fintype.equivFin (MovieEndpointTag M events)).symm
    let row := movieEndpointRow ∘ e
    let col := movieEndpointColumn ∘ e
    0 < side → D.carriers.card ≤ arrayBound →
    (∀ p ∈ D.carriers, D.height p = top) →
    (∀ p ∈ D.carriers, (arrayFootprint movie (D.atom p) scale).IsNestedIn (G.room tag)) →
    (∀ p ∈ D.carriers, ∀ j, (G.room tag).lower j + (arrayGap : ℤ) ≤ (arrayFootprint movie (D.atom p) scale).lower j ∧
      (arrayFootprint movie (D.atom p) scale).upper j + (arrayGap : ℤ) ≤ (G.room tag).upper j) →
    D.footprintSupport ⊆ base.finsetCells → physical ⊆ base.finsetCells →
    Disjoint D.footprintSupport physical →
    (∀ p j, j ≠ ports.normal p → (aperture : ℤ) ≤ (ports.box p).upper j - (ports.box p).lower j) →
    Pairwise (fun p q => (ports.footprint p).SeparatedBy (ports.footprint q) guard) →
    (∀ p q, q ∈ W.upperCapOwners →
      (ports.footprint p).SeparatedBy (projectedLatticeBox (W.physicalBox (Sum.elim id id q)) movie) space) →
    (∀ p (q : ↥Y.owners), (Y.chart.collars q).count = 0 →
      (ports.footprint p).SeparatedBy (Y.chart.outer q.val) 0) →
    (∀ p j, movie.succAbove j ≠ ports.normal p →
      base.lower j + guard ≤ (ports.footprint p).lower j ∧ (ports.footprint p).upper j + guard ≤ base.upper j) →
    (∀ p j, movie.succAbove j = ports.normal p →
      (ports.footprint p).NormalWallMargins base j pad ∧
      (pad : ℤ) ≤ (ports.footprint p).upper j - (ports.footprint p).lower j ∧
      ((far : ℤ) ≤ (ports.footprint p).lower j - base.lower j ∨ (far : ℤ) ≤ base.upper j - (ports.footprint p).upper j)) →
    pad ≤ far →
    outward ⊆ extrudedRegion movie start top (base.finsetCells \ (physical ∪ D.footprintSupport)) →
    FiniteRegionTiling P (extrudedRegion movie start top (base.finsetCells \ (physical ∪ D.footprintSupport)) \ outward) →
    ∃ Z : UpperCapMachineOutput Y scale aperture arrayBound portBound guard obstacle J
      ((M : ℕ) + 1) ((M : ℕ) + 1) width depth side margin arrayGap reserveGap n row col,
      Z.machine = G.machine ∧ Z.array = D ∧
      (∀ p, let b := Z.ports.orientedParkingClip p
        (far : ℤ) ≤ b.footprint.lower b.normal - base.lower b.normal ∨
        (far : ℤ) ≤ base.upper b.normal - b.footprint.upper b.normal) ∧
      ∃ key : Fin Z.ports.count ≃ Fin ports.count, ∀ p,
        Z.ports.footprint p = ports.footprint (key p) ∧ Z.ports.normal p = ports.normal (key p) ∧
        ∀ j, (Z.ports.box p).upper j - (Z.ports.box p).lower j =
          (ports.box (key p)).upper j - (ports.box (key p)).lower j := by
  intro base physical start tag n e row col hSide hCount hHeight hArrayNest hArrayInsets hArrays hPhysical hDis
    hWidths hPair hOwners hAvoid hTransverse hNormal hPadFar hSub hTile
  obtain ⟨out, key, hKey, hStage⟩ := D.reflect_preparedCollaredCap base.finsetCells physical
    start top (aperture + (M : ℕ)) portBound outward ports hHeight hArrays hPhysical hDis hSub hTile
  let room := G.room tag
  have hRPos (j : Fin 3) : room.lower j < room.upper j :=
    lt_of_sub_pos ((G.roomWidth tag j).symm ▸ Int.natCast_pos.mpr hSide)
  have hFits (j : Fin 3) (C : HalfOpenLatticeBox 3)
      (h : C = arrayGridStrip G.machine 0 width (movieEndpointRow tag).val ∨
        C = arrayGridStrip G.machine 1 width (movieEndpointColumn tag).val) :
      C.lower j ≤ room.lower j ∧ room.lower j ≤ room.upper j ∧ room.upper j ≤ C.upper j := by
    obtain ⟨hl, hu⟩ := G.strips tag j C h
    change _ ≤ room.lower j at hl
    change room.upper j + _ ≤ _ at hu
    have hm := Int.natCast_nonneg margin
    exact ⟨by omega, (hRPos j).le, by omega⟩
  have hR : room.IsNestedIn (arrayGridStrip G.machine 0 width (top % (M : ℕ) + 1)) :=
    fun j => hFits j _ (Or.inl rfl)
  have hL : room.IsNestedIn (arrayGridStrip G.machine 1 width 0) :=
    fun j => hFits j _ (Or.inr rfl)
  have hSlots : D.OutputRoomSlots M G.machine width arrayGap :=
    D.outputRoomSlots_of_room M G.machine room width arrayGap (top % (M : ℕ))
      (fun p hp => congrArg (fun u => u % (M : ℕ)) (hHeight p hp)) hR hL hArrayInsets
  have hAvoid' (p : Fin out.count) (q : ↥Y.owners) (hZero : (Y.chart.collars q).count = 0) :
      (out.footprint p).SeparatedBy (Y.chart.outer q.val) 0 := by
    rw [(hKey p).1]
    exact hAvoid (key p) q hZero
  refine ⟨
    { machine := G.machine
      cell := G.room ∘ e
      array := D
      channels := _
      ports := out
      machine_size := ?_
      machine_avoid := G.originalAvoid
      cell_nested := fun p => G.roomNested (e p)
      cell_size := fun p => G.roomWidth (e p)
      cell_strips := fun p j C h => G.strips (e p) j C h
      cell_pair := fun p q h => G.roomPair (e.injective.ne h)
      array_count := hCount
      array_heights := hHeight
      array_slots := hSlots
      port_width := ?_
      port_pair := ?_
      active_clear := ?_
      no_outlet_clear := hAvoid'
      neighbor_clear := Y.ports_clear_guard out hStage hAvoid'
      normal_wall := ?_
      stage := Y.stage_readback D (ArrayBoundary.empty P movie scale) _ hStage
      transverse_guard := ?_
      normal_far := ?_ }, rfl, rfl, ?_, key, hKey⟩
  · intro j
    fin_cases j
    · change G.machine.upper 0 - G.machine.lower 0 = (((((M : ℕ) + 1) * width : ℕ)) : ℤ)
      rw [G.lateralSize 0 (by decide), add_sub_cancel_left, Nat.cast_mul]
    · change G.machine.upper 1 - G.machine.lower 1 = (((((M : ℕ) + 1) * width : ℕ)) : ℤ)
      rw [G.lateralSize 1 (by decide), add_sub_cancel_left, Nat.cast_mul]
    · exact G.depthSize
  · intro p j hj
    rw [(hKey p).2.2 j]
    exact hWidths (key p) j (hj.trans_eq (hKey p).2.1)
  · intro p q hn
    rw [(hKey p).1, (hKey q).1]
    exact hPair (key.injective.ne hn)
  · intro p q hq
    rw [(hKey p).1]
    exact hOwners (key p) q hq
  · intro p j hj
    rw [(hKey p).1]
    exact (hNormal (key p) j (hj.trans (hKey p).2.1)).1
  · intro p j hj
    rw [(hKey p).1]
    exact hTransverse (key p) j (fun h => hj (h.trans (hKey p).2.1.symm))
  · intro p j hj
    rw [(hKey p).1]
    have h := (hNormal (key p) j (hj.trans (hKey p).2.1)).2
    exact ⟨h.1, h.2.imp ((Int.ofNat_le.mpr hPadFar).trans ·) ((Int.ofNat_le.mpr hPadFar).trans ·)⟩
  · intro p c
    have hAxis : movie.succAbove c.normal = out.normal p := out.clipNormal_eq p
    change (far : ℤ) ≤ (out.footprint p).lower c.normal - base.lower c.normal ∨
      (far : ℤ) ≤ base.upper c.normal - (out.footprint p).upper c.normal
    rw [(hKey p).1]
    exact (hNormal (key p) c.normal (hAxis.trans (hKey p).2.1)).2.2

end ContinuousRectangleTilings.ScheduledMovieRealization.UpperCapLookahead

