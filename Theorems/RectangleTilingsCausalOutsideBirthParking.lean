import Theorems.RectangleTilingsCausalOutsideWaiting
import Theorems.RectangleTilingsStationaryDuringBirth

/-! Restore the earlier arrays through a genuine birth and join the
adjacent parking; the right-edge seed comes from that same parking. -/

set_option autoImplicit false
set_option maxHeartbeats 5600000
noncomputable section

namespace ContinuousRectangleTilings.ProjectedArray.OutsideCellBatch.CellPositive

open scoped Classical

variable {M : ℕ+} {movie : Fin 4} {start finish : ℤ}
  {C : LiteralMovieChronology start finish M} {base : Finset (Site 3)}
  {P : Finset (Box 4)} {scale : ℕ}

theorem of_birth_and_parking (physical : Finset (Site 4)) (prior : Finset (Site 3))
    {k : Fin C.count} (B : OutsideCellBatch C movie base k) (stored born : ArrayBoundary P movie scale)
    (birth park : EventInterval) (hStart : birth.lower = (C.cell k.val).lower)
    (hBetween : birth.upper = park.lower) (hFinish : park.upper = (C.cell k.val).upper)
    (hScale : 0 < scale) (hM : ∀ R ∈ P, (R movie : ℕ) ∣ (M : ℕ))
    (hPeriod : (M : ℕ) ∣ birth.width) (hBirthHeight : (M : ℕ) ≤ birth.width) (hParkHeight : 0 < park.width)
    (hStored : stored.footprintSupport ⊆ base) (hBorn : born.Fits (base \ stored.footprintSupport) birth.width) :
    let world := cellWorld physical prior B
    let birthMask := world ∩ extrudedRegion movie birth.lower birth.width base
    let parkMask := world ∩ extrudedRegion movie park.lower park.width base
    let held := extrudedRegion movie birth.lower birth.width stored.footprintSupport
    Disjoint birthMask held →
    PositiveArrayStage base (ArrayBoundary.empty P movie scale) born (birthMask ∪ held)
      birth.lower birth.width →
    (∀ next : ArrayBoundary P movie scale, next.carriers = stored.carriers ∪ born.carriers →
      (∀ p ∈ stored.carriers, Nat.ModEq M (next.height p) (stored.height p)) →
      (∀ p ∈ born.carriers, next.height p = born.height p) →
      ∃ parked : ArrayBoundary P movie scale, parked.PhaseMatched M next ∧
        PositiveArrayStage base parked parked parkMask park.lower park.width) →
    ∃ next : ArrayBoundary P movie scale, next.carriers = stored.carriers ∪ born.carriers ∧
      (∀ p ∈ stored.carriers, Nat.ModEq M (next.height p) (stored.height p)) ∧
      (∀ p ∈ born.carriers, next.height p = born.height p) ∧ CellPositive physical prior B stored next := by
  intro world birthMask parkMask held hDis hBirth hPark
  obtain ⟨L, next, hLeft, hKeys, hOld, hNew, hEvent⟩ :=
    PositiveArrayStage.keepStationaryArraysDuringBirth M hM stored born base birth.lower birth.width birthMask
      hScale hPeriod hBirthHeight hStored hBorn hDis hBirth
  obtain ⟨parked, hPhase, hParking⟩ := hPark next hKeys hOld hNew
  have hAt : birth.lower + (birth.width : ℤ) = park.lower := by
    have h := birth.width_cast
    omega
  have hEnd : park.lower + (park.width : ℤ) = (C.cell k.val).upper := by
    have h := park.width_cast
    omega
  have hParking' : PositiveArrayStage base parked parked parkMask
      (birth.lower + (birth.width : ℤ)) park.width := hAt.symm ▸ hParking
  have hJoin := hEvent.append hParking' hM hPeriod (ArrayBoundary.phaseMatched_symm hPhase)
  have hWidth : (C.cell k.val).width = birth.width + park.width := by
    apply Int.ofNat_inj.mp
    rw [(C.cell k.val).width_cast, Nat.cast_add, ← hEnd, ← hAt, ← hStart]
    ring
  have hMask : birthMask ∪ parkMask = world ∩ slit (base := base) (C := C) (movie := movie) k.val := by
    unfold slit
    dsimp only [birthMask, parkMask]
    rw [hWidth, ← hStart, ← (extrudedRegion_append movie base birth.lower birth.width park.width).2, hAt]
    exact (Finset.inter_union_distrib_left _ _ _).symm
  rw [hMask, hStart, ← hWidth] at hJoin
  refine ⟨next, hKeys, hOld, hNew, L, parked.shiftHeight birth.width, hLeft, hPhase.shiftHeight_left hPeriod,
    hJoin, .constant parked park.lower park.width hParkHeight hEnd hParking hPhase⟩

/-- A streamless birth still has its entire scheduled parking slab.
It is filled using the real final slice of the birth, with no moving slots. -/
theorem of_streamless_birth_and_wait (physical : Finset (Site 4)) (prior : Finset (Site 3))
    (k : Fin C.count) (stored born : ArrayBoundary P movie scale)
    (birth park : EventInterval) (hStart : birth.lower = (C.cell k.val).lower)
    (hBetween : birth.upper = park.lower) (hFinish : park.upper = (C.cell k.val).upper)
    (hScale : 0 < scale) (hM : ∀ R ∈ P, (R movie : ℕ) ∣ (M : ℕ))
    (hPeriod : (M : ℕ) ∣ birth.width) (hBirthHeight : (M : ℕ) ≤ birth.width)
    (hParkHeight : 0 < park.width) (hParkPeriod : (M : ℕ) ∣ park.width)
    (hStored : stored.footprintSupport ⊆ base) (hBorn : born.Fits (base \ stored.footprintSupport) birth.width)
    (hStrict : ∀ p ∈ born.carriers, born.height p < birth.width)
    (remaining released : Finset (Site 3))
    (hRelease : released ⊆ base \ remaining)
    (hReleased : FiniteRegionTiling (deleteAxisPalette P movie) released) :
    let B := OutsideCellBatch.empty (movie := movie) (base := base) k
    let world := cellWorld physical prior B
    let birthMask := world ∩ extrudedRegion movie birth.lower birth.width base
    let parkMask := world ∩ extrudedRegion movie park.lower park.width base
    let held := extrudedRegion movie birth.lower birth.width stored.footprintSupport
    Disjoint birthMask held →
    PositiveArrayStage base (ArrayBoundary.empty P movie scale) born (birthMask ∪ held)
      birth.lower birth.width →
    parkMask = extrudedRegion movie park.lower park.width remaining →
    maskedMovieSlice movie (park.lower - 1) world base = remaining ∪ released →
    ∃ next : ArrayBoundary P movie scale, next.carriers = stored.carriers ∪ born.carriers ∧
      (∀ p ∈ stored.carriers, Nat.ModEq M (next.height p) (stored.height p)) ∧
      (∀ p ∈ born.carriers, next.height p = born.height p) ∧ CellPositive physical prior B stored next := by
  intro B world birthMask parkMask held hClear hBirth hRead hLast
  apply of_birth_and_parking physical prior B stored born birth park hStart hBetween hFinish hScale hM
    hPeriod hBirthHeight hParkHeight hStored hBorn hClear hBirth
  intro next hKeys _ _
  have hSupport : next.footprintSupport = stored.footprintSupport ∪ born.footprintSupport := by
    unfold ArrayBoundary.footprintSupport
    rw [hKeys, Finset.union_biUnion]
    rfl
  have hBirthPos : 0 < birth.width := M.pos.trans_le hBirthHeight
  have hEndpoint : birth.lower + (birth.width : ℤ) = park.lower := by
    have h := birth.width_cast
    omega
  have hSource : RightEdgeStageSource M base world next park.lower :=
    .streamless_birth stored born birth.lower birth.width hBirthPos hEndpoint hBirth
      hStrict hStored hClear hSupport
  obtain ⟨hPhysical, hSafe, hPositive⟩ := hSource.projected_seed
  rw [hLast] at hPhysical hSafe hPositive
  have hRelease' : released ⊆ base \ (remaining ∪ next.footprintSupport) := by
    intro u hu
    obtain ⟨hb, ha⟩ := Finset.mem_sdiff.mp (hRelease hu)
    refine Finset.mem_sdiff.mpr ⟨hb, ?_⟩
    rintro h
    rcases Finset.mem_union.mp h with h | h
    · exact ha h
    · exact (Finset.mem_sdiff.mp (hSafe h)).2 (Finset.mem_union_right _ hu)
  have hRest : base \ (remaining ∪ next.footprintSupport) =
      (base \ ((remaining ∪ released) ∪ next.footprintSupport)) ∪ released := by
    ext u
    have h := fun hr => Finset.mem_sdiff.mp (hRelease' (show u ∈ released from hr))
    simp only [Finset.mem_sdiff, Finset.mem_union] at h ⊢
    tauto
  have hDis : Disjoint (base \ ((remaining ∪ released) ∪ next.footprintSupport)) released := by
    apply Finset.disjoint_left.mpr
    intro u hu hr
    exact (Finset.mem_sdiff.mp hu).2 (Finset.mem_union_left _ (Finset.mem_union_right _ hr))
  have hRestPositive : FiniteRegionTiling (deleteAxisPalette P movie) (base \ (remaining ∪ next.footprintSupport)) :=
    hRest.symm ▸ hPositive.union hReleased hDis
  let parked := next.periodicRepresentative M
  have hPhase : parked.PhaseMatched M next := ArrayBoundary.phaseMatched_symm (next.periodicRepresentative_phase M)
  refine ⟨parked, hPhase, ?_⟩
  change PositiveArrayStage base parked parked parkMask park.lower park.width
  rw [hRead]
  apply PositiveArrayStage.constantInventory_of_projected_tiling M parked base _ _ _ hM hParkPeriod
    (Finset.subset_union_left.trans hPhysical)
  · intro p hp
    refine ⟨(Nat.mod_lt _ M.pos).le.trans (Nat.le_of_dvd hParkHeight hParkPeriod), ?_⟩
    intro x hx
    have he : x ∈ parked.footprintSupport := Finset.mem_biUnion.mpr ⟨p, hp, hx⟩
    rw [hPhase.footprintSupport_eq] at he
    obtain ⟨hb, hn⟩ := Finset.mem_sdiff.mp (hSafe he)
    exact Finset.mem_sdiff.mpr ⟨hb, fun h => hn (Finset.mem_union_left _ h)⟩
  · simpa only [hPhase.footprintSupport_eq] using hRestPositive

end ContinuousRectangleTilings.ProjectedArray.OutsideCellBatch.CellPositive
