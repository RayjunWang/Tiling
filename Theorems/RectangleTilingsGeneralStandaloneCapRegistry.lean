import Theorems.RectangleTilingsStandaloneCapParkingRegistry
import Theorems.RectangleTilingsUnaryParkingNestedRegistry
import Theorems.RectangleTilingsActualMovieBank
import Theorems.RectangleTilingsActualGuardedCapBank
import Theorems.RectangleTilingsPreselectedBatchParking

/-! Read the general standalone cap parking registry at the actual outside slice. -/

set_option autoImplicit false
set_option maxHeartbeats 8900000
noncomputable section

namespace ContinuousRectangleTilings.ScheduledMovieRealization.UpperCapMachineOutput

open ProjectedArray
open scoped Classical

variable {ι κ : Type} [DecidableEq ι] {P : Finset (Box 4)} {A : HalfOpenLatticeBox 4}
  {I : Finset ι} {B : ι → HalfOpenLatticeBox 4} {movie : Fin 4} {M : ℕ+}
  {kind : ι → DirectionalHoleKind movie} {bottom top length gap countBound maxWidth expansion a K : ℕ}
  {S : ScheduledDirectionalMovie P A I B movie M kind bottom top length gap countBound maxWidth expansion a K}
  {W : ScheduledMovieRealization S} {pad coarse capWidth : ℕ} {radius space : ℤ}
  {X : UpperCapCollars W pad coarse capWidth radius space} {Rcap : UpperCapRecodingWindow S}
  {regularGuard : ι → HalfOpenLatticeBox 3} {lookWidth lookReach : ℕ}
  {Y : UpperCapLookahead X Rcap regularGuard lookWidth lookReach}
  {scale aperture arrayBound portBound : ℕ} {guard : ℤ}
  {O : κ → HalfOpenLatticeBox 3} {obstacles : Finset κ}
  {rows cols width depth side margin arrayGap machineGap n : ℕ}
  {row : Fin n → Fin rows} {col : Fin n → Fin cols}
  (Z : UpperCapMachineOutput Y scale aperture arrayBound portBound guard
    O obstacles rows cols width depth side margin arrayGap machineGap n row col)

/-- Both kinds of current native columns were already covered when the actual
bank was allocated, even though the cap sources may pass through the machine room. -/
theorem standalone_nativeRegistry_in_bank (machine : HalfOpenLatticeBox 3)
    (hNest : ∀ p ∈ I, (B p).IsNestedIn A)
    (hHeld : ∀ p ∈ Z.array.carriers, (arrayFootprint movie (Z.array.atom p) scale).IsNestedIn machine) :
    let U := Z.array.waitingDual M
    let keys := S.finalPhysicalKeys.disjSum U.carriers
    let native := Sum.elim (fun p => projectedLatticeBox (B p) movie) (fun p => arrayFootprint movie (U.atom p) scale)
    ∀ p ∈ keys, ∃ q ∈ bankObstacleKeys I, (native p).IsNestedIn (W.bankObstacle machine q) := by
  intro U keys native p hp
  rcases p with p | p
  · obtain ⟨hp', hRun, _⟩ := Finset.mem_filter.mp (Finset.inl_mem_disjSum.mp hp)
    refine ⟨Sum.inl p, Finset.inl_mem_disjSum.mpr hp', ?_⟩
    change (projectedLatticeBox (B p) movie).IsNestedIn (projectedLatticeBox (W.physicalBox p) movie)
    rw [W.physicalBox_eq_native p hRun]
    intro j
    exact ⟨le_rfl, (hNest p hp' (movie.succAbove j)).2.1, le_rfl⟩
  · exact ⟨Sum.inr (), Finset.inr_mem_disjSum.mpr (Finset.mem_singleton_self ()),
      hHeld p (Finset.inr_mem_disjSum.mp hp)⟩

/-- Assign each genuine cap source its preselected fine address. The collar
uses the native registry covered by the original fixed allocation. -/
theorem exists_standaloneParking_on_actualBank
    {τ : Type} (machine : HalfOpenLatticeBox 3) {mesh : ℕ+} {phase : Site 3}
    {wide bankSide bankGap bankMargin : ℕ} {bankKeys : Finset τ}
    (outerBank : PreselectedTransverseLanes mesh phase (projectedLatticeBox A movie) (Finset.univ : Finset Unit)
      (bankObstacleKeys I) (W.bankObstacle machine) wide bankGap bankMargin)
    (fineBank : PreselectedTransverseLanes mesh phase (projectedLatticeBox A movie) bankKeys
      (bankObstacleKeys I) (W.bankObstacle machine) bankSide bankGap bankMargin)
    (hNested : ∀ p : τ × Fin 3, (fineBank.box p).IsNestedIn (outerBank.box ((), p.2)))
    (key : Fin Z.ports.count ↪ τ) (hKey : ∀ p, key p ∈ bankKeys) (slack : ℕ)
    (hRoom : aperture + (M : ℕ) + (M : ℕ) + 2 * slack ≤ bankSide) (hSlack : bankGap ≤ slack)
    (hPeriodPad : (M : ℕ) ≤ pad) (hGuard : 0 ≤ guard)
    (hNest : ∀ p ∈ I, (B p).IsNestedIn A)
    (hHeld : ∀ p ∈ Z.array.carriers, (arrayFootprint movie (Z.array.atom p) scale).IsNestedIn machine)
    (hClear : ∀ p j, (Z.ports.footprint p).SeparatedBy (outerBank.box ((), j)) 0) :
    let U := Z.array.waitingDual M
    let nativeKeys := S.finalPhysicalKeys.disjSum U.carriers
    let native := Sum.elim (fun p => projectedLatticeBox (B p) movie) (fun p => arrayFootprint movie (U.atom p) scale)
    let srcs := (Finset.univ : Finset (Fin Z.ports.count))
    let pulled := fineBank.pullbackKeys srcs key (fun p _ => hKey p)
    ∃ F : FixedRunParking M movie (projectedLatticeBox A movie) srcs Z.ports.orientedParkingClip
      nativeKeys native bankGap bankMargin,
    (∀ p, F.shift p = pulled.sourceShift slack Z.ports.orientedParkingClip p) ∧
    (∀ p, (F.parked p).footprint.IsNestedIn (fineBank.box (key p, (Z.ports.orientedParkingClip p).normal))) ∧
    (∀ p, (F.parked p).footprint.SeparatedBy machine (bankGap : ℤ)) := by
  intro U nativeKeys native srcs pulled
  let source := Z.ports.orientedParkingClip
  let width := aperture + (M : ℕ)
  have hP : 0 < pad := M.pos.trans_le hPeriodPad
  have hN := (Z.oriented_parking_geometry 0 0 width 0 0 0 (Nat.zero_le _) (Nat.zero_le _) le_rfl (Nat.zero_le _)
    (by simpa only [Nat.zero_add] using hPeriodPad) (Nat.zero_le _) hGuard hGuard hP).1
  have hW (p : Fin Z.ports.count) (_ : p ∈ srcs) (j : Fin 3) (hj : j ≠ (source p).normal) :
      (source p).footprint.upper j - (source p).footprint.lower j ≤ (width : ℤ) :=
    (Z.ports.orientedParkingClip_transverse p j hj).2
  have hPos (p : Fin Z.ports.count) (_ : p ∈ srcs) (j : Fin 3) :
      (source p).footprint.lower j < (source p).footprint.upper j := by
    apply lt_of_sub_pos
    by_cases hj : j = (source p).normal
    · subst j
      exact (Int.ofNat_lt.mpr M.pos).trans_le (Z.ports.orientedParkingClip_normal_lower p)
    · exact (Z.ports.orientedParkingClip_transverse p j hj).1
  have hSourceFine (p q : Fin Z.ports.count) (_ : p ∈ srcs) (_ : q ∈ srcs) :
      Disjoint (pulled.box (p, (source p).normal)).finsetCells (source q).footprint.finsetCells := by
    have h := outerBank.clearFine_of_clearCompartments fineBank hNested (hClear q) (key p, (source p).normal)
    exact h.symm.disjoint_finsetCells le_rfl
  let F0 := pulled.toParking_of_disjoint_sources slack width source hRoom hSlack (fun p _ => hN p) hW hPos
    (fun p hp q hq => hSourceFine p q hp hq)
  let F := F0.withNestedRegistry nativeKeys native (Z.standalone_nativeRegistry_in_bank machine hNest hHeld)
  refine ⟨F, fun _ => rfl, ?_, ?_⟩
  · intro p
    exact (pulled.sourceShift_geometry slack width source hRoom (fun p _ => hN p) hW p (Finset.mem_univ _)).1
  · intro p
    exact F0.clears_obstacles p (Finset.mem_univ _) (Sum.inr ())
      (Finset.inr_mem_disjSum.mpr (Finset.mem_singleton_self ()))

theorem standalone_originalParkingRegistry
    {ζ : Type} {events gridSide gridWidth gridDepth gridMargin gridOuter gridGap : ℕ}
    (J : Finset ζ) (O' : ζ → HalfOpenLatticeBox 3)
    (G : SharedMovieEndpointGrid M events (projectedLatticeBox A movie) J O'
      gridSide gridWidth gridDepth gridMargin gridOuter gridGap)
    (hGap : S.finalOutsideCut < A.upper movie - (top : ℤ)) (hTop : 0 < top)
    (hM : ∀ T ∈ P, ∀ j, (T j : ℕ) ∣ (M : ℕ))
    (g0 B0 Gclose minimum bound count nativeGuard sourceGap : ℕ)
    (hG0 : 0 < g0)
    (hGeom : ∀ p ∈ I, DirectionalHoleAdmissible A (B p) movie M g0 B0 Gclose (kind p))
    (hSep : (I : Set ι).Pairwise fun p q => (B p).SeparatedBy (B q) (Gclose : ℤ))
    (hMin : minimum ≤ g0) (hScale : minimum ≤ scale)
    (hBound : max B0 (scale * (M : ℕ)) ≤ bound)
    (hNativeG : nativeGuard ≤ Gclose) (hNativeOuter : nativeGuard ≤ gridOuter)
    (hNativeCount : I.card + Z.array.carriers.card ≤ count)
    (hPhys : ∀ p ∈ I, ∃ q ∈ J, O' q = projectedLatticeBox (B p) movie)
    (hHeld : ∀ p ∈ Z.array.carriers, (arrayFootprint movie (Z.array.atom p) scale).IsNestedIn G.machine)
    (hHeldPair : (Z.array.carriers : Set (ArrayCarrier P)).Pairwise fun p q =>
      (arrayFootprint movie (Z.array.atom p) scale).SeparatedBy (arrayFootprint movie (Z.array.atom q) scale) (nativeGuard : ℤ))
    (hSourceHeld : ∀ p q, q ∈ Z.array.carriers →
      (Z.ports.footprint p).SeparatedBy (arrayFootprint movie (Z.array.atom q) scale) space)
    (hSourceGap : (sourceGap : ℤ) ≤ space) (hMachineGuard : nativeGuard ≤ gridGap) :
    let U := Z.array.waitingDual M
    let base := projectedLatticeBox A movie
    let Pk := S.finalPhysicalKeys
    let keys := Pk.disjSum U.carriers
    let box := Sum.elim (fun p => projectedLatticeBox (B p) movie) (fun p => arrayFootprint movie (U.atom p) scale)
    keys.card ≤ count ∧
    (∀ p ∈ keys, (box p).IsNestedIn base) ∧
    (∀ p ∈ keys, ∀ j, (minimum : ℤ) ≤ (box p).upper j - (box p).lower j ∧
      (box p).upper j - (box p).lower j ≤ (bound : ℤ)) ∧
    (∀ p ∈ keys, ∀ j, ((box p).lower j = base.lower j ∨ (nativeGuard : ℤ) ≤ (box p).lower j - base.lower j) ∧
      ((box p).upper j = base.upper j ∨ (nativeGuard : ℤ) ≤ base.upper j - (box p).upper j)) ∧
    ((keys : Set (ι ⊕ ArrayCarrier P)).Pairwise fun p q => (box p).SeparatedBy (box q) (nativeGuard : ℤ)) ∧
    (∀ p q, q ∈ keys → (Z.ports.orientedParkingClip p).footprint.SeparatedBy (box q) (sourceGap : ℤ)) ∧
    (keys.biUnion fun p => (box p).finsetCells) = S.finalPhysicalBase ∪ U.footprintSupport ∧
    Disjoint S.finalPhysicalBase U.footprintSupport ∧
    finiteRegionCharge (deleteAxisPalette P movie) (base.finsetCells \ (S.finalPhysicalBase ∪ U.footprintSupport)) = 0 := by
  intro U base Pk keys box
  have hKey (p : ι) (hp : p ∈ Pk) :
      p ∈ I ∧ (kind p).isBaseRun = false ∧ (B p).upper movie = A.upper movie := Finset.mem_filter.mp hp
  have hOldSize (p : ι) (hp : p ∈ Pk) (j : Fin 3) :
      (minimum : ℤ) ≤ (projectedLatticeBox (B p) movie).upper j - (projectedLatticeBox (B p) movie).lower j ∧
      (projectedLatticeBox (B p) movie).upper j - (projectedLatticeBox (B p) movie).lower j ≤ (bound : ℤ) := by
    have h := hGeom p (hKey p hp).1
    exact ⟨(Int.ofNat_le.mpr hMin).trans (h.minimum_width (movie.succAbove j)),
      (h.projected_width_bound (hKey p hp).2.1 j).trans (Int.ofNat_le.mpr ((le_max_left _ _).trans hBound))⟩
  have hOldNest (p : ι) (hp : p ∈ Pk) : (projectedLatticeBox (B p) movie).IsNestedIn base :=
    fun j => (hGeom p (hKey p hp).1).nested (movie.succAbove j)
  have hOldWall (p : ι) (hp : p ∈ Pk) (j : Fin 3) :
      ((projectedLatticeBox (B p) movie).lower j = base.lower j ∨
        (nativeGuard : ℤ) ≤ (projectedLatticeBox (B p) movie).lower j - base.lower j) ∧
      ((projectedLatticeBox (B p) movie).upper j = base.upper j ∨
        (nativeGuard : ℤ) ≤ base.upper j - (projectedLatticeBox (B p) movie).upper j) := by
    have h := (hGeom p (hKey p hp).1).boundary_gaps (movie.succAbove j)
    rw [(kind p).base_gap_of_not_run (hKey p hp).2.1 g0 Gclose j] at h
    exact ⟨h.1.imp_right ((Int.ofNat_le.mpr hNativeG).trans ·), h.2.imp_right ((Int.ofNat_le.mpr hNativeG).trans ·)⟩
  have hOldPair : (Pk : Set ι).Pairwise fun p q => (projectedLatticeBox (B p) movie).SeparatedBy
      (projectedLatticeBox (B q) movie) (nativeGuard : ℤ) := by
    intro p hp q hq hn
    obtain ⟨j, hj⟩ := (hSep (hKey p hp).1 (hKey q hq).1 hn).lower_gap (Int.ofNat_le.mpr hNativeG)
    have hP := (hGeom p (hKey p hp).1).minimum_width movie
    have hQ := (hGeom q (hKey q hq).1).minimum_width movie
    obtain rfl | ⟨j, rfl⟩ := Fin.eq_self_or_eq_succAbove movie j
    · have hpu := (hKey p hp).2.2
      have hqu := (hKey q hq).2.2
      have gPos : (0 : ℤ) < g0 := Int.ofNat_lt.mpr hG0
      have hGNonneg := Int.natCast_nonneg nativeGuard
      rcases hj with hj | hj <;> omega
    · exact ⟨j, hj⟩
  have hRoomWall (j : Fin 3) : base.lower j + (nativeGuard : ℤ) ≤ G.machine.lower j ∧
      G.machine.upper j + (nativeGuard : ℤ) ≤ base.upper j := by
    have hg := (Int.ofNat_le.mpr hNativeOuter : (nativeGuard : ℤ) ≤ gridOuter)
    have h := G.wall j
    change base.lower j + (gridOuter : ℤ) ≤ G.machine.lower j ∧
      G.machine.upper j + (gridOuter : ℤ) ≤ base.upper j at h
    exact ⟨by have := h.1; omega, by have := h.2; omega⟩
  have hOldRoom (p : ι) (hp : p ∈ Pk) :
      G.machine.SeparatedBy (projectedLatticeBox (B p) movie) (nativeGuard : ℤ) := by
    obtain ⟨q, hq, he⟩ := hPhys p (hKey p hp).1
    exact he ▸ (G.originalAvoid q hq).lower_gap (Int.ofNat_le.mpr hMachineGuard)
  have hKeyCount : Pk.card + U.carriers.card ≤ count := by
    exact (Nat.add_le_add_right (Finset.card_le_card (Finset.filter_subset _ _)) _).trans hNativeCount
  obtain ⟨hK, hRead, hNest, hWidth, hWalls, hPair, finishCharge⟩ :=
    U.nativeColumns_with_unchangedPhysical M hM base G.machine Pk (fun p => projectedLatticeBox (B p) movie)
      minimum bound count nativeGuard hScale ((le_max_right _ _).trans hBound) (Int.natCast_nonneg _)
      hKeyCount G.nested hRoomWall hHeld hHeldPair hOldNest hOldSize hOldWall hOldPair hOldRoom
  let face := A.upper movie - (top : ℤ)
  let allTop := Y.owners.biUnion (fun p => (Y.footprint p).finsetCells)
  have hExact : extrudedRegion movie face top allTop = W.wrappedPhysical ∩ extrudedRegion movie face top base.finsetCells :=
    Y.exact_clip
  have hWhole := W.finalPhysical_reserve_exact (fun p hp => (hGeom p hp).nested) hGap
  have hFinal : S.finalOutsideCut + ((S.finalOutsideWidth + top : ℕ) : ℤ) = A.upper movie := by
    rw [Nat.cast_add, S.finalOutsideWidth_cast]
    ring
  have hActual : allTop = S.finalPhysicalBase := by
    ext u
    let v : Site 4 := movie.insertNth face u
    have hv : v movie = face := Fin.insertNth_apply_same _ _ _
    have hProj : movie.removeNth v = u := Fin.removeNth_insertNth _ _ _
    have hTop' : face < A.upper movie := by
      have h := Int.natCast_pos.mpr hTop
      dsimp only [face]
      omega
    have hBase (h : v ∈ W.wrappedPhysical ∩ extrudedRegion movie face top base.finsetCells) :
        v ∈ extrudedRegion movie S.finalOutsideCut (S.finalOutsideWidth + top) S.finalPhysicalBase := by
      rw [hWhole]
      refine Finset.mem_inter.mpr ⟨(Finset.mem_inter.mp h).1, (mem_extrudedRegion _ _ _ _ _).mpr ?_⟩
      rw [hv, hFinal]
      exact ⟨hGap.le, hTop', ((mem_extrudedRegion _ _ _ _ _).mp (Finset.mem_inter.mp h).2).2.2⟩
    constructor
    · intro hu
      have hv' : v ∈ extrudedRegion movie face top allTop := (mem_extrudedRegion _ _ _ _ _).mpr
        ⟨by simpa only [hv] using (le_rfl : face ≤ face), by rw [hv]; exact lt_add_of_pos_right _ (Int.natCast_pos.mpr hTop),
          by rw [hProj]; exact hu⟩
      have hh := hBase (hExact ▸ hv')
      have hv'' := ((mem_extrudedRegion _ _ _ _ _).mp hh).2.2
      simpa only [hProj] using hv''
    · intro hu
      have hv' : v ∈ extrudedRegion movie S.finalOutsideCut (S.finalOutsideWidth + top) S.finalPhysicalBase :=
        (mem_extrudedRegion _ _ _ _ _).mpr ⟨by rw [hv]; exact hGap.le,
          by rw [hv, hFinal]; exact hTop', by rw [hProj]; exact hu⟩
      rw [hWhole] at hv'
      have hv'' : v ∈ W.wrappedPhysical ∩ extrudedRegion movie face top base.finsetCells := by
        refine Finset.mem_inter.mpr ⟨(Finset.mem_inter.mp hv').1, (mem_extrudedRegion _ _ _ _ _).mpr ?_⟩
        exact ⟨by simpa only [hv] using (le_rfl : face ≤ face), by rw [hv]; exact lt_add_of_pos_right _ (Int.natCast_pos.mpr hTop),
          ((mem_extrudedRegion _ _ _ _ _).mp (Finset.mem_inter.mp hv').2).2.2⟩
      have hh := ((mem_extrudedRegion movie face top allTop v).mp (hExact.symm ▸ hv'')).2.2
      simpa only [hProj] using hh
  have hPhysicalCharge : finiteRegionCharge (deleteAxisPalette P movie) (base.finsetCells \ S.finalPhysicalBase) = 0 := by
    rw [← hActual]
    exact Y.neutral
  have hCharge := finishCharge hPhysicalCharge
  have hSource (p : Fin Z.ports.count) (q : ι ⊕ ArrayCarrier P) (hq : q ∈ keys) :
      (Z.ports.orientedParkingClip p).footprint.SeparatedBy (box q) (sourceGap : ℤ) := by
    rcases q with q | q
    · have hq' := hKey q (Finset.inl_mem_disjSum.mp hq)
      have hCap : q ∈ physicalCapInventory I A B movie true :=
        (mem_physicalCapInventory I A B movie true q).mpr ⟨hq'.1, hq'.2.2⟩
      have hOwner : (Sum.inl q : ι ⊕ ι) ∈ W.upperCapOwners :=
        Finset.inl_mem_disjSum.mpr (Finset.mem_filter.mpr ⟨hCap, hq'.2.1⟩)
      have h := (Z.active_clear p (Sum.inl q) hOwner).lower_gap hSourceGap
      simpa only [Sum.elim_inl, id_eq, W.physicalBox_eq_native q hq'.2.1] using h
    · have hq' : q ∈ Z.array.carriers := Finset.inr_mem_disjSum.mp hq
      exact (hSourceHeld p q hq').lower_gap hSourceGap
  have hDis : Disjoint S.finalPhysicalBase U.footprintSupport := by
    apply Finset.disjoint_left.mpr
    intro u hu hv
    obtain ⟨p, hp, hx⟩ := Finset.mem_biUnion.mp hu
    obtain ⟨q, hq, hy⟩ := Finset.mem_biUnion.mp hv
    have hg : (box (Sum.inl p)).SeparatedBy (box (Sum.inr q)) (nativeGuard : ℤ) :=
      hPair (Finset.inl_mem_disjSum.mpr hp) (Finset.inr_mem_disjSum.mpr hq) (by simp)
    exact Finset.disjoint_left.mp (hg.disjoint_finsetCells (Int.natCast_nonneg _)) hx hy
  exact ⟨hK, hNest, hWidth, hWalls, hPair, hSource, hRead, hDis, hCharge⟩

end ContinuousRectangleTilings.ScheduledMovieRealization.UpperCapMachineOutput

