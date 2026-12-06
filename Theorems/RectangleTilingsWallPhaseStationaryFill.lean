import Theorems.RectangleTilingsPositiveStationaryAtlas
import Theorems.RectangleTilingsWallPhaseStationaryEnclosure
import Theorems.RectangleTilingsForeignPaddingSeparation
import Theorems.RectangleTilingsRunReserveNeutrality
import Theorems.RectangleTilingsProtectedPuncturePartition
import Theorems.RectangleTilingsMachineStationaryExterior

/-! Restore neutral temporary walls and hold the original parked lanes. -/

set_option autoImplicit false
set_option maxHeartbeats 4800000
noncomputable section

namespace ContinuousRectangleTilings

open scoped Classical

/-- Original stationary neutral rods and the machine room can share
one asymmetric wall-phase atlas. All resulting collars are restored
positively, and the original bounded-hole coordinates stay unchanged. -/
theorem TwoAxisCondition.exists_positiveWallPhaseStationaryFill_three_periodBound
    {Q : Finset (Box 3)} (hQ : TwoAxisCondition Q) :
    ∃ D : ℕ, 0 < D ∧
    ∀ (M : ℕ+) (_hM : ∀ R ∈ Q, ∀ j, (R j : ℕ) ∣ (M : ℕ)), D ≤ (M : ℕ) →
    ∃ minimum : ℕ, 0 < minimum ∧ minimum ≤ (M : ℕ) ∧
    ∀ longCount oldCount oldBound : ℕ,
    ∃ fat clearance : ℕ, 0 < fat ∧ 0 < clearance ∧
    ∀ {V ι : Type} [Fintype V] (B : HalfOpenLatticeBox 3) (raw : V → HalfOpenLatticeBox 3)
      (I : Finset ι) (old : ι → HalfOpenLatticeBox 3) (_phase : Site 3) (mesh reach bound : ℕ),
    let grow := max (4 * mesh) (reach + 2 * mesh)
    let physical := I.biUnion fun p => (old p).finsetCells
    let lanes := Finset.univ.biUnion fun q => (raw q).finsetCells
    Fintype.card V ≤ longCount → I.card ≤ oldCount →
    max minimum (max fat clearance) ≤ mesh → (M : ℕ) ∣ mesh → bound + minimum ≤ reach →
    fat ≤ reach → 2 * fat + (M : ℕ) ≤ mesh →
    (∀ j, 2 * (reach : ℤ) + 4 * (mesh : ℤ) + (fat : ℤ) ≤ B.upper j - B.lower j) →
    (∀ j, (oldBound : ℤ) + 8 * (mesh : ℤ) < B.upper j - B.lower j) →
    (∀ p, (raw p).IsNestedIn B) →
    (∀ p j, (minimum : ℤ) ≤ (raw p).upper j - (raw p).lower j) →
    (∀ p j, ((raw p).lower j = B.lower j ∨ (minimum : ℤ) ≤ (raw p).lower j - B.lower j) ∧
      ((raw p).upper j = B.upper j ∨ (minimum : ℤ) ≤ B.upper j - (raw p).upper j)) →
    (∀ p, ∃ own helper : Fin 3, helper ≠ own ∧
      (∀ j ≠ own, (raw p).upper j - (raw p).lower j ≤ (bound : ℤ)) ∧
      ((raw p).lower helper = B.lower helper ∨ 4 * (mesh : ℤ) ≤ (raw p).lower helper - B.lower helper) ∧
      ((raw p).upper helper = B.upper helper ∨ 4 * (mesh : ℤ) ≤ B.upper helper - (raw p).upper helper)) →
    (∀ j, (bound : ℤ) + 2 * (grow : ℤ) < B.upper j - B.lower j) →
    (Pairwise fun p q => (raw p).SeparatedBy (raw q) (2 * (grow : ℤ) + 1)) →
    (∀ p, finiteRegionCharge Q (raw p).finsetCells = 0) →
    (∀ p ∈ I, (old p).IsNestedIn B) →
    (∀ p ∈ I, ∀ j, (minimum : ℤ) ≤ (old p).upper j - (old p).lower j ∧
      (old p).upper j - (old p).lower j ≤ (oldBound : ℤ)) →
    (∀ p ∈ I, ∀ j, ((old p).lower j = B.lower j ∨ (clearance : ℤ) ≤ (old p).lower j - B.lower j) ∧
      ((old p).upper j = B.upper j ∨ (clearance : ℤ) ≤ B.upper j - (old p).upper j)) →
    ((I : Set ι).Pairwise fun p q => (old p).SeparatedBy (old q) (8 * (mesh : ℤ) + 1)) →
    (∀ p ∈ I, ∀ q, (old p).SeparatedBy (raw q) (4 * (mesh : ℤ) + (grow : ℤ) + 1)) →
    finiteRegionCharge Q (B.finsetCells \ physical) = 0 →
    FiniteRegionTiling Q (B.finsetCells \ (physical ∪ lanes)) := by
  obtain ⟨D, hD, atlas⟩ := hQ.exists_positiveStationaryAtlas_three_periodBound
  obtain ⟨threshold, hThreshold, build⟩ := hQ.exists_wallPhaseStationaryEnclosure_three
  let periodThreshold := max D threshold
  refine ⟨periodThreshold, hD.trans_le (le_max_left _ _), ?_⟩
  intro M hM hPeriodThreshold
  obtain ⟨oldMinimum, _, hOldMinimum, atlas⟩ := atlas M hM ((le_max_left _ _).trans hPeriodThreshold)
  let minimum := max threshold oldMinimum
  have h₀ : threshold ≤ minimum := le_max_left _ _
  have h₁ : oldMinimum ≤ minimum := le_max_right _ _
  refine ⟨minimum, hThreshold.trans_le h₀, max_le ((le_max_right _ _).trans hPeriodThreshold) hOldMinimum,
    fun longCount oldCount oldBound => ?_⟩
  obtain ⟨fat, clearance, hFat, hClear, fill⟩ := atlas longCount oldCount oldBound
  refine ⟨fat, clearance, hFat, hClear, ?_⟩
  intro V ι _ B raw I old phase mesh reach bound grow physical lanes hN hCount hMesh hMeshM
    hReach hReachFat hCapacity hWallWide hWide hRawNest hRawSize hRawWall hAxes hRoom hRawPair hRawCharge
    hOldNest hOldSize hOldWall hOldPair hOldClear hZero
  have hMF : max fat clearance ≤ mesh := (le_max_right _ _).trans hMesh
  have hTF : threshold ≤ mesh := h₀.trans ((le_max_left _ _).trans hMesh)
  have hMeshPos := hThreshold.trans_le hTF
  have hFatMesh : fat ≤ mesh := (le_max_left _ _).trans hMF
  obtain ⟨A⟩ := exists_wallPhaseAtlas B phase mesh M fat reach hMeshPos M.pos hCapacity hReachFat hWallWide
  have select (p : V) : ∃ E, (raw p).IsNestedIn E ∧ E.IsNestedIn B ∧
      ProjectedRodExterior.NonspanningTwo B E ∧
      (∀ j, A.Cut j (E.lower j) ∧ A.Cut j (E.upper j)) ∧
      (∀ j, (raw p).lower j - E.lower j ≤ (grow : ℤ) ∧ E.upper j - (raw p).upper j ≤ (grow : ℤ)) ∧
      FiniteRegionTiling Q (E.finsetCells \ (raw p).finsetCells) := by
    obtain ⟨own, helper, hOther, hShort, hLow, hHigh⟩ := hAxes p
    obtain ⟨E, hIn, hOut, hSpan, hCut, hStep, _, ht⟩ :=
      build A hM (raw p) bound own helper hOther hTF hFatMesh hMeshM
        ((Nat.add_le_add_left h₀ bound).trans hReach) (hRawNest p)
        (fun j => (Int.ofNat_le.mpr h₀).trans (hRawSize p j))
        (fun j => ((hRawWall p j).1).imp_right ((Int.ofNat_le.mpr h₀).trans ·))
        (fun j => ((hRawWall p j).2).imp_right ((Int.ofNat_le.mpr h₀).trans ·))
        hShort (fun j _ => hRoom j) hLow hHigh (hRawCharge p)
    exact ⟨E, hIn, hOut, hSpan, hCut, hStep, ht⟩
  choose E hIn hOut hSpan hCuts hStep hTile using select
  have hPos (p : V) (j : Fin 3) : (E p).lower j < (E p).upper j := by
    have h := (hIn p) j
    have hp := (Int.natCast_pos.mpr (hThreshold.trans_le h₀)).trans_le (hRawSize p j)
    omega
  have hPair : Pairwise fun p q => (E p).SeparatedBy (E q) 1 := by
    intro p q hne
    have hs : (raw p).SeparatedBy (raw q) ((1 : ℤ) + grow + grow) := by
      rw [show (1 : ℤ) + grow + grow = 2 * (grow : ℤ) + 1 by omega]
      exact hRawPair hne
    exact HalfOpenLatticeBox.SeparatedBy.of_bounded_expansions hs (hStep p) (hStep q)
  have hAway (p : ι) (hp : p ∈ I) (q : V) : (old p).SeparatedBy (E q) (4 * (mesh : ℤ) + 1) := by
    obtain ⟨j, h | h⟩ := hOldClear p hp q
    · exact ⟨j, Or.inl (by have h' := (hStep q j).1; omega)⟩
    · exact ⟨j, Or.inr (by have h' := (hStep q j).2; omega)⟩
  have hES (p : V) : (E p).finsetCells ⊆ B.finsetCells \ physical := by
    intro u hu
    refine Finset.mem_sdiff.mpr ⟨(hOut p).finsetCells_subset hu, ?_⟩
    intro hv
    obtain ⟨q, hq, hv⟩ := Finset.mem_biUnion.mp hv
    have h := (hAway q hq p).disjoint_finsetCells (by have := Int.natCast_nonneg mesh; omega)
    exact Finset.disjoint_left.mp h hv hu
  have hEPair : (↑(Finset.univ : Finset V) : Set V).PairwiseDisjoint (fun p => (E p).finsetCells) :=
    fun _ _ _ _ hn => (hPair hn).disjoint_finsetCells (by norm_num)
  have hEZero (p : V) : finiteRegionCharge Q (E p).finsetCells = 0 := by
    have he := (hTile p).charge_eq_zero
    rw [finiteRegionCharge_sdiff_of_subset _ _ _ (hIn p).finsetCells_subset, hRawCharge p, sub_zero] at he
    exact he
  let omitted := Finset.univ.biUnion fun p => (E p).finsetCells
  have hNewZero : finiteRegionCharge Q (B.finsetCells \ (omitted ∪ physical)) = 0 := by
    have he : B.finsetCells \ (omitted ∪ physical) = (B.finsetCells \ physical) \ omitted := by
      ext u
      simp only [Finset.mem_sdiff, Finset.mem_union]
      tauto
    rw [he]
    exact (finiteRegionCharge_sdiff_neutral_reserves _ Finset.univ (fun p => (E p).finsetCells)
      (fun p _ => hES p) hEPair (fun p _ => hEZero p)).trans hZero
  have hFill := fill B E I old phase mesh hN hCount hMF hWide (StationaryAtlasCuts.of_wall_phases A hFatMesh hCuts)
    hOut hPos hSpan hPair hOldNest
    (fun p hp j => ⟨(Int.ofNat_le.mpr h₁).trans (hOldSize p hp j).1, (hOldSize p hp j).2⟩)
    hOldWall hOldPair hAway hNewZero
  rw [show omitted ∪ physical = physical ∪ omitted by exact Finset.union_comm _ _] at hFill
  have hShell := FiniteRegionTiling.biUnion Finset.univ (fun p => (E p).finsetCells \ (raw p).finsetCells)
    (fun p hp q hq hn => (hEPair hp hq hn).mono Finset.sdiff_subset Finset.sdiff_subset)
    (fun p _ => hTile p)
  have hBoth := hFill.union hShell (protected_enclosure_parts_disjoint B.finsetCells physical Finset.univ
    (fun p => (E p).finsetCells) (fun p => (raw p).finsetCells))
  rwa [protected_enclosure_partition B.finsetCells physical Finset.univ (fun p => (E p).finsetCells)
    (fun p => (raw p).finsetCells) (fun p _ => hES p) (fun p _ => (hIn p).finsetCells_subset) hEPair] at hBoth

theorem TwoAxisCondition.exists_positiveWallPhaseStationaryFill_three
    {Q : Finset (Box 3)} (hQ : TwoAxisCondition Q) :
    ∃ D : ℕ, 0 < D ∧
    ∀ (M : ℕ+) (_hM : ∀ R ∈ Q, ∀ j, (R j : ℕ) ∣ (M : ℕ)), D ≤ (M : ℕ) →
    ∃ minimum : ℕ, 0 < minimum ∧
    ∀ longCount oldCount oldBound : ℕ,
    ∃ fat clearance : ℕ, 0 < fat ∧ 0 < clearance ∧
    ∀ {V ι : Type} [Fintype V] (B : HalfOpenLatticeBox 3) (raw : V → HalfOpenLatticeBox 3)
      (I : Finset ι) (old : ι → HalfOpenLatticeBox 3) (_phase : Site 3) (mesh reach bound : ℕ),
    let grow := max (4 * mesh) (reach + 2 * mesh)
    let physical := I.biUnion fun p => (old p).finsetCells
    let lanes := Finset.univ.biUnion fun q => (raw q).finsetCells
    Fintype.card V ≤ longCount → I.card ≤ oldCount →
    max minimum (max fat clearance) ≤ mesh → (M : ℕ) ∣ mesh → bound + minimum ≤ reach →
    fat ≤ reach → 2 * fat + (M : ℕ) ≤ mesh →
    (∀ j, 2 * (reach : ℤ) + 4 * (mesh : ℤ) + (fat : ℤ) ≤ B.upper j - B.lower j) →
    (∀ j, (oldBound : ℤ) + 8 * (mesh : ℤ) < B.upper j - B.lower j) →
    (∀ p, (raw p).IsNestedIn B) →
    (∀ p j, (minimum : ℤ) ≤ (raw p).upper j - (raw p).lower j) →
    (∀ p j, ((raw p).lower j = B.lower j ∨ (minimum : ℤ) ≤ (raw p).lower j - B.lower j) ∧
      ((raw p).upper j = B.upper j ∨ (minimum : ℤ) ≤ B.upper j - (raw p).upper j)) →
    (∀ p, ∃ own helper : Fin 3, helper ≠ own ∧
      (∀ j ≠ own, (raw p).upper j - (raw p).lower j ≤ (bound : ℤ)) ∧
      ((raw p).lower helper = B.lower helper ∨ 4 * (mesh : ℤ) ≤ (raw p).lower helper - B.lower helper) ∧
      ((raw p).upper helper = B.upper helper ∨ 4 * (mesh : ℤ) ≤ B.upper helper - (raw p).upper helper)) →
    (∀ j, (bound : ℤ) + 2 * (grow : ℤ) < B.upper j - B.lower j) →
    (Pairwise fun p q => (raw p).SeparatedBy (raw q) (2 * (grow : ℤ) + 1)) →
    (∀ p, finiteRegionCharge Q (raw p).finsetCells = 0) →
    (∀ p ∈ I, (old p).IsNestedIn B) →
    (∀ p ∈ I, ∀ j, (minimum : ℤ) ≤ (old p).upper j - (old p).lower j ∧
      (old p).upper j - (old p).lower j ≤ (oldBound : ℤ)) →
    (∀ p ∈ I, ∀ j, ((old p).lower j = B.lower j ∨ (clearance : ℤ) ≤ (old p).lower j - B.lower j) ∧
      ((old p).upper j = B.upper j ∨ (clearance : ℤ) ≤ B.upper j - (old p).upper j)) →
    ((I : Set ι).Pairwise fun p q => (old p).SeparatedBy (old q) (8 * (mesh : ℤ) + 1)) →
    (∀ p ∈ I, ∀ q, (old p).SeparatedBy (raw q) (4 * (mesh : ℤ) + (grow : ℤ) + 1)) →
    finiteRegionCharge Q (B.finsetCells \ physical) = 0 →
    FiniteRegionTiling Q (B.finsetCells \ (physical ∪ lanes)) :=
  (hQ.exists_positiveWallPhaseStationaryFill_three_periodBound).imp fun _ h =>
    And.intro h.1 (fun M hM hDM =>
      (h.2 M hM hDM).imp fun _ hm => And.intro hm.1 hm.2.2)

namespace ProjectedArray.PositiveArrayStage

/-- Use the same literal projected complement at either end of a periodic
machine. The actual machine outputs and array carriers are unchanged. -/
theorem extend_to_projectedExterior {P : Finset (Box 4)} {movie : Fin 4} {scale : ℕ}
    {base room physical : Finset (Site 3)} {A B : ArrayBoundary P movie scale}
    {channels : Finset (Site 4)} {start : ℤ} {height : ℕ}
    (S : PositiveArrayStage room A B channels start height)
    (hRoom : room ⊆ base) (hOld : physical ⊆ base \ room)
    (hPer : ∀ T ∈ P, (T movie : ℕ) ∣ height)
    (hFill : FiniteRegionTiling (deleteAxisPalette P movie) (base \ (physical ∪ room))) :
    PositiveArrayStage base A B (channels ∪ extrudedRegion movie start height physical) start height := by
  apply S.extend_to_exterior hRoom
  · intro x hx
    obtain ⟨hl, hu, hp⟩ := (mem_extrudedRegion _ _ _ _ _).mp hx
    exact (mem_extrudedRegion _ _ _ _ _).mpr ⟨hl, hu, hOld hp⟩
  · rw [← extrudedRegion_sdiff_set, sdiff_sdiff]
    change FiniteRegionTiling P (extrudedRegion movie start height (base \ (room ∪ physical)))
    rw [Finset.union_comm room physical]
    exact hFill.extruded movie start height hPer

end ProjectedArray.PositiveArrayStage
end ContinuousRectangleTilings
