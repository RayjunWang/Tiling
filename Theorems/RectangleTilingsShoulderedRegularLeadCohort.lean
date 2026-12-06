import Theorems.RectangleTilingsWallReserveRegularLead
import Theorems.RectangleTilingsShoulderedNativeCohort

/-! Route the shouldered positive auxiliary cover through the literal regular comb atlas. -/
set_option autoImplicit false
set_option maxHeartbeats 8500000
set_option maxRecDepth 16000
noncomputable section

namespace ContinuousRectangleTilings

open ProjectedArray

theorem exists_wallProtectedAuxiliaryCover_of_shoulderedRegularLeadCohort_four {P : Finset (Box 4)} (movie : Fin 4)
    (M c d : ℕ+) (width : ℕ) (hWide : 0 < width) (hc : width ≤ c) (hd : width ≤ d) (hcd : Nat.Coprime c d) (hTilePeriod : ∀ R ∈ P, ∀ j, (R j : ℕ) ∣ (M : ℕ)) :
    ∃ D : ℕ, 0 < D ∧ ∀ (period : ℕ+)
      (_hPeriod : ∀ R ∈ auxiliaryBarPalette M c d, ∀ j, (R j : ℕ) ∣ (period : ℕ))
      (_hM : (M : ℕ) ∣ (period : ℕ)), D ≤ (period : ℕ) →
      ∀ reserve : ℕ, (period : ℤ) ∣ (reserve : ℤ) →
      ∃ minimum : ℕ, 0 < minimum ∧
      ∀ a : ℕ, minimum ≤ a → Nat.ModEq (period : ℕ) a 1 →
      ∃ K nativeFat nativeClear : ℕ, 0 < nativeFat ∧ 0 < nativeClear ∧
      ∀ N arrayCount nativeCount : ℕ, ∃ regularFat regularClear : ℕ,
        0 < regularFat ∧ 0 < regularClear ∧
      ∀ gap depth : ℕ, nativeClear ≤ gap → regularClear ≤ gap → a * period + gap ≤ depth →
      ∃ bound : ℕ,
      ∀ W : ℕ, (period : ℕ) ≤ W → (period : ℕ) ∣ W →
      ∀ {κ V E : Type} [Fintype κ] [Fintype V] [Fintype E] {g : ℤ}
        (A : HalfOpenLatticeBox 3) (L : ProtectedNetworkLayout V E g) (root : V)
        (outer lead : κ → HalfOpenLatticeBox 3) (axis : κ → Fin 3)
        (side : κ → Bool) (into : κ → V) (cap : V)
        (input path : κ → Finset (Site 3)) (C : ∀ i, ExteriorFatChart ((nativeFat : ℤ) + 2 * (reserve : ℤ)) (path i))
        (first last : ∀ i, Fin (C i).count)
        (_F : ∀ i, CohortInputBoxChart ((nativeFat : ℤ) + 2 * (reserve : ℤ)) (input i) ((C i).cell (first i)))
        (R S : κ → HalfOpenLatticeBox 3) (front oldGap : ℕ)
        (X : PhysicalCohortArrayPattern P M movie (Finset.univ.biUnion input) (L.roomCore cap) a oldGap front arrayCount),
      let region := L.innerNetwork ∪ Finset.univ.biUnion fun i => (lead i).finsetCells
      let out := L.roomCore cap
      let branch := Finset.univ.biUnion (fun i => input i ∪ path i)
      let paddingGap := max oldGap (regularClear + 2 * reserve + 2 * (period : ℕ) + 1)
      let span := 2 * (a * (period : ℕ) + gap) + 2 * gap + K * (a * (period : ℕ) + period + gap)
      let floor := nativeFat + regularFat + depth + span + 10 * reserve + 3
      let keep := max floor (footprintPackingWidth (M : ℕ) a paddingGap arrayCount)
      let count := 2 * (N + 11 * nativeCount) + 2
      (∀ j, A.lower j + 2 * (reserve : ℤ) < A.upper j) →
      L.arena ⊆ (⟨fun j => A.lower j + (reserve : ℤ) + 1,
        fun j => A.upper j - (reserve : ℤ) - 1⟩ : HalfOpenLatticeBox 3).finsetCells →
      (∀ i j, A.lower j + (reserve : ℤ) < (lead i).lower j ∧ (lead i).lower j ≤ (lead i).upper j ∧
        (lead i).upper j < A.upper j - (reserve : ℤ)) →
      (regularFat : ℤ) + 2 * (reserve : ℤ) ≤ g → (∀ v, Relation.ReflTransGen L.roomAdjacent root v) →
      (∀ i, StraightCorridorShell (outer i) (lead i) (axis i) g) →
      (∀ i, CorridorRoomProfile (outer i) (lead i) (L.room (into i)) (L.roomCore (into i)) (axis i) (side i)) →
      (∀ i, annularArmIndex (axis i) (side i) ∈ L.arms (into i)) →
      (∀ i, Disjoint L.innerNetwork (lead i).finsetCells) →
      (Pairwise fun i j => Disjoint (lead i).finsetCells (lead j).finsetCells) →
      7 * Fintype.card V + Fintype.card E + Fintype.card κ ≤ N →
      Fintype.card κ ≤ nativeCount →
      (∀ i, (C i).count ≤ 7) → (∀ i, Disjoint (input i) (path i)) →
      (Pairwise fun i j => Disjoint (input i ∪ path i) (input j ∪ path j)) →
      (∀ i, input i ∪ path i ⊆ (R i).finsetCells) →
      (∀ i, Disjoint region (R i).finsetCells) → (∀ i j, (R i).lower j < (R i).upper j) →
      (∀ i, ((C i).cell (last i)).IsNestedIn (R i) ∧ (S i).IsNestedIn ((C i).cell (last i))) →
      (∀ i, if side i then (S i).lower (axis i) = (R i).lower (axis i)
        else (S i).upper (axis i) = (R i).upper (axis i)) →
      (∀ i, ((a * period + gap : ℕ) : ℤ) + 2 * (reserve : ℤ) ≤ (S i).upper (axis i) - (S i).lower (axis i)) →
      (∀ i j, j ≠ axis i → 2 * ((a * period + gap : ℕ) : ℤ) + 2 * (gap : ℤ) +
        ((K * (a * period + period + gap) : ℕ) : ℤ) + 2 * (reserve : ℤ) ≤ (S i).upper j - (S i).lower j) →
      (∀ i, (depth : ℤ) + 2 * (reserve : ℤ) ≤ (lead i).upper (axis i) - (lead i).lower (axis i)) →
      (∀ i j, j ≠ axis i → (lead i).lower j ≤ (S i).lower j ∧ (S i).upper j ≤ (lead i).upper j) →
      (∀ i j, j ≠ axis i → (R i).lower j ≤ (lead i).lower j ∧ (lead i).upper j ≤ (R i).upper j) →
      (∀ i, if side i then (lead i).upper (axis i) = (R i).lower (axis i)
        else (lead i).lower (axis i) = (R i).upper (axis i)) →
      (∀ i v, EarlyWallReserve.EligibleBox A ((C i).cell v) reserve) →
      (∀ i v, EarlyWallReserve.EligibleBox A ((_F i).box v) reserve) →
      (∀ i, EarlyWallReserve.EligibleBox A (R i) reserve ∧ EarlyWallReserve.EligibleBox A (S i) reserve) →
      (∀ j, (capRoomTemplateWidth (period : ℕ) keep count (2 * arrayCount * (W - (period : ℕ))) : ℤ)
        ≤ out.upper j - out.lower j) →
      region ∪ branch ⊆ A.finsetCells →
      (∀ Y : PhysicalCohortArrayPattern P M movie (Finset.univ.biUnion input)
          out a paddingGap front arrayCount,
        finiteRegionCharge (auxiliaryBarPalette M c d) ((region \ Y.region) ∪ branch) = 0) →
      ∃ Y : PhysicalCohortArrayPattern P M movie (Finset.univ.biUnion input)
        out a paddingGap front arrayCount,
      let atom (p : Fin Y.count) := arrayFootprint movie (Y.array p) a
      let collars (p : Fin Y.count) := paletteHalo (atom p) W
      let holes := Finset.univ.biUnion fun p => (collars p).finsetCells
      ∃ H : AuxiliaryBasePrimitiveCover M width bound ((region \ holes) ∪ branch),
        (∀ p, (collars p).IsNestedIn out) ∧
        (Pairwise fun p q => Disjoint (collars p).finsetCells (collars q).finsetCells) ∧
        (∀ p, (H.box p).NormalWallMargins A (H.normal p) reserve ∧
          (H.box p).NormalContactWidth A (H.normal p) reserve) := by
  classical
  obtain ⟨D, hD, solve⟩ := exists_wallProtectedAuxiliaryCover_of_shoulderedNativeCohort_four movie M c d width hWide hc hd hcd hTilePeriod
  refine ⟨D, hD, fun period hp hm hdp reserve hDiv => ?_⟩
  obtain ⟨minimum, hMin, solve⟩ := solve period hp hm hdp reserve hDiv
  refine ⟨minimum, hMin, fun a ha hMod => ?_⟩
  obtain ⟨K, nativeFat, nativeClear, hNFat, hNClear, solve⟩ := solve a ha hMod
  refine ⟨K, nativeFat, nativeClear, hNFat, hNClear, fun N arrayCount nativeCount => ?_⟩
  obtain ⟨regularFat, regularClear, hRFat, hRClear, solve⟩ := solve N arrayCount nativeCount
  refine ⟨regularFat, regularClear, hRFat, hRClear, ?_⟩
  intro gap depth hGN hGR hDepth
  obtain ⟨bound, solve⟩ := solve gap depth hGN hGR hDepth
  refine ⟨bound, ?_⟩
  intro W hW hWP κ V E _ _ _ g A L root outer lead axis side into cap input path C first last F R S front oldGap X
    region out branch paddingGap span floor keep count hRoom hArena hLeadIn hFat hConn hShell hProfile hArm hOutside hPair hCount hNative
    hC hDis hBPair hFit hOmit hPos hNest hFace hSD hSW hLD hLT hRC hShared hCCut hFCut hRSCut hSize hActive hZero
  have hr := Int.natCast_nonneg reserve
  have hrf := Int.natCast_pos.mpr hRFat
  have hf : 0 < (regularFat : ℤ) + 2 * (reserve : ℤ) := by omega
  have hg : 0 < g := hf.trans_le hFat
  obtain ⟨chart, hAN, hCell, hLead, hEligible⟩ := L.exists_innerLeadChart_eligible hg root hConn outer lead axis side into
    hShell hProfile hArm hOutside hPair A reserve hArena hLeadIn
  let B := chart.weakenFat hFat
  let box : κ ⊕ Unit → HalfOpenLatticeBox 3 := Sum.elim lead (fun _ => out)
  have hBox : ∀ t, ∃ p, B.cell p = box t := by
    rintro (i | t)
    · exact hLead i
    · exact hCell (L.roomCoreSlot cap)
  choose mark hMark using hBox
  have hRoomIn : out.finsetCells ⊆ L.innerNetwork := L.roomCore_subset_innerNetwork cap
  have hBoxes : Pairwise fun i j => Disjoint (box i).finsetCells (box j).finsetCells := by
    rintro (i | i) (j | j) hn
    · exact hPair (fun h => hn (congrArg Sum.inl h))
    · exact (hOutside i).symm.mono_right hRoomIn
    · exact (hOutside j).mono_left hRoomIn
    · exact (hn (congrArg Sum.inr (Subsingleton.elim i j))).elim
  have hMarkIn := B.mark_injective_of_disjoint_cells hf box mark hMark hBoxes
  have hLeadMark (i : κ) : B.cell (mark (.inl i)) = lead i := hMark (.inl i)
  have hArrayMark : B.cell (mark (.inr ())) = out := hMark (.inr ())
  let X' : PhysicalCohortArrayPattern P M movie (Finset.univ.biUnion input)
      (B.cell (mark (.inr ()))) a oldGap front arrayCount := hArrayMark.symm ▸ X
  have hZero' (Y : PhysicalCohortArrayPattern P M movie (Finset.univ.biUnion input)
      (B.cell (mark (.inr ()))) a paddingGap front arrayCount) :
      finiteRegionCharge (auxiliaryBarPalette M c d) ((region \ Y.region) ∪ branch) = 0 := by
    generalize B.cell (mark (.inr ())) = old at Y hArrayMark
    subst old
    exact hZero Y
  have hSize' : ∀ j, (capRoomTemplateWidth (period : ℕ) keep count (2 * arrayCount * (W - (period : ℕ))) : ℤ) ≤
      (B.cell (mark (.inr ()))).upper j - (B.cell (mark (.inr ()))).lower j := by
    rw [hArrayMark]
    exact hSize
  obtain ⟨Y, H, hNestH, hPairH, hWall⟩ :=
    solve W hW hWP A B input path C first last F R S axis side mark front oldGap X'
      hRoom hMarkIn (hAN.trans hCount) hNative hC hDis hBPair hFit hOmit hPos hNest hFace hSD hSW
      (by intro i; simpa only [hLeadMark i] using hLD i)
      (by intro i; simpa only [hLeadMark i] using hLT i)
      (by intro i; simpa only [hLeadMark i] using hRC i)
      (by intro i; simpa only [hLeadMark i] using hShared i)
      hEligible hCCut hFCut hRSCut hSize' hActive hZero'
  clear X' hZero' hSize' hMarkIn hLeadMark hMark
  generalize B.cell (mark (.inr ())) = old at Y hArrayMark
  subst old
  exact ⟨Y, H, hNestH, hPairH, hWall⟩

end ContinuousRectangleTilings