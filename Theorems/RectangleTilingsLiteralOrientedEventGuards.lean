import Theorems.RectangleTilingsPhysicalEventGuardReadback

/-! Select and read back the native guards of the original scheduled subband. -/
set_option autoImplicit false
set_option maxHeartbeats 8500000
set_option maxRecDepth 17000
noncomputable section

namespace ContinuousRectangleTilings.LiteralCohortTags

open RectilinearNetworkSkeleton

/-- The original physically separated holes determine the actual
local carriers and every native exit for either orientation. The
stationary registry is included before any of their labels are chosen. -/
theorem exists_literalOrientedEventGuards {ι σ : Type} [DecidableEq ι] [Fintype σ]
    (M : ℕ+) (T pad fat enlargement countBound width stationaryWidth : ℕ)
    (wallReserve collarReserve landingDepth outerDepth : ℕ)
    (hFat : 0 < fat) (hFT : fat ≤ T) (hPad : fat ≤ pad) (hReserve : wallReserve < fat)
    (A : HalfOpenLatticeBox 4) (original : ι → HalfOpenLatticeBox 4) (I : Finset ι)
    (movie : Fin 4) (kind : ι → DirectionalHoleKind movie) (band : EventInterval) (reverse : Bool)
    (minimum clearance : ℕ) (stationaryBoxes : σ → HalfOpenLatticeBox 3)
    (stationaryActual : σ → Finset (Site 3)) (long : σ → Fin 3) :
    let mesh := wideNativeGridScale T enlargement
    let wing := wideNativeGridWing T enlargement
    let extCount := Fintype.card σ * stationaryWidth
    let banBound := countBound * width + extCount
    let extra := paddedWideLandingBudget T enlargement fat (2 * countBound) banBound
    let travel := extra + 4 * T + landingDepth
    let near := fat + mesh
    let margin := max fat collarReserve
    let radius := 2 * width + margin + (M : ℕ) + travel + fat + mesh + outerDepth + near
    let growth := (radius : ℤ) + 2 * (mesh : ℤ)
    let B := projectedLatticeBox A movie
    let S := regularPhysicalMovieBandInventory I original movie kind band
    let V := ↥S
    let F (p : V) := projectedLatticeBox (original p.val) movie
    let f (p : V) (j : Fin 3) := ((F p).upper j - (F p).lower j).toNat
    let len (p : ι) := ((original p).upper movie - (original p).lower movie).toNat
    let level (p : ι) := if reverse then (band.lower + band.upper) - ((original p).lower movie + (len p : ℤ))
      else (original p).lower movie
    let slots := Slot S level len band.lower band.upper
    let own := eventOwner S level len band.lower band.upper
    let axis := LiteralCohortTags.axis S level len band.lower band.upper
    let statHalo (p : σ) := paletteHalo (stationaryBoxes p) 1
    let blocked (j : Fin 3) :=
      (stationaryLeadBans (Finset.univ : Finset σ) statHalo long mesh j).image (wideNativeFineLabel enlargement)
    let banned (j : Fin 3) := blockedCohortMeshLabels (Finset.univ : Finset V) F T j ∪ blocked j
    (∀ p j, j ≠ long p → (statHalo p).upper j - (statHalo p).lower j ≤ (stationaryWidth : ℤ)) →
    I.card ≤ countBound → 14 * T + 3 * pad ≤ minimum →
    2 * (radius + 2 * mesh) + 1 ≤ clearance → radius + 4 * mesh ≤ clearance →
    band.upper - band.lower ≤ (clearance : ℤ) →
    (∀ j ≠ movie, 2 * ((radius : ℤ) + 2 * mesh) + 1 ≤ A.upper j - A.lower j) →
    (∀ p ∈ I, DirectionalHoleAdmissible A (original p) movie M minimum width clearance (kind p)) →
    ((I : Set ι).Pairwise fun p q => (original p).SeparatedBy (original q) (clearance : ℤ)) →
    (∀ p, stationaryActual p ⊆ (stationaryBoxes p).finsetCells) →
    (∀ p, (stationaryBoxes p).IsNestedIn B) →
    (∀ v p, (F v).SeparatedBy (stationaryBoxes p) (growth + 1)) →
    ∃ (L : V → Fin 3 → ℕ) (side : V → Fin 3 → Bool) (G : V → HalfOpenLatticeBox 3),
    let anchor (v : V) := openCornerAnchor (F v) (side v)
    let cut (t : slots) := ((openCornerReach (f (own t)) (L (own t)) (openCornerTurnAxis (axis t)) + fat + wing : ℕ) : ℤ)
    let carrier (v : V) := (openCornerArenas (anchor v) (side v) (f v) (L v)).carrier
    let station := Finset.univ.biUnion stationaryActual
    (∀ v j, (M : ℕ) ∣ L v j ∧ f v j + fat ≤ L v j ∧ f v j + collarReserve ≤ L v j ∧ L v j < f v j + margin + M) ∧
    (∀ v j, fat ≤ f v j ∧ f v j ≤ width) ∧
    (∀ v, (F v).IsNestedIn (G v) ∧ (G v).IsNestedIn B) ∧
    (∀ v j, IsCoarseAtlasCut B 0 mesh fat j ((G v).lower j) ∧ IsCoarseAtlasCut B 0 mesh fat j ((G v).upper j)) ∧
    (∀ v j, (openCornerAmbientLo (anchor v) (side v) (G v) j = 0 ∧ openCornerAmbientLo (anchor v) (side v) B j = 0) ∨
      openCornerAmbientLo (anchor v) (side v) (G v) j ≤ -(fat : ℤ) - (mesh : ℤ)) ∧
    (∀ v j, ((openCornerReach (f v) (L v) j + travel + fat + mesh + (if j = 2 then outerDepth else 0) : ℕ) : ℤ) ≤
      openCornerAmbientHi (anchor v) (side v) (G v) j) ∧
    (∀ v j, if side v j then B.lower j + (fat : ℤ) ≤ (G v).lower j else (G v).upper j + (fat : ℤ) ≤ B.upper j) ∧
    (∀ v j, (if side v j then (G v).upper j = B.upper j else (G v).lower j = B.lower j) →
      openCornerAmbientLo (anchor v) (side v) (G v) j = 0) ∧
    (∀ v j, (F v).lower j - (G v).lower j ≤ growth ∧ (G v).upper j - (F v).upper j ≤ growth) ∧
    (Pairwise fun v w => (G v).SeparatedBy (G w) 1) ∧
    (∀ v p, (G v).SeparatedBy (stationaryBoxes p) 1) ∧
    (∀ v, (carrier v).IsNestedIn (G v)) ∧
    (Pairwise fun v w => Disjoint (carrier v).finsetCells (carrier w).finsetCells) ∧
    (∀ v, (carrier v).finsetCells ⊆ B.finsetCells ∧ Disjoint (carrier v).finsetCells station) ∧
    station ⊆ B.finsetCells ∧
    (∀ t, (wallReserve : ℤ) < cut t) ∧
    let J := Fin ((banBound + Fintype.card slots + 1) * (8 * enlargement + 1) + Fintype.card slots)
    ∃ (X : ∀ t, FixedApertureBentExit J banned T pad (wing + fat) fat extra
        (F (own t)) (f (own t)) (L (own t)) (side (own t)) (axis t) (cut t))
      (coarse : slots → Site 3),
      (∀ t j, j ≠ (2 : Fin 3) → (X t).far j = wideNativeFineLabel enlargement (coarse t j) ∧
        (X t).far j ∉ banned j ∧ coarse t j ∉ stationaryLeadBans (Finset.univ : Finset σ) statHalo long mesh j) ∧
      (∀ j ≠ (2 : Fin 3), Function.Injective fun t => coarse t j) ∧
      (∀ t, let j := openCornerTurnAxis (axis t)
        (openCornerReach (f (own t)) (L (own t)) j : ℤ) + (fat : ℤ) ≤ cut t ∧
        cut t + ((X t).turn : ℤ) + 3 * (T : ℤ) ≤ (openCornerReach (f (own t)) (L (own t)) j : ℤ) + extra) ∧
      ∀ t j, j ≠ (2 : Fin 3) → let r := (openCornerReach (f (own t)) (L (own t)) j : ℤ)
        let z := if j = axis t then r + ((X t).native.span : ℤ) else cut t + ((X t).turn : ℤ)
        r + (fat : ℤ) + wing ≤ z + (T : ℤ) ∧ z + 2 * (T : ℤ) + wing + fat ≤ r + extra := by
  classical
  intro mesh wing extCount banBound extra travel near margin radius growth B S V F f len level slots own axis statHalo blocked banned
    hStatWidth hCount hOpening hGap hWall hBand hAmbient hGeom hSep hActual hStationIn hStationPair
  obtain ⟨hBlock, hCompatible⟩ :=
    wideNativeStationaryBans_compatible (Finset.univ : Finset σ) statHalo long T enlargement stationaryWidth
      (fun p _ => hStatWidth p)
  obtain ⟨L, side, G, hDvd, hUpper, hNested, hCuts, hNear, hFar, hAway, hCopy, hGrow, hPair,
    X, coarse, hCoarse, hInj, hBend, hCut, hWindow⟩ :=
    exists_orientedActualPaddedWideGuards_with_length_bounds M T pad fat enlargement countBound width extCount
      wallReserve collarReserve landingDepth outerDepth hFat hFT hPad hReserve A original I movie kind band reverse
      minimum clearance blocked hCount hOpening hGap hWall hBand hAmbient hGeom hSep
      (fun j => by simpa [extCount, blocked, mesh] using hBlock j)
  let anchor (v : V) := openCornerAnchor (F v) (side v)
  let carrier (v : V) := (openCornerArenas (anchor v) (side v) (f v) (L v)).carrier
  have hWidth (v : V) (j : Fin 3) : fat ≤ f v j ∧ f v j ≤ width := by
    obtain ⟨⟨hp, _⟩, hk⟩ := (mem_regularPhysicalMovieBandInventory I original movie kind band v.val).mp v.property
    have hMin := (hGeom v.val hp).minimum_width (movie.succAbove j)
    have hMax := (hGeom v.val hp).projected_width_bound hk j
    have hSize : (f v j : ℤ) = (F v).upper j - (F v).lower j :=
      Int.toNat_of_nonneg (sub_nonneg.mpr ((hGeom v.val hp).nested (movie.succAbove j)).2.1)
    change (minimum : ℤ) ≤ (F v).upper j - (F v).lower j at hMin
    change (F v).upper j - (F v).lower j ≤ (width : ℤ) at hMax
    rw [← hSize] at hMin hMax
    exact ⟨(by omega : fat ≤ minimum).trans (Int.ofNat_le.mp hMin), Int.ofNat_le.mp hMax⟩
  have hCar (v : V) : (carrier v).IsNestedIn (G v) := by
    apply openCornerCarrier_nested_in_paddedGuard (F v) (G v) (side v) (f v) (L v)
    · exact fun j => (Nat.le_add_right _ _).trans (hDvd v j).2.1
    · intro j
      rcases hNear v j with h | h
      · exact h.1.le
      · have hf := Int.natCast_nonneg fat
        have hm := Int.natCast_nonneg mesh
        change openCornerAmbientLo (anchor v) (side v) (G v) j ≤ -(fat : ℤ) - mesh at h
        exact h.trans (by omega : -(fat : ℤ) - (mesh : ℤ) ≤ 0)
    · intro j
      have h := hFar v j
      change ((openCornerReach (f v) (L v) j + travel + fat + mesh + (if j = 2 then outerDepth else 0) : ℕ) : ℤ) ≤
        openCornerAmbientHi (openCornerAnchor (F v) (side v)) (side v) (G v) j at h
      exact (Int.ofNat_le.mpr (by omega)).trans h
  let station := Finset.univ.biUnion stationaryActual
  have hGuardStation (v : V) (p : σ) : (G v).SeparatedBy (stationaryBoxes p) 1 := by
    obtain ⟨j, h | h⟩ := hStationPair v p
    · have hh := (hGrow v j).2
      change (G v).upper j - (F v).upper j ≤ growth at hh
      exact ⟨j, Or.inl (by omega)⟩
    · have hh := (hGrow v j).1
      change (F v).lower j - (G v).lower j ≤ growth at hh
      exact ⟨j, Or.inr (by omega)⟩
  have hCarStation (v : V) : Disjoint (carrier v).finsetCells station := by
    apply Finset.disjoint_left.mpr
    intro x hx hStay
    obtain ⟨p, _, hp⟩ := Finset.mem_biUnion.mp hStay
    exact Finset.disjoint_left.mp ((hGuardStation v p).disjoint_finsetCells (by norm_num)) ((hCar v).finsetCells_subset hx) (hActual p hp)
  refine ⟨L, side, G, fun v j => ⟨(hDvd v j).1, (hDvd v j).2.1, (hDvd v j).2.2, hUpper v j⟩,
    hWidth, hNested, hCuts, hNear, hFar, hAway, hCopy, hGrow, hPair, hGuardStation, hCar, ?_, ?_,
    Finset.biUnion_subset.mpr (fun p _ => (hActual p).trans (hStationIn p).finsetCells_subset), hCut,
    X, coarse, ?_, hInj, ?_, hWindow⟩
  · intro v w he
    exact ((hPair he).disjoint_finsetCells (by norm_num)).mono (hCar v).finsetCells_subset (hCar w).finsetCells_subset
  · intro v
    exact ⟨(hCar v).finsetCells_subset.trans (hNested v).2.finsetCells_subset, hCarStation v⟩
  · intro t j hj
    have h := hCoarse t j hj
    have hn : (X t).far j ∉ blocked j := fun hp => h.2 (Finset.mem_union_right _ hp)
    exact ⟨h.1, h.2, hCompatible j (coarse t j) ((X t).far j) h.1 hn⟩
  · intro t
    refine ⟨?_, hBend t⟩
    have h := Int.natCast_nonneg wing
    change (openCornerReach (f (own t)) (L (own t)) (openCornerTurnAxis (axis t)) : ℤ) + (fat : ℤ) ≤
      ((openCornerReach (f (own t)) (L (own t)) (openCornerTurnAxis (axis t)) + fat + wing : ℕ) : ℤ)
    push_cast
    omega

end ContinuousRectangleTilings.LiteralCohortTags

