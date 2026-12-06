import Theorems.RectangleTilingsActualJointNativeEventGuards
import Theorems.RectangleTilingsNativeInnerAtlasCuts

/-! Joint wide native geometry on the exact literal event inventory. -/
set_option autoImplicit false
set_option maxHeartbeats 4400000
noncomputable section

namespace ContinuousRectangleTilings

open LiteralCohortTags

/-- Choose the real coarse guards and both protected wide paths for the
actual finite F/G tags of a movie band. The physical projected separation
is deduced from separation of the original four-dimensional holes. -/
theorem exists_actualPaddedWideGuards_with_length_bounds
    (M : ℕ+) (T pad fat enlargement countBound width externalCount : ℕ)
    (collarReserve landingDepth outerDepth : ℕ)
    (hFat : 0 < fat) (hFT : fat ≤ T) (hPad : fat ≤ pad) :
    let mesh := wideNativeGridScale T enlargement
    let wing := wideNativeGridWing T enlargement
    let banBound := countBound * width + externalCount
    let extra := paddedWideLandingBudget T enlargement fat (2 * countBound) banBound
    let travel := extra + 4 * T + landingDepth
    let near := fat + mesh
    let margin := max fat collarReserve
    let radius := 2 * width + margin + (M : ℕ) + travel + fat + mesh + outerDepth + near
    ∀ {ι : Type} (A : HalfOpenLatticeBox 4) (B : ι → HalfOpenLatticeBox 4) (I : Finset ι)
      (movie : Fin 4) (kind : ι → DirectionalHoleKind movie) (band : EventInterval)
      (minimum clearance : ℕ) (blocked : Fin 3 → Finset ℤ),
    I.card ≤ countBound → 14 * T + 3 * pad ≤ minimum →
    2 * (radius + 2 * mesh) + 1 ≤ clearance → radius + 4 * mesh ≤ clearance →
    band.upper - band.lower ≤ (clearance : ℤ) →
    (∀ j ≠ movie, 2 * ((radius : ℤ) + 2 * mesh) + 1 ≤ A.upper j - A.lower j) →
    (∀ p ∈ I, DirectionalHoleAdmissible A (B p) movie M minimum width clearance (kind p)) →
    ((I : Set ι).Pairwise fun p q => (B p).SeparatedBy (B q) (clearance : ℤ)) →
    (∀ j, (blocked j).card ≤ externalCount) →
    let S := regularPhysicalMovieBandInventory I B movie kind band
    let V := ↥S
    let level (p : ι) := (B p).lower movie
    let len (p : ι) := ((B p).upper movie - (B p).lower movie).toNat
    let slots := Slot S level len band.lower band.upper
    let F (v : V) := projectedLatticeBox (B v.val) movie
    let f (v : V) (j : Fin 3) := ((F v).upper j - (F v).lower j).toNat
    let owner := eventOwner S level len band.lower band.upper
    let axis := LiteralCohortTags.axis S level len band.lower band.upper
    let ambient := projectedLatticeBox A movie
    let banned (j : Fin 3) := blockedCohortMeshLabels (Finset.univ : Finset V) F T j ∪ blocked j
    ∃ (L : V → Fin 3 → ℕ) (s : V → Fin 3 → Bool) (G : V → HalfOpenLatticeBox 3),
      let reach (v : V) (j : Fin 3) :=
        openCornerReach (f v) (L v) j + travel + fat + mesh + if j = 2 then outerDepth else 0
      let cut (t : slots) := ((openCornerReach (f (owner t)) (L (owner t)) (openCornerTurnAxis (axis t)) + fat + wing : ℕ) : ℤ)
      (∀ v j, (M : ℕ) ∣ L v j ∧ f v j + fat ≤ L v j ∧ f v j + collarReserve ≤ L v j) ∧
      (∀ v j, L v j < f v j + margin + M) ∧
      (∀ v, (F v).IsNestedIn (G v) ∧ (G v).IsNestedIn ambient) ∧
      (∀ v j, IsCoarseAtlasCut ambient 0 mesh fat j ((G v).lower j) ∧ IsCoarseAtlasCut ambient 0 mesh fat j ((G v).upper j)) ∧
      (∀ v j, let a := openCornerAnchor (F v) (s v)
        (openCornerAmbientLo a (s v) (G v) j = 0 ∧ openCornerAmbientLo a (s v) ambient j = 0) ∨
          openCornerAmbientLo a (s v) (G v) j ≤ -(fat : ℤ) - (mesh : ℤ)) ∧
      (∀ v j, (reach v j : ℤ) ≤ openCornerAmbientHi (openCornerAnchor (F v) (s v)) (s v) (G v) j) ∧
      (∀ v j, if s v j then ambient.lower j + (fat : ℤ) ≤ (G v).lower j
        else (G v).upper j + (fat : ℤ) ≤ ambient.upper j) ∧
      (∀ v j, (if s v j then (G v).upper j = ambient.upper j else (G v).lower j = ambient.lower j) →
        openCornerAmbientLo (openCornerAnchor (F v) (s v)) (s v) (G v) j = 0) ∧
      (∀ v j, (F v).lower j - (G v).lower j ≤ (radius : ℤ) + 2 * mesh ∧
        (G v).upper j - (F v).upper j ≤ (radius : ℤ) + 2 * mesh) ∧
      (Pairwise fun v u => (G v).SeparatedBy (G u) 1) ∧
      let J := Fin ((banBound + Fintype.card slots + 1) * (8 * enlargement + 1) + Fintype.card slots)
      ∃ (X : ∀ t, FixedApertureBentExit J banned T pad (wing + fat) fat extra
          (F (owner t)) (f (owner t)) (L (owner t)) (s (owner t)) (axis t) (cut t))
        (coarse : slots → Site 3),
        (∀ t j, j ≠ (2 : Fin 3) → (X t).far j = wideNativeFineLabel enlargement (coarse t j) ∧ (X t).far j ∉ banned j) ∧
        (∀ j ≠ (2 : Fin 3), Function.Injective fun t => coarse t j) ∧
        (∀ t, cut t + ((X t).turn : ℤ) + 3 * (T : ℤ) ≤
          (openCornerReach (f (owner t)) (L (owner t)) (openCornerTurnAxis (axis t)) : ℤ) + extra) ∧
        ∀ t j, j ≠ (2 : Fin 3) →
          let r := (openCornerReach (f (owner t)) (L (owner t)) j : ℤ)
          let z := if j = axis t then r + ((X t).native.span : ℤ) else cut t + ((X t).turn : ℤ)
          r + (fat : ℤ) + wing ≤ z + (T : ℤ) ∧ z + 2 * (T : ℤ) + wing + fat ≤ r + extra := by
  classical
  intro mesh wing banBound extra travel near margin radius ι A B I movie kind band minimum clearance blocked hCount
    hMinimum hGap hWall hBand hAmbient hGeom hSep hBlocked S V level len slots F f owner axis ambient banned
  have hS : S.card ≤ countBound := (regularPhysicalMovieBandInventory_card_le I B movie kind band).trans hCount
  have info (v : V) := (mem_regularPhysicalMovieBandInventory I B movie kind band v.val).mp v.property
  have hI (v : V) := (info v).1.1
  have hMin (v : V) (j : Fin 3) : (minimum : ℤ) ≤ (F v).upper j - (F v).lower j :=
    (hGeom v.val (hI v)).minimum_width (movie.succAbove j)
  have hFN (v : V) : (F v).IsNestedIn ambient :=
    fun j => (hGeom v.val (hI v)).nested (movie.succAbove j)
  have hSize (v : V) (j : Fin 3) : (F v).upper j - (F v).lower j = (f v j : ℤ) :=
    (Int.toNat_of_nonneg ((Int.natCast_nonneg minimum).trans (hMin v j))).symm
  have hWidths (v : V) (j : Fin 3) : 14 * T + 3 * pad ≤ f v j ∧ f v j ≤ width := by
    have hHi := (hGeom v.val (hI v)).projected_width_bound (info v).2 j
    change (F v).upper j - (F v).lower j ≤ (width : ℤ) at hHi
    rw [hSize v j] at hHi
    have hh := hMin v j
    rw [hSize v j] at hh
    exact ⟨hMinimum.trans (Int.ofNat_le.mp hh), Int.ofNat_le.mp hHi⟩
  have hFaces (v : V) (j : Fin 3) :
      ((F v).lower j = ambient.lower j ∨ (radius : ℤ) + 4 * mesh ≤ (F v).lower j - ambient.lower j) ∧
      ((F v).upper j = ambient.upper j ∨ (radius : ℤ) + 4 * mesh ≤ ambient.upper j - (F v).upper j) := by
    have h := (hGeom v.val (hI v)).boundary_gaps (movie.succAbove j)
    rw [(kind v.val).base_gap_of_not_run (info v).2 minimum clearance j] at h
    have hC : (radius : ℤ) + 4 * mesh ≤ clearance := by exact_mod_cast hWall
    exact ⟨h.1.imp_right hC.trans, h.2.imp_right hC.trans⟩
  have hPair : Pairwise fun v w : V => (F v).SeparatedBy (F w) (2 * ((radius : ℤ) + 2 * mesh) + 1) := by
    intro v w hne
    have hv := (mem_physicalMovieBandInventory I B movie band v.val).mpr (info v).1
    have hw := (mem_physicalMovieBandInventory I B movie band w.val).mpr (info w).1
    have hp := physicalMovieBandInventory_projected_separation I B movie band clearance hBand hSep
      hv hw (fun h => hne (Subtype.ext h))
    apply hp.lower_gap
    exact_mod_cast hGap
  have hV : Fintype.card V ≤ countBound := by simpa only [V, Fintype.card_coe] using hS
  have hJ : Fintype.card slots ≤ 2 * countBound := by
    change Fintype.card ↥(tags S level len band.lower band.upper) ≤ _
    rw [Fintype.card_coe]
    exact (card_tags_le S level len band.lower band.upper).trans (Nat.mul_le_mul_left 2 hS)
  exact exists_paddedWideGuardAssembly_with_length_bounds M T pad fat enlargement countBound (2 * countBound) width externalCount
    collarReserve landingDepth outerDepth hFat hFT hPad ambient F f owner axis blocked hV hJ
    (axis_ne_vertical S level len band.lower band.upper) hFN hSize hWidths
    (fun j => hAmbient (movie.succAbove j) (Fin.succAbove_ne _ _)) hFaces hPair hBlocked

theorem exists_actualPaddedWideGuards
    (M : ℕ+) (T pad fat enlargement countBound width externalCount : ℕ)
    (collarReserve landingDepth outerDepth : ℕ)
    (hFat : 0 < fat) (hFT : fat ≤ T) (hPad : fat ≤ pad) :
    let mesh := wideNativeGridScale T enlargement
    let wing := wideNativeGridWing T enlargement
    let banBound := countBound * width + externalCount
    let extra := paddedWideLandingBudget T enlargement fat (2 * countBound) banBound
    let travel := extra + 4 * T + landingDepth
    let near := fat + mesh
    let margin := max fat collarReserve
    let radius := 2 * width + margin + (M : ℕ) + travel + fat + mesh + outerDepth + near
    ∀ {ι : Type} (A : HalfOpenLatticeBox 4) (B : ι → HalfOpenLatticeBox 4) (I : Finset ι)
      (movie : Fin 4) (kind : ι → DirectionalHoleKind movie) (band : EventInterval)
      (minimum clearance : ℕ) (blocked : Fin 3 → Finset ℤ),
    I.card ≤ countBound → 14 * T + 3 * pad ≤ minimum →
    2 * (radius + 2 * mesh) + 1 ≤ clearance → radius + 4 * mesh ≤ clearance →
    band.upper - band.lower ≤ (clearance : ℤ) →
    (∀ j ≠ movie, 2 * ((radius : ℤ) + 2 * mesh) + 1 ≤ A.upper j - A.lower j) →
    (∀ p ∈ I, DirectionalHoleAdmissible A (B p) movie M minimum width clearance (kind p)) →
    ((I : Set ι).Pairwise fun p q => (B p).SeparatedBy (B q) (clearance : ℤ)) →
    (∀ j, (blocked j).card ≤ externalCount) →
    let S := regularPhysicalMovieBandInventory I B movie kind band
    let V := ↥S
    let level (p : ι) := (B p).lower movie
    let len (p : ι) := ((B p).upper movie - (B p).lower movie).toNat
    let slots := Slot S level len band.lower band.upper
    let F (v : V) := projectedLatticeBox (B v.val) movie
    let f (v : V) (j : Fin 3) := ((F v).upper j - (F v).lower j).toNat
    let owner := eventOwner S level len band.lower band.upper
    let axis := LiteralCohortTags.axis S level len band.lower band.upper
    let ambient := projectedLatticeBox A movie
    let banned (j : Fin 3) := blockedCohortMeshLabels (Finset.univ : Finset V) F T j ∪ blocked j
    ∃ (L : V → Fin 3 → ℕ) (s : V → Fin 3 → Bool) (G : V → HalfOpenLatticeBox 3),
      let reach (v : V) (j : Fin 3) :=
        openCornerReach (f v) (L v) j + travel + fat + mesh + if j = 2 then outerDepth else 0
      let cut (t : slots) := ((openCornerReach (f (owner t)) (L (owner t)) (openCornerTurnAxis (axis t)) + fat + wing : ℕ) : ℤ)
      (∀ v j, (M : ℕ) ∣ L v j ∧ f v j + fat ≤ L v j ∧ f v j + collarReserve ≤ L v j) ∧
      (∀ v, (F v).IsNestedIn (G v) ∧ (G v).IsNestedIn ambient) ∧
      (∀ v j, IsCoarseAtlasCut ambient 0 mesh fat j ((G v).lower j) ∧ IsCoarseAtlasCut ambient 0 mesh fat j ((G v).upper j)) ∧
      (∀ v j, let a := openCornerAnchor (F v) (s v)
        (openCornerAmbientLo a (s v) (G v) j = 0 ∧ openCornerAmbientLo a (s v) ambient j = 0) ∨
          openCornerAmbientLo a (s v) (G v) j ≤ -(fat : ℤ) - (mesh : ℤ)) ∧
      (∀ v j, (reach v j : ℤ) ≤ openCornerAmbientHi (openCornerAnchor (F v) (s v)) (s v) (G v) j) ∧
      (∀ v j, if s v j then ambient.lower j + (fat : ℤ) ≤ (G v).lower j
        else (G v).upper j + (fat : ℤ) ≤ ambient.upper j) ∧
      (∀ v j, (if s v j then (G v).upper j = ambient.upper j else (G v).lower j = ambient.lower j) →
        openCornerAmbientLo (openCornerAnchor (F v) (s v)) (s v) (G v) j = 0) ∧
      (∀ v j, (F v).lower j - (G v).lower j ≤ (radius : ℤ) + 2 * mesh ∧
        (G v).upper j - (F v).upper j ≤ (radius : ℤ) + 2 * mesh) ∧
      (Pairwise fun v u => (G v).SeparatedBy (G u) 1) ∧
      let J := Fin ((banBound + Fintype.card slots + 1) * (8 * enlargement + 1) + Fintype.card slots)
      ∃ (X : ∀ t, FixedApertureBentExit J banned T pad (wing + fat) fat extra
          (F (owner t)) (f (owner t)) (L (owner t)) (s (owner t)) (axis t) (cut t))
        (coarse : slots → Site 3),
        (∀ t j, j ≠ (2 : Fin 3) → (X t).far j = wideNativeFineLabel enlargement (coarse t j) ∧ (X t).far j ∉ banned j) ∧
        (∀ j ≠ (2 : Fin 3), Function.Injective fun t => coarse t j) ∧
        (∀ t, cut t + ((X t).turn : ℤ) + 3 * (T : ℤ) ≤
          (openCornerReach (f (owner t)) (L (owner t)) (openCornerTurnAxis (axis t)) : ℤ) + extra) ∧
        ∀ t j, j ≠ (2 : Fin 3) →
          let r := (openCornerReach (f (owner t)) (L (owner t)) j : ℤ)
          let z := if j = axis t then r + ((X t).native.span : ℤ) else cut t + ((X t).turn : ℤ)
          r + (fat : ℤ) + wing ≤ z + (T : ℤ) ∧ z + 2 * (T : ℤ) + wing + fat ≤ r + extra := by
  intro mesh wing banBound extra travel near margin radius ι A B I movie kind band minimum clearance blocked hCount
    hMinimum hGap hWall hBand hAmbient hGeom hSep hBlocked S V level len slots F f owner axis ambient banned
  obtain ⟨L, s, G, hL, _, hNest, hCuts, hNear, hReach, hFar, hWall', hGrowth, hApart, hX⟩ :=
    exists_actualPaddedWideGuards_with_length_bounds M T pad fat enlargement countBound width externalCount
      collarReserve landingDepth outerDepth hFat hFT hPad A B I movie kind band minimum clearance blocked hCount
      hMinimum hGap hWall hBand hAmbient hGeom hSep hBlocked
  exact ⟨L, s, G, hL, hNest, hCuts, hNear, hReach, hFar, hWall', hGrowth, hApart, hX⟩

end ContinuousRectangleTilings
