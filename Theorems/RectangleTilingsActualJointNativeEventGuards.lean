import Theorems.RectangleTilingsActualEventTagModes
import Theorems.RectangleTilingsJointNativeRelayGuards

/-! Construct the native guards on the literal bounded inventory of a
physical movie band. The guard enlargement precedes physical separation. -/

set_option autoImplicit false
set_option maxHeartbeats 3400000

noncomputable section

namespace ContinuousRectangleTilings

open LiteralCohortTags

/-- Choose simultaneous native guards with an independently larger
reserve for literal starting collars. The physical tag windows still
use the original native aperture. -/
theorem exists_jointNativeGuards_of_actualEventBand_withCollarReserve
    (M : ℕ+) (T fat pad collarReserve requiredWidth receiverHeight capDepth : ℕ)
    (hFat : 0 < fat) (hT : fat ≤ T) (hPad : fat ≤ pad) (countBound width : ℕ) :
    ∃ radius extra : ℕ, requiredWidth ≤ extra ∧
    ∀ {ι : Type} (A : HalfOpenLatticeBox 4) (B : ι → HalfOpenLatticeBox 4) (I : Finset ι)
      (movie : Fin 4) (kind : ι → DirectionalHoleKind movie) (band : EventInterval) (minimum clearance : ℕ),
    I.card ≤ countBound → 14 * T + 3 * pad ≤ minimum →
    fat + (M : ℕ) ≤ clearance → 2 * radius ≤ clearance →
    band.upper - band.lower ≤ (clearance : ℤ) →
    (∀ j ≠ movie, (2 * (radius : ℤ)) ≤ A.upper j - A.lower j) →
    (∀ p ∈ I, DirectionalHoleAdmissible A (B p) movie M minimum width clearance (kind p)) →
    ((I : Set ι).Pairwise fun p q => (B p).SeparatedBy (B q) (clearance : ℤ)) →
    let S := regularPhysicalMovieBandInventory I B movie kind band
    let V := ↥S
    let level (p : ι) := (B p).lower movie
    let len (p : ι) := ((B p).upper movie - (B p).lower movie).toNat
    let J := Slot S level len band.lower band.upper
    let F (v : V) := projectedLatticeBox (B v.val) movie
    let f (v : V) (j : Fin 3) := ((F v).upper j - (F v).lower j).toNat
    let owner := eventOwner S level len band.lower band.upper
    let axis := LiteralCohortTags.axis S level len band.lower band.upper
    let banned := blockedCohortMeshLabels (Finset.univ : Finset V) F T
    ∃ (L : V → Fin 3 → ℕ) (s : V → Fin 3 → Bool) (G : V → HalfOpenLatticeBox 3),
      let cut (t : J) := (openCornerReach (f (owner t)) (L (owner t)) (openCornerTurnAxis (axis t)) : ℤ) + fat
      (∀ v j, (M : ℕ) ∣ L v j ∧ f v j + fat ≤ L v j ∧ f v j + collarReserve ≤ L v j) ∧
      (∀ v, (F v).IsNestedIn (G v) ∧ (G v).IsNestedIn (projectedLatticeBox A movie)) ∧
      Pairwise (fun v w => Disjoint (G v).cells (G w).cells) ∧
      (∀ v j, (F v).lower j - (G v).lower j ≤ (radius : ℤ) ∧
        (G v).upper j - (F v).upper j ≤ (radius : ℤ)) ∧
      (∀ v j, let a := openCornerAnchor (F v) (s v)
        openCornerAmbientLo a (s v) (G v) j = 0 ∨
        openCornerAmbientLo a (s v) (G v) j ≤ -(fat : ℤ) - (M : ℕ)) ∧
      (∀ v j, (openCornerReach (f v) (L v) j : ℤ) + (extra : ℤ) + 2 * (fat : ℤ) + (M : ℕ) +
        (if j = 2 then (receiverHeight : ℤ) + capDepth else 0) ≤
        openCornerAmbientHi (openCornerAnchor (F v) (s v)) (s v) (G v) j) ∧
      ∃ X : ∀ t, FixedApertureBentExit J banned T pad fat fat extra
          (F (owner t)) (f (owner t)) (L (owner t)) (s (owner t)) (axis t) (cut t),
        (∀ j ≠ (2 : Fin 3), Function.Injective fun t => (X t).far j) ∧
        (∀ t j, j ≠ (2 : Fin 3) → (X t).far j ∉ banned j) ∧
        (∀ t, (X t).turn + 3 * T ≤ extra) := by
  classical
  obtain ⟨radius, extra, hExtra, build⟩ := exists_jointNativeRelayGuards_withCollarReserve M T fat pad collarReserve requiredWidth
    receiverHeight capDepth hFat hT hPad countBound (2 * countBound) width
  refine ⟨radius, extra, hExtra, ?_⟩
  intro ι A B I movie kind band minimum clearance hCount hMinimum hGap hRadius hBand hAmbient hGeom hSep
    S V level len J F f owner axis banned
  have hS : S.card ≤ countBound := (regularPhysicalMovieBandInventory_card_le I B movie kind band).trans hCount
  have info (v : V) := (mem_regularPhysicalMovieBandInventory I B movie kind band v.val).mp v.property
  have hI (v : V) := (info v).1.1
  have hMin (v : V) (j : Fin 3) : (minimum : ℤ) ≤ (F v).upper j - (F v).lower j :=
    (hGeom v.val (hI v)).minimum_width (movie.succAbove j)
  have hFN (v : V) : (F v).IsNestedIn (projectedLatticeBox A movie) :=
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
      ((F v).lower j = (projectedLatticeBox A movie).lower j ∨
        ((fat + M : ℕ) : ℤ) ≤ (F v).lower j - (projectedLatticeBox A movie).lower j) ∧
      ((F v).upper j = (projectedLatticeBox A movie).upper j ∨
        ((fat + M : ℕ) : ℤ) ≤ (projectedLatticeBox A movie).upper j - (F v).upper j) := by
    have h := (hGeom v.val (hI v)).boundary_gaps (movie.succAbove j)
    rw [(kind v.val).base_gap_of_not_run (info v).2 minimum clearance j] at h
    exact ⟨h.1.imp_right (fun hh => (Int.ofNat_le.mpr hGap).trans hh),
      h.2.imp_right (fun hh => (Int.ofNat_le.mpr hGap).trans hh)⟩
  have hPair : Pairwise fun v w : V => (F v).SeparatedBy (F w) (2 * (radius : ℤ)) := by
    intro v w hne
    have hv := (mem_physicalMovieBandInventory I B movie band v.val).mpr (info v).1
    have hw := (mem_physicalMovieBandInventory I B movie band w.val).mpr (info w).1
    have hp := physicalMovieBandInventory_projected_separation I B movie band clearance hBand hSep
      hv hw (fun h => hne (Subtype.ext h))
    apply hp.lower_gap
    exact_mod_cast hRadius
  have hV : Fintype.card V ≤ countBound := by simpa only [V, Fintype.card_coe] using hS
  have hJ : Fintype.card J ≤ 2 * countBound := by
    change Fintype.card ↥(tags S level len band.lower band.upper) ≤ _
    rw [Fintype.card_coe]
    exact (card_tags_le S level len band.lower band.upper).trans (Nat.mul_le_mul_left 2 hS)
  exact build (projectedLatticeBox A movie) F f owner axis hV hJ
    (axis_ne_vertical S level len band.lower band.upper)
    hFN hSize hWidths (fun j => hAmbient (movie.succAbove j) (Fin.succAbove_ne _ _)) hFaces hPair

theorem exists_jointNativeGuards_of_actualEventBand
    (M : ℕ+) (T fat pad requiredWidth receiverHeight capDepth : ℕ)
    (hFat : 0 < fat) (hT : fat ≤ T) (hPad : fat ≤ pad) (countBound width : ℕ) :
    ∃ radius extra : ℕ, requiredWidth ≤ extra ∧
    ∀ {ι : Type} (A : HalfOpenLatticeBox 4) (B : ι → HalfOpenLatticeBox 4) (I : Finset ι)
      (movie : Fin 4) (kind : ι → DirectionalHoleKind movie) (band : EventInterval) (minimum clearance : ℕ),
    I.card ≤ countBound → 14 * T + 3 * pad ≤ minimum →
    fat + (M : ℕ) ≤ clearance → 2 * radius ≤ clearance →
    band.upper - band.lower ≤ (clearance : ℤ) →
    (∀ j ≠ movie, (2 * (radius : ℤ)) ≤ A.upper j - A.lower j) →
    (∀ p ∈ I, DirectionalHoleAdmissible A (B p) movie M minimum width clearance (kind p)) →
    ((I : Set ι).Pairwise fun p q => (B p).SeparatedBy (B q) (clearance : ℤ)) →
    let S := regularPhysicalMovieBandInventory I B movie kind band
    let V := ↥S
    let level (p : ι) := (B p).lower movie
    let len (p : ι) := ((B p).upper movie - (B p).lower movie).toNat
    let J := Slot S level len band.lower band.upper
    let F (v : V) := projectedLatticeBox (B v.val) movie
    let f (v : V) (j : Fin 3) := ((F v).upper j - (F v).lower j).toNat
    let owner := eventOwner S level len band.lower band.upper
    let axis := LiteralCohortTags.axis S level len band.lower band.upper
    let banned := blockedCohortMeshLabels (Finset.univ : Finset V) F T
    ∃ (L : V → Fin 3 → ℕ) (s : V → Fin 3 → Bool) (G : V → HalfOpenLatticeBox 3),
      let cut (t : J) := (openCornerReach (f (owner t)) (L (owner t)) (openCornerTurnAxis (axis t)) : ℤ) + fat
      (∀ v j, (M : ℕ) ∣ L v j ∧ f v j + fat ≤ L v j) ∧
      (∀ v, (F v).IsNestedIn (G v) ∧ (G v).IsNestedIn (projectedLatticeBox A movie)) ∧
      Pairwise (fun v w => Disjoint (G v).cells (G w).cells) ∧
      (∀ v j, (F v).lower j - (G v).lower j ≤ (radius : ℤ) ∧
        (G v).upper j - (F v).upper j ≤ (radius : ℤ)) ∧
      (∀ v j, let a := openCornerAnchor (F v) (s v)
        openCornerAmbientLo a (s v) (G v) j = 0 ∨
        openCornerAmbientLo a (s v) (G v) j ≤ -(fat : ℤ) - (M : ℕ)) ∧
      (∀ v j, (openCornerReach (f v) (L v) j : ℤ) + (extra : ℤ) + 2 * (fat : ℤ) + (M : ℕ) +
        (if j = 2 then (receiverHeight : ℤ) + capDepth else 0) ≤
        openCornerAmbientHi (openCornerAnchor (F v) (s v)) (s v) (G v) j) ∧
      ∃ X : ∀ t, FixedApertureBentExit J banned T pad fat fat extra
          (F (owner t)) (f (owner t)) (L (owner t)) (s (owner t)) (axis t) (cut t),
        (∀ j ≠ (2 : Fin 3), Function.Injective fun t => (X t).far j) ∧
        (∀ t j, j ≠ (2 : Fin 3) → (X t).far j ∉ banned j) ∧
        (∀ t, (X t).turn + 3 * T ≤ extra) := by
  obtain ⟨radius, extra, hExtra, place⟩ :=
    exists_jointNativeGuards_of_actualEventBand_withCollarReserve
      M T fat pad 0 requiredWidth receiverHeight capDepth hFat hT hPad countBound width
  refine ⟨radius, extra, hExtra, ?_⟩
  intro ι A B I movie kind band minimum clearance hCount hMinimum hGap hRadius hBand hAmbient hGeom hSep
    S V level len J F f owner axis banned
  obtain ⟨L, s, G, hL, hFG, hPair, hGrowth, hNear, hFar, X, hInjective, hBanned, hTurn⟩ :=
    place A B I movie kind band minimum clearance hCount hMinimum hGap hRadius hBand hAmbient hGeom hSep
  exact ⟨L, s, G, fun v j => ⟨(hL v j).1, (hL v j).2.1⟩, hFG, hPair, hGrowth,
    hNear, hFar, X, hInjective, hBanned, hTurn⟩

end ContinuousRectangleTilings

