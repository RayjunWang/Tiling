import Theorems.RectangleTilingsRunAllocation

/-! Choose the actual emission direction for an interior scheduled run,
while preserving the complete cap-extended wrapper and normal endpoints.
The existing ScheduledRunPacket interface is unchanged. -/

set_option autoImplicit false
set_option maxHeartbeats 4000000
noncomputable section

namespace ContinuousRectangleTilings

structure OrientedScheduledRunPacket (P : Finset (Box 4)) (A B : HalfOpenLatticeBox 4)
    (movie normal : Fin 4) (M bottom top expansion minSide maxPorts : ℕ)
    (band : EventInterval) (forward : Bool) where
  reserve : HalfOpenLatticeBox 4
  count : ℕ
  port : Fin count → HalfOpenLatticeBox 4
  geometry : ScheduledRunReserve A B reserve movie normal bottom top expansion band
  periodic_base : ∀ j ≠ movie, (M : ℤ) ∣ reserve.upper j - reserve.lower j
  count_le : count ≤ maxPorts
  port_geometry : ∀ p, (port p).lower normal = B.lower normal ∧ (port p).upper normal = B.upper normal ∧
    (if forward then (port p).upper movie = reserve.upper movie
      else (port p).lower movie = reserve.lower movie) ∧
    ∀ j ≠ normal, (minSide : ℤ) ≤ (port p).upper j - (port p).lower j
  port_disjoint : Pairwise fun p q => Disjoint (port p).finsetCells (port q).finsetCells
  avoids_hole : Disjoint B.finsetCells ((Finset.univ : Finset (Fin count)).biUnion fun p => (port p).finsetCells)
  footprint : B.finsetCells ∪ ((Finset.univ : Finset (Fin count)).biUnion fun p => (port p).finsetCells) ⊆ reserve.finsetCells
  positive : FiniteRegionTiling P (reserve.finsetCells \
    (B.finsetCells ∪ ((Finset.univ : Finset (Fin count)).biUnion fun p => (port p).finsetCells)))

def OrientedScheduledRunPacket.ports {P : Finset (Box 4)} {A B : HalfOpenLatticeBox 4}
    {movie normal : Fin 4} {M bottom top expansion a K : ℕ} {band : EventInterval} {forward : Bool}
    (R : OrientedScheduledRunPacket P A B movie normal M bottom top expansion a K band forward) : Finset (Site 4) :=
  Finset.univ.biUnion fun p => (R.port p).finsetCells

/-- The legacy packet embeds without changing one cell or port. Its
old top-contact convention is retained as its actual orientation. -/
def ScheduledRunPacket.oriented {P : Finset (Box 4)} {A B : HalfOpenLatticeBox 4}
    {movie normal : Fin 4} {M bottom top expansion a K : ℕ} {band : EventInterval}
    (R : ScheduledRunPacket P A B movie normal M bottom top expansion a K band) :
    OrientedScheduledRunPacket P A B movie normal M bottom top expansion a K band
      (if B.upper movie = A.upper movie then false else true) where
  reserve := R.reserve
  count := R.count
  port := R.port
  geometry := R.geometry
  periodic_base := R.periodic_base
  count_le := R.count_le
  port_geometry := by
    intro p
    have h := R.port_geometry p
    by_cases ht : B.upper movie = A.upper movie
    · simpa only [if_pos ht, Bool.false_eq_true, if_false] using h
    · simpa only [if_neg ht, if_true] using h
  port_disjoint := R.port_disjoint
  avoids_hole := R.avoids_hole
  footprint := R.footprint
  positive := R.positive

/-- At either allowed direction the complete original run is handled
by the existing upper/lower positive wrapper construction. A run
touching a cap emits inward; an interior run may use either direction.
All quantitative constants precede physical count and positions. -/
theorem TwoAxisCondition.exists_oriented_scheduledRunPacket_four {P : Finset (Box 4)}
    (hP : TwoAxisCondition P) (movie normal : Fin 4) (hne : normal ≠ movie) :
    ∃ threshold : ℕ, 0 < threshold ∧
    ∀ (M : ℕ+) (_hM : ∀ R ∈ P, ∀ j, (R j : ℕ) ∣ (M : ℕ)), threshold ≤ (M : ℕ) →
    ∃ minimum padding a K : ℕ, 0 < minimum ∧ 0 < a ∧
    ∀ basePadding margin bound clearance : ℕ, padding ≤ basePadding →
      basePadding + (M : ℕ) + margin ≤ clearance →
    ∀ (A B : HalfOpenLatticeBox 4),
      DirectionalHoleAdmissible A B movie M minimum bound clearance (.baseRun normal hne) →
      (∀ j ≠ normal, (bound : ℤ) < A.upper j - A.lower j) →
    ∀ (bottom top : ℕ) (band : EventInterval),
      A.lower movie + (bottom : ℤ) ≤ band.lower → band.upper ≤ A.upper movie - (top : ℤ) →
      (if B.lower movie = A.lower movie then band.lower = A.lower movie + (bottom : ℤ)
        else band.lower + (padding : ℤ) ≤ B.lower movie) →
      (if B.upper movie = A.upper movie then band.upper = A.upper movie - (top : ℤ)
        else B.upper movie + (padding : ℤ) ≤ band.upper) →
    ∀ forward : Bool, (if forward then B.upper movie ≠ A.upper movie else B.lower movie ≠ A.lower movie) →
      Nonempty (OrientedScheduledRunPacket P A B movie normal M bottom top
        (bound + 2 * basePadding + (M : ℕ)) a K band forward) := by
  obtain ⟨D₁, hD₁, up⟩ := hP.exists_upper_directionalRunWrapper_four movie normal hne
  obtain ⟨D₂, _, down⟩ := hP.exists_lower_directionalRunWrapper_four movie normal hne
  refine ⟨max D₁ D₂, hD₁.trans_le (le_max_left _ _), fun M hM hThreshold => ?_⟩
  obtain ⟨g₁, pad₁, a₁, K₁, hg₁, ha₁, up⟩ := up M hM ((le_max_left _ _).trans hThreshold)
  obtain ⟨g₂, pad₂, a₂, K₂, hg₂, ha₂, down⟩ := down M hM ((le_max_right _ _).trans hThreshold)
  let minimum := max g₁ g₂
  let padding := max pad₁ pad₂
  let a := min a₁ a₂
  let K := max K₁ K₂
  have h₁ : g₁ ≤ minimum := le_max_left _ _
  have h₂ : g₂ ≤ minimum := le_max_right _ _
  have hp₁ : pad₁ ≤ padding := le_max_left _ _
  have hp₂ : pad₂ ≤ padding := le_max_right _ _
  have hA₁ : (a : ℤ) ≤ a₁ := Int.ofNat_le.mpr (min_le_left _ _)
  have hA₂ : (a : ℤ) ≤ a₂ := Int.ofNat_le.mpr (min_le_right _ _)
  refine ⟨minimum, padding, a, K, hg₁.trans_le h₁,
    lt_min (hg₁.trans_le ha₁) (hg₂.trans_le ha₂), ?_⟩
  intro basePadding margin bound clearance hPad hClear A B hGeom hWide bottom top band hStart hEnd hLo hHi forward hAllowed
  let start := directionalRunWindowLower A B movie band
  let finish := directionalRunWindowUpper A B movie band
  obtain ⟨hL, _, _, hU, _, _, _, hWindow⟩ := directionalRunWindow_geometry A B movie normal hne M minimum
    bound clearance bottom top padding band hGeom (hWide movie hne.symm) ⟨hStart, hEnd⟩ hLo hHi
  have hBand := directionalRunWindow_in_runBand A B movie bottom top padding band hStart hEnd hLo hHi
  change runBandLower A movie bottom band ≤ start ∧ finish ≤ runBandUpper A movie top band at hBand
  have hOrd (j : Fin 4) (hj : j ≠ normal) (_ : j ≠ movie) := hWide j hj
  cases forward
  · change B.lower movie ≠ A.lower movie at hAllowed
    have hFront : start + (pad₂ : ℤ) ≤ B.lower movie := by
      have hh := hLo
      rw [if_neg hAllowed] at hh
      change start + (pad₂ : ℤ) ≤ _
      have hs : start = band.lower := if_neg hAllowed
      rw [hs]
      have hp : (pad₂ : ℤ) ≤ padding := Int.ofNat_le.mpr hp₂
      omega
    have hBack : finish = B.upper movie ∨ B.upper movie + (pad₂ : ℤ) ≤ finish := by
      by_cases ht : B.upper movie = A.upper movie
      · exact Or.inl ((show finish = A.upper movie from if_pos ht).trans ht.symm)
      · rw [if_neg ht] at hWindow
        exact Or.inr (by have hp : (pad₂ : ℤ) ≤ padding := Int.ofNat_le.mpr hp₂; omega)
    obtain ⟨W, r, port, hW, hB, hWL, hWU, hNL, hNU, hPer, hWidth, hR, hPort, hPair, hApart, hSub, hPositive⟩ :=
      down basePadding margin bound clearance (hp₂.trans hPad) hClear A B
        (hGeom.weaken h₂ le_rfl le_rfl) hOrd start finish hL hFront hBack hU
    rw [← hWL, ← hWU] at hBand
    refine ⟨⟨W, r, port, ⟨hW, hB, ⟨hWL, hWU⟩, hBand, ⟨hNL, hNU⟩, hWidth⟩,
      hPer, hR.trans (le_max_right _ _), ?_, hPair, hApart, hSub, hPositive⟩⟩
    intro p
    obtain ⟨hl, hu, ht, hw⟩ := hPort p
    exact ⟨hl, hu, by simpa only [Bool.false_eq_true, if_false, hWL] using ht,
      fun j hj => hA₂.trans (hw j hj)⟩
  · change B.upper movie ≠ A.upper movie at hAllowed
    rw [if_neg hAllowed] at hWindow
    have hFront : start = B.lower movie ∨ start + (pad₁ : ℤ) ≤ B.lower movie :=
      hWindow.1.imp id (fun h => by have hp : (pad₁ : ℤ) ≤ padding := Int.ofNat_le.mpr hp₁; omega)
    have hBack : B.upper movie + (pad₁ : ℤ) ≤ finish :=
      by have hp : (pad₁ : ℤ) ≤ padding := Int.ofNat_le.mpr hp₁; omega
    obtain ⟨W, r, port, hW, hB, hWL, hWU, hNL, hNU, hPer, hWidth, hR, hPort, hPair, hApart, hSub, hPositive⟩ :=
      up basePadding margin bound clearance (hp₁.trans hPad) hClear A B
        (hGeom.weaken h₁ le_rfl le_rfl) hOrd start finish hL hFront hBack hU
    rw [← hWL, ← hWU] at hBand
    refine ⟨⟨W, r, port, ⟨hW, hB, ⟨hWL, hWU⟩, hBand, ⟨hNL, hNU⟩, hWidth⟩,
      hPer, hR.trans (le_max_left _ _), ?_, hPair, hApart, hSub, hPositive⟩⟩
    intro p
    obtain ⟨hl, hu, ht, hw⟩ := hPort p
    exact ⟨hl, hu, by simpa only [if_true, hWU] using ht, fun j hj => hA₁.trans (hw j hj)⟩

end ContinuousRectangleTilings
