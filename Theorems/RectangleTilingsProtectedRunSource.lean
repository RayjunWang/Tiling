import Theorems.RectangleTilingsActualRunSourcePorts
import Theorems.RectangleTilingsActualSplitLowerRun
import Theorems.RectangleTilingsOrientedScheduledRunsFloor
import Theorems.RectangleTilingsDirectionalAdmissibility

/-! An oriented actual source keeps one physical reserve, and every
outlet has an independently protected far normal endpoint. -/

set_option autoImplicit false
set_option maxHeartbeats 4000000
noncomputable section

namespace ContinuousRectangleTilings

open ProjectedArray

structure ProtectedRunSource (P : Finset (Box 4)) (A B : HalfOpenLatticeBox 4)
    (movie normal : Fin 4) (M : ℕ+) (bottom top expansion a K buffer : ℕ)
    (band : EventInterval) (forward : Bool) where
  packet : ScheduledRunPortPacket P A B movie normal M bottom top expansion a K band
  normal_periodic : ∀ p, (packet.port p).lower normal < (packet.port p).upper normal ∧
    (M : ℤ) ∣ (packet.port p).upper normal - (packet.port p).lower normal
  on_face : ∀ p, (if forward then (packet.port p).upper movie else (packet.port p).lower movie) =
    (if forward then band.upper else band.lower)
  far_port_end : ∀ p, (buffer : ℤ) ≤ (packet.port p).lower normal - A.lower normal ∨
    (buffer : ℤ) ≤ A.upper normal - (packet.port p).upper normal
  boundary_ports : ∀ p,
    ((packet.port p).lower normal = B.lower normal ∨ (buffer : ℤ) ≤ (packet.port p).lower normal - B.lower normal) ∧
    ((packet.port p).upper normal = B.upper normal ∨ (buffer : ℤ) ≤ B.upper normal - (packet.port p).upper normal)

def ScheduledRunPortPacket.weakenBounds {P : Finset (Box 4)} {A B : HalfOpenLatticeBox 4}
    {movie normal : Fin 4} {M bottom top expansion a K a' K' : ℕ} {band : EventInterval}
    (Q : ScheduledRunPortPacket P A B movie normal M bottom top expansion a K band)
    (ha : a' ≤ a) (hK : K ≤ K') :
    ScheduledRunPortPacket P A B movie normal M bottom top expansion a' K' band where
  toScheduledRunFootprint := Q.toScheduledRunFootprint
  count := Q.count
  port := Q.port
  count_le := Q.count_le.trans hK
  port_normal := Q.port_normal
  port_minimum := fun p j hj => (Int.ofNat_le.mpr ha).trans (Q.port_minimum p j hj)
  port_disjoint := Q.port_disjoint
  avoids_hole := Q.avoids_hole
  footprint := Q.footprint
  positive := Q.positive

def ProtectedRunSource.sourcePorts {P : Finset (Box 4)} {A B : HalfOpenLatticeBox 4}
    {movie normal : Fin 4} {M : ℕ+} {bottom top expansion a K buffer : ℕ}
    {band : EventInterval} {forward : Bool}
    (R : ProtectedRunSource P A B movie normal M bottom top expansion a K buffer band forward)
    (ha : 0 < a) (hn : normal ≠ movie) (upper : ℕ)
    (hUp : max expansion (band.width + bottom + top) ≤ upper) :
    LiteralMoviePorts M movie (if forward then band.upper else band.lower) upper K forward R.packet.ports :=
  R.packet.toLiteralPorts ha hn upper hUp forward _ R.normal_periodic R.on_face

theorem TwoAxisCondition.exists_uniform_protectedRunSource_four {P : Finset (Box 4)}
    (hP : TwoAxisCondition P) (movie normal : Fin 4) (hn : normal ≠ movie) :
    ∃ threshold : ℕ, 0 < threshold ∧
    ∀ (M : ℕ+) (_hM : ∀ R ∈ P, ∀ j, (R j : ℕ) ∣ (M : ℕ)), threshold ≤ (M : ℕ) → ∀ floor : ℕ,
    ∃ minimum a K extra : ℕ, 0 < minimum ∧ floor ≤ minimum ∧ floor ≤ a ∧ 0 < a ∧
    ∀ gapFloor : ℕ, ∃ padding : ℕ,
    ∀ guard : ℕ, ∃ baseMinimum : ℕ,
    ∀ (A B : HalfOpenLatticeBox 4) (bottom top basePadding margin bound clearance buffer : ℕ)
      (band : EventInterval),
      0 < buffer → baseMinimum ≤ basePadding → basePadding + (M : ℕ) + margin ≤ clearance →
      DirectionalHoleAdmissible A B movie M minimum bound clearance (.baseRun normal hn) →
      (∀ j ≠ normal, (bound : ℤ) < A.upper j - A.lower j) →
      2 * (buffer : ℤ) + 2 * (max minimum buffer : ℤ) + (M : ℤ) ≤ A.upper normal - A.lower normal →
      A.lower movie + (bottom : ℤ) ≤ band.lower → band.upper ≤ A.upper movie - (top : ℤ) →
      (if B.lower movie = A.lower movie then band.lower = A.lower movie + (bottom : ℤ)
        else band.lower + (padding : ℤ) ≤ B.lower movie) →
      (if B.upper movie = A.upper movie then band.upper = A.upper movie - (top : ℤ)
        else B.upper movie + (padding : ℤ) ≤ band.upper) →
      ∀ forward : Bool, (if forward then B.upper movie ≠ A.upper movie else B.lower movie ≠ A.lower movie) →
        ∃ R : ProtectedRunSource P A B movie normal M bottom top
            (bound + 2 * basePadding + (M : ℕ)) a K buffer band forward,
          (∀ p j, j ≠ normal →
            (R.packet.port p).upper j - (R.packet.port p).lower j ≤
              (extra : ℤ)) ∧
          (Pairwise fun p q => (R.packet.port p).SeparatedBy (R.packet.port q) (gapFloor : ℤ)) ∧
          ∃ S : RunPortSupportGroups R.packet.port movie normal guard, S.HasBoundedFootprints padding := by
  obtain ⟨D₀, hD₀, unsplit⟩ := hP.exists_oriented_scheduledRunPacket_four_withFloor_and_bound movie normal hn
  obtain ⟨D₁, _, splitUp⟩ := hP.exists_uniform_scheduled_splitUpperRunPacket_four movie normal hn
  obtain ⟨D₂, _, splitDown⟩ := hP.exists_uniform_scheduled_splitLowerRunPacket_four movie normal hn
  let threshold := max D₀ (max D₁ D₂)
  refine ⟨threshold, hD₀.trans_le (le_max_left _ _), fun M hM hD floor => ?_⟩
  obtain ⟨g₀, a₀, K₀, extra₀, hg₀, hfg₀, hfa₀, ha₀, unsplit⟩ :=
    unsplit M hM ((le_max_left _ _).trans hD) floor
  obtain ⟨g₁, a₁, K₁, hg₁, hfg₁, hga₁, splitUp⟩ :=
    splitUp M hM ((le_max_left _ _).trans ((le_max_right _ _).trans hD)) floor
  obtain ⟨g₂, a₂, K₂, hg₂, hfg₂, hga₂, splitDown⟩ :=
    splitDown M hM ((le_max_right _ _).trans ((le_max_right _ _).trans hD)) floor
  let minimum := max g₀ (max g₁ g₂)
  let a := min a₀ (min a₁ a₂)
  let K := max K₀ (max (2 * K₁) (2 * K₂))
  let extra := max extra₀ (2 * (max a₁ a₂ * (M : ℕ)))
  have splitExtra (d : ℕ) (hd : d ≤ max a₁ a₂) : 2 * ((d * (M : ℕ) : ℕ) : ℤ) ≤ (extra : ℤ) := by
    have h : 2 * (d * (M : ℕ)) ≤ extra :=
      (Nat.mul_le_mul_left 2 (Nat.mul_le_mul_right (M : ℕ) hd)).trans (le_max_right _ _)
    exact_mod_cast h
  have hg0 : g₀ ≤ minimum := le_max_left _ _
  have hg1 : g₁ ≤ minimum := (le_max_left _ _).trans (le_max_right _ _)
  have hg2 : g₂ ≤ minimum := (le_max_right _ _).trans (le_max_right _ _)
  have ha0 : a ≤ a₀ := min_le_left _ _
  have ha1 : a ≤ a₁ := (min_le_right _ _).trans (min_le_left _ _)
  have ha2 : a ≤ a₂ := (min_le_right _ _).trans (min_le_right _ _)
  have hK0 : K₀ ≤ K := le_max_left _ _
  have hK1 : 2 * K₁ ≤ K := (le_max_left _ _).trans (le_max_right _ _)
  have hK2 : 2 * K₂ ≤ K := (le_max_right _ _).trans (le_max_right _ _)
  refine ⟨minimum, a, K, extra, hg₀.trans_le hg0, hfg₀.trans hg0,
    le_min hfa₀ (le_min (hfg₁.trans hga₁) (hfg₂.trans hga₂)),
    lt_min ha₀ (lt_min (hg₁.trans_le hga₁) (hg₂.trans_le hga₂)), fun gapFloor => ?_⟩
  obtain ⟨p₀, unsplit⟩ := unsplit gapFloor
  obtain ⟨p₁, splitUp⟩ := splitUp gapFloor
  obtain ⟨p₂, splitDown⟩ := splitDown gapFloor
  let padding := max p₀ (max p₁ p₂)
  have hp0 : p₀ ≤ padding := le_max_left _ _
  have hp1 : p₁ ≤ padding := (le_max_left _ _).trans (le_max_right _ _)
  have hp2 : p₂ ≤ padding := (le_max_right _ _).trans (le_max_right _ _)
  refine ⟨padding, fun guard => ?_⟩
  obtain ⟨base₁, splitUp⟩ := splitUp guard
  obtain ⟨base₂, splitDown⟩ := splitDown guard
  let baseMinimum := max padding (max base₁ base₂)
  refine ⟨baseMinimum, ?_⟩
  intro A B bottom top basePadding margin bound clearance buffer band hBuffer hBase hClear
    hGeom hWide hAmbient hBandL hBandU hLow hHigh forward hDirection
  have hPad : padding ≤ basePadding := (le_max_left _ _).trans hBase
  have hLo (d : ℕ) (hd : d ≤ padding) : if B.lower movie = A.lower movie then
      band.lower = A.lower movie + (bottom : ℤ) else band.lower + (d : ℤ) ≤ B.lower movie := by
    split_ifs at hLow ⊢ with h
    · exact hLow
    · have hh : (d : ℤ) ≤ padding := Int.ofNat_le.mpr hd
      omega
  have hHi (d : ℕ) (hd : d ≤ padding) : if B.upper movie = A.upper movie then
      band.upper = A.upper movie - (top : ℤ) else B.upper movie + (d : ℤ) ≤ band.upper := by
    split_ifs at hHigh ⊢ with h
    · exact hHigh
    · have hh : (d : ℤ) ≤ padding := Int.ofNat_le.mpr hd
      omega
  have hPos : B.lower normal < B.upper normal := by
    exact sub_pos.mp ((Int.natCast_pos.mpr (hg₀.trans_le hg0)).trans_le (hGeom.minimum_width normal))
  by_cases hFar : (buffer : ℤ) ≤ B.lower normal - A.lower normal ∨
      (buffer : ℤ) ≤ A.upper normal - B.upper normal
  · obtain ⟨old, hPortBound, hProtected, hSpread⟩ := unsplit basePadding margin bound clearance (hp0.trans hPad) hClear A B
      (hGeom.weaken hg0 le_rfl le_rfl) hWide bottom top band hBandL hBandU (hLo p₀ hp0) (hHi p₀ hp0) forward hDirection
    obtain ⟨hPeriods, hFace⟩ := old.toRunPortPacket_sourceReadback hn hPos
    let packet := old.toRunPortPacket.weakenBounds ha0 hK0
    have groups := RunPortSupportGroups.of_common old.port movie normal guard (B.lower normal) (B.upper normal)
      (fun p => ⟨(old.port_geometry p).1, (old.port_geometry p).2.1⟩)
    have hGroup : groups.HasBoundedFootprints padding :=
      fun p q _ j hn hm => (hSpread p q j hn hm).trans (Int.ofNat_le.mpr hp0)
    refine ⟨⟨packet, hPeriods, ?_, ?_, ?_⟩, ?_, hProtected, groups, hGroup⟩
    · intro p
      have h := hFace p
      cases forward
      · change B.lower movie ≠ A.lower movie at hDirection
        simpa only [Bool.false_eq_true, if_false, directionalRunWindowLower, if_neg hDirection] using h
      · change B.upper movie ≠ A.upper movie at hDirection
        simpa only [if_true, directionalRunWindowUpper, if_neg hDirection] using h
    · intro p
      change (buffer : ℤ) ≤ (old.port p).lower normal - A.lower normal ∨
        (buffer : ℤ) ≤ A.upper normal - (old.port p).upper normal
      rwa [(old.port_geometry p).1, (old.port_geometry p).2.1]
    · intro p
      exact ⟨Or.inl (old.port_geometry p).1, Or.inl (old.port_geometry p).2.1⟩
    · intro p j hj
      have he : (extra₀ : ℤ) ≤ (extra : ℤ) := Int.ofNat_le.mpr (le_max_left _ _)
      exact (hPortBound p j hj).trans he
  have hLen : 2 * (max minimum buffer : ℤ) + (M : ℤ) ≤ B.upper normal - B.lower normal := by
    push_neg at hFar
    omega
  let start := directionalRunWindowLower A B movie band
  let finish := directionalRunWindowUpper A B movie band
  have hL : A.lower movie ≤ start := by
    unfold start directionalRunWindowLower
    split <;> omega
  have hU : finish ≤ A.upper movie := by
    unfold finish directionalRunWindowUpper
    split <;> omega
  have hBand := directionalRunWindow_in_runBand A B movie bottom top padding band hBandL hBandU hLow hHigh
  have hSize (g : ℕ) (hg : g ≤ minimum) :
      2 * (max g buffer : ℤ) + (M : ℤ) ≤ B.upper normal - B.lower normal := by
    have h : (g : ℤ) ≤ minimum := Int.ofNat_le.mpr hg
    have hh : max (g : ℤ) (buffer : ℤ) ≤ max (minimum : ℤ) (buffer : ℤ) := max_le_max_right _ h
    omega
  cases forward
  · change B.lower movie ≠ A.lower movie at hDirection
    have hStart : start = band.lower := if_neg hDirection
    have hBefore : start + (p₂ : ℤ) ≤ B.lower movie := by
      rw [hStart]
      simpa only [if_neg hDirection] using hLo p₂ hp2
    have hAfter : finish = B.upper movie ∨ B.upper movie + (p₂ : ℤ) ≤ finish := by
      by_cases hc : B.upper movie = A.upper movie
      · exact Or.inl (by simp [finish, directionalRunWindowUpper, hc])
      · right
        simpa only [finish, directionalRunWindowUpper, if_neg hc] using hHi p₂ hp2
    have hbase : base₂ ≤ basePadding := ((le_max_right _ _).trans (le_max_right _ _)).trans hBase
    obtain ⟨packet, hPr, hFace, hEnds, hBoundary, hPortBound, _, _, hProtected, ⟨groups, hGroup⟩, _⟩ :=
      splitDown A B bottom top basePadding margin bound clearance buffer band hBuffer hbase hClear
        (hGeom.weaken hg2 le_rfl le_rfl) (fun j hj _ => hWide j hj) (hSize g₂ hg2)
        hL hU hBand.1 hBand.2 hBefore hAfter
    refine ⟨⟨packet.weakenBounds ha2 hK2, hPr, fun p => (hFace p).trans hStart, hEnds, hBoundary⟩,
      ?_, hProtected, groups, hGroup.weaken hp2⟩
    intro p j hj
    exact (hPortBound p j hj).trans (splitExtra a₂ (le_max_right _ _))
  · change B.upper movie ≠ A.upper movie at hDirection
    have hFinish : finish = band.upper := if_neg hDirection
    have hAfter : B.upper movie + (p₁ : ℤ) ≤ finish := by
      rw [hFinish]
      simpa only [if_neg hDirection] using hHi p₁ hp1
    have hBefore : start = B.lower movie ∨ start + (p₁ : ℤ) ≤ B.lower movie := by
      by_cases hc : B.lower movie = A.lower movie
      · exact Or.inl (by simp [start, directionalRunWindowLower, hc])
      · right
        simpa only [start, directionalRunWindowLower, if_neg hc] using hLo p₁ hp1
    have hbase : base₁ ≤ basePadding := ((le_max_left _ _).trans (le_max_right _ _)).trans hBase
    obtain ⟨packet, hPr, hFace, hEnds, hBoundary, hPortBound, _, _, hProtected, ⟨groups, hGroup⟩, _⟩ :=
      splitUp A B bottom top basePadding margin bound clearance buffer band hBuffer hbase hClear
        (hGeom.weaken hg1 le_rfl le_rfl) (fun j hj _ => hWide j hj) (hSize g₁ hg1)
        hL hU hBand.1 hBand.2 hBefore hAfter
    refine ⟨⟨packet.weakenBounds ha1 hK1, hPr, fun p => (hFace p).trans hFinish, hEnds, hBoundary⟩,
      ?_, hProtected, groups, hGroup.weaken hp1⟩
    intro p j hj
    exact (hPortBound p j hj).trans (splitExtra a₁ (le_max_left _ _))

end ContinuousRectangleTilings
