import Theorems.RectangleTilingsDenseOutwardWorkspace

/-! Dense transport with a selected bounded extraction displacement. -/

set_option autoImplicit false
noncomputable section

namespace ContinuousRectangleTilings.ParticleBoundaryStages

open TypedParticle SparseDetours SparseDetourStages

/-- One protected workspace suffices to move an extreme particle to a
specified sparse parking site and to perform the reverse insertion. -/
theorem exists_protected_macro_parking_stage_uniform_threshold {P : Finset (Box 3)}
    (hP : TwoAxisCondition P) :
    ∃ C : ℕ, 0 < C ∧ ∀ M : ℕ, (∀ R ∈ P, ∀ i, (R i : ℕ) ∣ M) →
      ∀ (base : HalfOpenLatticeBox 2) (a : ℕ) (ha : 0 < a) (foreign : Boundary a)
      (carrierAnchor : Site 2) (sizes : Box 2) (axis : Fin 2) (I : Finset (Offset sizes))
      (source : Offset sizes) (height : Offset sizes → ℕ) (g S N B0 low high : ℕ)
      (start : ℤ) (park : Site 2),
      let B := macroGridBox carrierAnchor a sizes
      let p := macroCellAnchor carrierAnchor a source
      let Q := denseOutwardWorkspace B axis a S M
      let dense := Boundary.macroSubset carrierAnchor a ha sizes I height
      let tags := holeTags foreign.anchors
      let O := taggedHole B (square a)
      let H := low + high
      C ≤ M → C ≤ a → C ≤ low → C ≤ high → M ∣ H → 6 * C ≤ g → g ≤ S →
      isolation N M B0 a g ≤ (S : ℤ) → StageGeometry C base foreign.anchors (square a) B →
      Q.upper axis + (g : ℤ) ≤ base.upper axis →
      (∀ i ≠ axis, base.lower i + (g : ℤ) ≤ B.lower i ∧ B.upper i + (g : ℤ) ≤ base.upper i) →
      (∀ t ∈ foreign.anchors, Q.SeparatedBy (square a t) (S : ℤ)) →
      source ∉ I → (∀ o ∈ I, (o axis).val ≤ (source axis).val) →
      foreign.Fits base.finsetCells H → (∀ o ∈ I, height o ≤ H) →
      tags.card ≤ N → a ≤ B0 → (∀ i, B.upper i - B.lower i ≤ (B0 : ℤ)) →
      BoundaryMargin a g base park → (∀ i, Int.ModEq (M : ℤ) (p i) (park i)) →
      (∀ i, 2 * reach N M B0 a g + (a : ℤ) + 2 * (g : ℤ) ≤ base.upper i - base.lower i) →
      (∀ t ∈ tags, (square a park).SeparatedBy (O t) (S : ℤ)) →
      ∃ hf : Disjoint foreign.footprints dense.footprints,
        let stable := foreign.append dense hf
        let A := Boundary.single a p low
        let Z := Boundary.single a park (5 * H - high)
        ∃ hi : Disjoint stable.footprints A.footprints, ∃ ho : Disjoint stable.footprints Z.footprints,
          PositiveBoundaryStage P base.finsetCells (stable.append A hi)
            ((stable.append Z ho).shiftHeight H) ∅ start (H + 5 * H) ∧
          PositiveBoundaryStage P base.finsetCells (stable.append (Boundary.single a park low) ho)
            ((stable.append A hi).shiftHeight (5 * H)) ∅ start (5 * H + H) := by
  obtain ⟨C, hC, htransport⟩ := exists_macro_to_parking_stage_uniform_threshold hP
  refine ⟨C, hC, ?_⟩
  intro M hM base a ha foreign carrierAnchor sizes axis I source height g S N B0 low high start park
  dsimp only
  intro hCP haC hl hh hH hg hgS hIso hB hOut hSides hProtected hsrc hExtreme hFit hTypes
    hcount haB hWidth hp hpq hroom hpS
  let B := macroGridBox carrierAnchor a sizes
  let p := macroCellAnchor carrierAnchor a source
  have hpB : (square a p).IsNestedIn B := by
    have h := regularBoxCell_nested B ha (macroGrid_thick carrierAnchor a sizes)
      (macroCellIndex carrierAnchor a ha sizes source)
    rw [← macroCellBox_eq_regularCell carrierAnchor a ha sizes] at h
    exact h
  obtain ⟨D, hD, hqB, hExt, hE, hq, hqIso, hqOther⟩ :=
    exists_denseOutwardWorkspace C a S M g ha (hC.trans_le hCP) base B foreign.anchors
      (square a) p axis hB hpB hg hgS hOut hSides hProtected
  let q := p + Pi.single axis (D : ℤ)
  have hqB' : B.upper axis + (S : ℤ) ≤ q axis := hqB
  have hqEnd : B.upper axis ≤ q axis := by omega
  have hqres (i : Fin 2) : Int.ModEq (M : ℤ) (q i) (park i) := by
    have hpd : (M : ℤ) ∣ (D : ℤ) := by exact_mod_cast hD
    have hd : ((D : ℕ) : ℤ) ≡ 0 [ZMOD (M : ℤ)] := Int.modEq_zero_iff_dvd.mpr hpd
    by_cases hi : i = axis
    · subst i
      have hh' := (Int.ModEq.refl (p axis)).add hd
      exact (by simpa [q] using hh' : Int.ModEq (M : ℤ) (q axis) (p axis)).trans (hpq axis)
    · simpa [q, Pi.single_eq_of_ne hi] using hpq i
  apply htransport M hM base a ha foreign carrierAnchor sizes axis I source height D g N B0 low high
    start park hCP haC hl hh hH hD hg hE hB hExt hqEnd hsrc hExtreme hFit hTypes hcount haB hWidth
    hq hp hqres hroom
  · intro t ht
    cases t with
    | none => exact hqIso.lower_gap hIso
    | some t => exact (hqOther t (by simpa [holeTags] using ht)).lower_gap hIso
  · exact fun t ht => (hpS t ht).lower_gap hIso

end ContinuousRectangleTilings.ParticleBoundaryStages
