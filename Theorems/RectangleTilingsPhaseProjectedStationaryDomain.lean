import Theorems.RectangleTilingsPhaseCollectorReadback
import Theorems.RectangleTilingsStreamBalance

/-! Recover the exact projected domain at each phase block, even when
the stationary cells were chosen with shared internal faces. -/

set_option autoImplicit false
set_option maxHeartbeats 3700000
noncomputable section

namespace ContinuousRectangleTilings

theorem projectedRegionSlice_box_of_inside (B : HalfOpenLatticeBox 4)
    (i : Fin 4) (z : ℤ) (hLo : B.lower i ≤ z) (hHi : z < B.upper i) :
    projectedRegionSlice i z B.finsetCells = (projectedLatticeBox B i).finsetCells := by
  ext v
  rw [mem_projectedRegionSlice, HalfOpenLatticeBox.mem_finsetCells_iff,
    HalfOpenLatticeBox.mem_finsetCells_iff]
  constructor
  · intro h j
    simpa only [projectedLatticeBox, Fin.removeNth, Fin.insertNth_apply_succAbove] using h (i.succAbove j)
  · intro h j
    obtain he | ⟨k, rfl⟩ := Fin.eq_self_or_eq_succAbove i j
    · subst j
      simpa only [Fin.insertNth_apply_same] using And.intro hLo hHi
    · simpa only [projectedLatticeBox, Fin.removeNth, Fin.insertNth_apply_succAbove] using h k

theorem TwoAxisCondition.phaseProjectedStationary_domain_readback_four
    {P : Finset (Box 4)} (hP : TwoAxisCondition P) (M : ℕ+)
    (hM : ∀ R ∈ P, ∀ j, (R j : ℕ) ∣ (M : ℕ))
    {ι : Type} (I : Finset ι) (C : ι → HalfOpenLatticeBox 3)
    (A : HalfOpenLatticeBox 3) (movie : Fin 4) (axis : Fin 3)
    (time : ℤ) (height : ℕ) (hHeight : (M : ℕ) ∣ height)
    (start finish anchor z : ℤ)
    (hStart : A.lower axis ≤ start) (hFinish : finish ≤ A.upper axis)
    (hAt : start ≤ z ∧ z < finish) (hPhase : z ≡ anchor [ZMOD (M : ℤ)])
    (hAligned : ∀ p ∈ I, max start ((C p).lower axis) ≡ anchor [ZMOD (M : ℤ)] ∧
      min finish ((C p).upper axis) ≡ anchor [ZMOD (M : ℤ)]) :
    let target := movie.succAbove axis
    let ambient := extrudedBox movie time height A
    let lifted (p : ι) := extrudedBox movie time height (C p)
    let lower (p : ι) := max start ((lifted p).lower target)
    let upper (p : ι) := min finish ((lifted p).upper target)
    let projected (p : ι) := projectedLatticeBox (phaseNormalClip (lifted p) target start finish) target
    let active := I.filter fun p => lower p ≤ z ∧ z + (M : ℤ) ≤ upper p
    let removed := I.biUnion fun p => (C p).finsetCells
    let domain := (projectedLatticeBox ambient target).finsetCells \ active.biUnion (fun p => (projected p).finsetCells)
    projectedRegionSlice target z (extrudedRegion movie time height (A.finsetCells \ removed)) = domain ∧
      finiteRegionCharge (ContinuousRectangleTilings.deleteAxisPalette P target) domain = 0 := by
  classical
  intro target ambient lifted lower upper projected active removed domain
  have hNe : target ≠ movie := Fin.succAbove_ne movie axis
  have hAmbientLo : ambient.lower target ≤ z := by
    simpa only [ambient, target, extrudedBox_transverse_lower] using hStart.trans hAt.1
  have hAmbientHi : z < ambient.upper target := by
    simpa only [ambient, target, extrudedBox_transverse_upper] using hAt.2.trans_le hFinish
  let aligned := I.filter fun p => lower p ≤ upper p
  let width (p : ι) := (upper p - lower p).toNat
  obtain ⟨hWidth, _, hRead⟩ := phaseNormalClip_stationaryFamily I C movie target hNe time height M hHeight start finish
  change
    (∀ p ∈ aligned, lower p + (width p : ℤ) = upper p ∧
      ∃ j, (M : ℤ) ∣ (projected p).upper j - (projected p).lower j) at hWidth
  change
    (aligned.biUnion fun p => extrudedRegion target (lower p) (width p) (projected p).finsetCells) =
    (I.biUnion fun p => (lifted p).finsetCells).filter (fun u => start ≤ u target ∧ u target < finish) at hRead
  have hLifted : I.biUnion (fun p => (lifted p).finsetCells) = extrudedRegion movie time height removed := by
    simp only [lifted, ← extrudedRegion_box, removed, extrudedRegion_biUnion]
  rw [hLifted] at hRead
  have hNoClip (U : Finset (Site 4)) :
      projectedRegionSlice target z (U.filter (fun u => start ≤ u target ∧ u target < finish)) =
        projectedRegionSlice target z U := by
    ext v
    simp only [mem_projectedRegionSlice, Finset.mem_filter, Fin.insertNth_apply_same, hAt.1, hAt.2, and_true]
  have hActive : activeProjectedPorts aligned lower width z = active := by
    ext p
    simp only [activeProjectedPorts, active, aligned, Finset.mem_filter]
    constructor
    · rintro ⟨⟨hp, hOrder⟩, hL, hU⟩
      have ha : p ∈ aligned := Finset.mem_filter.mpr ⟨hp, hOrder⟩
      have hEnd : lower p + (width p : ℤ) = upper p := (hWidth p ha).1
      have hUpper : z < upper p := hEnd ▸ hU
      have hEnds : lower p ≡ anchor [ZMOD (M : ℤ)] ∧ upper p ≡ anchor [ZMOD (M : ℤ)] := by
        simpa only [lower, upper, target, lifted, extrudedBox_transverse_lower,
          extrudedBox_transverse_upper] using hAligned p hp
      have hinside := phaseBlock_inside_or_disjoint (M : ℕ) M.pos anchor (lower p) (upper p) z
        hEnds.1 hEnds.2 hPhase
      rcases hinside with h | h | h
      · have qm : (0 : ℤ) < (M : ℤ) := by exact_mod_cast M.pos
        omega
      · omega
      · exact ⟨hp, hL, h.2⟩
    · rintro ⟨hp, hl, hh⟩
      have hm : (0 : ℤ) < (M : ℤ) := by exact_mod_cast M.pos
      have hBounds : lower p ≤ upper p := by omega
      have ha : p ∈ aligned := Finset.mem_filter.mpr ⟨hp, hBounds⟩
      have hEnd : lower p + (width p : ℤ) = upper p := (hWidth p ha).1
      exact ⟨⟨hp, hBounds⟩, hl, by rw [hEnd]; omega⟩
  have hRemoved : projectedRegionSlice target z (extrudedRegion movie time height removed) =
      active.biUnion (fun p => (projected p).finsetCells) := by
    rw [← hNoClip, ← hRead, projectedRegionSlice_extrudedRegion_biUnion, hActive]
  have hDomain : projectedRegionSlice target z (extrudedRegion movie time height (A.finsetCells \ removed)) = domain := by
    rw [extrudedRegion_sdiff_set, projectedRegionSlice_sdiff, extrudedRegion_box,
      projectedRegionSlice_box_of_inside ambient target z hAmbientLo hAmbientHi, hRemoved]
  refine ⟨hDomain, ?_⟩
  rw [← hDomain]
  exact hP.projectedSlice_extruded_off_normal M hM movie target hNe.symm time z height hHeight _

end ContinuousRectangleTilings