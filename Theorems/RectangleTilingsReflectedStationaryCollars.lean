import Theorems.RectangleTilingsStationaryCollarExports

/-! Turn stationary collar exports inward without moving their long supports. -/

set_option autoImplicit false
set_option maxHeartbeats 2500000
noncomputable section

namespace ContinuousRectangleTilings

theorem HalfOpenLatticeBox.SeparatedBy.reflect_same {d : ℕ} {A B : HalfOpenLatticeBox d} {gap : ℤ}
    (h : A.SeparatedBy B gap) (axis : Fin d) (c : ℤ) :
    (A.reflect axis c).SeparatedBy (B.reflect axis c) gap := by
  obtain ⟨j, hj⟩ := h
  refine ⟨j, ?_⟩
  by_cases he : j = axis
  · subst j
    simp only [HalfOpenLatticeBox.reflect, Function.update_self]
    rcases hj with h₁ | h₂
    · exact Or.inr (by omega)
    · exact Or.inl (by omega)
  · simpa only [HalfOpenLatticeBox.reflect, Function.update_of_ne he] using hj

theorem extrudedBox_reflect_own_height (movie : Fin 4) (start : ℤ) (height : ℕ)
    (B : HalfOpenLatticeBox 3) :
    (extrudedBox movie start height B).reflect movie (start + start + (height : ℤ)) =
      extrudedBox movie start height B := by
  apply HalfOpenLatticeBox.ext <;> funext i <;> by_cases hi : i = movie
  · subst i
    simp only [HalfOpenLatticeBox.reflect, Function.update_self, extrudedBox_normal_lower, extrudedBox_normal_upper]
    omega
  · simp [HalfOpenLatticeBox.reflect, Function.update_of_ne hi]
  · subst i
    simp only [HalfOpenLatticeBox.reflect, Function.update_self, extrudedBox_normal_lower, extrudedBox_normal_upper]
    omega
  · simp [HalfOpenLatticeBox.reflect, Function.update_of_ne hi]

open StationaryColumnCollar ProjectedArray

/-- The top cap's stationary collar fills positively with at most six
inward streams. Each stream is separated from its physical column. -/
theorem TwoAxisCondition.exists_stationaryCollarLowerExports_four {P : Finset (Box 4)}
    (hP : TwoAxisCondition P) (M : ℕ+) (hM : ∀ R ∈ P, ∀ j, (R j : ℕ) ∣ (M : ℕ)) :
    ∃ minimum : ℕ, 0 < minimum ∧ ∀ S : ℕ, ∃ W : ℕ, 0 < W ∧ (M : ℕ) ∣ W ∧ S ≤ W ∧
      ∀ (outer inner : HalfOpenLatticeBox 3) (movie : Fin 4) (start : ℤ) (height : ℕ),
      minimum ≤ height → inner.IsNestedIn outer →
      (∀ j, (minimum : ℤ) ≤ inner.upper j - inner.lower j) →
      (∀ j b, let w := annularGridInterval outer inner j (some b)
        w.2 - w.1 = 0 ∨ w.2 - w.1 = (W : ℤ)) →
      (∀ j, ∃ b : Bool, (j, b) ∈ availableFaces outer inner) →
      let faces := availableFaces outer inner
      let shell := outer.finsetCells \ inner.finsetCells
      ∃ ports : ↥faces → HalfOpenLatticeBox 4,
        let full := extrudedRegion movie start height shell
        let omitted := Finset.univ.biUnion (fun f => (ports f).finsetCells)
        faces.card ≤ 6 ∧
        (∀ f, let support := movie.succAbove f.val.1
          let w := annularGridInterval outer inner f.val.1 (some f.val.2)
          (ports f).lower support = w.1 ∧ (ports f).upper support = w.2 ∧
          (ports f).upper support - (ports f).lower support = (W : ℤ) ∧
          (ports f).lower movie = start ∧
          (∀ j ≠ support, 0 < (ports f).upper j - (ports f).lower j ∧
            (ports f).upper j - (ports f).lower j ≤ (minimum : ℤ)) ∧
          (ports f).SeparatedBy (extrudedBox movie start height inner) (S : ℤ)) ∧
        Pairwise (fun f g => Disjoint (ports f).finsetCells (ports g).finsetCells) ∧
        omitted ⊆ full ∧ FiniteRegionTiling P (full \ omitted) ∧
        finiteRegionCharge (periodPalette M) shell = 0 := by
  obtain ⟨minimum, hMin, fill⟩ := hP.exists_stationaryCollarUpperExports_four M hM
  refine ⟨minimum, hMin, fun S => ?_⟩
  obtain ⟨W, hW, hPeriod, hSW, fill⟩ := fill S
  refine ⟨W, hW, hPeriod, hSW, ?_⟩
  intro outer inner movie start height hHeight hNested hFat hWidths hAvailable faces shell
  obtain ⟨raw, hCount, hRaw, hDisj, hSub, hTile, hCharge⟩ :=
    fill outer inner movie start height hHeight hNested hFat hWidths hAvailable
  let c := start + start + (height : ℤ)
  let ports (p : ↥faces) := (raw p).reflect movie c
  let full := extrudedRegion movie start height shell
  let omitted := Finset.univ.biUnion (fun p => (ports p).finsetCells)
  let old := Finset.univ.biUnion (fun p => (raw p).finsetCells)
  have hSame : reflectRegion movie c full = full := by
    change reflectRegion movie c (extrudedRegion movie start height shell) = _
    rw [reflectRegion_movie_extruded]
    have hs : c - (start + (height : ℤ)) = start := by unfold c; omega
    rw [hs]
  have hPorts : reflectRegion movie c old = omitted := reflectRegion_biUnion_boxes movie c Finset.univ raw
  refine ⟨ports, hCount, ?_, ?_, ?_, ?_, hCharge⟩
  · intro f
    obtain ⟨hl, hu, hw, ht, hWidth, hSep⟩ := hRaw f
    have hi := Fin.succAbove_ne movie f.val.1
    have hlo : (ports f).lower (movie.succAbove f.val.1) = (raw f).lower (movie.succAbove f.val.1) := by
      simp only [ports, HalfOpenLatticeBox.reflect, Function.update_of_ne hi]
    have hup : (ports f).upper (movie.succAbove f.val.1) = (raw f).upper (movie.succAbove f.val.1) := by
      simp only [ports, HalfOpenLatticeBox.reflect, Function.update_of_ne hi]
    refine ⟨hlo.trans hl, hup.trans hu, ?_, ?_, ?_, ?_⟩
    · simpa only [hlo, hup] using hw
    · simp only [ports, HalfOpenLatticeBox.reflect, Function.update_self, c]
      omega
    · intro j hj
      have h := hWidth j hj
      by_cases he : j = movie
      · subst j
        simp only [ports, HalfOpenLatticeBox.reflect, Function.update_self]
        omega
      · simpa only [ports, HalfOpenLatticeBox.reflect, Function.update_of_ne he] using h
    · have h := hSep.reflect_same movie c
      simpa only [c, extrudedBox_reflect_own_height] using h
  · intro f g hne
    apply Finset.disjoint_left.mpr
    intro u hf hg
    rw [← reflectRegion_box, mem_reflectRegion] at hf hg
    exact Finset.disjoint_left.mp (hDisj hne) hf hg
  · change omitted ⊆ full
    rw [← hPorts, ← hSame]
    intro u hu
    exact (mem_reflectRegion _ _ _ _).mpr (hSub ((mem_reflectRegion _ _ _ _).mp hu))
  · have h := hTile.reflect movie c
    change FiniteRegionTiling P (reflectRegion movie c (full \ old)) at h
    rw [reflectRegion_sdiff, hSame, hPorts] at h
    exact h

end ContinuousRectangleTilings
