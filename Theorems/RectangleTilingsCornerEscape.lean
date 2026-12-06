import Theorems.RectangleTilingsDenseOutwardWorkspace

/-!
# Positive escape from a lower-corner carrier

The remaining occupied macro cells wait while the selected square makes
its second, tangential move. The sweep may start at the outer face.
-/

set_option autoImplicit false
noncomputable section

namespace ContinuousRectangleTilings
open TypedParticle SparseDetours SparseDetourStages

private theorem nested_trans {A B C : HalfOpenLatticeBox 2} (hAB : A.IsNestedIn B)
    (hBC : B.IsNestedIn C) : A.IsNestedIn C :=
  fun i => ⟨(hBC i).1.trans (hAB i).1, (hAB i).2.1, (hAB i).2.2.trans (hBC i).2.2⟩

namespace SparseDetourStages

/-- Add a new sweep to the stationary holes of an existing punctured
background, retaining its old carrier as an additional stationary hole. -/
theorem StageGeometry.add_sweep {ι : Type} {C : ℕ} {base B W : HalfOpenLatticeBox 2}
    {T : Finset ι} {O : ι → HalfOpenLatticeBox 2}
    (G : StageGeometry C base T O B) (hB : ∀ i, (C : ℤ) ≤ B.upper i - B.lower i)
    (hW : W.IsNestedIn base)
    (hlo : ∀ i, W.lower i = base.lower i ∨ (C : ℤ) ≤ W.lower i - base.lower i)
    (hhi : ∀ i, W.upper i = base.upper i ∨ (C : ℤ) ≤ base.upper i - W.upper i)
    (hclear : ∀ t ∈ holeTags T, W.SeparatedBy (taggedHole B O t) (6 * (C : ℤ))) :
    StageGeometry C base (holeTags T) (taggedHole B O) W := by
  refine ⟨G.baseThick, ?_, ?_, ?_, ?_, ?_⟩
  · intro t ht
    cases t with
    | none => exact hW
    | some t => exact G.nested t (by simpa [holeTags] using ht)
  · intro t ht
    cases t with
    | none => exact hB
    | some t => exact G.stationaryThick t (by simpa [holeTags] using ht)
  · intro t ht
    cases t with
    | none => exact hlo
    | some t => exact G.lowerGap t (by simpa [holeTags] using ht)
  · intro t ht
    cases t with
    | none => exact hhi
    | some t => exact G.upperGap t (by simpa [holeTags] using ht)
  · intro t ht s hs hne
    cases t with
    | none =>
      cases s with
      | none => exact (hne rfl).elim
      | some s => exact hclear s (by simpa [holeTags] using hs)
    | some t =>
      cases s with
      | none =>
        obtain ⟨i, hi | hi⟩ := hclear t (by simpa [holeTags] using ht)
        · exact ⟨i, Or.inr hi⟩
        · exact ⟨i, Or.inl hi⟩
      | some s =>
        exact G.separated t (by simpa [holeTags] using ht) s (by simpa [holeTags] using hs)
          (fun he => hne (congrArg some he))

end SparseDetourStages

namespace ParticleBoundaryStages

private theorem square_nested_swept (a : ℕ) (q r : Site 2) :
    (square a q).IsNestedIn (sweptRectangle a q r) := by
  intro i
  change min (q i) (r i) ≤ q i ∧ q i ≤ q i + (a : ℤ) ∧
    q i + (a : ℤ) ≤ max (q i) (r i) + (a : ℤ)
  have h := le_max_left (q i) (r i)
  exact ⟨min_le_left _ _, le_add_of_nonneg_right (Int.natCast_nonneg _), by omega⟩

/-- A straight isolated sweep, possibly touching a base face, gives
positive stages in both directions with a fixed occupied macro array. -/
theorem exists_denseCarrierStraight_uniform_threshold {P : Finset (Box 3)}
    (hP : TwoAxisCondition P) :
    ∃ C : ℕ, 0 < C ∧ ∀ (M : ℕ), (∀ R ∈ P, ∀ i, (R i : ℕ) ∣ M) →
      ∀ (base : HalfOpenLatticeBox 2) (a : ℕ) (ha : 0 < a) (foreign : Boundary a)
      (carrier : Site 2) (sizes : Box 2) (I : Finset (Offset sizes)) (height : Offset sizes → ℕ)
      (low high : ℕ) (start : ℤ) (q r : Site 2),
      let B := macroGridBox carrier a sizes
      let dense := Boundary.macroSubset carrier a ha sizes I height
      let H := low + high
      C ≤ M → C ≤ a → C ≤ low → C ≤ high → M ∣ H →
      (q 0 = r 0 ∨ q 1 = r 1) → (∀ i, Int.ModEq (M : ℤ) (q i) (r i)) →
      StageGeometry C base (holeTags foreign.anchors) (taggedHole B (square a))
        (sweptRectangle a q r) →
      foreign.Fits base.finsetCells H → (∀ o ∈ I, height o ≤ H) →
      ∃ hf : Disjoint foreign.footprints dense.footprints,
        let stable := foreign.append dense hf
        let A := Boundary.single a q low
        let Z := Boundary.single a r low
        ∃ hi : Disjoint stable.footprints A.footprints, ∃ ho : Disjoint stable.footprints Z.footprints,
          PositiveBoundaryStage P base.finsetCells (stable.append A hi)
            (stable.append Z ho) ∅ start H ∧
          PositiveBoundaryStage P base.finsetCells (stable.append Z ho)
            (stable.append A hi) ∅ start H := by
  obtain ⟨CI, hCI, hidle⟩ := exists_denseIdle_threshold hP (leastSidePeriod P)
    (fun _ hR => side_dvd_leastSidePeriod hR 0)
  obtain ⟨CM, _, hmotion⟩ := exists_straight_square_stage_uniform_threshold hP
  let C := max CI CM
  have hIC : CI ≤ C := le_max_left _ _
  have hMC : CM ≤ C := le_max_right _ _
  refine ⟨C, hCI.trans_le hIC, ?_⟩
  intro M hM base a ha foreign carrier sizes I height low high start q r
  dsimp only
  intro hPeriod haC hl hh hH hstraight hres G hFit hheight
  let H := low + high
  let B := macroGridBox carrier a sizes
  let W := sweptRectangle a q r
  let dense := Boundary.macroSubset carrier a ha sizes I height
  let tags := holeTags foreign.anchors
  let O := taggedHole B (square a)
  let indices := I.map (macroCellIndex carrier a ha sizes).toEmbedding
  have hC0 : (0 : ℤ) ≤ 6 * (C : ℤ) := by positivity
  have hWidth := macroGrid_thick carrier a sizes
  have hW : W.IsNestedIn base := G.nested none (by simp [holeTags])
  have hSB : W.SeparatedBy B (6 * (C : ℤ)) :=
    G.separated none (by simp [holeTags]) (some none) (by simp [holeTags]) (by simp)
  have hBSub : B.finsetCells ⊆ base.finsetCells :=
    (G.nested (some none) (by simp [holeTags])).finsetCells_subset
  have hDCells : dense.footprints = indices.biUnion fun k => (regularBoxCell B a k).finsetCells :=
    Boundary.macroSubset_regular_footprints _ _ _ _ _ _
  have hDB : dense.footprints ⊆ B.finsetCells := by
    rw [hDCells]
    intro u hu
    obtain ⟨j, _, hj⟩ := Finset.mem_biUnion.mp hu
    exact regularBoxCell_subset B a ha hWidth j hj
  have hBF : Disjoint B.finsetCells foreign.footprints := by
    apply Finset.disjoint_left.mpr
    intro u hu hv
    obtain ⟨t, ht, htu⟩ := Finset.mem_biUnion.mp hv
    have hs : B.SeparatedBy (square a t) (6 * (C : ℤ)) :=
      G.separated (some none) (by simp [holeTags]) (some (some t))
        (by simpa [holeTags] using ht) (by simp)
    exact Finset.disjoint_left.mp (hs.disjoint_finsetCells hC0) hu htu
  have hWF : Disjoint W.finsetCells foreign.footprints := by
    apply Finset.disjoint_left.mpr
    intro u hu hv
    obtain ⟨t, ht, htu⟩ := Finset.mem_biUnion.mp hv
    have hs : W.SeparatedBy (square a t) (6 * (C : ℤ)) :=
      G.separated none (by simp [holeTags]) (some (some t))
        (by simpa [holeTags] using ht) (by simp)
    exact Finset.disjoint_left.mp (hs.disjoint_finsetCells hC0) hu htu
  have hq : (square a q).finsetCells ⊆ W.finsetCells := (square_nested_swept a q r).finsetCells_subset
  have hr : (square a r).finsetCells ⊆ W.finsetCells := by
    change (square a r).finsetCells ⊆ (sweptRectangle a q r).finsetCells
    rw [sweptRectangle_comm]
    exact (square_nested_swept a r q).finsetCells_subset
  have hWait := hidle B a indices start H (hIC.trans haC) hWidth ((leastSidePeriod_dvd hM).trans hH)
  rw [← hDCells] at hWait
  have hMove := hmotion M hM base tags O a low high start q r
    (hMC.trans hPeriod) (hMC.trans haC) (hMC.trans hl) (hMC.trans hh) hH hstraight hres (G.mono hMC)
  have hG' : StageGeometry C base tags O (sweptRectangle a r q) := by rwa [sweptRectangle_comm]
  have hBack := hmotion M hM base tags O a low high start r q
    (hMC.trans hPeriod) (hMC.trans haC) (hMC.trans hl) (hMC.trans hh) hH
      (hstraight.imp Eq.symm Eq.symm) (fun i => (hres i).symm) (hG'.mono hMC)
  dsimp only [tags, O] at hMove hBack
  rw [tagged_union] at hMove hBack
  have hf : Disjoint foreign.footprints dense.footprints := hBF.symm.mono_right hDB
  let stable := foreign.append dense hf
  have hStable : stable.Fits base.finsetCells H :=
    Boundary.fits_append ha hf hFit (Boundary.macroSubset_fits _ _ _ _ _ _ _ _ hBSub hheight)
  have hBW := (hSB.disjoint_finsetCells hC0).symm
  have hd {v : Site 2} (hv : (square a v).finsetCells ⊆ W.finsetCells) :
      Disjoint stable.footprints (square a v).finsetCells := by
    rw [Boundary.footprints_append]
    exact Finset.disjoint_union_left.mpr ⟨hWF.symm.mono_right hv,
      (hBW.mono_left hDB).mono_right hv⟩
  have hPositive {x y : Site 2} (hx : (square a x).finsetCells ⊆ W.finsetCells)
      (hy : (square a y).finsetCells ⊆ W.finsetCells)
      (hT : FiniteRegionTiling P (region base.finsetCells (B.finsetCells ∪ foreign.footprints)
        (square a x).finsetCells (square a y).finsetCells start H low high)) :
      ∃ hi : Disjoint stable.footprints (Boundary.single a x low).footprints,
        ∃ ho : Disjoint stable.footprints (Boundary.single a y low).footprints,
          PositiveBoundaryStage P base.finsetCells
            (stable.append (Boundary.single a x low) hi)
            (stable.append (Boundary.single a y low) ho) ∅ start H := by
    have htil := sparseMotion_fill_denseCarrier base.finsetCells B.finsetCells dense.footprints
      foreign.footprints (square a x).finsetCells (square a y).finsetCells start H low high
      hBSub hDB hBF (hBW.mono_right hx) (hBW.mono_right hy) hT hWait
    have htil' : FiniteRegionTiling P (region base.finsetCells stable.footprints
        (square a x).finsetCells (square a y).finsetCells start H low high) := by
      dsimp only [stable]
      simpa only [Boundary.footprints_append, Finset.union_comm] using htil
    have hEnd : H - high = low := by dsimp [H]; omega
    obtain ⟨hi, ho, hfi, hfo, hdis, hpos⟩ := certify_single_particle_motion ha base stable x y start
      (le_refl H) hStable (hx.trans hW.finsetCells_subset) (hy.trans hW.finsetCells_subset)
      (hd hx) (hd hy) htil'
    simp only [hEnd] at ho hfo hdis hpos
    exact ⟨hi, ho, ⟨hfi, hfo, by simp, hdis, by simp, hpos⟩⟩
  obtain ⟨hi, ho, hgo⟩ := hPositive hq hr hMove
  obtain ⟨_, _, hret⟩ := hPositive hr hq hBack
  exact ⟨hf, hi, ho, hgo, hret⟩

end ParticleBoundaryStages

namespace TypedParticle

/-- One finite protected box for both moves at a lower corner. -/
def cornerEscapeWorkspace (B : HalfOpenLatticeBox 2) (a M g S : ℕ) : HalfOpenLatticeBox 2 :=
  ⟨B.lower, ![B.upper 0 + (max a S : ℕ) + (a : ℤ) + (M : ℤ),
    B.upper 1 + (g : ℤ) + (a : ℤ) + (M : ℤ)]⟩

def cornerHorizontal (p : Site 2) (D : ℕ) : Site 2 := p + Pi.single 0 (D : ℤ)

def cornerEscaped (p : Site 2) (D V : ℕ) : Site 2 := cornerHorizontal p D + Pi.single 1 (V : ℤ)

theorem cornerEscaped_modEq {M D V : ℕ} (p : Site 2) (hD : M ∣ D) (hV : M ∣ V)
    (i : Fin 2) : Int.ModEq (M : ℤ) (p i) (cornerEscaped p D V i) := by
  apply Int.modEq_iff_dvd.mpr
  fin_cases i
  · change (M : ℤ) ∣ cornerEscaped p D V 0 - p 0
    simpa [cornerEscaped, cornerHorizontal, Pi.single_eq_of_ne] using
      (Int.natCast_dvd_natCast.mpr hD)
  · change (M : ℤ) ∣ cornerEscaped p D V 1 - p 1
    simpa [cornerEscaped, cornerHorizontal, Pi.single_eq_of_ne] using
      (Int.natCast_dvd_natCast.mpr hV)

structure CornerEscapeGeometry {ι : Type} (C a M g S : ℕ)
    (base B : HalfOpenLatticeBox 2) (T : Finset ι) (O : ι → HalfOpenLatticeBox 2)
    (p : Site 2) (D V : ℕ) : Prop where
  horizontal_period : M ∣ D
  vertical_period : M ∣ V
  horizontal_clear : B.upper 0 + (S : ℤ) ≤ cornerHorizontal p D 0
  horizontal_thick : (a : ℤ) ≤ cornerHorizontal p D 0 + (a : ℤ) - B.upper 0
  horizontal_stage : StageGeometry C base T O
    (B.axisSlab 0 (B.lower 0) (cornerHorizontal p D 0 + (a : ℤ)))
  horizontal_workspace : (B.axisSlab 0 (B.lower 0) (cornerHorizontal p D 0 + (a : ℤ))).IsNestedIn
    (cornerEscapeWorkspace B a M g S)
  vertical_stage : StageGeometry C base (holeTags T) (taggedHole B O)
    (sweptRectangle a (cornerHorizontal p D) (cornerEscaped p D V))
  vertical_workspace : (sweptRectangle a (cornerHorizontal p D) (cornerEscaped p D V)).IsNestedIn
    (cornerEscapeWorkspace B a M g S)
  escaped_margin : BoundaryMargin a g base (cornerEscaped p D V)
  escaped_clear : ∀ t ∈ holeTags T,
    (square a (cornerEscaped p D V)).SeparatedBy (taggedHole B O t) (S : ℤ)

private theorem exists_escape_heights (M g : ℕ) (hM : 0 < M) (a : ℕ)
    (lower p upper : ℤ) (hp : lower ≤ p) (hu : p + a ≤ upper) :
    ∃ V : ℕ, M ∣ V ∧ lower + g ≤ p + V ∧ p + V + a ≤ upper + g + a + M := by
  let target := max 0 (lower + (g : ℤ) - p)
  obtain ⟨hd, hl, hh⟩ := roundUpMultiple_spec hM target
  let V := (roundUpMultiple M target).toNat
  have hVcast : (V : ℤ) = roundUpMultiple M target := Int.toNat_of_nonneg ((le_max_left _ _).trans hl)
  have hV : M ∣ V := Int.natCast_dvd_natCast.mp (hVcast.symm ▸ hd)
  rw [← hVcast] at hl hh
  have ht : lower + (g : ℤ) - p ≤ target := le_max_right _ _
  refine ⟨V, hV, by omega, ?_⟩
  dsimp only [target] at hh
  rcases le_total (lower + (g : ℤ) - p) 0 with h | h
  · rw [max_eq_left h] at hh
    omega
  · rw [max_eq_right h] at hh
    omega

/-- Round the outward displacement and then the tangential displacement.
The second sweep has a zero lower gap or a gap of at least one grid side. -/
theorem exists_cornerEscapeGeometry {ι : Type} (C a M g S : ℕ) (ha : 0 < a) (hM : 0 < M)
    (base : HalfOpenLatticeBox 2) (T : Finset ι) (O : ι → HalfOpenLatticeBox 2)
    (carrier : Site 2) (sizes : Box 2) (source : Offset sizes)
    (hCa : C ≤ a) (hCg : 6 * C ≤ g) (hgS : g ≤ S) (hface : carrier 1 = base.lower 1) :
    let B := macroGridBox carrier a sizes
    let Q := cornerEscapeWorkspace B a M g S
    StageGeometry C base T O B →
    (∀ i, Q.upper i + (g : ℤ) ≤ base.upper i) →
    (∀ t ∈ T, Q.SeparatedBy (O t) (S : ℤ)) →
    ∃ D V, CornerEscapeGeometry C a M g S base B T O (macroCellAnchor carrier a source) D V := by
  dsimp only
  intro G hRoom hProtected
  let B := macroGridBox carrier a sizes
  let Q := cornerEscapeWorkspace B a M g S
  let p := macroCellAnchor carrier a source
  have hFace : B.lower 1 = base.lower 1 := hface
  have hb : B.IsNestedIn base := G.nested none (by simp [holeTags])
  have hWidth := macroGrid_thick carrier a sizes
  have hp : (square a p).IsNestedIn B := by
    change (macroCellBox carrier a source).IsNestedIn B
    rw [macroCellBox_eq_regularCell carrier a ha sizes]
    exact regularBoxCell_nested B ha hWidth _
  have ha0 : (0 : ℤ) < a := by exact_mod_cast ha
  have hg0 : (0 : ℤ) ≤ g := Int.natCast_nonneg _
  have hCg' : (C : ℤ) ≤ g := by exact_mod_cast (show C ≤ g by omega)
  have hgS' : (g : ℤ) ≤ S := by exact_mod_cast hgS
  have hSC : 6 * (C : ℤ) ≤ (S : ℤ) := by exact_mod_cast hCg.trans hgS
  obtain ⟨D, hD, hx, ht, hf⟩ := exists_denseExtraction_displacement M a S hM
    (show p 0 ≤ p 0 + (a : ℤ) by omega) (show p 0 + (a : ℤ) ≤ B.upper 0 from (hp 0).2.2)
  let q := cornerHorizontal p D
  have hq0 : q 0 = p 0 + (D : ℤ) := by simp [q, cornerHorizontal]
  have hq1 : q 1 = p 1 := by simp [q, cornerHorizontal, Pi.single_eq_of_ne]
  have hIso : B.upper 0 + (S : ℤ) ≤ q 0 := by rwa [hq0]
  have hqBound : q 0 + (a : ℤ) ≤ Q.upper 0 := by
    change q 0 + (a : ℤ) ≤ B.upper 0 + (max a S : ℕ) + (a : ℤ) + (M : ℤ)
    rw [hq0]
    omega
  have hq0lo : base.lower 0 + (g : ℤ) ≤ q 0 := by
    have h := (hb 0).1
    have hw : (a : ℤ) ≤ B.upper 0 - B.lower 0 := hWidth 0
    omega
  have hq1lo : base.lower 1 ≤ q 1 := by rw [hq1, ← hFace]; exact (hp 1).1
  have hq1hi : q 1 + (a : ℤ) ≤ B.upper 1 := by rw [hq1]; exact (hp 1).2.2
  obtain ⟨V, hV, hy, hVbound⟩ := exists_escape_heights M g hM a (base.lower 1) (q 1)
    (B.upper 1) hq1lo hq1hi
  let r := cornerEscaped p D V
  have hr0 : r 0 = q 0 := by simp [r, q, cornerEscaped, Pi.single_eq_of_ne]
  have hr1 : r 1 = q 1 + (V : ℤ) := by simp [r, q, cornerEscaped]
  have hr1lo : base.lower 1 + (g : ℤ) ≤ r 1 := by rw [hr1]; exact hy
  have hr1bound : r 1 + (a : ℤ) ≤ Q.upper 1 := by
    change r 1 + (a : ℤ) ≤ B.upper 1 + (g : ℤ) + (a : ℤ) + (M : ℤ)
    rw [hr1]
    exact hVbound
  have hQR (i : Fin 2) : Q.upper i + (g : ℤ) ≤ base.upper i := hRoom i
  have hq1gap : q 1 = base.lower 1 ∨ (C : ℤ) ≤ q 1 - base.lower 1 := by
    rw [hq1]
    change carrier 1 + ((a * (source 1).val : ℕ) : ℤ) = base.lower 1 ∨
      (C : ℤ) ≤ carrier 1 + ((a * (source 1).val : ℕ) : ℤ) - base.lower 1
    rw [hface]
    by_cases hzero : (source 1).val = 0
    · exact Or.inl (by simp [hzero])
    · right
      have hle : C ≤ a * (source 1).val := hCa.trans
        (by simpa only [Nat.mul_one] using Nat.mul_le_mul_left a (show 1 ≤ (source 1).val by omega))
      simpa only [add_sub_cancel_left] using (Int.ofNat_le.mpr hle)
  let E := B.axisSlab 0 (B.lower 0) (q 0 + (a : ℤ))
  have hEL : E.lower = B.lower := by simp [E, HalfOpenLatticeBox.axisSlab]
  have hEU0 : E.upper 0 = q 0 + (a : ℤ) := by simp [E, HalfOpenLatticeBox.axisSlab]
  have hEU1 : E.upper 1 = B.upper 1 := by
    simp [E, HalfOpenLatticeBox.axisSlab, Function.update_of_ne]
  have hEN : E.IsNestedIn Q := by
    intro i
    rw [hEL]
    fin_cases i
    · change B.lower 0 ≤ B.lower 0 ∧ B.lower 0 ≤ E.upper 0 ∧ E.upper 0 ≤ Q.upper 0
      rw [hEU0]
      exact ⟨le_rfl, by have e := (hb 0).2.1; omega, hqBound⟩
    · change B.lower 1 ≤ B.lower 1 ∧ B.lower 1 ≤ E.upper 1 ∧ E.upper 1 ≤ Q.upper 1
      rw [hEU1]
      refine ⟨le_rfl, (hb 1).2.1, ?_⟩
      change B.upper 1 ≤ B.upper 1 + (g : ℤ) + (a : ℤ) + (M : ℤ)
      omega
  have hQN : Q.IsNestedIn base := by
    intro i
    have hh := hQR i
    have hi := (hEN i).2.1.trans (hEN i).2.2
    rw [hEL] at hi
    exact ⟨(hb i).1, hi, by omega⟩
  have hEgeom := G.replace_carrier (nested_trans hEN hQN)
    (fun i => by rw [hEL]; exact G.lowerGap none (by simp [holeTags]) i)
    (fun i => Or.inr (by have ht := hQR i; have hh := (hEN i).2.2; omega))
    (fun t ht => ((hProtected t ht).subbox_left hEN).lower_gap hSC)
  let W := sweptRectangle a q r
  have hWL : W.lower = q := by
    funext i
    change min (q i) (r i) = q i
    apply min_eq_left
    fin_cases i
    · change q 0 ≤ r 0
      exact hr0.symm.le
    · change q 1 ≤ r 1
      rw [hr1]
      exact le_add_of_nonneg_right (Int.natCast_nonneg _)
  have hWU : W.upper = (square a r).upper := by
    funext i
    change max (q i) (r i) + (a : ℤ) = r i + (a : ℤ)
    congr 1
    apply max_eq_right
    fin_cases i
    · change q 0 ≤ r 0
      exact hr0.symm.le
    · change q 1 ≤ r 1
      rw [hr1]
      exact le_add_of_nonneg_right (Int.natCast_nonneg _)
  have hWN : W.IsNestedIn Q := by
    intro i
    have h := ParticleBoundaryStages.square_nested_swept a q r i
    refine ⟨?_, (h.1.trans h.2.1).trans h.2.2, ?_⟩
    · rw [hWL]
      fin_cases i
      · have he := (hb 0).2.1
        change B.lower 0 ≤ q 0
        omega
      · change B.lower 1 ≤ q 1
        rw [hFace]
        exact hq1lo
    · rw [hWU]
      fin_cases i
      · change r 0 + (a : ℤ) ≤ Q.upper 0
        rw [hr0]
        exact hqBound
      · exact hr1bound
  have hWC : W.SeparatedBy B (S : ℤ) := ⟨0, Or.inr (by rw [hWL]; exact hIso)⟩
  have hWgeom := G.add_sweep (fun i => (Int.ofNat_le.mpr hCa).trans (hWidth i))
    (nested_trans hWN hQN)
    (fun i => by
      rw [hWL]
      fin_cases i
      · exact Or.inr (show (C : ℤ) ≤ q 0 - base.lower 0 by omega)
      · exact hq1gap)
    (fun i => Or.inr (by have ht := hQR i; have hh := (hWN i).2.2; omega))
    (fun t ht => by
      cases t with
      | none => exact hWC.lower_gap hSC
      | some t => exact ((hProtected t (by simpa [holeTags] using ht)).subbox_left hWN).lower_gap hSC)
  have hMargin : BoundaryMargin a g base r := by
    intro i
    have ht := hQR i
    have hh := (hWN i).2.2
    rw [hWU] at hh
    change r i + (a : ℤ) ≤ Q.upper i at hh
    refine ⟨?_, by omega⟩
    fin_cases i
    · change base.lower 0 + (g : ℤ) ≤ r 0
      rw [hr0]
      exact hq0lo
    · exact hr1lo
  have hRsub : (square a r).IsNestedIn W := by
    change (square a r).IsNestedIn (sweptRectangle a q r)
    rw [sweptRectangle_comm]
    exact ParticleBoundaryStages.square_nested_swept a r q
  have hThick : (a : ℤ) ≤ q 0 + (a : ℤ) - B.upper 0 := by rw [hq0]; omega
  refine ⟨D, V, hD, hV, hIso, hThick, hEgeom, hEN, hWgeom, hWN, hMargin, ?_⟩
  intro t ht
  cases t with
  | none => exact hWC.subbox_left hRsub
  | some t => exact ((hProtected t (by simpa [holeTags] using ht)).subbox_left hWN).subbox_left hRsub

end TypedParticle

namespace ParticleBoundaryStages

/-- Two period-aligned positive stages extract an extreme square from a
carrier attached to the lower tangential face, including a corner carrier.
The other literal particle heights are maintained at both normalized endpoints. -/
theorem exists_lowerCornerExtraction_uniform_threshold {P : Finset (Box 3)}
    (hP : TwoAxisCondition P) :
    ∃ C : ℕ, 0 < C ∧ ∀ (M : ℕ), (∀ R ∈ P, ∀ i, (R i : ℕ) ∣ M) →
      ∀ (base : HalfOpenLatticeBox 2) (a : ℕ) (ha : 0 < a) (foreign : Boundary a)
      (carrier : Site 2) (sizes : Box 2) (I : Finset (Offset sizes)) (source : Offset sizes)
      (height : Offset sizes → ℕ) (g S low high : ℕ),
      let B := macroGridBox carrier a sizes
      let W := cornerEscapeWorkspace B a M g S
      let p := macroCellAnchor carrier a source
      let dense := Boundary.macroSubset carrier a ha sizes I height
      let H := low + high
      C ≤ M → C ≤ a → C ≤ low → C ≤ high → M ∣ H → 6 * C ≤ g → g ≤ S →
      carrier 1 = base.lower 1 → StageGeometry C base foreign.anchors (square a) B →
      (∀ i, W.upper i + (g : ℤ) ≤ base.upper i) →
      (∀ t ∈ foreign.anchors, W.SeparatedBy (square a t) (S : ℤ)) →
      source ∉ I → (∀ o ∈ I, (o 0).val ≤ (source 0).val) →
      foreign.Fits base.finsetCells H → (∀ o ∈ I, height o ≤ H) →
      ∃ D V, CornerEscapeGeometry C a M g S base B foreign.anchors (square a) p D V ∧
        ∃ hf : Disjoint foreign.footprints dense.footprints,
          let stable := foreign.append dense hf
          let A := Boundary.single a p low
          let Z := Boundary.single a (cornerEscaped p D V) low
          ∃ hi : Disjoint stable.footprints A.footprints, ∃ ho : Disjoint stable.footprints Z.footprints,
            ∀ start : ℤ,
            PositiveBoundaryStage P base.finsetCells (stable.append A hi)
              ((stable.append Z ho).shiftHeight H) ∅ start (H + H) ∧
            PositiveBoundaryStage P base.finsetCells (stable.append Z ho)
              ((stable.append A hi).shiftHeight H) ∅ start (H + H) := by
  obtain ⟨CX, hCX, extract⟩ := exists_macro_extraction_boundary_stage_uniform_threshold hP
  obtain ⟨CY, _, escape⟩ := exists_denseCarrierStraight_uniform_threshold hP
  obtain ⟨CJ, join⟩ := ParticleRestGaps.exists_positive_spanning_join_uniform_threshold hP
  let C := max CX (max CY CJ)
  have hXC : CX ≤ C := le_max_left _ _
  have hYC : CY ≤ C := (le_max_left CY CJ).trans (le_max_right _ _)
  have hJC : CJ ≤ C := (le_max_right CY CJ).trans (le_max_right _ _)
  have hC : 0 < C := hCX.trans_le hXC
  refine ⟨C, hC, ?_⟩
  intro M hM base a ha foreign carrier sizes I source height g S low high
  dsimp only
  intro hCP hCa hLow hHigh hH hCg hgS hface G hRoom hWClear hSource hExtreme hFit hHeight
  obtain ⟨D, V, placement⟩ := exists_cornerEscapeGeometry C a M g S ha (hC.trans_le hCP)
    base foreign.anchors (square a) carrier sizes source hCa hCg hgS hface G hRoom hWClear
  let p := macroCellAnchor carrier a source
  let q := cornerHorizontal p D
  let r := cornerEscaped p D V
  let H := low + high
  have hDir : q 0 = r 0 := by simp [r, q, cornerEscaped, Pi.single_eq_of_ne]
  have hRes (i : Fin 2) : Int.ModEq (M : ℤ) (q i) (r i) := by
    fin_cases i
    · change Int.ModEq (M : ℤ) (q 0) (r 0)
      rw [hDir]
    · apply Int.modEq_iff_dvd.mpr
      have h : (M : ℤ) ∣ (V : ℤ) := Int.natCast_dvd_natCast.mpr placement.vertical_period
      change (M : ℤ) ∣ r 1 - q 1
      simpa [r, q, cornerEscaped] using h
  have hClear : (macroGridBox carrier a sizes).upper 0 ≤ q 0 := by
    have hh : (macroGridBox carrier a sizes).upper 0 + (S : ℤ) ≤ q 0 := placement.horizontal_clear
    omega
  have hOut (z : ℤ) := extract M hM base a ha foreign carrier sizes 0 I source height D low high z
    (placement.horizontal_stage.mono hXC) (hXC.trans hCa) placement.horizontal_thick
    hClear placement.horizontal_period
    (hXC.trans hLow) (hXC.trans hHigh) hH hSource hExtreme hFit hHeight
  have hUp (z : ℤ) := escape M hM base a ha foreign carrier sizes I height low high z q r
    (hYC.trans hCP) (hYC.trans hCa) (hYC.trans hLow) (hYC.trans hHigh) hH
    (Or.inl hDir) hRes (placement.vertical_stage.mono hYC) hFit hHeight
  obtain ⟨hf, hi, hm, _, _⟩ := hOut 0
  obtain ⟨_, _, ho, _, _⟩ := hUp 0
  refine ⟨D, V, placement, hf, hi, ho, ?_⟩
  intro start
  obtain ⟨_, _, _, hLeft, _⟩ := hOut start
  obtain ⟨_, _, _, hRight, _⟩ := hUp (start + (H : ℤ))
  obtain ⟨_, _, _, _, hDown⟩ := hUp start
  obtain ⟨_, _, _, _, hInto⟩ := hOut (start + (H : ℤ))
  let stable := foreign.append (Boundary.macroSubset carrier a ha sizes I height) hf
  let U := stable.append (Boundary.single a q low) hm
  have hDepth (u : Site 2) (hu : u ∈ U.anchors) := (hLeft.outputFits u hu).1
  have hPhase : PhaseMatched M U U := ⟨rfl, fun _ _ => rfl⟩
  have hj := join M hM a U U start H 0 (hJC.trans hCa) hDepth hH (dvd_zero M) hPhase
  rw [ParticleRestGaps.spanningJoin_eq_joinRegion _ _ _ _ _ hDepth, Nat.add_zero] at hj
  constructor
  · simpa only [Finset.empty_union] using hLeft.append hRight hj
  · simpa only [Finset.empty_union] using hDown.append hInto hj

/-- A corner extraction followed by the existing sparse detour moves the
selected particle to interior parking, and the reverse gathers it back. -/
theorem exists_lowerCornerToParking_uniform_threshold {P : Finset (Box 3)}
    (hP : TwoAxisCondition P) :
    ∃ C : ℕ, 0 < C ∧ ∀ (M : ℕ), (∀ R ∈ P, ∀ i, (R i : ℕ) ∣ M) →
      ∀ (base : HalfOpenLatticeBox 2) (a : ℕ) (ha : 0 < a) (foreign : Boundary a)
      (carrier : Site 2) (sizes : Box 2) (I : Finset (Offset sizes)) (source : Offset sizes)
      (height : Offset sizes → ℕ) (g S N B0 low high : ℕ) (park : Site 2),
      let B := macroGridBox carrier a sizes
      let W := cornerEscapeWorkspace B a M g S
      let p := macroCellAnchor carrier a source
      let dense := Boundary.macroSubset carrier a ha sizes I height
      let H := low + high
      let tags := holeTags foreign.anchors
      let O := taggedHole B (square a)
      C ≤ M → C ≤ a → C ≤ low → C ≤ high → M ∣ H → 6 * C ≤ g → g ≤ S →
      carrier 1 = base.lower 1 → StageGeometry C base foreign.anchors (square a) B →
      (∀ i, W.upper i + (g : ℤ) ≤ base.upper i) →
      (∀ t ∈ foreign.anchors, W.SeparatedBy (square a t) (S : ℤ)) →
      source ∉ I → (∀ o ∈ I, (o 0).val ≤ (source 0).val) →
      foreign.Fits base.finsetCells H → (∀ o ∈ I, height o ≤ H) →
      tags.card ≤ N → a ≤ B0 → (∀ i, B.upper i - B.lower i ≤ (B0 : ℤ)) →
      isolation N M B0 a g ≤ (S : ℤ) →
      BoundaryMargin a g base park → (∀ i, Int.ModEq (M : ℤ) (p i) (park i)) →
      (∀ i, 2 * reach N M B0 a g + (a : ℤ) + 2 * (g : ℤ) ≤ base.upper i - base.lower i) →
      (∀ t ∈ tags, (square a park).SeparatedBy (O t) (isolation N M B0 a g)) →
      ∃ hf : Disjoint foreign.footprints dense.footprints,
        let stable := foreign.append dense hf
        let A := Boundary.single a p low
        let L := Boundary.single a park low
        let Z := Boundary.single a park (5 * H - high)
        ∃ hi : Disjoint stable.footprints A.footprints, ∃ ho : Disjoint stable.footprints Z.footprints,
          ∀ start : ℤ,
            PositiveBoundaryStage P base.finsetCells (stable.append A hi)
              ((stable.append Z ho).shiftHeight (H + H)) ∅ start ((H + H) + 5 * H) ∧
            PositiveBoundaryStage P base.finsetCells (stable.append L ho)
              (((stable.append A hi).shiftHeight H).shiftHeight (5 * H)) ∅ start (5 * H + (H + H)) := by
  obtain ⟨CE, hCE, escape⟩ := exists_lowerCornerExtraction_uniform_threshold hP
  obtain ⟨CD, _, detour⟩ := exists_denseCarrierDetour_uniform_threshold hP
  obtain ⟨CJ, join⟩ := ParticleRestGaps.exists_positive_spanning_join_uniform_threshold hP
  let C := max CE (max CD CJ)
  have hEC : CE ≤ C := le_max_left _ _
  have hDC : CD ≤ C := (le_max_left CD CJ).trans (le_max_right _ _)
  have hJC : CJ ≤ C := (le_max_right CD CJ).trans (le_max_right _ _)
  refine ⟨C, hCE.trans_le hEC, ?_⟩
  intro M hM base a ha foreign carrier sizes I source height g S N B0 low high park
  dsimp only
  intro hCP hCa hl hh hH hCg hgS hface hG hRoom hClear hSource hExtreme hFit hHeights
    hCard hAB hB0 hIsoS hPark hRes hWide hParkClear
  let H := low + high
  let p := macroCellAnchor carrier a source
  obtain ⟨D, V, geometry, hf, hi, hm, hEscape⟩ := escape M hM base a ha foreign carrier sizes
    I source height g S low high (hEC.trans hCP) (hEC.trans hCa) (hEC.trans hl) (hEC.trans hh) hH
    ((Nat.mul_le_mul_left 6 hEC).trans hCg) hgS hface (hG.mono hEC) hRoom hClear
    hSource hExtreme hFit hHeights
  let r := cornerEscaped p D V
  let stable := foreign.append (Boundary.macroSubset carrier a ha sizes I height) hf
  let mid := stable.append (Boundary.single a r low) hm
  have hR (i : Fin 2) : Int.ModEq (M : ℤ) (r i) (park i) :=
    (cornerEscaped_modEq p geometry.horizontal_period geometry.vertical_period i).symm.trans (hRes i)
  have hRclear (t : Option (Site 2)) (ht : t ∈ holeTags foreign.anchors) :
      (square a r).SeparatedBy (taggedHole (macroGridBox carrier a sizes) (square a) t)
        (isolation N M B0 a g) :=
    (geometry.escaped_clear t ht).lower_gap hIsoS
  have hFive : H ≤ 5 * H := by omega
  have hMove (z : ℤ) := detour M hM N B0 a g low high ha base foreign carrier sizes
    I height z r park (hDC.trans hCP) (hDC.trans hCa) (hDC.trans hl) (hDC.trans hh)
    hH ((Nat.mul_le_mul_left 6 hDC).trans hCg) hCard hAB hB0 (hG.mono hDC)
    (ParticleRestGaps.fits_of_le hFit hFive) (fun o ho => (hHeights o ho).trans hFive)
    geometry.escaped_margin hPark hR hWide hRclear hParkClear
  have hBack (z : ℤ) := detour M hM N B0 a g low high ha base foreign carrier sizes
    I height z park r (hDC.trans hCP) (hDC.trans hCa) (hDC.trans hl) (hDC.trans hh)
    hH ((Nat.mul_le_mul_left 6 hDC).trans hCg) hCard hAB hB0 (hG.mono hDC)
    (ParticleRestGaps.fits_of_le hFit hFive) (fun o ho => (hHeights o ho).trans hFive)
    hPark geometry.escaped_margin (fun i => (hR i).symm) hWide hParkClear hRclear
  obtain ⟨_, _, ho, _⟩ := hMove 0
  refine ⟨hf, hi, ho, ?_⟩
  intro start
  have h2 : M ∣ H + H := dvd_add hH hH
  have h5 : M ∣ 5 * H := dvd_mul_of_dvd_right hH 5
  have hSame : PhaseMatched M mid mid := ⟨rfl, fun _ _ => rfl⟩
  constructor
  · have hLeft := (hEscape start).1
    obtain ⟨_, _, _, hRight⟩ := hMove (start + ((H + H : ℕ) : ℤ))
    have hDepth (u : Site 2) (hu : u ∈ (mid.shiftHeight H).anchors) := (hLeft.outputFits u hu).1
    have hj := join M hM a (mid.shiftHeight H) mid start (H + H) 0
      (hJC.trans hCa) hDepth h2 (dvd_zero M) (hSame.shiftHeight_left hH)
    rw [ParticleRestGaps.spanningJoin_eq_joinRegion _ _ _ _ _ hDepth, Nat.add_zero] at hj
    simpa only [Finset.empty_union] using hLeft.append hRight hj
  · obtain ⟨_, _, hOut, hLeft⟩ := hBack start
    have hRight := (hEscape (start + ((5 * H : ℕ) : ℤ))).2
    let endOfDetour := stable.append (Boundary.single a r (5 * H - high)) hOut
    have hCut : 5 * H - high = 4 * H + low := by dsimp [H]; omega
    have hCong : Nat.ModEq M (5 * H - high) low := by
      rw [hCut]
      have h4 : Nat.ModEq M (4 * H) 0 := Nat.modEq_zero_iff_dvd.mpr (dvd_mul_of_dvd_right hH 4)
      simpa only [zero_add] using h4.add (Nat.ModEq.refl low)
    have hPhase : PhaseMatched M endOfDetour mid := by
      refine ⟨rfl, fun u _ => ?_⟩
      change Nat.ModEq M (if u ∈ stable.anchors then stable.height u else 5 * H - high)
        (if u ∈ stable.anchors then stable.height u else low)
      split
      · rfl
      · exact hCong
    have hDepth (u : Site 2) (hu : u ∈ endOfDetour.anchors) := (hLeft.outputFits u hu).1
    have hj := join M hM a endOfDetour mid start (5 * H) 0
      (hJC.trans hCa) hDepth h5 (dvd_zero M) hPhase
    rw [ParticleRestGaps.spanningJoin_eq_joinRegion _ _ _ _ _ hDepth, Nat.add_zero] at hj
    simpa only [Finset.empty_union] using hLeft.append hRight hj

end ParticleBoundaryStages

end ContinuousRectangleTilings
