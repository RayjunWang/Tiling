import Theorems.RectangleTilingsParkedOrdinaryStationaryAtlas
import Theorems.RectangleTilingsStationaryUnaryRod

/-! Positive ordinary charts around the literal, still unparked cap rods.
Only a single transverse helper direction needs a late wall margin. -/
set_option autoImplicit false
set_option maxHeartbeats 10000000
noncomputable section

namespace ContinuousRectangleTilings

open ProjectedArray LiteralCohortTags

theorem exists_rawCapOrdinaryAtlas_four {P : Finset (Box 4)}
    (hP : TwoAxisCondition P) (movie : Fin 4) :
    ∃ threshold : ℕ, 0 < threshold ∧
    ∀ (M : ℕ+) (hM : ∀ Q ∈ P, ∀ j, (Q j : ℕ) ∣ (M : ℕ))
      {α ν : Type} (B : HalfOpenLatticeBox 3) (mesh fat rawBound rodMinimum rodClearance : ℕ)
      (clip : α → PeriodicMovieClip M movie) (helper : α → Fin 3)
      (native : ν → HalfOpenLatticeBox 3) (nativeGap : ℤ),
    threshold ≤ mesh → fat ≤ mesh → (M : ℕ) ∣ mesh →
    threshold ≤ rodMinimum → threshold ≤ rodClearance →
    (∀ j, (rawBound : ℤ) + 8 * (mesh : ℤ) < B.upper j - B.lower j) →
    (∀ p, StationaryUnaryRod B (clip p) rodMinimum rawBound rodClearance) →
    (∀ p, 4 * (mesh : ℤ) ≤ (clip p).footprint.lower (helper p) - B.lower (helper p) ∧
      4 * (mesh : ℤ) ≤ B.upper (helper p) - (clip p).footprint.upper (helper p)) →
    (Pairwise fun p q => (clip p).footprint.SeparatedBy (clip q).footprint (1 + 8 * (mesh : ℤ))) →
    (∀ q p, (native q).SeparatedBy (clip p).footprint (nativeGap + 4 * (mesh : ℤ))) →
    ∃ E : OrdinaryStationaryAtlas (deleteAxisPalette P movie) B 0 mesh fat (rawBound + 8 * mesh + 2)
      (fun p => (clip p).footprint.finsetCells) (fun p => (clip p).normal),
      (∀ p, (clip p).footprint.IsNestedIn (E.box p)) ∧
      (∀ p j, (clip p).footprint.lower j - (E.box p).lower j ≤ 4 * (mesh : ℤ) ∧
        (E.box p).upper j - (clip p).footprint.upper j ≤ 4 * (mesh : ℤ)) ∧
      ∀ q p, (native q).SeparatedBy (E.box p) nativeGap := by
  obtain ⟨cutoff, hCutoff, build⟩ := (hP.deleteAxisPalette movie).exists_positiveOrdinaryStationaryFamily_three
  refine ⟨cutoff, hCutoff, ?_⟩
  intro M hM α ν B mesh fat rawBound rodMinimum rodClearance clip helper native nativeGap
    hMesh hFat hMeshPeriod hMinimum hClearance hRoom hRod hHelper hPair hNative
  have hProjected (Q : Box 3) (hQ : Q ∈ deleteAxisPalette P movie) (j : Fin 3) :
      (Q j : ℕ) ∣ (M : ℕ) := by
    obtain ⟨T, hT, rfl⟩ := Finset.mem_image.mp hQ
    exact hM T hT (movie.succAbove j)
  have hWidth (p : α) (j : Fin 3) : (cutoff : ℤ) ≤ (clip p).footprint.upper j - (clip p).footprint.lower j :=
    (Int.ofNat_le.mpr hMinimum).trans ((hRod p).minWidth j)
  have hClear : (cutoff : ℤ) ≤ rodClearance := Int.ofNat_le.mpr hClearance
  have hWall (p : α) (j : Fin 3) :
      (((clip p).footprint.lower j = B.lower j) ∨
        (cutoff : ℤ) ≤ (clip p).footprint.lower j - B.lower j) ∧
      (((clip p).footprint.upper j = B.upper j) ∨
        (cutoff : ℤ) ≤ B.upper j - (clip p).footprint.upper j) := by
    by_cases h : j = (clip p).normal
    · subst j
      exact ⟨(hRod p).normal.1.imp id hClear.trans, (hRod p).normal.2.imp id hClear.trans⟩
    · obtain ⟨hl, hu⟩ := (hRod p).transverse j h
      exact ⟨Or.inr (by omega), Or.inr (by omega)⟩
  obtain ⟨E, hNest, hCuts, hGrow, hShort, hApart, hAvoid, hTile⟩ :=
    build M hProjected B 0 mesh fat rawBound nativeGap hMesh hFat hMeshPeriod
      (fun p => (clip p).footprint) (fun p => (clip p).normal) helper native
      (fun p => (hRod p).nested) hWidth (fun p j => (hWall p j).1) (fun p j => (hWall p j).2)
      (fun p => (hRod p).maxWidth) hRoom (fun p => (hHelper p).1) (fun p => (hHelper p).2)
      (fun p => (hP.deleteAxisPalette movie).finiteRegionCharge_periodicSide_three M hProjected
        (clip p).footprint (clip p).ordered (clip p).normal (clip p).periodic)
      hPair hNative
  refine ⟨{
    box := E
    contains := fun p => (hNest p).1.finsetCells_subset
    nested := fun p => (hNest p).2.1
    positive := ?_
    nonspanning := fun p => (hNest p).2.2
    cuts := hCuts
    short := ?_
    separated := hApart
    tiling := hTile }, fun p => (hNest p).1, hGrow, hAvoid⟩
  · intro p j
    have hPos := sub_pos.mp ((Int.natCast_pos.mpr hCutoff).trans_le (hWidth p j))
    exact ((hNest p).1 j).1.trans_lt (hPos.trans_le ((hNest p).1 j).2.2)
  · intro p j hj
    simpa only [Nat.cast_add, Nat.cast_mul, Nat.cast_ofNat] using hShort p j hj

end ContinuousRectangleTilings
