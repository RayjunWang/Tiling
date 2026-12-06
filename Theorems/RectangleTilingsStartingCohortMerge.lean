import Theorems.RectangleTilingsLiteralCohortStagePair
import Theorems.RectangleTilingsStartingCollarStreamClearance

/-! The exact starting G cohort with the two direct collar exports attached. -/
set_option autoImplicit false
set_option maxHeartbeats 4800000
noncomputable section

namespace ContinuousRectangleTilings

open ProjectedArray

theorem LiteralCohortStageCertificate.footprint_subset_arena
    {P : Finset (Box 4)} {M : ℕ+} {movie : Fin 4} {scale upper bound height : ℕ} {start cut : ℤ}
    {arena input : Finset (Site 3)} {n : ℕ} {a : Fin n → Atom P}
    (C : LiteralCohortStageCertificate P M movie scale upper bound start cut height arena input a)
    (t : Fin C.streams.count) : (C.streams.footprint t).finsetCells ⊆ arena := by
  intro x hx
  let u : Site 4 := movie.insertNth (LiteralMoviePorts.nearMovieLevel (start + (height : ℤ)) true) x
  have hBox := (C.streams.footprint_mem_iff t x).mp hx
  have hu : u ∈ C.ports := by
    rw [← C.streams.cover]
    exact Finset.mem_biUnion.mpr ⟨t, Finset.mem_univ _, hBox⟩
  have ht := (mem_extrudedRegion _ _ _ _ u).mp (C.portsContained hu)
  have hv := (Finset.mem_sdiff.mp ht.2.2).1
  simpa only [u, Fin.removeNth_insertNth] using hv

theorem ProjectedArray.LiteralMoviePorts.footprint_pos
    {M : ℕ+} {movie : Fin 4} {face : ℤ} {upper bound : ℕ} {forward : Bool} {U : Finset (Site 4)}
    (S : LiteralMoviePorts M movie face upper bound forward U) (t : Fin S.count) (j : Fin 3) :
    (S.footprint t).lower j < (S.footprint t).upper j := by
  change (S.box t).lower (movie.succAbove j) < (S.box t).upper (movie.succAbove j)
  by_cases h : movie.succAbove j = S.normal t
  · rw [h]
    exact S.normal_pos t
  · exact sub_pos.mp (S.transverse t _ h).1

/-- The direct and ordinary starting pieces use the same literal
cut. The sitewise G geometry proves every cross-stream clearance,
including when a primitive crosses the trimmed G seam. -/
theorem FixedApertureBentExit.exists_merge_startingCohort
    {P : Finset (Box 4)} {M : ℕ+} {movie : Fin 4}
    {scale upper bound height : ℕ} {start time : ℤ}
    {J : Type} [Fintype J] {banned : Fin 3 → Finset ℤ}
    {T pad minSpan turnMargin extra : ℕ} {F : HalfOpenLatticeBox 3} {f L : Fin 3 → ℕ}
    {s : Fin 3 → Bool} {cut : ℤ}
    (X : FixedApertureBentExit J banned T pad minSpan turnMargin extra F f L s 1 cut)
    (R : HalfOpenLatticeBox 3) (wing : ℕ) (plane : ℤ) (hWing : wing ≤ X.native.span)
    (w u : Fin 2 → ℕ) (width guard : ℤ)
    (hY : f 1 + w 0 ≤ L 1) (hZ : f 2 + w 1 ≤ L 2) (hGuard : (f 1 : ℤ) + w 0 + guard ≤ L 1)
    {n : ℕ} (atoms : Fin n → Atom P) :
    let a := openCornerAnchor F s
    let C : StartingColumnCollar := ⟨a, s, f, L, w, u⟩
    let arena := C.remainingG ∪ X.nativePathCore R wing plane
    ∀ (ordinary : LiteralCohortStageCertificate P M movie scale upper bound start time height arena C.remainingG atoms)
      (direct : LiteralCohortStageCertificate P M movie scale upper bound start time height C.directBase C.directInput
        (Fin.elim0 : Fin 0 → Atom P)),
    (∀ t j, j ≠ ordinary.streams.normal t →
      width ≤ (ordinary.streams.box t).upper j - (ordinary.streams.box t).lower j) →
    (∀ t j, j ≠ direct.streams.normal t →
      width ≤ (direct.streams.box t).upper j - (direct.streams.box t).lower j) →
    (Pairwise fun t v => (ordinary.streams.footprint t).SeparatedBy (ordinary.streams.footprint v) guard) →
    (Pairwise fun t v => (direct.streams.footprint t).SeparatedBy (direct.streams.footprint v) guard) →
    (∀ t, if s 0 then (direct.streams.footprint t).upper 0 + guard ≤ C.original.footprint.lower 0
      else C.original.footprint.upper 0 + guard ≤ (direct.streams.footprint t).lower 0) →
    ∃ E : LiteralCohortStageCertificate P M movie scale upper (2 * bound) start time height
        (arena ∪ C.directBase) C.original.gTerminal atoms,
      E.ports = ordinary.ports ∪ direct.ports ∧
      (∀ t j, j ≠ E.streams.normal t → width ≤ (E.streams.box t).upper j - (E.streams.box t).lower j) ∧
      (Pairwise fun t v => (E.streams.footprint t).SeparatedBy (E.streams.footprint v) guard) ∧
      (∀ t, (∃ u, E.streams.box t = ordinary.streams.box u ∧ E.streams.normal t = ordinary.streams.normal u) ∨
        (∃ u, E.streams.box t = direct.streams.box u ∧ E.streams.normal t = direct.streams.normal u)) := by
  intro a C arena ordinary direct hWidthO hWidthD hPairO hPairD hPortX
  have hPath := (X.startingCollar_disjoint_and_clear R wing plane hWing w u 0 hY (by
    have hh := Int.ofNat_le.mpr hY
    have hw := Int.natCast_nonneg (w 0)
    omega)).1
  have hPart (p : Fin 5) : Disjoint (C.upperPiece p).finsetCells (X.nativePathCore R wing plane) := hPath p
  have hApart : Disjoint arena C.directBase := by
    apply Disjoint.symm
    refine Finset.disjoint_union_right.mpr ⟨C.directBase_disjoint_remainingG, ?_⟩
    apply Finset.disjoint_union_left.mpr
    refine ⟨Finset.disjoint_union_left.mpr ⟨hPart 0, hPart 1⟩, hPart 2⟩
  let D := openCornerRect a s 0 (f 0 + max (u 0) (u 1) : ℕ) 0 (f 1 + w 0 : ℕ) 0 (f 2 + w 1 : ℕ)
  have hD : C.directBase ⊆ D.finsetCells := by
    intro x hx
    have hU := Int.ofNat_le.mpr (le_max_left (u 0) (u 1))
    have hV := Int.ofNat_le.mpr (le_max_right (u 0) (u 1))
    have h0 := Int.natCast_nonneg (w 0)
    have h1 := Int.natCast_nonneg (w 1)
    have h2 := Int.natCast_nonneg (max (u 0) (u 1))
    simp [C, a, D, StartingColumnCollar.directBase, StartingColumnCollar.face, StartingColumnCollar.corner,
      mem_openCornerRect, Nat.cast_add] at hx ⊢
    omega
  have hCross (t : Fin ordinary.streams.count) (v : Fin direct.streams.count) :
      (ordinary.streams.footprint t).SeparatedBy (direct.streams.footprint v) guard := by
    have hx := hPortX v
    have hy := HalfOpenLatticeBox.endpoint_bounds_of_finset_subset (direct.streams.footprint_pos v)
      ((direct.footprint_subset_arena v).trans hD) 1
    apply X.startingOrdinaryPrimitive_separated_from_directPort R _ _ wing plane hWing w u guard hGuard
      (ordinary.streams.footprint_pos t) (ordinary.footprint_subset_arena t)
    · cases hs : s 0 <;>
        simp [C, a, StartingColumnCollar.original, openCornerArenas, openCornerRect, openCornerBox, hs] at hx ⊢ <;>
        exact hx
    · cases hs : s 1 <;> simp [D, a, openCornerRect, openCornerBox, hs, Nat.cast_add] at hy ⊢ <;> omega
  have h := ordinary.exists_union_empty_right direct hApart width guard hWidthO hWidthD hPairO hPairD hCross
  rwa [Finset.union_comm C.remainingG C.directInput, C.directInput_union_remainingG hY hZ] at h

end ContinuousRectangleTilings
