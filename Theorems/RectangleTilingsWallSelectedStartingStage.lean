import Theorems.RectangleTilingsSelectedStartingCollarStage
import Theorems.RectangleTilingsWallStartingStage
import Theorems.RectangleTilingsWallCompiledLiteralCohorts
import Theorems.RectangleTilingsAuxiliaryPrimitiveBoundary

/-! A positive direct starting patch from the collar widths selected in the grid. -/
set_option autoImplicit false
set_option maxHeartbeats 3200000
noncomputable section

namespace ContinuousRectangleTilings.StartingColumnCollar

open ProjectedArray

/-- The width choices used by the projected starting receiver also suffice
for positive original tiles below and above the literal event cut. The
required transverse aperture is chosen early. A later increase in clearance
only increases the two shared extension lengths in the free guard. -/
theorem exists_wallDirectStartingStage_from_selectedWidths_four {P : Finset (Box 4)}
    (hP : TwoAxisCondition P) (M : ℕ+) (hM : ∀ R ∈ P, ∀ j, (R j : ℕ) ∣ (M : ℕ))
    (width : ℕ) (hWidth : 0 < width) (retile : PrimitiveWindowRetiler P M width) (guard : ℤ) (hGuard : 0 ≤ guard) :
    ∃ front rear aperture : ℕ, ∃ widthNeed : ℕ → Fin 3 → ℕ, 0 < front ∧ 0 < rear ∧ 0 < aperture ∧
      (∀ clear j, aperture ≤ widthNeed clear j) ∧
      (∀ clear (j : Fin 3), j ≠ 0 → widthNeed clear j = aperture) ∧
      ∀ (a : Site 3) (s : Fin 3 → Bool) (f L : Fin 3 → ℕ) (w u : Fin 2 → ℕ)
        (B : HalfOpenLatticeBox 3) (clear margin buffer : ℕ)
        (movie : Fin 4) (start cut : ℤ) (height scale : ℕ),
      let C : StartingColumnCollar := ⟨a, s, f, L, w, u⟩
      let widths (j : Fin 3) := (![u 0, w 0, w 1] : Fin 3 → ℕ) j
      C.original.carrier.IsNestedIn B → C.directBase ⊆ B.finsetCells → buffer ≤ margin → u 0 = u 1 →
      (∀ j, max aperture margin ≤ f j) →
      (∀ j, widthNeed clear j ≤ widths j ∧ (M : ℕ) ∣ widths j ∧ f j + widths j + margin ≤ L j) →
      start + (front : ℤ) ≤ cut → cut + (rear : ℤ) ≤ start + (height : ℤ) →
      ∃ X : LiteralCohortStageCertificate P M movie scale (width + M) 2 start cut height C.directBase C.directInput
          (Fin.elim0 : Fin 0 → Atom P),
        X.streams.count = 2 ∧
        (∀ t j, j ≠ X.streams.normal t → (width : ℤ) ≤ (X.streams.box t).upper j - (X.streams.box t).lower j) ∧
        (∀ t, ∃ k : Fin 2, X.streams.normal t = movie.succAbove (normal k) ∧
          (X.streams.box t).lower (X.streams.normal t) = (C.face k).lower (normal k) ∧
          (X.streams.box t).upper (X.streams.normal t) = (C.face k).upper (normal k) ∧
          B.lower (normal k) + (margin : ℤ) ≤ (X.streams.box t).lower (X.streams.normal t) ∧
          (X.streams.box t).upper (X.streams.normal t) + (margin : ℤ) ≤ B.upper (normal k)) ∧
        (∀ t, (X.streams.footprint t).SeparatedBy C.original.footprint clear) ∧
        (Pairwise fun t v => (X.streams.footprint t).SeparatedBy (X.streams.footprint v) guard) ∧
        finiteRegionCharge P X.ports =
          finiteRegionCharge P (literalTailRegion movie cut (start + (height : ℤ)) C.directBase) ∧
        (∀ t, if s 0 then (X.streams.footprint t).upper 0 + (clear : ℤ) ≤ C.original.footprint.lower 0
          else C.original.footprint.upper 0 + (clear : ℤ) ≤ (X.streams.footprint t).lower 0) ∧
        (∀ t, EventStreamProtection B movie (X.streams.box t) (X.streams.normal t) buffer guard) := by
  obtain ⟨front, minimum, rear, radius, hFront, hMin, hRear, hRadius, solve⟩ :=
    exists_wallDirectStartingStage_four hP M hM width hWidth retile guard hGuard
  let thin : ℤ := 2 * (radius + 1) + (M : ℤ)
  let aperture := max (max front minimum) thin.toNat
  let need (clear : ℕ) (j : Fin 3) :=
    if j = 0 then max aperture (2 * ((clear : ℤ) + radius + 1) + (M : ℤ)).toNat else aperture
  have hAp : 0 < aperture := hFront.trans_le ((le_max_left _ _).trans (le_max_left _ _))
  have hApNeed (clear : ℕ) (j : Fin 3) : aperture ≤ need clear j := by
    by_cases hj : j = 0 <;> simp [need, hj]
  refine ⟨front, rear, aperture, need, hFront, hRear, hAp, hApNeed,
    fun clear j hj => if_neg hj, ?_⟩
  intro a s f L w u B clear margin buffer movie start cut height scale C widths hNest hBase hBuf hSame hF hWidths hb ha
  have hMinAp : minimum ≤ aperture := (le_max_right _ _).trans (le_max_left _ _)
  have hFrontAp : front ≤ aperture := (le_max_left _ _).trans (le_max_left _ _)
  have hFoot (j : Fin 3) : aperture ≤ C.footprintWidth j := (le_max_left _ _).trans (hF j)
  have hW (k : Fin 2) : aperture ≤ C.collarWidth k ∧ (M : ℕ) ∣ C.collarWidth k := by
    have h : k = 0 ∨ k = 1 := by omega
    rcases h with rfl | rfl
    · exact ⟨(hApNeed clear 1).trans (hWidths 1).1, (hWidths 1).2.1⟩
    · exact ⟨(hApNeed clear 2).trans (hWidths 2).1, (hWidths 2).2.1⟩
  have hU0 : aperture ≤ u 0 ∧ (M : ℕ) ∣ u 0 := ⟨(hApNeed clear 0).trans (hWidths 0).1, (hWidths 0).2.1⟩
  have hU (k : Fin 2) : C.extensionWidth k = u 0 := by
    have h : k = 0 ∨ k = 1 := by omega
    rcases h with rfl | rfl
    · rfl
    · exact hSame.symm
  have hUClear (k : Fin 2) : 2 * ((clear : ℤ) + radius + 1) + (M : ℤ) ≤ (C.extensionWidth k : ℤ) := by
    have h := (hWidths 0).1
    change max aperture (2 * ((clear : ℤ) + radius + 1) + (M : ℤ)).toNat ≤ u 0 at h
    have hh := (le_max_right _ _).trans h
    rw [hU k]
    omega
  have hThin (j : Fin 3) (_hj : j ≠ 0) :
      2 * (radius + 1) + (M : ℤ) ≤ (C.footprintWidth j : ℤ) := by
    have h : thin.toNat ≤ C.footprintWidth j := (le_max_right _ _).trans (hFoot j)
    change thin ≤ _
    omega
  have hFar (k : Fin 2) :
      (margin : ℤ) ≤ (C.carrierWidth (normal k) : ℤ) - C.footprintWidth (normal k) - C.collarWidth k := by
    have h : k = 0 ∨ k = 1 := by omega
    rcases h with rfl | rfl
    · have h := (hWidths 1).2.2
      change f 1 + w 0 + margin ≤ L 1 at h
      change (margin : ℤ) ≤ L 1 - (f 1 : ℤ) - w 0
      omega
    · have h := (hWidths 2).2.2
      change f 2 + w 1 + margin ≤ L 2 at h
      change (margin : ℤ) ≤ L 2 - (f 2 : ℤ) - w 1
      omega
  have hNear (k : Fin 2) : (margin : ℤ) ≤ (C.footprintWidth (normal k) : ℤ) :=
    Int.ofNat_le.mpr ((le_max_right _ _).trans (hF (normal k)))
  have periodW (k : Fin 2) : 0 < C.collarWidth k ∧ (M : ℕ) ∣ C.collarWidth k :=
    ⟨hAp.trans_le (hW k).1, (hW k).2⟩
  have periodU (k : Fin 2) : (M : ℕ) ∣ C.extensionWidth k := (hU k).symm ▸ hU0.2
  obtain ⟨boundsExt, boundsCorner, _⟩ := C.positivePiece_widths aperture hFoot
    (fun k => (hW k).1) (fun k => (hU k).symm ▸ hU0.1)
  have hFace (k : Fin 2) : (C.face k).IsNestedIn B := by
    apply HalfOpenLatticeBox.isNestedIn_of_positive_cells_subset
    · intro j
      apply sub_pos.mp
      by_cases hn : j = normal k
      · subst j
        rw [C.face_normal_width]
        exact Int.natCast_pos.mpr (periodW k).1
      · by_cases hx : j = 0
        · subst j
          have h := hFoot 0
          have hf := Int.ofNat_lt.mpr (hAp.trans_le h)
          have he := Int.natCast_nonneg (C.extensionWidth k)
          fin_cases k <;> simp [face, openCornerRect_width, Nat.cast_add] <;> omega
        · rw [C.face_other_width k j hx hn]
          exact Int.natCast_pos.mpr (hAp.trans_le (hFoot j))
    · apply Finset.Subset.trans _ hBase
      fin_cases k
      · exact Finset.subset_union_left.trans Finset.subset_union_left
      · exact Finset.subset_union_right.trans Finset.subset_union_left
  obtain ⟨X, hCount, hWidths, hEnds, hOwn, hPair, hCharge, hX, hInset⟩ :=
    solve C B clear margin movie start cut height scale (Int.natCast_nonneg _) hNest hFace hNear hFar periodW
      periodU hUClear hThin (fun j => (Int.ofNat_le.mpr hMinAp).trans (boundsCorner j))
      (fun k j => (Int.ofNat_le.mpr hFrontAp).trans (boundsExt k j)) hb ha
  refine ⟨X, hCount, hWidths, hEnds, hOwn, hPair, hCharge, hX, ?_⟩
  intro t
  obtain ⟨k, hAxis, hL, hU, hlo, hhi⟩ := hEnds t
  have hb' := Int.ofNat_le.mpr hBuf
  refine ⟨?_, ?_, hInset t, ?_⟩
  · intro j hj
    have e : j = normal k := Fin.succAbove_right_injective (hj.trans hAxis)
    subst j
    exact ⟨Or.inr (by omega), Or.inr (by omega)⟩
  · intro j hj
    have e : j = normal k := Fin.succAbove_right_injective (hj.trans hAxis)
    subst j
    exact Or.inl (by omega)
  · intro j hj hTouch
    have e : j = normal k := Fin.succAbove_right_injective (hj.trans hAxis)
    subst j
    have hPos := X.streams.normal_pos t
    change (X.streams.box t).lower (movie.succAbove (normal k)) = B.lower (normal k) ∨
      (X.streams.box t).upper (movie.succAbove (normal k)) = B.upper (normal k) at hTouch
    change (buffer : ℤ) ≤ (X.streams.box t).upper (movie.succAbove (normal k)) -
      (X.streams.box t).lower (movie.succAbove (normal k))
    rw [← hAxis] at hTouch ⊢
    rcases hTouch with h | h <;> omega

end ContinuousRectangleTilings.StartingColumnCollar
