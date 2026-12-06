import Theorems.RectangleTilingsNativeInputContact

/-! The bounded connected early auxiliary chart from an actual F/G terminal. -/
set_option autoImplicit false
set_option maxHeartbeats 4100000
noncomputable section

namespace ContinuousRectangleTilings

open RectilinearNetworkSkeleton

/-- All seven physical path boxes form one fat chart. This chart uses
only the fixed early fatness, independently of the late landing width. -/
def FixedApertureBentExit.nativePathChart
    {J : Type*} [Fintype J] {banned : Fin 3 → Finset ℤ}
    {T pad minSpan turnMargin extra : ℕ} {F : HalfOpenLatticeBox 3} {f L : Fin 3 → ℕ}
    {s : Fin 3 → Bool} {axis : Fin 3} {cut : ℤ}
    (X : FixedApertureBentExit J banned T pad minSpan turnMargin extra F f L s axis cut)
    (R : HalfOpenLatticeBox 3) (wing : ℕ) (plane : ℤ) (width : ℕ)
    (hAxis : axis ≠ 2) (hT : width ≤ T) (hPad : width ≤ pad) (hf : width ≤ f 1)
    (hL : f 0 + width ≤ L 0) (hSpan : width ≤ X.native.span) (hTurn : width ≤ turnMargin) :
    let before := nativeBeforeLanding R (s 2) plane
    let enter := X.native.literalArmCore.finsetCells ∪ X.native.bentTrackCells X.far (openCornerTurnAxis axis)
    (width : ℤ) ≤ (nativeDeliveryEnd before T X.far (s 2)).2 - (nativeDeliveryEnd before T X.far (s 2)).1 →
    (if s 2 then (width : ℤ) ≤ plane - R.lower 2 else (width : ℤ) ≤ R.upper 2 - plane) →
    (∀ x ∈ enter, if s 2 then plane ≤ x 2 else x 2 < plane) →
    Disjoint enter (nativeDeliveryCollar before T X.far (s 2)).finsetCells →
    ExteriorFatChart width (X.nativePathCore R wing plane) := by
  intro before enter hUD hLD hIn hClear
  let B := X.nativePathBox R wing plane
  let U := nativeDeliveryColumn before T X.far (s 2)
  let V := nativeLandingRoom R T wing X.far (s 2) plane
  let Q := X.native.bentTrackCells X.far (openCornerTurnAxis axis)
  let track := X.native.trackBox X.far (openCornerTurnAxis axis)
  let pos (j : Fin 4) : Fin 7 := ⟨j.val + 1, by have := j.isLt; omega⟩
  have hPos (j : Fin 4) : B (pos j) = track j := by
    fin_cases j <;> rfl
  have hKind (k : Fin 7) : k = 0 ∨ (∃ j, k = pos j) ∨ k = 5 ∨ k = 6 := by
    fin_cases k
    · exact Or.inl rfl
    · exact Or.inr (Or.inl ⟨0, rfl⟩)
    · exact Or.inr (Or.inl ⟨1, rfl⟩)
    · exact Or.inr (Or.inl ⟨2, rfl⟩)
    · exact Or.inr (Or.inl ⟨3, rfl⟩)
    · exact Or.inr (Or.inr (Or.inl rfl))
    · exact Or.inr (Or.inr (Or.inr rfl))
  have hQt (j : Fin 4) : (B (pos j)).finsetCells ⊆ Q := by
    rw [hPos]
    change (track j).finsetCells ⊆ X.native.bentTrackCells X.far (openCornerTurnAxis axis)
    rw [← X.native.trackBox_cover]
    exact fun _ hx => Finset.mem_biUnion.mpr ⟨j, Finset.mem_univ _, hx⟩
  have hUcollar : U.finsetCells ⊆ (nativeDeliveryCollar before T X.far (s 2)).finsetCells := by
    intro x hx
    apply (HalfOpenLatticeBox.mem_finsetCells_iff _ _).mpr
    intro j
    have hh := (U.mem_finsetCells_iff x).mp hx j
    by_cases hj : j = 2
    · subst j
      simpa [U, nativeDeliveryColumn, nativeDeliveryCollar, HalfOpenLatticeBox.axisSlab] using hh
    · have ht := Int.natCast_nonneg T
      simp only [nativeDeliveryCollar, HalfOpenLatticeBox.axisSlab, Function.update_of_ne hj, placedGridRoom]
      simp only [U, nativeDeliveryColumn, HalfOpenLatticeBox.axisSlab, Function.update_of_ne hj, placedGridCore] at hh
      omega
  have hUclear := hClear.mono_right hUcollar
  have hVclear : Disjoint (enter ∪ U.finsetCells) V.finsetCells := by
    apply Finset.disjoint_left.mpr
    intro x hx hy
    have h := (V.mem_finsetCells_iff x).mp hy 2
    rcases Finset.mem_union.mp hx with hx | hx
    · have hh := hIn x hx
      cases hs : s 2 <;> simp [V, nativeLandingRoom, HalfOpenLatticeBox.axisSlab, hs] at h hh <;> omega
    · have hh := (U.mem_finsetCells_iff x).mp hx 2
      cases hs : s 2 <;>
        simp [U, V, before, nativeBeforeLanding, nativeDeliveryColumn, nativeDeliveryEnd,
          nativeLandingRoom, HalfOpenLatticeBox.axisSlab, hs] at h hh <;> omega
  have hFirst : (B 0).finsetCells ⊆ enter := Finset.subset_union_left
  have hOther (j : Fin 4) : (B (pos j)).finsetCells ⊆ enter := (hQt j).trans Finset.subset_union_right
  have hUV : Disjoint (B 5).finsetCells (B 6).finsetCells := hVclear.mono_left Finset.subset_union_right
  have hA5 : Disjoint (B 0).finsetCells (B 5).finsetCells := hUclear.mono_left hFirst
  have hA6 : Disjoint (B 0).finsetCells (B 6).finsetCells :=
    hVclear.mono_left (hFirst.trans Finset.subset_union_left)
  have hAT (j : Fin 4) : Disjoint (B 0).finsetCells (B (pos j)).finsetCells :=
    X.literalArmCore_disjoint_bentTrack.mono_right (hQt j)
  have hT5 (j : Fin 4) : Disjoint (B (pos j)).finsetCells (B 5).finsetCells := hUclear.mono_left (hOther j)
  have hT6 (j : Fin 4) : Disjoint (B (pos j)).finsetCells (B 6).finsetCells :=
    hVclear.mono_left ((hOther j).trans Finset.subset_union_left)
  have hPair : Pairwise (fun k l => Disjoint (B k).finsetCells (B l).finsetCells) := by
    intro k l hne
    rcases hKind k with rfl | ⟨u, rfl⟩ | rfl | rfl <;>
      rcases hKind l with rfl | ⟨v, rfl⟩ | rfl | rfl
    · exact (hne rfl).elim
    · exact hAT v
    · exact hA5
    · exact hA6
    · exact (hAT u).symm
    · rw [hPos, hPos]
      exact X.trackBox_pairwiseDisjoint (fun he => hne (congrArg pos he))
    · exact hT5 u
    · exact hT6 u
    · exact hA5.symm
    · exact (hT5 v).symm
    · exact (hne rfl).elim
    · exact hUV
    · exact hA6.symm
    · exact (hT6 v).symm
    · exact hUV.symm
    · exact (hne rfl).elim
  have hTrackWidth (k : Fin 4) (j : Fin 3) : (width : ℤ) ≤ (track k).upper j - (track k).lower j := by
    let C := X.bentTrackCoreCover 1 width (one_dvd _) hT hSpan hTurn
    have h := C.fat (Fintype.equivFin (Fin 4) k) j
    simpa [C, FixedApertureBentExit.bentTrackCoreCover, CohortCoreCover.ofIndexed, track] using h
  have hWidth (k : Fin 7) (j : Fin 3) : (width : ℤ) ≤ (B k).upper j - (B k).lower j := by
    rcases hKind k with rfl | ⟨u, rfl⟩ | rfl | rfl
    · let S := X.literalArmShell width hAxis hT hPad hf hL
      change (width : ℤ) ≤ X.native.literalArmCore.upper j - X.native.literalArmCore.lower j
      by_cases hj : j = axis
      · subst j
        rw [S.lower_end, S.upper_end]
        exact S.length
      · exact S.transverse j hj none
    · rw [hPos]
      exact hTrackWidth u j
    · change (width : ℤ) ≤ U.upper j - U.lower j
      by_cases hj : j = 2
      · subst j
        simpa [U, nativeDeliveryColumn, HalfOpenLatticeBox.axisSlab] using hUD
      · rw [nativeDeliveryColumn_tangent_width before T X.far (s 2) j hj]
        exact Int.ofNat_le.mpr hT
    · change (width : ℤ) ≤ V.upper j - V.lower j
      by_cases hj : j = 2
      · subst j
        cases hs : s 2 <;> simpa [V, nativeLandingRoom, HalfOpenLatticeBox.axisSlab, hs] using hLD
      · rw [nativeLandingRoom_tangent_width R T wing X.far (s 2) plane j hj]
        have ht := Int.ofNat_le.mpr hT
        have hw := Int.natCast_nonneg wing
        omega
  refine ⟨7, B, 0, X.nativePathBox_cover R wing plane, ?_, hWidth, X.nativePathBox_connected R wing plane width hT⟩
  intro k l h
  exact Set.disjoint_left.mpr fun x hx hy =>
    Finset.disjoint_left.mp (hPair h) (((B k).mem_finsetCells_iff x).mpr hx)
      (((B l).mem_finsetCells_iff x).mpr hy)

/-- Merge the actual F/G input chart with the checked seven-box core
chart. The landing cell stays a literal chart cell, giving its full
far face as the outgoing auxiliary outlet window. -/
theorem CohortInputBoxChart.attach_nativePath
    {input path : Finset (Site 3)} {width : ℤ}
    (C : ExteriorFatChart width path) (first last : Fin C.count)
    (A : CohortInputBoxChart width input (C.cell first))
    (hDis : Disjoint input path) :
    ∃ D : ExteriorFatChart width (input ∪ path),
      D.count = A.count + C.count ∧ ∃ v, D.cell v = C.cell last := by
  let C₀ : ExteriorFatChart width input :=
    ⟨A.count, A.box, A.entrance, A.union_eq,
      fun k l h => Set.disjoint_left.mpr fun x hx hy =>
        Finset.disjoint_left.mp (A.disjoint h) (((A.box k).mem_finsetCells_iff x).mpr hx)
          (((A.box l).mem_finsetCells_iff x).mpr hy),
      A.fat, A.connected⟩
  have hConn : ∀ p : Unit, ∃ v w,
      FatRectangularFaceAdjacent width (C₀.cell v) ((fun _ : Unit => C) p |>.cell w) :=
    fun _ => ⟨A.entrance, first, A.attaches⟩
  obtain ⟨D, hD, _, hLast⟩ := C₀.attach_preserving (fun _ : Unit => path) (fun _ => C)
    (fun _ => hDis) (fun p q h => (h (Subsingleton.elim p q)).elim) hConn
  have hEq : input ∪ (Finset.univ : Finset Unit).biUnion (fun _ => path) = input ∪ path := by simp
  refine hEq ▸ ⟨D, ?_, hLast () last⟩
  simpa [C₀] using hD

end ContinuousRectangleTilings
