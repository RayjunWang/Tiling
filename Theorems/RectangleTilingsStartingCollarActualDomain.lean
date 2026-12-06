import Theorems.RectangleTilingsStartingCollarResidual
import Theorems.RectangleTilingsNativeLandingPlacement

/-! The starting wrapper occupies the actual original native exterior. -/
set_option autoImplicit false
set_option maxHeartbeats 4600000
noncomputable section

namespace ContinuousRectangleTilings

open RectilinearNetworkSkeleton

theorem StartingColumnCollar.extensions_subset_freeWrapper (C : StartingColumnCollar)
    (hSame : C.extensionWidth 0 = C.extensionWidth 1) :
    (C.extension 0).finsetCells ∪ (C.extension 1).finsetCells ⊆ C.freeWrapper.finsetCells := by
  intro x hx
  have hy := Int.natCast_nonneg (C.collarWidth 0)
  have hz := Int.natCast_nonneg (C.collarWidth 1)
  simp [StartingColumnCollar.extension, StartingColumnCollar.freeWrapper, mem_openCornerRect, ← hSame, Nat.cast_add] at hx ⊢
  omega

/-- The extra rectangular wrapper lies in the original landing exterior.
Its x position avoids the raw node, its y endpoint avoids the native
track and delivery, and its z endpoint avoids the widened room. -/
theorem FixedApertureBentExit.freeWrapper_subset_originalNativeDomain
    {J : Type} [Fintype J] {banned : Fin 3 → Finset ℤ}
    {T pad minSpan turnMargin extra : ℕ} {F : HalfOpenLatticeBox 3} {f L : Fin 3 → ℕ}
    {s : Fin 3 → Bool} {cut : ℤ}
    (X : FixedApertureBentExit J banned T pad minSpan turnMargin extra F f L s 1 cut)
    (w u : Fin 2 → ℕ) (lo hi : Site 3) (wing : ℕ) (level : ℤ)
    (hT : 0 < T) (hL : ∀ j, f j ≤ L j) (hLo : ∀ j, lo j ≤ 0)
    (hY : f 1 + w 0 ≤ L 1)
    (hHi : ∀ j, ((![f 0 + u 0, f 1 + w 0, f 2 + w 1] : Fin 3 → ℕ) j : ℤ) ≤ hi j)
    (hLevel : if s 2 then level + (f 2 : ℤ) + w 1 ≤ openCornerAnchor F s 2
      else openCornerAnchor F s 2 + (f 2 : ℤ) + w 1 ≤ level) :
    let a := openCornerAnchor F s
    let C : StartingColumnCollar := ⟨a, s, f, L, w, u⟩
    let A := openCornerBox a s lo hi
    let box := nativeLandingChartBoxes .startingParked F A f L s (fun _ : Unit => (1 : Fin 3))
      (fun _ => X.native) (fun _ => X.far) wing level
    (C.freeWrapper.finsetCells) ⊆ cohortCommonExterior A Finset.univ box := by
  intro a C A box x hx
  have hxyz := hx
  simp only [C, StartingColumnCollar.freeWrapper, mem_openCornerRect] at hxyz
  have hCoord (j : Fin 3) : 0 ≤ openCornerCoordinate a s x j ∧
      openCornerCoordinate a s x j < ((![f 0 + u 0, f 1 + w 0, f 2 + w 1] : Fin 3 → ℕ) j : ℤ) := by
    fin_cases j
    · exact ⟨(Int.natCast_nonneg _).trans hxyz.1.1, hxyz.1.2⟩
    · exact hxyz.2.1
    · exact hxyz.2.2
  have hA : x ∈ A.cells := (A.mem_finsetCells_iff x).mp
    ((mem_openCornerBox a s lo hi x).mpr (fun j => ⟨(hLo j).trans (hCoord j).1, (hCoord j).2.trans_le (hHi j)⟩))
  have hBeforeY := hxyz.2.1.2.trans_le (Int.ofNat_le.mpr hY)
  have hTurn : openCornerTurnAxis (1 : Fin 3) = 0 := by decide
  have hSame (k : Fin 3) (hk : k ≠ 0) : X.far k = X.native.site k := X.same k (by rwa [hTurn])
  obtain ⟨B, _, hPlane, _, _, hTrack, _⟩ :=
    X.native.exists_bentTrack_detourEnvelope X.far 0 (by decide) (by decide) (by decide) hSame hT
  change x ∈ (cohortCommonExterior A Finset.univ box : Set (Site 3))
  change x ∈ (cohortCommonExterior A Finset.univ (nativeLandingChartBoxes .startingParked F A f L s
    (fun _ : Unit => (1 : Fin 3)) (fun _ => X.native) (fun _ => X.far) wing level) : Set (Site 3))
  rw [nativeLandingChart_remove_exact, nativeBentChart_remove_exact]
  refine ⟨⟨hA, ?_⟩, ?_⟩
  · rintro (hn | ⟨_, ht⟩)
    · exact Finset.disjoint_left.mp (C.freeWrapper_disjoint_nativeObstacle hL) hx hn
    · rw [hTurn] at ht
      have hy := hTrack ht 1
      have hf := Int.natCast_nonneg (f 1)
      cases hs : s 1 <;>
        simp [a, openCornerCoordinate, openCornerReach, physicalChartCut, hs, Nat.cast_add] at hBeforeY hPlane <;>
        omega
  · rintro ⟨_, hl | hc⟩
    · have hz := hl 2
      have hw := hxyz.2.2.2
      cases hs : s 2 <;>
        simp [a, nativeLandingRoom, HalfOpenLatticeBox.axisSlab, openCornerCoordinate, hs, Nat.cast_add] at hz hw hLevel <;>
        omega
    · have hy := hc 1
      have hOut := X.farRoom_outward_near (by decide : (1 : Fin 3) ≠ 2) 1 (by decide)
      have hf := Int.natCast_nonneg (f 1)
      have hSpan := Int.natCast_nonneg X.native.span
      have ht := Int.natCast_nonneg T
      cases hs : s 1 <;>
        simp [a, nativeDeliveryColumn, HalfOpenLatticeBox.axisSlab, placedGridCore, placedGridRoom,
          openCornerCoordinate, openCornerReach, hs, Nat.cast_add] at hy hOut hBeforeY <;> omega

end ContinuousRectangleTilings
