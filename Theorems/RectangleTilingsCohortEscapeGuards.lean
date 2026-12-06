import Theorems.RectangleTilingsCohortShelfPlacement

/-! Literal guards for the initial open-corner links and first rooms. -/

set_option autoImplicit false
noncomputable section

namespace ContinuousRectangleTilings

open RectilinearNetworkSkeleton

def openCornerExitGuard (a : Site 3) (s : Fin 3 → Bool) (i : Fin 3) (cut : ℤ)
    (width : Fin 3 → ℕ) (T maxSpan : ℕ) : HalfOpenLatticeBox 3 :=
  openCornerBox a s (fun j => if j = i then cut else 0)
    (fun j => if j = i then cut + maxSpan + 3 * (T : ℤ) else width j)

/-- The first link and its first room stay within the literal outward
prism. Its extra reach is at most the selected link-span bound plus
one room width, independently of the later private comb. -/
theorem openCorner_exitLinkWithRoom_subset_guard (a : Site 3) (s : Fin 3 → Bool)
    (i : Fin 3) (cut : ℤ) (q width : Fin 3 → ℕ) (p : Site 3) (T span maxSpan : ℕ)
    (hSpan : span ≤ maxSpan) (hFit : ∀ j ≠ i, q j + 3 * T ≤ width j)
    (hProfile : CorridorRoomProfile (openCornerGridExitLink a s i cut q (3 * T) span)
      (openCornerGridExitLink a s i cut (openCornerExitOffset q T) T span)
      (placedGridRoom T p) (placedGridCore T p) i (s i)) :
    (openCornerGridExitLink a s i cut q (3 * T) span).finsetCells ∪
        (placedGridRoom T p).finsetCells ⊆
      (openCornerExitGuard a s i cut width T maxSpan).finsetCells := by
  intro u hu
  rw [openCornerExitGuard, mem_openCornerBox]
  have hs : (span : ℤ) ≤ maxSpan := by exact_mod_cast hSpan
  have hT : (0 : ℤ) ≤ T := Int.natCast_nonneg _
  intro j
  by_cases hj : j = i
  · subst j
    rcases Finset.mem_union.mp hu with hu | hu
    · rw [openCornerGridExitLink, mem_openCornerBox] at hu
      have h := hu i
      simp at h ⊢
      omega
    · have hU := ((placedGridRoom T p).mem_finsetCells_iff u).mp hu i
      have hWidth : (placedGridRoom T p).upper i - (placedGridRoom T p).lower i = 3 * (T : ℤ) := by
        simp only [placedGridRoom]
        omega
      have hEnd := hProfile.end_face
      cases hSide : s i <;>
        simp [openCornerGridExitLink, openCornerCoordinate, openCornerBox, hSide] at hEnd ⊢ <;> omega
  · have hFit' : (q j : ℤ) + 3 * (T : ℤ) ≤ width j := by exact_mod_cast hFit j hj
    have hq : (0 : ℤ) ≤ q j := Int.natCast_nonneg _
    have h' : (q j : ℤ) ≤ openCornerCoordinate a s u j ∧
        openCornerCoordinate a s u j < (q j : ℤ) + 3 * (T : ℤ) := by
      have hSeg : u ∈ (openCornerGridExitLink a s i cut q (3 * T) span).finsetCells ∨
          u ∈ (placedGridRoom T p).finsetCells := Finset.mem_union.mp hu
      rcases hSeg with hU | hU
      · rw [openCornerGridExitLink, mem_openCornerBox] at hU
        simpa [hj] using hU j
      · obtain ⟨hLo, hHi, _, _⟩ := hProfile.transverse j hj
        have h := ((placedGridRoom T p).mem_finsetCells_iff u).mp hU j
        rw [hLo, hHi] at h
        cases hh : s j <;>
          simp [openCornerGridExitLink, openCornerCoordinate, openCornerBox, hh, hj] at h ⊢ <;> omega
    simp only [if_neg hj]
    omega

theorem openCorner_FGguards_disjoint (a : Site 3) (s : Fin 3 → Bool) (f L : Fin 3 → ℕ)
    (T maxF maxG : ℕ) (hL : f 0 ≤ L 0) :
    Disjoint (openCornerExitGuard a s 0 (L 0) f T maxF).finsetCells
      (openCornerExitGuard a s 1 ((L 1 : ℤ) + f 1) f T maxG).finsetCells := by
  apply Finset.disjoint_left.mpr
  intro u hu hv
  rw [openCornerExitGuard, mem_openCornerBox] at hu hv
  have hu0 := hu 0
  have hv0 := hv 0
  have h : (f 0 : ℤ) ≤ L 0 := Int.ofNat_le.mpr hL
  simp at hu0 hv0
  omega

/-- The literal F and G exits have simultaneously disjoint first
links and rooms, even when the two original input neighborhoods meet. -/
theorem exists_openCornerFGProtectedFirstRooms (a : Site 3) (s : Fin 3 → Bool) (f L : Fin 3 → ℕ)
    (T clearance minSpan : ℕ) (hT : 0 < T) (hLF : f 0 ≤ L 0)
    (hFit : ∀ j, 3 * T + 4 * T + clearance ≤ f j) :
    ∃ (qF qG : Fin 3 → ℕ) (pF pG : Site 3) (spanF spanG : ℕ),
      let OF := openCornerFExitLink a s L qF (3 * T) spanF
      let OG := openCornerGExitLink a s f L qG (3 * T) spanG
      let CF := openCornerFExitLink a s L (openCornerExitOffset qF T) T spanF
      let CG := openCornerGExitLink a s f L (openCornerExitOffset qG T) T spanG
      minSpan ≤ spanF ∧ spanF < minSpan + 4 * T ∧ minSpan ≤ spanG ∧ spanG < minSpan + 4 * T ∧
      CorridorRoomProfile OF CF (placedGridRoom T pF) (placedGridCore T pF) 0 (s 0) ∧
      CorridorRoomProfile OG CG (placedGridRoom T pG) (placedGridCore T pG) 1 (s 1) ∧
      Disjoint (OF.finsetCells ∪ (placedGridRoom T pF).finsetCells)
        (OG.finsetCells ∪ (placedGridRoom T pG).finsetCells) := by
  obtain ⟨qF, qG, pF, pG, spanF, spanG, ⟨hLoF, hHiF⟩, ⟨hLoG, hHiG⟩, hF, hG, pF', pG'⟩ :=
    exists_openCornerFGGridExitRooms a s f L T clearance minSpan hT hFit
  have hF' := pF'
  have hG' := pG'
  rw [← openCornerGridExitLink_F, ← openCornerGridExitLink_F] at hF'
  rw [← openCornerGridExitLink_G, ← openCornerGridExitLink_G] at hG'
  let bound := minSpan + 4 * T
  have hsF := openCorner_exitLinkWithRoom_subset_guard a s 0 (L 0) qF f pF T spanF bound hHiF.le
    (fun j hj => (hF j hj).2) hF'
  have hsG := openCorner_exitLinkWithRoom_subset_guard a s 1 ((L 1 : ℤ) + f 1) qG f pG T spanG bound hHiG.le
    (fun j hj => (hG j hj).2) hG'
  rw [openCornerGridExitLink_F] at hsF
  rw [openCornerGridExitLink_G] at hsG
  exact ⟨qF, qG, pF, pG, spanF, spanG, hLoF, hHiF, hLoG, hHiG, pF', pG',
    (openCorner_FGguards_disjoint a s f L T bound bound hLF).mono hsF hsG⟩

end ContinuousRectangleTilings

