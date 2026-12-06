import Theorems.RectangleTilingsEventStationaryGuardBox
import Theorems.RectangleTilingsStartingCollarStage
import Theorems.RectangleTilingsStartingCollarNativeClearance
import Theorems.RectangleTilingsWideNativeLeadTube
import Theorems.RectangleTilingsActualStartingSlots
import Theorems.RectangleTilingsCohortPhysicalOverlay

/-! Keep the upper starting cohort away from its own persistent physical column. -/

set_option autoImplicit false
set_option maxHeartbeats 3600000
noncomputable section

namespace ContinuousRectangleTilings

open RectilinearNetworkSkeleton

theorem StartingColumnCollar.remainingG_disjoint_originalGuard
    (C : StartingColumnCollar) (B : HalfOpenLatticeBox 3) (gap : ℕ)
    (hWidth : ∀ k, gap ≤ C.collarWidth k) :
    Disjoint C.remainingG (B.clippedGuard C.original.footprint gap).finsetCells := by
  rw [StartingColumnCollar.remainingG, Finset.disjoint_union_left]
  exact ⟨B.disjoint_clippedGuard_of_separated C.original.footprint gap
      (C.far_separated 0 (gap : ℤ) (Int.ofNat_le.mpr (hWidth 0))),
    B.disjoint_clippedGuard_of_separated C.original.footprint gap
      (C.far_separated 1 (gap : ℤ) (Int.ofNat_le.mpr (hWidth 1)))⟩

theorem FixedApertureBentExit.startingNativePath_disjoint_originalGuard
    {J : Type} [Fintype J] {banned : Fin 3 → Finset ℤ}
    {T pad minSpan turnMargin extra : ℕ} {F : HalfOpenLatticeBox 3} {f L : Fin 3 → ℕ}
    {s : Fin 3 → Bool} {cut : ℤ}
    (X : FixedApertureBentExit J banned T pad minSpan turnMargin extra F f L s 1 cut)
    (R B : HalfOpenLatticeBox 3) (wing : ℕ) (plane : ℤ) (hWing : wing ≤ X.native.span)
    (w u : Fin 2 → ℕ) (gap : ℕ) (hY : f 1 + w 0 ≤ L 1) (hClear : f 1 + gap ≤ L 1) :
    let C : StartingColumnCollar := ⟨openCornerAnchor F s, s, f, L, w, u⟩
    Disjoint (X.nativePathCore R wing plane) (B.clippedGuard C.original.footprint gap).finsetCells := by
  classical
  intro C
  have hLen : (gap : ℤ) ≤ (L 1 : ℤ) - f 1 := by
    have h := Int.ofNat_le.mpr hClear
    push_cast at h
    omega
  have h := (X.startingCollar_disjoint_and_clear R wing plane hWing w u (gap : ℤ) hY hLen).2
  rw [← X.nativePathBox_cover R wing plane]
  apply Finset.disjoint_left.mpr
  intro x hx hx'
  obtain ⟨k, _, hk⟩ := Finset.mem_biUnion.mp hx
  exact Finset.disjoint_left.mp (B.disjoint_clippedGuard_of_separated C.original.footprint gap (h k)) hk hx'

/-- The outward end of the receiver provides room independently of its
inward wall face. Every cell of the attached lead is farther outward. -/
theorem nativeWideLead_separatedFromPhysical (R F : HalfOpenLatticeBox 3) (mesh : ℕ)
    (q : Site 3) (reflected core : Bool) (gap : ℤ)
    (hFar : if reflected then R.lower 2 + gap ≤ F.lower 2 else F.upper 2 + gap ≤ R.upper 2) :
    (nativeWideLeadTube R mesh q reflected core).SeparatedBy F gap := by
  refine ⟨2, ?_⟩
  cases reflected
  · exact Or.inr (by
      simpa only [nativeWideLeadTube, nativeWideLeadEnds, HalfOpenLatticeBox.axisSlab, if_false,
        Bool.false_eq_true, Function.update_self] using hFar)
  · exact Or.inl (by
      simpa only [nativeWideLeadTube, nativeWideLeadEnds, HalfOpenLatticeBox.axisSlab, if_true,
        Function.update_self] using hFar)

namespace LiteralCohortTags

theorem slot_mem_startingCollar_of_topActive {ι : Type}
    (S : Finset ι) (level : ι → ℤ) (len : ι → ℕ) (start : ℤ) (height : ℕ)
    (t : Slot S level len start (start + (height : ℤ)))
    (hPark : t.val.1 ∈ parkedBandPorts S start height level len) :
    t ∈ startingCollarSlots S level len start (start + (height : ℤ)) := by
  classical
  have hEnd := (Finset.mem_filter.mp hPark).2.2.2
  have hNotEnd : (t.val.1, true) ∉ tags S level len start (start + (height : ℤ)) := by
    intro h
    have ht := (mem_tags.mp h).2.2.2
    simp only [LiteralCohortTags.height, if_true] at ht
    omega
  have hFalse : t.val.2 = false := by
    by_cases h : t.val.2 = true
    · exact False.elim (hNotEnd ((Prod.ext rfl h : t.val = (t.val.1, true)) ▸ t.property))
    · exact Bool.eq_false_of_not_eq_true h
  have hStart : (t.val.1, false) ∈ tags S level len start (start + (height : ℤ)) :=
    (Prod.ext rfl hFalse : t.val = (t.val.1, false)) ▸ t.property
  refine (mem_startingCollarSlots S level len start _).mpr ⟨hFalse, ?_⟩
  simp only [eventMode, if_pos hStart, if_neg hNotEnd]

end LiteralCohortTags

end ContinuousRectangleTilings
