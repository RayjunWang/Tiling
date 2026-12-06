import Theorems.RectangleTilingsStartingCohortGuardClosure
import Theorems.RectangleTilingsJointNativeOwnerReceivers

/-! Read starting guards directly from the selected collar and wide receiver. -/
set_option autoImplicit false
set_option maxHeartbeats 4800000
noncomputable section

namespace ContinuousRectangleTilings

open StartingColumnCollar

theorem FixedApertureBentExit.reindexAxis_nativePathCore
    {J : Type} [Fintype J] {banned : Fin 3 → Finset ℤ}
    {T pad minSpan turnMargin extra : ℕ} {F : HalfOpenLatticeBox 3} {f L : Fin 3 → ℕ}
    {s : Fin 3 → Bool} {axis other : Fin 3} {cut : ℤ}
    (X : FixedApertureBentExit J banned T pad minSpan turnMargin extra F f L s axis cut)
    (h : axis = other) (R : HalfOpenLatticeBox 3) (wing : ℕ) (plane : ℤ) :
    (X.reindexAxis h).nativePathCore R wing plane = X.nativePathCore R wing plane := by
  cases h
  rfl

/-- The chosen widths already leave the required halo at the outer
direct edges; the only near savings come from a true copied wall. -/
theorem NativeOwnerReceiver.startingGuard_of_selectedWidths
    {P : Finset (Box 3)} {M a K gap height T mesh outerDepth : ℕ}
    {J : Type} [Fintype J] {banned : Fin 3 → Finset ℤ}
    {pad minSpan turnMargin extra : ℕ} {F G : HalfOpenLatticeBox 3}
    {f L : Fin 3 → ℕ} {s : Fin 3 → Bool} {axis : Fin 3} {cut : ℤ}
    (X : FixedApertureBentExit J banned T pad minSpan turnMargin extra F f L s axis cut)
    (hAxis : axis = 1)
    (N : NativeOwnerReceiver P M a K gap height T mesh outerDepth (openCornerAnchor F s) s G)
    (B : HalfOpenLatticeBox 3) (w u : Fin 2 → ℕ) (wing aperture slack : ℕ) (guard clear : ℤ)
    (hGuard : 0 ≤ guard) (hClear : guard ≤ clear)
    (hAp : guard ≤ (aperture : ℤ)) (hSlack : guard ≤ (slack : ℤ))
    (hNear : ∀ j, (N.lo j = 0 ∧ openCornerAmbientLo (openCornerAnchor F s) s G j = 0) ∨
      N.lo j + (aperture : ℤ) ≤ 0)
    (hWall : ∀ j, openCornerAmbientLo (openCornerAnchor F s) s G j = 0 →
      openCornerAmbientLo (openCornerAnchor F s) s B j = 0)
    (hFar : ∀ j, (openCornerReach f L j : ℤ) ≤ N.hi j)
    (hSame : u 0 = u 1)
    (hWidths : ∀ j, let e := (![u 0, w 0, w 1] : Fin 3 → ℕ) j
      f j + e + slack ≤ L j)
    (hWing : (L 1 : ℤ) + (wing : ℤ) ≤ (openCornerReach f L 1 : ℤ) + X.native.span + T) :
    let C : StartingColumnCollar := ⟨openCornerAnchor F s, s, f, L, w, u⟩
    C.directBase ⊆ N.box.finsetCells ∧
    ∀ Q : HalfOpenLatticeBox 3, Q.finsetCells ⊆ C.directBase →
      (∀ j, Q.lower j < Q.upper j) →
      (if C.reflected 0 then Q.upper 0 + clear ≤ C.original.footprint.lower 0
        else C.original.footprint.upper 0 + clear ≤ Q.lower 0) →
      (Q.guardNeighborhood guard).finsetCells ∩ B.finsetCells ⊆ N.box.finsetCells ∧
      Disjoint (C.remainingG ∪ X.nativePathCore N.box wing N.cut) (Q.guardNeighborhood guard).finsetCells := by
  intro C
  have hWidth (j : Fin 3) : C.directUpper j + guard ≤ (L j : ℤ) := by
    have h := hWidths j
    have h' : (f j : ℤ) + ((![u 0, w 0, w 1] : Fin 3 → ℕ) j : ℤ) + slack ≤ L j := by
      exact_mod_cast h
    fin_cases j <;> simp [C, directUpper, ← hSame] at h' ⊢ <;> omega
  have hHigh (j : Fin 3) : C.directUpper j + guard ≤ N.hi j := by
    refine (hWidth j).trans (?_ : (L j : ℤ) ≤ N.hi j)
    refine (show (L j : ℤ) ≤ (openCornerReach f L j : ℤ) from ?_).trans (hFar j)
    fin_cases j <;> simp [openCornerReach]
  have hLow (j : Fin 3) : N.lo j + guard ≤ 0 ∨
      N.lo j = openCornerAmbientLo C.anchor C.reflected B j := by
    rcases hNear j with ⟨hl, hg⟩ | hh
    · exact Or.inr (hl.trans (hWall j hg).symm)
    · exact Or.inl (by omega)
  constructor
  · intro x hx
    have hHull := (mem_openCornerBox _ _ _ _ _).mp (C.directBase_subset_directHull hx)
    apply (mem_openCornerBox _ _ _ _ _).mpr
    intro j
    have h := hHull j
    have hl := N.lo_nonpos j
    have hu := hHigh j
    change 0 ≤ openCornerCoordinate C.anchor C.reflected x j ∧
      openCornerCoordinate C.anchor C.reflected x j < C.directUpper j at h
    change N.lo j ≤ openCornerCoordinate C.anchor C.reflected x j ∧
      openCornerCoordinate C.anchor C.reflected x j < N.hi j
    exact ⟨by omega, by omega⟩
  · intro Q hFit hPos hAway
    refine ⟨C.directGuard_clipped_subset_enclosure B Q N.lo N.hi guard hLow hHigh hPos hFit, ?_⟩
    have hY : (f 1 : ℤ) + (w 0 : ℤ) + guard ≤ L 1 := by
      simpa [C, directUpper] using hWidth 1
    have hWing' : (L 1 : ℤ) + (wing : ℤ) ≤
        (openCornerReach f L 1 : ℤ) + (X.reindexAxis hAxis).native.span + T := by
      rw [(X.reindexAxis_readback hAxis).2.1]
      exact hWing
    have h := StartingColumnCollar.directGuard_disjoint_nativePath (X.reindexAxis hAxis)
      w u N.box Q wing N.cut guard clear hClear hY hWing' hPos hFit hAway
    rwa [FixedApertureBentExit.reindexAxis_nativePathCore] at h

end ContinuousRectangleTilings

