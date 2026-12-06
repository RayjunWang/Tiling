import Theorems.RectangleTilingsSelectedStartingGuard

/-! Read the common direct-port separation from actual selected receiver data. -/
set_option autoImplicit false
set_option maxHeartbeats 6800000
noncomputable section

namespace ContinuousRectangleTilings.LiteralCohortTags

theorem selectedStartingGuards_avoid_cohorts
    {ι J : Type} [Fintype J] {P : Finset (Box 3)}
    {M a K gap height T mesh outerDepth pad minSpan turnMargin extra : ℕ}
    (S : Finset ι) (level : ι → ℤ) (len : ι → ℕ) (start top : ℤ)
    (B : HalfOpenLatticeBox 3) (Fbox G : ↥S → HalfOpenLatticeBox 3)
    (f L : ↥S → Fin 3 → ℕ) (s : ↥S → Fin 3 → Bool)
    (banned : Fin 3 → Finset ℤ) (cut : Slot S level len start top → ℤ)
    (F carrier : ι → Finset (Site 3)) (late : Cut S level len start top → Finset (Site 3))
    (wing aperture slack : ℕ) (guard clear : ℤ) (hGuard : 0 ≤ guard) (hClear : guard ≤ clear)
    (hAp : guard ≤ (aperture : ℤ)) (hSlack : guard ≤ (slack : ℤ)) :
    let own := eventOwner S level len start top
    let D := ↥(startingCollarSlots S level len start top)
    let anchor (v : ↥S) := openCornerAnchor (Fbox v) (s v)
    ∀ (N : ∀ v, NativeOwnerReceiver P M a K gap height T mesh outerDepth (anchor v) (s v) (G v))
      (C : D → StartingColumnCollar)
      (X : ∀ t : Slot S level len start top, FixedApertureBentExit J banned T pad minSpan turnMargin extra
        (Fbox (own t)) (f (own t)) (L (own t)) (s (own t)) (axis S level len start top t) (cut t)),
    let R (v : ↥S) := (N v).box
    let path (t : Slot S level len start top) := (X t).nativePathCore (R (own t)) wing (N (own t)).cut
    let arena (z : Cut S level len start top) :=
      (groups S level len start top z).biUnion (slotTrimmedInput S level len start top F carrier C) ∪
        ((Finset.univ.biUnion fun t : CohortNative z => path t.val) ∪ late z)
    (∀ v, (G v).IsNestedIn B) →
    (Pairwise fun v w => Disjoint (R v).finsetCells (R w).finsetCells) →
    (∀ t, slotTrimmedInput S level len start top F carrier C t ∪ path t ⊆ (R (own t)).finsetCells) →
    (∀ z v, Disjoint (late z) (R v).finsetCells) → (∀ z, late z ⊆ B.finsetCells) →
    (∀ (d : D), let v := own d.val
      C d = ⟨anchor v, s v, f v, L v, (C d).collarWidth, (C d).extensionWidth⟩) →
    (∀ d, (C d).extensionWidth 0 = (C d).extensionWidth 1) →
    (∀ (d : D) j, let v := own d.val
      let e := (![ (C d).extensionWidth 0, (C d).collarWidth 0, (C d).collarWidth 1] : Fin 3 → ℕ) j
      f v j + e + slack ≤ L v j) →
    (∀ (d : D) j, let v := own d.val
      ((N v).lo j = 0 ∧ openCornerAmbientLo (anchor v) (s v) (G v) j = 0) ∨ (N v).lo j + (aperture : ℤ) ≤ 0) →
    (∀ v j, openCornerAmbientLo (anchor v) (s v) (G v) j = 0 → openCornerAmbientLo (anchor v) (s v) B j = 0) →
    (∀ v j, (openCornerReach (f v) (L v) j : ℤ) ≤ (N v).hi j) →
    (∀ (d : D), let v := own d.val
      (L v 1 : ℤ) + (wing : ℤ) ≤ (openCornerReach (f v) (L v) 1 : ℤ) + (X d.val).native.span + T) →
    (∀ d : D, (C d).directBase ⊆ (R (own d.val)).finsetCells) ∧
    ∀ (d : D) (Q : HalfOpenLatticeBox 3), Q.finsetCells ⊆ (C d).directBase →
      (∀ j, Q.lower j < Q.upper j) →
      (if (C d).reflected 0 then Q.upper 0 + clear ≤ (C d).original.footprint.lower 0
        else (C d).original.footprint.upper 0 + clear ≤ Q.lower 0) →
      (∀ z, Disjoint (arena z) (Q.guardNeighborhood guard).finsetCells) ∧
        (∀ e ≠ d, Disjoint (C e).directBase (Q.guardNeighborhood guard).finsetCells) := by
  intro own D anchor N C X R path arena hG hPair hPath hLate hLateIn hC hSame hWidths hNear hWall hFar hWing
  have hLocal (d : D) :
      (C d).directBase ⊆ (R (own d.val)).finsetCells ∧
      ∀ Q : HalfOpenLatticeBox 3, Q.finsetCells ⊆ (C d).directBase →
      (∀ j, Q.lower j < Q.upper j) →
      (if (C d).reflected 0 then Q.upper 0 + clear ≤ (C d).original.footprint.lower 0
        else (C d).original.footprint.upper 0 + clear ≤ Q.lower 0) →
      (Q.guardNeighborhood guard).finsetCells ∩ B.finsetCells ⊆ (R (own d.val)).finsetCells ∧
      Disjoint ((C d).remainingG ∪ path d.val) (Q.guardNeighborhood guard).finsetCells := by
    let v := own d.val
    have H := (N v).startingGuard_of_selectedWidths (X d.val) (startingSlot_axis S level len start top d) B
      (C d).collarWidth (C d).extensionWidth wing aperture slack guard clear hGuard hClear hAp hSlack
      (hNear d) (hWall v) (hFar v) (hSame d) (hWidths d) (hWing d)
    let E : StartingColumnCollar := ⟨anchor v, s v, f v, L v, (C d).collarWidth, (C d).extensionWidth⟩
    change E.directBase ⊆ (R (own d.val)).finsetCells ∧ _ at H
    have he : E = C d := (hC d).symm
    exact he ▸ H
  have hDirect (d : D) := (hLocal d).1
  exact ⟨hDirect, startingGuard_avoids_actualCohortArenas S level len start top B R guard clear F carrier C path late
    (fun v => (N v).nested.finsetCells_subset.trans (hG v).finsetCells_subset)
    hPair hPath hDirect hLate hLateIn (fun d => (hLocal d).2)⟩

end ContinuousRectangleTilings.LiteralCohortTags

