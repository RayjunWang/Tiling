import Theorems.RectangleTilingsUniformActualGuardedEvent
import Theorems.RectangleTilingsOrdinaryNativeOwnerNode
import Theorems.RectangleTilingsPreparedStartingPath

/-! Produce every microscopic certificate from the actual prepared native tracks. -/
set_option autoImplicit false
set_option maxHeartbeats 6700000
set_option maxRecDepth 17500
noncomputable section

namespace ContinuousRectangleTilings.LiteralCohortTags

open RectilinearNetworkSkeleton

theorem exists_actualNativeEventPathCertificates {ι J : Type} [Fintype J]
    (S : Finset ι) (level : ι → ℤ) (len : ι → ℕ) (start top : ℤ)
    (F R : ↥S → HalfOpenLatticeBox 3) (f L : ↥S → Fin 3 → ℕ) (s : ↥S → Fin 3 → Bool)
    (banned : Fin 3 → Finset ℤ) (T pad minSpan turnMargin extra : ℕ)
    (cut : Slot S level len start top → ℤ) :
    let I := Slot S level len start top
    let own := eventOwner S level len start top
    let dir := LiteralCohortTags.axis S level len start top
    ∀ (X : ∀ t : I, FixedApertureBentExit J banned T pad minSpan turnMargin extra
      (F (own t)) (f (own t)) (L (own t)) (s (own t)) (dir t) (cut t))
      (A : ι → OpenCornerArenas)
      (C : ↥(startingCollarSlots S level len start top) → StartingColumnCollar)
      (M fat width wing : ℕ) (plane : ↥S → ℤ),
      let a (v : ↥S) := openCornerAnchor (F v) (s v)
      let mode (v : ↥S) := eventMode S level len start top v.val
      let Jv (v : ↥S) := ↥(nativeNodeSlots S level len start top v)
      let Y (v : ↥S) (t : Jv v) := transportNativeOwnerExit X
        ((mem_nativeNodeSlots S level len start top).mp t.property)
      let old (v : ↥S) := ((mode v).nativeObstacle (a v) (s v) (f v) (L v) : Set (Site 3)) ∪
        {x | ∃ t : Jv v, x ∈ (Y v t).native.bentTrackCells (Y v t).far (openCornerTurnAxis (dir t.val))}
      let before (v : ↥S) := nativeBeforeLanding (R v) (s v 2) (plane v)
      let path (t : I) := (X t).nativePathCore (R (own t)) wing (plane (own t))
      let foot (p : ι) := (A p).footprint.finsetCells
      let carrier (p : ι) := (A p).carrier.finsetCells
      (∀ v, A v.val = openCornerArenas (a v) (s v) (f v) (L v)) →
      (∀ i, let v := own i.val
        C i = ⟨a v, s v, f v, L v, (C i).collarWidth, (C i).extensionWidth⟩) →
      M ∣ T → M ∣ wing → max fat width ≤ T → max fat width ≤ pad →
      (∀ v j, max fat width ≤ f v j ∧ f v j + max fat width ≤ L v j) →
      max fat width ≤ turnMargin → (∀ t, max fat width ≤ (X t).native.span) →
      (∀ v x, x ∈ old v → if s v 2 then plane v ≤ x 2 else x 2 < plane v) →
      (∀ v (t : Jv v), Disjoint (nativeDeliveryCollar (before v) T (Y v t).far (s v 2)).cells (old v)) →
      (∀ v (t : Jv v), ((max fat width : ℕ) : ℤ) ≤
        (nativeDeliveryEnd (before v) T (Y v t).far (s v 2)).2 -
          (nativeDeliveryEnd (before v) T (Y v t).far (s v 2)).1) →
      (∀ v, if s v 2 then ((max fat width : ℕ) : ℤ) ≤ plane v - (R v).lower 2
        else ((max fat width : ℕ) : ℤ) ≤ (R v).upper 2 - plane v) →
      (∀ i, f (own i.val) 1 + (C i).collarWidth 0 + fat ≤ L (own i.val) 1) →
      (∀ i, f (own i.val) 2 + (C i).collarWidth 1 + fat ≤ L (own i.val) 2) →
      ∀ t : I, Nonempty (CohortCoreCover M width (path t)) ∧
        Nonempty (NativeAuxiliaryBranch fat (slotTrimmedInput S level len start top foot carrier C t)
          (path t) (nativeLandingRoom (R (own t)) T wing (X t).far (s (own t) 2) (plane (own t)))) := by
  classical
  intro I own dir X A C M fat width wing plane a mode Jv Y old before path foot carrier
    hA hCEq hMT hMW hT hPad hSize hTurn hSpan hOld hCollar hDepth hLanding hCY hCZ t
  let v := own t
  let u : Jv v := ⟨t, (mem_nativeNodeSlots S level len start top).mpr rfl⟩
  have hDirs : ∀ j, (mode v).hasExit j ↔ ∃ p : Jv v, dir p.val = j :=
    (nativeNodeSlots_modes S level len start top v).1
  have hSp (p : Jv v) : max fat width ≤ (Y v p).native.span := by
    have he := (transportNativeOwnerExit_readback X
      ((mem_nativeNodeSlots S level len start top).mp p.property)).2.1
    exact he.symm ▸ hSpan p.val
  have h := exists_preparedNativePathCertificates banned (mode v) (F v) (R v) (f v) (L v) (s v)
    (fun p : Jv v => dir p.val) (fun p => cut p.val) (Y v) M fat width wing (plane v)
    hMT hMW hT hPad (fun j => (hSize v j).1) (fun j => (hSize v j).2) hTurn hSp hDirs
    (hOld v) (hCollar v) (hDepth v) (hLanding v) u
  have hDef : Y v u = X t := by
    unfold Y transportNativeOwnerExit u v
    rfl
  dsimp only at h
  rw [hDef] at h
  refine ⟨h.1, ?_⟩
  by_cases ht : t ∈ startingCollarSlots S level len start top
  · let d : ↥(startingCollarSlots S level len start top) := ⟨t, ht⟩
    have hAxis : dir t = 1 := startingSlot_axis S level len start top d
    have hy := h.2.2 hAxis (C d).collarWidth (C d).extensionWidth (hCY d) (hCZ d)
    have hRead : slotTrimmedInput S level len start top foot carrier C t =
        (⟨a v, s v, f v, L v, (C d).collarWidth, (C d).extensionWidth⟩ : StartingColumnCollar).remainingG := by
      unfold slotTrimmedInput
      rw [dif_pos ht]
      exact congrArg StartingColumnCollar.remainingG (hCEq d)
    rw [hRead]
    exact hy
  · have hFit (j : Fin 3) : f v j ≤ L v j := (Nat.le_add_right _ _).trans (hSize v j).2
    have hg := (openCornerArenas_partitions (a v) (s v) (f v) (L v) hFit).gTerminal_eq
    have hRead : slotTrimmedInput S level len start top foot carrier C t =
        if dir t = 0 then (A v.val).footprint.finsetCells
        else (openCornerArenas (a v) (s v) (f v) (L v)).gTerminal := by
      unfold slotTrimmedInput
      rw [dif_neg ht]
      change (if t.val.2 then foot v.val else carrier v.val \ foot v.val) = _
      cases hb : t.val.2
      · simp [dir, LiteralCohortTags.axis, hb, foot, carrier, hA v, hg]
      · simp [dir, LiteralCohortTags.axis, hb, foot]
    rw [hRead, hA v]
    exact h.2.1

end ContinuousRectangleTilings.LiteralCohortTags

