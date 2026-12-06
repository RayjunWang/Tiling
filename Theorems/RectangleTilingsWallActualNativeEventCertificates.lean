import Theorems.RectangleTilingsActualNativeEventCertificates
import Theorems.RectangleTilingsWallPreparedNativePaths

/-! Literal scheduled-event slots carry wall-eligible, unshifted upper charts. -/
set_option autoImplicit false
set_option maxHeartbeats 7800000
set_option maxRecDepth 17500
noncomputable section

namespace ContinuousRectangleTilings.LiteralCohortTags

open RectilinearNetworkSkeleton

private theorem transportOwnerExit_path {I J V : Type} [Fintype J]
    {banned : Fin 3 → Finset ℤ} {T pad minSpan turnMargin extra : ℕ}
    {owner : I → V} {F : V → HalfOpenLatticeBox 3} {f L : V → Fin 3 → ℕ}
    {s : V → Fin 3 → Bool} {axis : I → Fin 3} {cut : I → ℤ}
    (X : ∀ t, FixedApertureBentExit J banned T pad minSpan turnMargin extra
      (F (owner t)) (f (owner t)) (L (owner t)) (s (owner t)) (axis t) (cut t))
    {t : I} {v : V} (h : owner t = v) (R : HalfOpenLatticeBox 3) (wing : ℕ) (plane : ℤ) :
    (transportNativeOwnerExit X h).nativePathCore R wing plane = (X t).nativePathCore R wing plane := by
  cases h
  rfl

theorem exists_wallActualNativeEventPathCertificates {ι J : Type} [Fintype J]
    (S : Finset ι) (level : ι → ℤ) (len : ι → ℕ) (start top : ℤ)
    (B : HalfOpenLatticeBox 3) (F R : ↥S → HalfOpenLatticeBox 3) (f L : ↥S → Fin 3 → ℕ) (s : ↥S → Fin 3 → Bool)
    (banned : Fin 3 → Finset ℤ) (T pad minSpan turnMargin extra : ℕ)
    (cut : Slot S level len start top → ℤ) :
    let I := Slot S level len start top
    let own := eventOwner S level len start top
    let dir := LiteralCohortTags.axis S level len start top
    ∀ (X : ∀ t : I, FixedApertureBentExit J banned T pad minSpan turnMargin extra
      (F (own t)) (f (own t)) (L (own t)) (s (own t)) (dir t) (cut t))
      (A : ι → OpenCornerArenas)
      (C : ↥(startingCollarSlots S level len start top) → StartingColumnCollar)
      (M fat width wing reserve : ℕ) (plane : ↥S → ℤ),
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
      reserve < fat → (∀ t, (reserve : ℤ) < cut t) →
      (∀ v j, if s v j then a v j = B.upper j ∨ a v j < B.upper j - (reserve : ℤ)
        else a v j = B.lower j ∨ B.lower j + (reserve : ℤ) < a v j) →
      (∀ v j, if s v j then B.lower j + (reserve : ℤ) < (R v).lower j else (R v).upper j < B.upper j - (reserve : ℤ)) →
      (∀ t j, j ≠ (2 : Fin 3) → let S := nativeLandingRoom (R (own t)) T wing (X t).far (s (own t) 2) (plane (own t))
        B.lower j + (reserve : ℤ) < S.lower j ∧ S.upper j < B.upper j - (reserve : ℤ)) →
      (∀ v p, ((openCornerArenas (a v) (s v) (f v) (L v)).terminalBoxes p).IsNestedIn (R v)) →
      (∀ t, path t ⊆ (R (own t)).finsetCells) →
      ∀ t : I, Nonempty (CohortCoreCover M width (path t)) ∧
        ∃ N : NativeAuxiliaryBranch fat (slotTrimmedInput S level len start top foot carrier C t)
          (path t) (nativeLandingRoom (R (own t)) T wing (X t).far (s (own t) 2) (plane (own t))),
          (∀ p, EarlyWallReserve.EligibleBox B (N.chart.cell p) reserve) ∧
          ∀ p, EarlyWallReserve.EligibleBox B (N.inputChart.box p) reserve := by
  classical
  intro I own dir X A C M fat width wing reserve plane a mode Jv Y old before path foot carrier
    hA hCEq hMT hMW hT hPad hSize hTurn hSpan hOld hCollar hDepth hLanding hCY hCZ hRes hCut hNear hFar hTang hTerms hPath t
  let v := own t
  let u : Jv v := ⟨t, (mem_nativeNodeSlots S level len start top).mpr rfl⟩
  have hDirs : ∀ j, (mode v).hasExit j ↔ ∃ p : Jv v, dir p.val = j :=
    (nativeNodeSlots_modes S level len start top v).1
  have hSp (p : Jv v) : max fat width ≤ (Y v p).native.span := by
    have he := (transportNativeOwnerExit_readback X
      ((mem_nativeNodeSlots S level len start top).mp p.property)).2.1
    exact he.symm ▸ hSpan p.val
  have hYGeom (p : Jv v) :
      let land := nativeLandingRoom (R v) T wing (Y v p).far (s v 2) (plane v)
      ∀ j ≠ (2 : Fin 3), B.lower j + (reserve : ℤ) < land.lower j ∧ land.upper j < B.upper j - (reserve : ℤ) := by
    intro land j hj
    have hOwner := (mem_nativeNodeSlots S level len start top).mp p.property
    have hFarRead := (transportNativeOwnerExit_readback X hOwner).1
    have hOwner' : own p.val = v := hOwner
    change B.lower j + (reserve : ℤ) < (nativeLandingRoom (R v) T wing (Y v p).far (s v 2) (plane v)).lower j ∧
      (nativeLandingRoom (R v) T wing (Y v p).far (s v 2) (plane v)).upper j < B.upper j - (reserve : ℤ)
    dsimp only [Y]
    rw [hFarRead]
    have hh := hTang p.val j hj
    change B.lower j + (reserve : ℤ) <
        (nativeLandingRoom (R (own p.val)) T wing (X p.val).far (s (own p.val) 2) (plane (own p.val))).lower j ∧
      (nativeLandingRoom (R (own p.val)) T wing (X p.val).far (s (own p.val) 2) (plane (own p.val))).upper j <
        B.upper j - (reserve : ℤ) at hh
    let valid (z : ↥S) :=
      let A := nativeLandingRoom (R z) T wing (X p.val).far (s z 2) (plane z)
      B.lower j + (reserve : ℤ) < A.lower j ∧ A.upper j < B.upper j - (reserve : ℤ)
    exact Eq.mp (congrArg valid hOwner') hh
  have hYPath (p : Jv v) : (Y v p).nativePathCore (R v) wing (plane v) ⊆ (R v).finsetCells := by
    have hOwner := (mem_nativeNodeSlots S level len start top).mp p.property
    have hOwner' : own p.val = v := hOwner
    dsimp only [Y]
    rw [transportOwnerExit_path X hOwner]
    have hh := hPath p.val
    change (X p.val).nativePathCore (R (own p.val)) wing (plane (own p.val)) ⊆ (R (own p.val)).finsetCells at hh
    let valid (z : ↥S) := (X p.val).nativePathCore (R z) wing (plane z) ⊆ (R z).finsetCells
    exact Eq.mp (congrArg valid hOwner') hh
  have h := exists_wallPreparedNativePathCertificates banned (mode v) B (F v) (R v) (f v) (L v) (s v)
    (fun p : Jv v => dir p.val) (fun p => cut p.val) (Y v) M fat width wing reserve (plane v)
    hMT hMW hT hPad (fun j => (hSize v j).1) (fun j => (hSize v j).2) hTurn hSp hDirs hRes (fun p => hCut p.val)
    (hNear v) (hFar v) (fun p => hYGeom p) (hTerms v) hYPath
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
