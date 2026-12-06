import Theorems.RectangleTilingsWideNativeBandNode
import Theorems.RectangleTilingsEventNativeSlotReadback
import Theorems.RectangleTilingsHeterogeneousReceiverSites

/-! Select a genuine ordinary Q receiver from the globally fixed literal native tracks. -/
set_option autoImplicit false
set_option maxHeartbeats 6800000
set_option maxRecDepth 18000
noncomputable section

namespace ContinuousRectangleTilings

open LiteralCohortTags RectilinearNetworkSkeleton

/-- Change only the owner index of a selected track. The selector's
finite avoidance-index type remains the original one. -/
def transportNativeOwnerExit {I J V : Type} [Fintype J]
    {banned : Fin 3 → Finset ℤ} {T pad minSpan turnMargin extra : ℕ}
    {owner : I → V} {F : V → HalfOpenLatticeBox 3} {f L : V → Fin 3 → ℕ}
    {s : V → Fin 3 → Bool} {axis : I → Fin 3} {cut : I → ℤ}
    (X : ∀ t, FixedApertureBentExit J banned T pad minSpan turnMargin extra
      (F (owner t)) (f (owner t)) (L (owner t)) (s (owner t)) (axis t) (cut t))
    {t : I} {v : V} (h : owner t = v) :
    FixedApertureBentExit J banned T pad minSpan turnMargin extra (F v) (f v) (L v) (s v) (axis t) (cut t) :=
  h ▸ X t

theorem transportNativeOwnerExit_readback {I J V : Type} [Fintype J]
    {banned : Fin 3 → Finset ℤ} {T pad minSpan turnMargin extra : ℕ}
    {owner : I → V} {F : V → HalfOpenLatticeBox 3} {f L : V → Fin 3 → ℕ}
    {s : V → Fin 3 → Bool} {axis : I → Fin 3} {cut : I → ℤ}
    (X : ∀ t, FixedApertureBentExit J banned T pad minSpan turnMargin extra
      (F (owner t)) (f (owner t)) (L (owner t)) (s (owner t)) (axis t) (cut t))
    {t : I} {v : V} (h : owner t = v) :
    let Y := transportNativeOwnerExit X h
    Y.far = (X t).far ∧ Y.native.span = (X t).native.span ∧ Y.turn = (X t).turn := by
  cases h
  exact ⟨rfl, rfl, rfl⟩

/-- The ordinary native F/G node is obtained on the actual physical
owner fibre. It retains the globally protected tracks and can fill its
own exact projected complement into a later-selected common cell. -/
theorem TwoAxisCondition.exists_ordinaryNativeOwnerNode_three
    {Q : Finset (Box 3)} (hQ : TwoAxisCondition Q) :
    ∃ D : ℕ, 0 < D ∧ ∀ (M : ℕ+) (_hM : ∀ B ∈ Q, ∀ j, (B j : ℕ) ∣ (M : ℕ)),
      D ≤ (M : ℕ) → ∃ minimum : ℕ, 0 < minimum ∧
      ∀ a : ℕ, minimum ≤ a → Nat.ModEq (M : ℕ) a 1 →
      ∃ K aperture clearance : ℕ, 2 ≤ aperture ∧ 0 < clearance ∧
      ∀ gap height : ℕ, clearance ≤ gap → a * M + gap ≤ height →
      ∀ {ι J : Type} [Fintype J]
        (S : Finset ι) (level : ι → ℤ) (len : ι → ℕ) (start top : ℤ)
        (F G : ↥S → HalfOpenLatticeBox 3) (f L : ↥S → Fin 3 → ℕ) (s : ↥S → Fin 3 → Bool)
        (banned : Fin 3 → Finset ℤ) (T pad minSpan turnMargin extra : ℕ)
        (cut : Slot S level len start top → ℤ),
      let I := Slot S level len start top
      let own := eventOwner S level len start top
      let dir := LiteralCohortTags.axis S level len start top
      ∀ (X : ∀ t : I, FixedApertureBentExit J banned T pad minSpan turnMargin extra
          (F (own t)) (f (own t)) (L (own t)) (s (own t)) (dir t) (cut t))
        (coarse : I → Site 3) (enlargement landingDepth outerDepth margin : ℕ) (v : ↥S),
      let Iv := ↥(nativeNodeSlots S level len start top v)
      let Y (t : Iv) := transportNativeOwnerExit X ((mem_nativeNodeSlots S level len start top).mp t.property)
      let mode := eventMode S level len start top v.val
      let anchor := openCornerAnchor (F v) (s v)
      let wing := wideNativeGridWing T enlargement
      let mesh := wideNativeGridScale T enlargement
      let travel := extra + 4 * T + landingDepth
      let required := ((((32 * 32) ^ 3 + 54) * projectedOutletWindowWidth M a K gap : ℕ) : ℤ)
      aperture ≤ T → aperture ≤ pad → 0 < minSpan → 0 < turnMargin →
      (∀ j, aperture ≤ f v j ∧ f v j + aperture ≤ L v j) →
      (∀ j, (F v).upper j - (F v).lower j = (f v j : ℤ)) →
      (∀ t : Iv, aperture ≤ (X t.val).native.span) →
      (∀ t : Iv, let r := (openCornerReach (f v) (L v) (openCornerTurnAxis (dir t.val)) : ℤ)
        r + (aperture : ℤ) ≤ cut t.val ∧ cut t.val + (X t.val).turn + 3 * (T : ℤ) ≤ r + extra) →
      (∀ (t : Iv) j, j ≠ (2 : Fin 3) → let r := (openCornerReach (f v) (L v) j : ℤ)
        let z := if j = dir t.val then r + ((X t.val).native.span : ℤ) else cut t.val + ((X t.val).turn : ℤ)
        r + (aperture : ℤ) + wing ≤ z + (T : ℤ) ∧ z + 2 * (T : ℤ) + wing + aperture ≤ r + extra) →
      (∀ t j, j ≠ (2 : Fin 3) → (X t).far j = wideNativeFineLabel enlargement (coarse t j) ∧ (X t).far j ∉ banned j) →
      (∀ j ≠ (2 : Fin 3), Function.Injective fun t => coarse t j) →
      (∀ j, blockedCohortMeshLabels (Finset.univ : Finset ↥S) F T j ⊆ banned j) →
      required < (margin : ℤ) → a * M + gap ≤ landingDepth → margin ≤ landingDepth → mesh ≤ margin →
      (∀ j ≠ (2 : Fin 3), (margin : ℤ) ≤ (openCornerReach (f v) (L v) j : ℤ) + aperture) →
      (∀ j, openCornerAmbientLo anchor (s v) (G v) j = 0 ∨
        openCornerAmbientLo anchor (s v) (G v) j ≤ -(aperture : ℤ) - (mesh : ℤ)) →
      (∀ j, (openCornerReach (f v) (L v) j : ℤ) + travel + (aperture : ℤ) + mesh +
        (if j = 2 then (outerDepth : ℤ) else 0) ≤ openCornerAmbientHi anchor (s v) (G v) j) →
      ∃ lo hi : Site 3, ∃ z : ℤ,
        let R := openCornerBox anchor (s v) lo hi
        let plane := physicalChartCut anchor (s v) 2 z
        let path (t : Iv) := (Y t).nativePathCore R wing plane
        let land (t : Iv) := nativeLandingRoom R T wing (Y t).far (s v 2) plane
        let terminals := mode.nativeTerminals anchor (s v) (f v) (L v)
        let before := nativeBeforeLanding R (s v 2) plane
        let old : Set (Site 3) := (mode.nativeObstacle anchor (s v) (f v) (L v) : Set (Site 3)) ∪
          {x | ∃ t, x ∈ (Y t).native.bentTrackCells (Y t).far (openCornerTurnAxis (dir t.val))}
        R.IsNestedIn (G v) ∧ (nativeFarReceiver R (s v 2) outerDepth).IsNestedIn (G v) ∧
        (∀ j, (mesh : ℤ) ∣ physicalChartCut anchor (s v) j (hi j)) ∧
        (∀ j, lo j = openCornerAmbientLo anchor (s v) (G v) j ∨
          (mesh : ℤ) ∣ physicalChartCut anchor (s v) j (lo j)) ∧
        (∀ j, lo j ≤ 0) ∧ (∀ j, (openCornerReach (f v) (L v) j : ℤ) + aperture ≤ hi j) ∧
        (∀ j, R.upper j - R.lower j ≤ (openCornerReach (f v) (L v) j : ℤ) + travel + 2 * (aperture : ℤ) + 2 * mesh) ∧
        (T : ℤ) ∣ plane ∧ R.lower 2 < plane ∧ plane < R.upper 2 ∧
        (landingDepth : ℤ) + T ≤ (if s v 2 then plane - R.lower 2 else R.upper 2 - plane) ∧
        (∀ x ∈ old, if s v 2 then plane + 1 ≤ x 2 else x 2 + 1 < plane) ∧
        (∀ t, (T : ℤ) ≤ (nativeDeliveryEnd before T (Y t).far (s v 2)).2 -
          (nativeDeliveryEnd before T (Y t).far (s v 2)).1) ∧
        (∀ t, Disjoint (nativeDeliveryCollar before T (Y t).far (s v 2)).cells old) ∧
        (∀ (t : Iv) j, j ≠ (2 : Fin 3) → R.lower j ≤ (placedGridRoom mesh (coarse t.val)).lower j ∧
          (placedGridRoom mesh (coarse t.val)).upper j ≤ R.upper j) ∧
        (∀ t, (land t).IsNestedIn R ∧ path t ⊆ R.finsetCells ∧ Disjoint terminals (path t)) ∧
        (Pairwise fun t u => Disjoint (path t) (path u)) ∧ terminals ⊆ R.finsetCells ∧
        ∃ N : ProjectedReceiverSite Q M a K gap height R (terminals ∪ Finset.univ.biUnion path),
          N.axis = 2 ∧ N.side = s v 2 ∧ N.required = required := by
  classical
  obtain ⟨D, hD, solve⟩ := hQ.exists_wideNativeBandNode_bounded_three
  refine ⟨D, hD, fun M hM hDM => ?_⟩
  obtain ⟨minimum, hMin, solve⟩ := solve M hM hDM
  refine ⟨minimum, hMin, fun a ha hPhase => ?_⟩
  obtain ⟨K, aperture, clearance, hAp, hClr, solve⟩ := solve a ha hPhase
  refine ⟨K, aperture, clearance, hAp, hClr, ?_⟩
  intro gap height hGap hHeight ι J _ S level len start top F G f L s banned T pad minSpan turnMargin extra cut
    I own dir X coarse enlargement landingDepth outerDepth margin v Iv Y mode anchor wing mesh travel required
    hAT hAP hMinS hTurnP hFL hSize hSpan hTurn hLocal hLabel hInject hBanned hOverlap hHeightL hLM hMM hRes hNear hHigh
  obtain ⟨hMode, hDir, hCards⟩ := nativeNodeSlots_modes S level len start top v
  have hY (t : Iv) := transportNativeOwnerExit_readback X ((mem_nativeNodeSlots S level len start top).mp t.property)
  have hFar (t : Iv) : (Y t).far = (X t.val).far := (hY t).1
  have hSp (t : Iv) : (Y t).native.span = (X t.val).native.span := (hY t).2.1
  have hTr (t : Iv) : (Y t).turn = (X t.val).turn := (hY t).2.2
  have hMargin : 0 < margin := by
    have h : 0 ≤ required := Int.natCast_nonneg _
    omega
  have hBlocked (j : Fin 3) : blockedCohortMeshLabels (Finset.univ : Finset Unit) (fun _ => F v) T j ⊆ banned j :=
    (oneOwner_blockedCohortMeshLabels_subset S F T v j).trans (hBanned j)
  obtain ⟨lo, hi, z, hNest, hOut, hHiPhase, hLoPhase, hRoom, _, hPlane, hPL, hPU, hLo, hHi, _,
    hWidth, hDep, hOld, _, hColDep, hSafe, hLand, hPath, hPair, hSep, hTerm, hFree, hExact, hFill⟩ :=
    solve gap height hGap hHeight mode (F v) (G v) (f v) (L v) (s v) (fun t : Iv => dir t.val)
      (fun t => cut t.val) Y (fun t => coarse t.val) enlargement landingDepth outerDepth margin
      hCards hAT hAP hMinS hTurnP hFL hSize hMode hDir
      (fun t => by simpa only [hSp] using hSpan t)
      (fun t => by simpa only [hTr] using hTurn t)
      (fun t j hj => by simpa only [hTr, hSp] using hLocal t j hj)
      (fun t j hj => by simpa only [hFar] using hLabel t.val j hj)
      (fun j hj t u he => Subtype.ext ((hInject j hj) he)) hBlocked hMargin hHeightL hLM hMM hRes hNear hHigh
  refine ⟨lo, hi, z, hNest, hOut, hHiPhase, hLoPhase, hLo, hHi, hWidth, hPlane, hPL, hPU,
    hDep, hOld, hColDep, hSafe, hRoom, fun t => ⟨hLand t, hPath t, hSep t⟩, hPair, hTerm, ?_⟩
  let R := openCornerBox anchor (s v) lo hi
  let free := nativeFreeCornerWindow R (s v 2) margin
  refine ⟨⟨2, s v 2, free, required, ?_, ?_⟩, rfl, rfl, rfl⟩
  · intro j hj
    have h := hFree j hj
    change free.lower j = R.lower j ∧ free.upper j = R.lower j + (margin : ℤ) at h
    exact ⟨h.1, by rw [h.1, h.2]; omega⟩
  · intro receiver hr
    obtain ⟨Z, hA, hS, hH, hT, hPositive, _⟩ := hFill receiver hr
    exact ⟨Z, hA, hS, hH, hT, by rw [← hExact]; exact hPositive⟩

end ContinuousRectangleTilings
