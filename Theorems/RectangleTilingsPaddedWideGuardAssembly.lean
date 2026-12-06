import Theorems.RectangleTilingsExactNativeGuards
import Theorems.RectangleTilingsPhasedStationaryEnclosure
import Theorems.RectangleTilingsPaddedWideLandingBudget

/-! Jointly reserve guarded native travel on the actual wide endpoint phase. -/
set_option autoImplicit false
set_option maxHeartbeats 4700000
noncomputable section

namespace ContinuousRectangleTilings

/-- The raw geometry pays for a coarse guard and both wide landing legs.
The independent collar reserve increases carrier widths, without increasing
the fixed early opening in the physical source footprint. -/
theorem exists_paddedWideGuardAssembly_with_length_bounds
    (M : ℕ+) (T pad fat enlargement nodeBound tagBound width externalCount : ℕ)
    (collarReserve landingDepth outerDepth : ℕ)
    (hFat : 0 < fat) (hFT : fat ≤ T) (hPad : fat ≤ pad) :
    let mesh := wideNativeGridScale T enlargement
    let wing := wideNativeGridWing T enlargement
    let banBound := nodeBound * width + externalCount
    let extra := paddedWideLandingBudget T enlargement fat tagBound banBound
    let travel := extra + 4 * T + landingDepth
    let near := fat + mesh
    let margin := max fat collarReserve
    let radius := 2 * width + margin + (M : ℕ) + travel + fat + mesh + outerDepth + near
    ∀ {V I : Type} [Fintype V] [Fintype I]
      (B : HalfOpenLatticeBox 3) (F : V → HalfOpenLatticeBox 3)
      (f : V → Fin 3 → ℕ) (owner : I → V) (axis : I → Fin 3) (blocked : Fin 3 → Finset ℤ),
    Fintype.card V ≤ nodeBound → Fintype.card I ≤ tagBound →
    (∀ t, axis t ≠ 2) → (∀ v, (F v).IsNestedIn B) →
    (∀ v j, (F v).upper j - (F v).lower j = (f v j : ℤ)) →
    (∀ v j, 14 * T + 3 * pad ≤ f v j ∧ f v j ≤ width) →
    (∀ j, 2 * ((radius : ℤ) + 2 * mesh) + 1 ≤ B.upper j - B.lower j) →
    (∀ v j, ((F v).lower j = B.lower j ∨ (radius : ℤ) + 4 * mesh ≤ (F v).lower j - B.lower j) ∧
      ((F v).upper j = B.upper j ∨ (radius : ℤ) + 4 * mesh ≤ B.upper j - (F v).upper j)) →
    (Pairwise fun v u => (F v).SeparatedBy (F u) (2 * ((radius : ℤ) + 2 * mesh) + 1)) →
    (∀ j, (blocked j).card ≤ externalCount) →
    let banned (j : Fin 3) := blockedCohortMeshLabels (Finset.univ : Finset V) F T j ∪ blocked j
    ∃ (L : V → Fin 3 → ℕ) (s : V → Fin 3 → Bool) (G : V → HalfOpenLatticeBox 3),
      let reach (v : V) (j : Fin 3) :=
        openCornerReach (f v) (L v) j + travel + fat + mesh + if j = 2 then outerDepth else 0
      let cut (t : I) := ((openCornerReach (f (owner t)) (L (owner t)) (openCornerTurnAxis (axis t)) + fat + wing : ℕ) : ℤ)
      (∀ v j, (M : ℕ) ∣ L v j ∧ f v j + fat ≤ L v j ∧ f v j + collarReserve ≤ L v j) ∧
      (∀ v j, L v j < f v j + margin + M) ∧
      (∀ v, (F v).IsNestedIn (G v) ∧ (G v).IsNestedIn B) ∧
      (∀ v j, IsCoarseAtlasCut B 0 mesh fat j ((G v).lower j) ∧ IsCoarseAtlasCut B 0 mesh fat j ((G v).upper j)) ∧
      (∀ v j, let a := openCornerAnchor (F v) (s v)
        (openCornerAmbientLo a (s v) (G v) j = 0 ∧ openCornerAmbientLo a (s v) B j = 0) ∨
          openCornerAmbientLo a (s v) (G v) j ≤ -(fat : ℤ) - (mesh : ℤ)) ∧
      (∀ v j, (reach v j : ℤ) ≤ openCornerAmbientHi (openCornerAnchor (F v) (s v)) (s v) (G v) j) ∧
      (∀ v j, if s v j then B.lower j + (fat : ℤ) ≤ (G v).lower j
        else (G v).upper j + (fat : ℤ) ≤ B.upper j) ∧
      (∀ v j, (if s v j then (G v).upper j = B.upper j else (G v).lower j = B.lower j) →
        openCornerAmbientLo (openCornerAnchor (F v) (s v)) (s v) (G v) j = 0) ∧
      (∀ v j, (F v).lower j - (G v).lower j ≤ (radius : ℤ) + 2 * mesh ∧
        (G v).upper j - (F v).upper j ≤ (radius : ℤ) + 2 * mesh) ∧
      (Pairwise fun v u => (G v).SeparatedBy (G u) 1) ∧
      let J := Fin ((banBound + Fintype.card I + 1) * (8 * enlargement + 1) + Fintype.card I)
      ∃ (X : ∀ t, FixedApertureBentExit J banned T pad (wing + fat) fat extra
          (F (owner t)) (f (owner t)) (L (owner t)) (s (owner t)) (axis t) (cut t))
        (coarse : I → Site 3),
        (∀ t j, j ≠ (2 : Fin 3) → (X t).far j = wideNativeFineLabel enlargement (coarse t j) ∧ (X t).far j ∉ banned j) ∧
        (∀ j ≠ (2 : Fin 3), Function.Injective fun t => coarse t j) ∧
        (∀ t, cut t + ((X t).turn : ℤ) + 3 * (T : ℤ) ≤
          (openCornerReach (f (owner t)) (L (owner t)) (openCornerTurnAxis (axis t)) : ℤ) + extra) ∧
        ∀ t j, j ≠ (2 : Fin 3) →
          let r := (openCornerReach (f (owner t)) (L (owner t)) j : ℤ)
          let z := if j = axis t then r + ((X t).native.span : ℤ) else cut t + ((X t).turn : ℤ)
          r + (fat : ℤ) + wing ≤ z + (T : ℤ) ∧ z + 2 * (T : ℤ) + wing + fat ≤ r + extra := by
  classical
  intro mesh wing banBound extra travel near margin radius V I _ _ B F f owner axis blocked
    hV hI hAxis hF hSize hWidths hWide hGap hPair hBlocked banned
  have hT := hFat.trans_le hFT
  have hfMesh : fat ≤ mesh := hFT.trans (wideNativeGridScale_ge T enlargement)
  have hMesh := hFat.trans_le hfMesh
  choose L hL using fun v : V => exists_openCorner_periodicLengths M (f v) margin
  have hMargins (v : V) (j : Fin 3) :
      (M : ℕ) ∣ L v j ∧ f v j + fat ≤ L v j ∧ f v j + collarReserve ≤ L v j :=
    ⟨(hL v j).1, (Nat.add_le_add_left (le_max_left _ _) _).trans (hL v j).2.1,
      (Nat.add_le_add_left (le_max_right _ _) _).trans (hL v j).2.1⟩
  have hL' (v : V) (j : Fin 3) : f v j ≤ L v j :=
    (Nat.le_add_right _ _).trans (hMargins v j).2.1
  let reach (v : V) (j : Fin 3) :=
    openCornerReach (f v) (L v) j + travel + fat + mesh + if j = 2 then outerDepth else 0
  have hReachEq (v : V) (j : Fin 3) :
      openCornerReach (f v) (L v) j = L v j + if j = 1 then f v j else 0 := by
    fin_cases j <;> simp [openCornerReach]
  have hRange (v : V) (j : Fin 3) : f v j < reach v j ∧ reach v j ≤ radius := by
    have hh := hL' v j
    have hU := (hL v j).2.2
    have hw := (hWidths v j).2
    dsimp only [reach]
    rw [hReachEq]
    dsimp only [radius]
    split <;> split <;> omega
  have hNearRadius : near ≤ radius := by dsimp only [radius]; omega
  have hGapNear (v : V) (j : Fin 3) :
      ((F v).lower j = B.lower j ∨ (near : ℤ) ≤ (F v).lower j - B.lower j) ∧
      ((F v).upper j = B.upper j ∨ (near : ℤ) ≤ B.upper j - (F v).upper j) := by
    have hh := Int.ofNat_le.mpr hNearRadius
    have hm := Int.natCast_nonneg mesh
    exact ⟨(hGap v j).1.imp_right (fun h => by omega), (hGap v j).2.imp_right (fun h => by omega)⟩
  choose s H hFH hHB hNear hReach hGrowth using fun v : V =>
    exists_exactInwardNativeGuard B (F v) (f v) (reach v) near radius (hF v) (hSize v)
      (fun j => (hRange v j).1) (fun j => (hRange v j).2) hNearRadius
      (fun j => by
        have hh := Int.ofNat_le.mpr (hRange v j).2
        have hw := hWide j
        have hm := Int.natCast_nonneg mesh
        have hf := Int.natCast_nonneg (f v j)
        omega) (hGapNear v)
  have hRPos (v : V) (j : Fin 3) : (F v).lower j < (F v).upper j := by
    have hf := (hWidths v j).1
    have hf' := hSize v j
    have ht := Int.natCast_pos.mpr hT
    omega
  have hHPos (v : V) (j : Fin 3) : (H v).lower j < (H v).upper j :=
    ((hFH v j).1.trans_lt ((hRPos v j).trans_le (hFH v j).2.2))
  have hHLo (v : V) (j : Fin 3) : (H v).lower j = B.lower j ∨
      4 * (mesh : ℤ) ≤ (H v).lower j - B.lower j := by
    have h₁ := (hFH v j).1
    have h₂ := (hHB v j).1
    have h₃ := (hGrowth v j).1
    exact (hGap v j).1.imp (fun h => by omega) (fun h => by omega)
  have hHHi (v : V) (j : Fin 3) : (H v).upper j = B.upper j ∨
      4 * (mesh : ℤ) ≤ B.upper j - (H v).upper j := by
    have h₁ := (hFH v j).2.2
    have h₂ := (hHB v j).2.2
    have h₃ := (hGrowth v j).2
    exact (hGap v j).2.imp (fun h => by omega) (fun h => by omega)
  choose G hHG hGB hCuts hCollar using fun v : V =>
    exists_phaseControlledEnclosure B (H v) 0 mesh fat hMesh hfMesh (hHB v) (hHPos v) (hHLo v) (hHHi v)
  have hFG (v : V) : (F v).IsNestedIn (G v) := fun j =>
    ⟨(hHG v j).1.trans (hFH v j).1, (hFH v j).2.1, (hFH v j).2.2.trans (hHG v j).2.2⟩
  have hGNear (v : V) (j : Fin 3) :
      let a := openCornerAnchor (F v) (s v)
      (openCornerAmbientLo a (s v) (G v) j = 0 ∧ openCornerAmbientLo a (s v) B j = 0) ∨
        openCornerAmbientLo a (s v) (G v) j ≤ -(fat : ℤ) - (mesh : ℤ) := by
    intro a
    have h0 := hNear v j
    change openCornerAmbientLo a (s v) (H v) j =
      (if openCornerAmbientLo a (s v) B j = 0 then 0 else -(near : ℤ)) at h0
    have hGH := hHG v j
    have hBG := hGB v j
    by_cases hWall : openCornerAmbientLo a (s v) B j = 0
    · left
      refine ⟨?_, hWall⟩
      rw [if_pos hWall] at h0
      cases hs : s v j <;> simp [openCornerAmbientLo, hs] at h0 hWall ⊢ <;> omega
    · right
      rw [if_neg hWall] at h0
      have hn : (near : ℤ) = (fat : ℤ) + mesh := by simp [near]
      cases hs : s v j <;> simp [openCornerAmbientLo, hs] at h0 ⊢ <;> omega
  have hGReach (v : V) (j : Fin 3) : (reach v j : ℤ) ≤
      openCornerAmbientHi (openCornerAnchor (F v) (s v)) (s v) (G v) j := by
    have hh := hReach v j
    have h := hHG v j
    cases hs : s v j <;> simp [openCornerAmbientHi, hs] at hh ⊢ <;> omega
  have hGrowthG (v : V) (j : Fin 3) : (F v).lower j - (G v).lower j ≤ (radius : ℤ) + 2 * mesh ∧
      (G v).upper j - (F v).upper j ≤ (radius : ℤ) + 2 * mesh := by
    have hu := hGrowth v j
    have h := (hCollar v j).2.2
    omega
  have hFarMargin (v : V) (j : Fin 3) : if s v j then B.lower j + (fat : ℤ) ≤ (G v).lower j
      else (G v).upper j + (fat : ℤ) ≤ B.upper j := by
    have hd := Int.ofNat_lt.mpr (hRange v j).1
    have hf := hGReach v j
    have hc := hGB v j
    have hg := hGrowthG v j
    have hSize' := hSize v j
    have hm := Int.ofNat_le.mpr hfMesh
    have hp := Int.natCast_pos.mpr hMesh
    cases hs : s v j
    · simp [openCornerAmbientHi, openCornerAnchor, hs] at hf ⊢
      rcases (hGap v j).2 with h | h <;> omega
    · simp [openCornerAmbientHi, openCornerAnchor, hs] at hf ⊢
      rcases (hGap v j).1 with h | h <;> omega
  have hNearWall (v : V) (j : Fin 3)
      (h : if s v j then (G v).upper j = B.upper j else (G v).lower j = B.lower j) :
      openCornerAmbientLo (openCornerAnchor (F v) (s v)) (s v) (G v) j = 0 := by
    have hg := hGrowthG v j
    have hp := Int.natCast_pos.mpr hMesh
    cases hs : s v j
    · simp [openCornerAmbientLo, openCornerAnchor, hs] at h ⊢
      rcases (hGap v j).1 with hh | hh <;> omega
    · simp [openCornerAmbientLo, openCornerAnchor, hs] at h ⊢
      rcases (hGap v j).2 with hh | hh <;> omega
  have hClean : Pairwise fun v u => (G v).SeparatedBy (G u) 1 := by
    intro v u hne
    obtain ⟨j, h | h⟩ := hPair hne
    all_goals
      have hv := hGrowthG v j
      have hu := hGrowthG u j
    · exact ⟨j, Or.inl (by omega)⟩
    · exact ⟨j, Or.inr (by omega)⟩
  have hBan (j : Fin 3) : (banned j).card ≤ banBound := by
    have hp := blockedCohortMeshLabels_card_le (Finset.univ : Finset V) F T width j
      (fun v _ => (hSize v j).trans_le (Int.ofNat_le.mpr (hWidths v j).2))
    simp only [Finset.card_univ] at hp
    apply (Finset.card_union_le _ _).trans
    exact Nat.add_le_add (hp.trans (Nat.mul_le_mul_right _ hV)) (hBlocked j)
  refine ⟨L, s, G, hMargins, (fun v j => (hL v j).2.2), fun v => ⟨hFG v, hGB v⟩, hCuts, hGNear, hGReach, hFarMargin, hNearWall,
    hGrowthG, hClean, ?_⟩
  exact exists_paddedWideNativeLandingFamily banned T pad fat extra enlargement tagBound banBound
    (F ∘ owner) (f ∘ owner) (L ∘ owner) (s ∘ owner) axis hT hI hBan hAxis
    (fun t j => (hWidths (owner t) j).1) (fun t => hL' (owner t)) le_rfl

theorem exists_paddedWideGuardAssembly
    (M : ℕ+) (T pad fat enlargement nodeBound tagBound width externalCount : ℕ)
    (collarReserve landingDepth outerDepth : ℕ)
    (hFat : 0 < fat) (hFT : fat ≤ T) (hPad : fat ≤ pad) :
    let mesh := wideNativeGridScale T enlargement
    let wing := wideNativeGridWing T enlargement
    let banBound := nodeBound * width + externalCount
    let extra := paddedWideLandingBudget T enlargement fat tagBound banBound
    let travel := extra + 4 * T + landingDepth
    let near := fat + mesh
    let margin := max fat collarReserve
    let radius := 2 * width + margin + (M : ℕ) + travel + fat + mesh + outerDepth + near
    ∀ {V I : Type} [Fintype V] [Fintype I]
      (B : HalfOpenLatticeBox 3) (F : V → HalfOpenLatticeBox 3)
      (f : V → Fin 3 → ℕ) (owner : I → V) (axis : I → Fin 3) (blocked : Fin 3 → Finset ℤ),
    Fintype.card V ≤ nodeBound → Fintype.card I ≤ tagBound →
    (∀ t, axis t ≠ 2) → (∀ v, (F v).IsNestedIn B) →
    (∀ v j, (F v).upper j - (F v).lower j = (f v j : ℤ)) →
    (∀ v j, 14 * T + 3 * pad ≤ f v j ∧ f v j ≤ width) →
    (∀ j, 2 * ((radius : ℤ) + 2 * mesh) + 1 ≤ B.upper j - B.lower j) →
    (∀ v j, ((F v).lower j = B.lower j ∨ (radius : ℤ) + 4 * mesh ≤ (F v).lower j - B.lower j) ∧
      ((F v).upper j = B.upper j ∨ (radius : ℤ) + 4 * mesh ≤ B.upper j - (F v).upper j)) →
    (Pairwise fun v u => (F v).SeparatedBy (F u) (2 * ((radius : ℤ) + 2 * mesh) + 1)) →
    (∀ j, (blocked j).card ≤ externalCount) →
    let banned (j : Fin 3) := blockedCohortMeshLabels (Finset.univ : Finset V) F T j ∪ blocked j
    ∃ (L : V → Fin 3 → ℕ) (s : V → Fin 3 → Bool) (G : V → HalfOpenLatticeBox 3),
      let reach (v : V) (j : Fin 3) :=
        openCornerReach (f v) (L v) j + travel + fat + mesh + if j = 2 then outerDepth else 0
      let cut (t : I) := ((openCornerReach (f (owner t)) (L (owner t)) (openCornerTurnAxis (axis t)) + fat + wing : ℕ) : ℤ)
      (∀ v j, (M : ℕ) ∣ L v j ∧ f v j + fat ≤ L v j ∧ f v j + collarReserve ≤ L v j) ∧
      (∀ v, (F v).IsNestedIn (G v) ∧ (G v).IsNestedIn B) ∧
      (∀ v j, IsCoarseAtlasCut B 0 mesh fat j ((G v).lower j) ∧ IsCoarseAtlasCut B 0 mesh fat j ((G v).upper j)) ∧
      (∀ v j, let a := openCornerAnchor (F v) (s v)
        (openCornerAmbientLo a (s v) (G v) j = 0 ∧ openCornerAmbientLo a (s v) B j = 0) ∨
          openCornerAmbientLo a (s v) (G v) j ≤ -(fat : ℤ) - (mesh : ℤ)) ∧
      (∀ v j, (reach v j : ℤ) ≤ openCornerAmbientHi (openCornerAnchor (F v) (s v)) (s v) (G v) j) ∧
      (∀ v j, if s v j then B.lower j + (fat : ℤ) ≤ (G v).lower j
        else (G v).upper j + (fat : ℤ) ≤ B.upper j) ∧
      (∀ v j, (if s v j then (G v).upper j = B.upper j else (G v).lower j = B.lower j) →
        openCornerAmbientLo (openCornerAnchor (F v) (s v)) (s v) (G v) j = 0) ∧
      (∀ v j, (F v).lower j - (G v).lower j ≤ (radius : ℤ) + 2 * mesh ∧
        (G v).upper j - (F v).upper j ≤ (radius : ℤ) + 2 * mesh) ∧
      (Pairwise fun v u => (G v).SeparatedBy (G u) 1) ∧
      let J := Fin ((banBound + Fintype.card I + 1) * (8 * enlargement + 1) + Fintype.card I)
      ∃ (X : ∀ t, FixedApertureBentExit J banned T pad (wing + fat) fat extra
          (F (owner t)) (f (owner t)) (L (owner t)) (s (owner t)) (axis t) (cut t))
        (coarse : I → Site 3),
        (∀ t j, j ≠ (2 : Fin 3) → (X t).far j = wideNativeFineLabel enlargement (coarse t j) ∧ (X t).far j ∉ banned j) ∧
        (∀ j ≠ (2 : Fin 3), Function.Injective fun t => coarse t j) ∧
        (∀ t, cut t + ((X t).turn : ℤ) + 3 * (T : ℤ) ≤
          (openCornerReach (f (owner t)) (L (owner t)) (openCornerTurnAxis (axis t)) : ℤ) + extra) ∧
        ∀ t j, j ≠ (2 : Fin 3) →
          let r := (openCornerReach (f (owner t)) (L (owner t)) j : ℤ)
          let z := if j = axis t then r + ((X t).native.span : ℤ) else cut t + ((X t).turn : ℤ)
          r + (fat : ℤ) + wing ≤ z + (T : ℤ) ∧ z + 2 * (T : ℤ) + wing + fat ≤ r + extra := by
  intro mesh wing banBound extra travel near margin radius V I _ _ B F f owner axis blocked
    hV hI hAxis hF hSize hWidths hWide hGap hPair hBlocked banned
  obtain ⟨L, s, G, hL, _, hNest, hCuts, hNear, hReach, hFar, hWall, hGrowth, hApart, hX⟩ :=
    exists_paddedWideGuardAssembly_with_length_bounds M T pad fat enlargement nodeBound tagBound width externalCount
      collarReserve landingDepth outerDepth hFat hFT hPad B F f owner axis blocked
      hV hI hAxis hF hSize hWidths hWide hGap hPair hBlocked
  exact ⟨L, s, G, hL, hNest, hCuts, hNear, hReach, hFar, hWall, hGrowth, hApart, hX⟩

end ContinuousRectangleTilings
