import Theorems.RectangleTilingsActualStartingCollarPlacement

/-! Keep the quantitative upper bounds of actual collar offset selection. -/
set_option autoImplicit false
set_option maxHeartbeats 2600000
noncomputable section

namespace ContinuousRectangleTilings

/-- Select actual starting offsets with a prescribed leftover guard.
The new cuts still avoid only the fixed local chart levels. -/
theorem FixedApertureBentExit.exists_startingCollar_on_actualLanding_withSlack
    {J : Type} [Fintype J] {banned : Fin 3 → Finset ℤ}
    {T pad minSpan turnMargin extra : ℕ} {F : HalfOpenLatticeBox 3} {f L : Fin 3 → ℕ}
    {s : Fin 3 → Bool} {cut : ℤ}
    (X : FixedApertureBentExit J banned T pad minSpan turnMargin extra F f L s 1 cut)
    (A : HalfOpenLatticeBox 3) (wing fat slack : ℕ) (level : ℤ) (M : ℕ+)
    (need : Fin 3 → ℕ)
    (hReserve : ∀ j, f j + need j + endpointAvoidanceWidth 24 M fat + (fat + slack) ≤ L j) :
    let a := openCornerAnchor F s
    let plain := nativeLandingChartBoxes .startingParked F A f L s (fun _ : Unit => (1 : Fin 3))
      (fun _ => X.native) (fun _ => X.far) wing level
    let levels (j : Fin 3) := bentTrackChartLevels A plain j ∪ nativeRawPhysicalLevels a s f L j
    ∃ w u : Fin 2 → ℕ, u 0 = u 1 ∧
      let delta (j : Fin 3) := (![u 0, w 0, w 1] : Fin 3 → ℕ) j
      (∀ j, need j ≤ delta j ∧ (M : ℕ) ∣ delta j ∧ f j + delta j + (fat + slack) ≤ L j) ∧
      (∀ j p, p ∈ levels j → (fat : ℤ) < |physicalChartCut a s j ((f j : ℤ) + delta j) - p|) := by
  classical
  intro a plain levels
  have hRaw (j : Fin 3) : (nativeRawPhysicalLevels a s f L j).card ≤ 4 := by
    apply Finset.card_image_le.trans
    calc
      _ ≤ ({(f j : ℤ), (L j : ℤ), (openCornerReach f L j : ℤ)} : Finset ℤ).card + 1 := Finset.card_insert_le _ _
      _ ≤ (({(L j : ℤ), (openCornerReach f L j : ℤ)} : Finset ℤ).card + 1) + 1 :=
        Nat.add_le_add_right (Finset.card_insert_le _ _) _
      _ ≤ 4 := by
        have hc := Finset.card_insert_le (L j : ℤ) ({(openCornerReach f L j : ℤ)} : Finset ℤ)
        simp only [Finset.card_singleton] at hc
        omega
  have hCount (j : Fin 3) : (levels j).card ≤ 24 := by
    have h := Finset.card_union_le (bentTrackChartLevels A plain j) (nativeRawPhysicalLevels a s f L j)
    change (levels j).card ≤ _ at h
    have hc := bentTrackChartLevels_card A plain j
    have hr := hRaw j
    simp at hc
    omega
  obtain ⟨C, _, _, _, _, hSame, hWidth, hSep⟩ :=
    StartingColumnCollar.exists_wrapperWidths_avoiding a s f L M fat 24 levels need hCount
  refine ⟨C.collarWidth, C.extensionWidth, hSame, ?_, hSep⟩
  intro j
  obtain ⟨hl, hu, hd⟩ := hWidth j
  have hr := hReserve j
  exact ⟨hl, hd, by omega⟩

end ContinuousRectangleTilings
