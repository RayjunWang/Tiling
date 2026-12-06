import Theorems.RectangleTilingsStartingCollarLandingChart

/-! Boundary-correct addition of the three periodic collar endpoints. -/
set_option autoImplicit false
set_option maxHeartbeats 3600000
noncomputable section

namespace ContinuousRectangleTilings

/-- The aligned wrapper adds at most one cut value in each direction.
The other endpoint is an original raw footprint or anchor level. -/
theorem StartingColumnCollar.freeWrapper_endpoint_cases (C : StartingColumnCollar) (j : Fin 3) :
    let delta := (![C.extensionWidth 0, C.collarWidth 0, C.collarWidth 1] : Fin 3 → ℕ) j
    let p := physicalChartCut C.anchor C.reflected j ((C.footprintWidth j : ℤ) + delta)
    let raw := nativeRawPhysicalLevels C.anchor C.reflected C.footprintWidth C.carrierWidth j
    (C.freeWrapper.lower j = p ∨ C.freeWrapper.lower j ∈ raw) ∧
      (C.freeWrapper.upper j = p ∨ C.freeWrapper.upper j ∈ raw) := by
  intro delta p raw
  have hZero : physicalChartCut C.anchor C.reflected j 0 ∈ raw :=
    Finset.mem_image_of_mem _ (by simp)
  have hf : physicalChartCut C.anchor C.reflected j (C.footprintWidth j) ∈ raw :=
    Finset.mem_image_of_mem _ (by simp)
  cases hs : C.reflected j <;> fin_cases j <;>
    simp [StartingColumnCollar.freeWrapper, openCornerRect, openCornerBox, physicalChartCut,
      Nat.cast_add, p, delta] at hZero hf ⊢ <;> simp_all

/-- Once the three collar widths avoid the actual finite native levels,
the entire wrapped landing grid retains the original fat separation. -/
theorem FixedApertureBentExit.startingLandingLevels_gap
    {J : Type} [Fintype J] {banned : Fin 3 → Finset ℤ}
    {T pad minSpan turnMargin extra : ℕ} {F : HalfOpenLatticeBox 3} {f L : Fin 3 → ℕ}
    {s : Fin 3 → Bool} {cut : ℤ}
    (X : FixedApertureBentExit J banned T pad minSpan turnMargin extra F f L s 1 cut)
    (w u : Fin 2 → ℕ) (A : HalfOpenLatticeBox 3) (wing fat : ℕ) (level : ℤ) :
    let a := openCornerAnchor F s
    let plain := nativeLandingChartBoxes .startingParked F A f L s (fun _ : Unit => (1 : Fin 3))
      (fun _ => X.native) (fun _ => X.far) wing level
    let raw (j : Fin 3) := nativeRawPhysicalLevels a s f L j
    let old (j : Fin 3) := bentTrackChartLevels A plain j ∪ raw j
    let next (j : Fin 3) := bentTrackChartLevels A (X.startingLandingBoxes w u A wing level) j ∪ raw j
    let delta (j : Fin 3) := (![u 0, w 0, w 1] : Fin 3 → ℕ) j
    (∀ j x y, x ∈ old j → y ∈ old j → x < y → (fat : ℤ) ≤ y - x) →
    (∀ j p, p ∈ old j → (fat : ℤ) < |physicalChartCut a s j ((f j : ℤ) + delta j) - p|) →
    ∀ j x y, x ∈ next j → y ∈ next j → x < y → (fat : ℤ) ≤ y - x := by
  classical
  intro a plain raw old next delta hOld hGap
  let C : StartingColumnCollar := ⟨a, s, f, L, w, u⟩
  let top (j : Fin 3) := physicalChartCut a s j ((f j : ℤ) + delta j)
  have hP (j : Fin 3) (p : ℤ) (hp : p ∈ next j) : p = top j ∨ p ∈ old j := by
    rcases Finset.mem_union.mp hp with h | h
    · simp only [bentTrackChartLevels, Finset.mem_insert, Finset.mem_biUnion, Finset.mem_univ,
        true_and, Finset.mem_singleton] at h
      have hEnds := C.freeWrapper_endpoint_cases j
      rcases h with rfl | rfl | ⟨i, h⟩
      · exact Or.inr (Finset.mem_union_left _ (Finset.mem_insert_self _ _))
      · exact Or.inr (Finset.mem_union_left _ (Finset.mem_insert_of_mem (Finset.mem_insert_self _ _)))
      · cases i with
        | inl i =>
          change p = C.freeWrapper.lower j ∨ p = C.freeWrapper.upper j at h
          rcases h with rfl | rfl
          · exact hEnds.1.imp_right (Finset.mem_union_right _)
          · exact hEnds.2.imp_right (Finset.mem_union_right _)
        | inr i =>
          apply Or.inr
          apply Finset.mem_union_left
          apply Finset.mem_insert_of_mem
          apply Finset.mem_insert_of_mem
          exact Finset.mem_biUnion.mpr ⟨i, Finset.mem_univ _, by simpa only [Finset.mem_insert, Finset.mem_singleton] using h⟩
    · exact Or.inr (Finset.mem_union_right _ h)
  intro j x y hx hy hlt
  rcases hP j x hx with hx | hx <;> rcases hP j y hy with hy | hy
  · omega
  · subst x
    have h := hGap j y hy
    change (fat : ℤ) < |top j - y| at h
    rw [abs_of_nonpos (by omega)] at h
    omega
  · subst y
    have h := hGap j x hx
    change (fat : ℤ) < |top j - x| at h
    rw [abs_of_nonneg (by omega)] at h
    omega
  · exact hOld j x y hx hy hlt

end ContinuousRectangleTilings
