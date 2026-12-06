import Theorems.RectangleTilingsActualEventCountBudget

/-! The source count is independent of the size of the stationary registry. -/
set_option autoImplicit false
noncomputable section

namespace ContinuousRectangleTilings.LiteralCohortTags

/-- The same local event solver in its source-first and legacy quantifier
orders. The boundary packet rule adds further tests where needed. -/
abbrev WallEventSourceOrder (sourceFirst : Bool) (nativeClear scaledPeriod : ℕ)
    (packetRule : ℕ → ℕ → Prop → Prop)
    (body : ℕ → ℕ → ℕ → ℕ → ℕ → ℕ → ℕ → ℕ → ℕ → ℕ → Prop) : Prop :=
  if sourceFirst then
    ∃ arrayBound regularFat regularClear : ℕ, 0 < regularFat ∧ 0 < regularClear ∧
    ∃ sourceBound : ℕ → ℕ → ℕ,
    ∀ stationaryBound : ℕ, ∃ qFat qClear : ℕ, 0 < qFat ∧ 0 < qClear ∧
    ∀ packetGap receiverDepth chartFat nativeGap nativeDepth : ℕ,
      qClear ≤ packetGap → qFat ≤ chartFat →
      packetRule packetGap receiverDepth
        (nativeClear ≤ nativeGap → regularClear ≤ nativeGap → scaledPeriod + nativeGap ≤ nativeDepth →
          body stationaryBound arrayBound regularFat regularClear packetGap receiverDepth chartFat nativeGap nativeDepth
            (sourceBound nativeGap nativeDepth))
  else
    ∀ stationaryBound : ℕ, ∃ arrayBound qFat qClear regularFat regularClear : ℕ,
      0 < qFat ∧ 0 < qClear ∧ 0 < regularFat ∧ 0 < regularClear ∧
    ∀ packetGap receiverDepth chartFat nativeGap nativeDepth : ℕ,
      qClear ≤ packetGap → qFat ≤ chartFat →
      packetRule packetGap receiverDepth
        (nativeClear ≤ nativeGap → regularClear ≤ nativeGap → scaledPeriod + nativeGap ≤ nativeDepth →
          ∃ bound : ℕ, body stationaryBound arrayBound regularFat regularClear packetGap receiverDepth chartFat
            nativeGap nativeDepth bound)

theorem WallEventSourceOrder.to_legacy
    {nativeClear scaledPeriod : ℕ}
    {packetRule : ℕ → ℕ → Prop → Prop}
    {body : ℕ → ℕ → ℕ → ℕ → ℕ → ℕ → ℕ → ℕ → ℕ → ℕ → Prop}
    (map : ∀ g d ⦃U V : Prop⦄, (U → V) → packetRule g d U → packetRule g d V)
    (h : WallEventSourceOrder true nativeClear scaledPeriod packetRule body) :
    WallEventSourceOrder false nativeClear scaledPeriod packetRule body := by
  obtain ⟨arrayBound, regularFat, regularClear, hRF, hRC, sourceBound, solve⟩ := h
  intro stationaryBound
  obtain ⟨qFat, qClear, hQF, hQC, solve⟩ := solve stationaryBound
  refine ⟨arrayBound, qFat, qClear, regularFat, regularClear, hQF, hQC, hRF, hRC, ?_⟩
  intro packetGap receiverDepth chartFat nativeGap nativeDepth hg hf
  exact map packetGap receiverDepth
    (fun solve hG hR hD => ⟨sourceBound nativeGap nativeDepth, solve hG hR hD⟩)
    (solve packetGap receiverDepth chartFat nativeGap nativeDepth hg hf)

end ContinuousRectangleTilings.LiteralCohortTags
