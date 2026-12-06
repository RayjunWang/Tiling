import Theorems.RectangleTilingsStrictWholeFingerRooms

/-! The actual normal construction has the sharper expansion needed by coarse-grid enclosure. -/

set_option autoImplicit false
set_option maxHeartbeats 4000000
noncomputable section

namespace ContinuousRectangleTilings

theorem exists_rawWholeFingerRooms_period_strict_with_normal_bounds {κ : Type} [Fintype κ]
    (ambient : HalfOpenLatticeBox 3) (physical : κ → HalfOpenLatticeBox 3)
    (mesh normalPeriod : ℕ+) (hPeriodLe : (normalPeriod : ℕ) ≤ mesh)
    (bound capDepth : ℕ) (lo hi phase : ℤ)
    (hAmbient : ∀ j, ((bound + mesh : ℕ) : ℤ) ≤ ambient.upper j - ambient.lower j)
    (hInside : ∀ i, (physical i).IsNestedIn ambient)
    (hPositive : ∀ i j, (physical i).lower j < (physical i).upper j)
    (hBound : ∀ i j, (physical i).upper j - (physical i).lower j ≤ (bound : ℤ))
    (hLower : ∀ i j, (physical i).lower j = ambient.lower j ∨
      (wholeFingerExpansion mesh capDepth : ℤ) ≤ (physical i).lower j - ambient.lower j)
    (hUpper : ∀ i j, (physical i).upper j = ambient.upper j ∨
      (wholeFingerExpansion mesh capDepth : ℤ) ≤ ambient.upper j - (physical i).upper j)
    (hLo : ambient.lower 0 ≤ lo) (hHi : hi ≤ ambient.upper 0)
    (hLoPhase : lo ≡ phase [ZMOD (normalPeriod : ℤ)]) (hHiPhase : hi ≡ phase [ZMOD (normalPeriod : ℤ)])
    (hCapLo : lo - ambient.lower 0 ≤ (capDepth : ℤ))
    (hCapHi : ambient.upper 0 - hi ≤ (capDepth : ℤ))
    (hSpan : 6 * (mesh : ℤ) ≤ hi - lo) :
    ∃ room, (∀ i, (physical i).lower 0 ≠ ambient.lower 0 → lo < (room i).lower 0) ∧
      (∀ i, (physical i).upper 0 ≠ ambient.upper 0 → (room i).upper 0 < hi) ∧
      (∀ i, (physical i).lower 0 - (room i).lower 0 < (wholeFingerExpansion mesh capDepth : ℤ) ∧
        (room i).upper 0 - (physical i).upper 0 < (wholeFingerExpansion mesh capDepth : ℤ)) ∧
      RawWholeFingerGeometry mesh bound capDepth ambient physical room lo hi phase normalPeriod := by
  classical
  have hPeriodLe' : (normalPeriod : ℤ) ≤ mesh := Int.ofNat_le.mpr hPeriodLe
  have hDelta : (mesh : ℤ) ≤ (wholeFingerExpansion mesh capDepth : ℤ) := by
    dsimp [wholeFingerExpansion]
    push_cast
    omega
  obtain ⟨lateral, hLateral⟩ := exists_nativeRoomGeometry mesh bound mesh.pos ambient physical hAmbient
    hInside hPositive hBound
    (fun i j => (hLower i j).imp id (fun h => hDelta.trans h))
    (fun i j => (hUpper i j).imp id (fun h => hDelta.trans h))
  have hNormal (i : κ) := exists_strictWholePhaseFinger_normalEnclosure ambient (physical i) 0 normalPeriod mesh mesh capDepth
    lo hi phase hLo hHi hLoPhase hHiPhase hCapLo hCapHi
      (by push_cast; omega) le_rfl (hInside i)
      (by
        have hh := hLower i 0
        dsimp [wholeFingerExpansion] at hh
        push_cast at hh ⊢
        omega)
      (by
        have hh := hUpper i 0
        dsimp [wholeFingerExpansion] at hh
        push_cast at hh ⊢
        omega)
  choose a b hContains hNormalInside hContactLo hContactHi hClearLo hClearHi hLossLo hLossHi
    hPhaseLo hPhaseHi hDepth hCapL hCapU hStrictLo hStrictHi using hNormal
  let room (i : κ) := (lateral i).axisSlab 0 (a i) (b i)
  have hN (i : κ) : a i ≤ (physical i).lower 0 ∧ (physical i).lower 0 ≤ (physical i).upper 0 ∧
      (physical i).upper 0 ≤ b i := by
    simpa only [HalfOpenLatticeBox.axisSlab, Function.update_self] using hContains i 0
  have hNI (i : κ) : ambient.lower 0 ≤ a i ∧ a i ≤ b i ∧ b i ≤ ambient.upper 0 := by
    simpa only [HalfOpenLatticeBox.axisSlab, Function.update_self] using hNormalInside i 0
  have hD (i : κ) : (mesh : ℤ) ≤ b i - a i := by
    have hd := hDepth i
    have hm := min_le_right hi (b i)
    have hx := le_max_right lo (a i)
    omega
  have hLossLower (i : κ) : (physical i).lower 0 - a i < (wholeFingerExpansion mesh capDepth : ℤ) := by
    have hh := hLossLo i
    dsimp [wholeFingerExpansion]
    push_cast at hh ⊢
    omega
  have hLossUpper (i : κ) : b i - (physical i).upper 0 < (wholeFingerExpansion mesh capDepth : ℤ) := by
    have hh := hLossHi i
    dsimp [wholeFingerExpansion]
    push_cast at hh ⊢
    omega
  refine ⟨room,
    (by intro i hi; simpa only [room, HalfOpenLatticeBox.axisSlab, Function.update_self] using hStrictLo i hi),
    (by intro i hi; simpa only [room, HalfOpenLatticeBox.axisSlab, Function.update_self] using hStrictHi i hi),
    (by intro i; simpa only [room, HalfOpenLatticeBox.axisSlab, Function.update_self] using And.intro (hLossLower i) (hLossUpper i)),
    ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩⟩
  · intro i j
    by_cases hj : j = 0
    · subst j
      simpa only [room, HalfOpenLatticeBox.axisSlab, Function.update_self] using hN i
    · simpa only [room, HalfOpenLatticeBox.axisSlab, Function.update_of_ne hj] using hLateral.contains i j
  · intro i j
    by_cases hj : j = 0
    · subst j
      simpa only [room, HalfOpenLatticeBox.axisSlab, Function.update_self] using hNI i
    · simpa only [room, HalfOpenLatticeBox.axisSlab, Function.update_of_ne hj] using hLateral.inside i j
  · intro i j
    by_cases hj : j = 0
    · subst j
      simpa only [room, HalfOpenLatticeBox.axisSlab, Function.update_self] using hD i
    · simpa only [room, HalfOpenLatticeBox.axisSlab, Function.update_of_ne hj] using (hLateral.width i j).1
  · intro i j
    by_cases hj : j = 0
    · subst j
      have hb := hBound i 0
      have hl := hLossLower i
      have hu := hLossUpper i
      change b i - a i ≤ (wholeFingerWidth bound mesh capDepth : ℤ)
      dsimp [wholeFingerWidth]
      push_cast
      omega
    · have hh := (hLateral.width i j).2
      change _ ≤ (wholeFingerWidth bound mesh capDepth : ℤ)
      simp only [room, HalfOpenLatticeBox.axisSlab, Function.update_of_ne hj]
      dsimp [wholeFingerWidth]
      push_cast at hh ⊢
      omega
  · intro i j
    by_cases hj : j = 0
    · subst j
      have hl := hLossLower i
      have hu := hLossUpper i
      simp only [room, HalfOpenLatticeBox.axisSlab, Function.update_self]
      constructor <;> omega
    · have hh := hLateral.expansion i j
      simp only [room, HalfOpenLatticeBox.axisSlab, Function.update_of_ne hj]
      constructor <;> omega
  · intro i j
    by_cases hj : j = 0
    · subst j
      simpa only [room, HalfOpenLatticeBox.axisSlab, Function.update_self] using hClearLo i
    · simpa only [room, HalfOpenLatticeBox.axisSlab, Function.update_of_ne hj] using hLateral.lowerPort i j
  · intro i j
    by_cases hj : j = 0
    · subst j
      simpa only [room, HalfOpenLatticeBox.axisSlab, Function.update_self] using hClearHi i
    · simpa only [room, HalfOpenLatticeBox.axisSlab, Function.update_of_ne hj] using hLateral.upperPort i j
  · intro i
    simpa only [room, HalfOpenLatticeBox.axisSlab, Function.update_self] using hPhaseLo i
  · intro i
    simpa only [room, HalfOpenLatticeBox.axisSlab, Function.update_self] using hPhaseHi i
  · intro i
    simpa only [room, HalfOpenLatticeBox.axisSlab, Function.update_self] using hDepth i
  · intro i
    simpa only [room, HalfOpenLatticeBox.axisSlab, Function.update_self] using hCapL i
  · intro i
    simpa only [room, HalfOpenLatticeBox.axisSlab, Function.update_self] using hCapU i
  · intro i j
    obtain ⟨l, hl, r, hr, hL, hU⟩ := hLateral.endpoints i j.succ
    refine ⟨l, hl, r, hr, ?_, ?_⟩
    · simpa only [room, HalfOpenLatticeBox.axisSlab, Function.update_of_ne (Fin.succ_ne_zero j)] using hL
    · simpa only [room, HalfOpenLatticeBox.axisSlab, Function.update_of_ne (Fin.succ_ne_zero j)] using hU

end ContinuousRectangleTilings
