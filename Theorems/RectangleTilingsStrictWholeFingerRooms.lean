import Theorems.RectangleTilingsRawWholeFingerRooms

/-! Actual noncontact native rooms avoid both cap boundary slices strictly. -/

set_option autoImplicit false
set_option maxHeartbeats 4000000
noncomputable section

namespace ContinuousRectangleTilings

theorem exists_strictWholePhaseFinger_normalEnclosure {d : ℕ} (A B : HalfOpenLatticeBox d)
    (axis : Fin d) (M : ℕ+) (pad room capDepth : ℕ) (lo hi phase : ℤ)
    (hLo : A.lower axis ≤ lo) (hHi : hi ≤ A.upper axis)
    (hLoPhase : lo ≡ phase [ZMOD (M : ℤ)]) (hHiPhase : hi ≡ phase [ZMOD (M : ℤ)])
    (hCapLo : lo - A.lower axis ≤ (capDepth : ℤ))
    (hCapHi : A.upper axis - hi ≤ (capDepth : ℤ))
    (hSpan : 2 * ((room + pad + (M : ℕ) : ℕ) : ℤ) ≤ hi - lo)
    (hPad : room ≤ pad) (hInside : B.IsNestedIn A)
    (hFreeLo : B.lower axis = A.lower axis ∨
      ((capDepth + room + pad + (M : ℕ) : ℕ) : ℤ) ≤ B.lower axis - A.lower axis)
    (hFreeHi : B.upper axis = A.upper axis ∨
      ((capDepth + room + pad + (M : ℕ) : ℕ) : ℤ) ≤ A.upper axis - B.upper axis) :
    ∃ a b : ℤ,
      let E := B.axisSlab axis a b
      B.IsNestedIn E ∧ E.IsNestedIn A ∧
      (a = A.lower axis ↔ B.lower axis = A.lower axis) ∧
      (b = A.upper axis ↔ B.upper axis = A.upper axis) ∧
      ((B.lower axis = a ∧ a = A.lower axis) ∨ (pad : ℤ) ≤ B.lower axis - a) ∧
      ((B.upper axis = b ∧ b = A.upper axis) ∨ (pad : ℤ) ≤ b - B.upper axis) ∧
      B.lower axis - a < ((capDepth + room + pad + (M : ℕ) : ℕ) : ℤ) ∧
      b - B.upper axis < ((capDepth + room + pad + (M : ℕ) : ℕ) : ℤ) ∧
      max lo a ≡ phase [ZMOD (M : ℤ)] ∧ min hi b ≡ phase [ZMOD (M : ℤ)] ∧
      (room : ℤ) ≤ min hi b - max lo a ∧
      (a < lo ↔ B.lower axis = A.lower axis ∧ A.lower axis < lo) ∧
      (hi < b ↔ B.upper axis = A.upper axis ∧ hi < A.upper axis) ∧
      (B.lower axis ≠ A.lower axis → lo < a) ∧ (B.upper axis ≠ A.upper axis → b < hi) := by
  let L := min (B.lower axis) (hi - (room : ℤ))
  let U := max (B.upper axis) (lo + (room : ℤ))
  obtain ⟨l, r, hl, hr, hl₁, hl₂, hr₁, hr₂⟩ :=
    exists_phasePadding_endpoints M M.pos phase L U pad
  let a := if B.lower axis = A.lower axis then A.lower axis else l
  let b := if B.upper axis = A.upper axis then A.upper axis else r
  have hm : (0 : ℤ) < (M : ℤ) := by exact_mod_cast M.pos
  have hroom : (room : ℤ) ≤ pad := Int.ofNat_le.mpr hPad
  have hPad0 : (0 : ℤ) ≤ pad := Int.natCast_nonneg _
  have hRoom0 : (0 : ℤ) ≤ room := Int.natCast_nonneg _
  have hCap0 : (0 : ℤ) ≤ capDepth := Int.natCast_nonneg _
  have hOrder := hInside axis
  have hSpan' : 2 * ((room : ℤ) + pad + M) ≤ hi - lo := by
    simpa only [Nat.cast_add] using hSpan
  have hFreeLo' := hFreeLo
  have hFreeHi' := hFreeHi
  simp only [Nat.cast_add] at hFreeLo' hFreeHi'
  have hL : L ≤ B.lower axis ∧ L ≤ hi - (room : ℤ) := ⟨min_le_left _ _, min_le_right _ _⟩
  have hU : B.upper axis ≤ U ∧ lo + (room : ℤ) ≤ U := ⟨le_max_left _ _, le_max_right _ _⟩
  have hLower : A.lower axis ≤ a ∧ a ≤ B.lower axis ∧
      ((B.lower axis = a ∧ a = A.lower axis) ∨ (pad : ℤ) ≤ B.lower axis - a) ∧
      (a + (room : ℤ) ≤ hi) ∧
      (B.lower axis ≠ A.lower axis → lo < a ∧ a ≡ phase [ZMOD (M : ℤ)]) := by
    by_cases h : B.lower axis = A.lower axis
    · simp only [a, if_pos h]
      exact ⟨le_rfl, h.ge, Or.inl ⟨h, True.intro⟩, by omega, fun hn => (hn h).elim⟩
    · have hf := hFreeLo'.resolve_left h
      have hMin : lo + (pad : ℤ) + M ≤ L := le_min (by omega) (by omega)
      have ha : lo < l := by omega
      simp only [a, if_neg h]
      exact ⟨by omega, by omega, Or.inr (by omega), by omega, fun _ => ⟨ha, hl⟩⟩
  have hUpper : B.upper axis ≤ b ∧ b ≤ A.upper axis ∧
      ((B.upper axis = b ∧ b = A.upper axis) ∨ (pad : ℤ) ≤ b - B.upper axis) ∧
      (lo + (room : ℤ) ≤ b) ∧
      (B.upper axis ≠ A.upper axis → b < hi ∧ b ≡ phase [ZMOD (M : ℤ)]) := by
    by_cases h : B.upper axis = A.upper axis
    · simp only [b, if_pos h]
      exact ⟨h.le, le_rfl, Or.inl ⟨h, True.intro⟩, by omega, fun hn => (hn h).elim⟩
    · have hf := hFreeHi'.resolve_left h
      have hMax : U ≤ hi - (pad : ℤ) - M := max_le (by omega) (by omega)
      have hb : r < hi := by omega
      simp only [b, if_neg h]
      exact ⟨by omega, by omega, Or.inr (by omega), by omega, fun _ => ⟨hb, hr⟩⟩
  have hLloss : B.lower axis - L ≤ (capDepth : ℤ) + room := by
    by_cases h : B.lower axis ≤ hi - (room : ℤ)
    · simp only [L, min_eq_left h]
      omega
    · rw [show L = hi - (room : ℤ) from min_eq_right (by omega)]
      omega
  have hUloss : U - B.upper axis ≤ (capDepth : ℤ) + room := by
    by_cases h : lo + (room : ℤ) ≤ B.upper axis
    · simp only [U, max_eq_left h]
      omega
    · rw [show U = lo + (room : ℤ) from max_eq_right (by omega)]
      omega
  have hLossLower : B.lower axis - a < ((capDepth + room + pad + (M : ℕ) : ℕ) : ℤ) := by
    by_cases h : B.lower axis = A.lower axis
    · simp only [a, if_pos h, h, sub_self, Nat.cast_add]
      omega
    · simp only [a, if_neg h, Nat.cast_add]
      omega
  have hLossUpper : b - B.upper axis < ((capDepth + room + pad + (M : ℕ) : ℕ) : ℤ) := by
    by_cases h : B.upper axis = A.upper axis
    · simp only [b, if_pos h, h, sub_self, Nat.cast_add]
      omega
    · simp only [b, if_neg h, Nat.cast_add]
      omega
  have hRoom : (room : ℤ) ≤ b - a := by
    by_cases h : B.lower axis = A.lower axis
    · by_cases h' : B.upper axis = A.upper axis
      · simp only [a, b, if_pos h, if_pos h']
        omega
      · simp only [a, b, if_pos h, if_neg h']
        omega
    · simp only [a, if_neg h]
      have hb := hUpper.1
      omega
  have hInner : (room : ℤ) ≤ min hi b - max lo a := by
    have hA := hLower.2.2.2.1
    have hB := hUpper.2.2.2.1
    rcases le_total lo a with h | h
    · rw [max_eq_right h]
      have hh : a + (room : ℤ) ≤ min hi b := le_min hA (by omega)
      omega
    · rw [max_eq_left h]
      have hh : lo + (room : ℤ) ≤ min hi b := le_min (by omega) hB
      omega
  have hPhaseLower : max lo a ≡ phase [ZMOD (M : ℤ)] := by
    by_cases h : B.lower axis = A.lower axis
    · simpa only [a, if_pos h, max_eq_left hLo] using hLoPhase
    · have hp := (hLower.2.2.2.2 h).2
      rcases le_total lo a with hc | hc
      · simpa only [max_eq_right hc] using hp
      · simpa only [max_eq_left hc] using hLoPhase
  have hPhaseUpper : min hi b ≡ phase [ZMOD (M : ℤ)] := by
    by_cases h : B.upper axis = A.upper axis
    · simpa only [b, if_pos h, min_eq_left hHi] using hHiPhase
    · have hp := (hUpper.2.2.2.2 h).2
      rcases le_total hi b with hc | hc
      · simpa only [min_eq_left hc] using hHiPhase
      · simpa only [min_eq_right hc] using hp
  refine ⟨a, b, ?_, ?_, ?_, ?_, hLower.2.2.1, hUpper.2.2.1,
    hLossLower, hLossUpper, hPhaseLower, hPhaseUpper, hInner, ?_, ?_,
    (fun h => (hLower.2.2.2.2 h).1), (fun h => (hUpper.2.2.2.2 h).1)⟩
  · intro j
    by_cases hj : j = axis
    · subst j
      simpa only [HalfOpenLatticeBox.axisSlab, Function.update_self] using
        And.intro hLower.2.1 (And.intro hOrder.2.1 hUpper.1)
    · simp only [HalfOpenLatticeBox.axisSlab, Function.update_of_ne hj]
      exact ⟨le_rfl, (hInside j).2.1, le_rfl⟩
  · intro j
    by_cases hj : j = axis
    · subst j
      simpa only [HalfOpenLatticeBox.axisSlab, Function.update_self] using
        And.intro hLower.1 (And.intro (by omega : a ≤ b) hUpper.2.1)
    · simpa only [HalfOpenLatticeBox.axisSlab, Function.update_of_ne hj] using hInside j
  · by_cases h : B.lower axis = A.lower axis
    · simp [a, h]
    · have hh := (hLower.2.2.2.2 h).1
      simp only [h, iff_false]
      exact fun he => by omega
  · by_cases h : B.upper axis = A.upper axis
    · simp [b, h]
    · have hh := (hUpper.2.2.2.2 h).1
      simp only [h, iff_false]
      exact fun he => by omega
  · by_cases h : B.lower axis = A.lower axis
    · simp [a, h]
    · have hh := (hLower.2.2.2.2 h).1
      simp only [h, false_and, iff_false]
      exact hh.not_gt
  · by_cases h : B.upper axis = A.upper axis
    · simp [b, h]
    · have hh := (hUpper.2.2.2.2 h).1
      simp only [h, false_and, iff_false]
      exact hh.not_gt

theorem exists_rawWholeFingerRooms_period_strict {κ : Type} [Fintype κ]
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
