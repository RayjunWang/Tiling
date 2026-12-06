import Theorems.RectangleTilingsInwardNativeGuards
import Theorems.RectangleTilingsBentExitFamily

/-! Simultaneous raw physical guards for fixed-aperture native relay nodes. -/

set_option autoImplicit false
set_option maxHeartbeats 2600000
noncomputable section

namespace ContinuousRectangleTilings

/-- The initial aperture remains fixed while a starting collar may
reserve more width around the raw footprint. Only the enclosing
radius grows with the collar reserve. -/
theorem exists_jointNativeRelayGuards_withCollarReserve
    (M : ℕ+) (T fat pad collarReserve requiredWidth receiverHeight capDepth : ℕ)
    (hFat : 0 < fat) (hT : fat ≤ T) (_hPad : fat ≤ pad) :
    ∀ (nodeCount tagCount width : ℕ),
    ∃ radius extra : ℕ, requiredWidth ≤ extra ∧
    ∀ {V I : Type} [Fintype V] [Fintype I]
      (ambient : HalfOpenLatticeBox 3) (F : V → HalfOpenLatticeBox 3)
      (f : V → Fin 3 → ℕ) (owner : I → V) (axis : I → Fin 3),
    Fintype.card V ≤ nodeCount → Fintype.card I ≤ tagCount → (∀ t, axis t ≠ 2) →
    (∀ v, (F v).IsNestedIn ambient) →
    (∀ v j, (F v).upper j - (F v).lower j = (f v j : ℤ)) →
    (∀ v j, 14 * T + 3 * pad ≤ f v j ∧ f v j ≤ width) →
    (∀ j, 2 * (radius : ℤ) ≤ ambient.upper j - ambient.lower j) →
    (∀ v j,
      ((F v).lower j = ambient.lower j ∨ ((fat + M : ℕ) : ℤ) ≤ (F v).lower j - ambient.lower j) ∧
      ((F v).upper j = ambient.upper j ∨ ((fat + M : ℕ) : ℤ) ≤ ambient.upper j - (F v).upper j)) →
    (Pairwise fun v w => (F v).SeparatedBy (F w) (2 * (radius : ℤ))) →
    let banned := blockedCohortMeshLabels (Finset.univ : Finset V) F T
    ∃ (L : V → Fin 3 → ℕ) (s : V → Fin 3 → Bool) (G : V → HalfOpenLatticeBox 3),
      let cut (t : I) := (openCornerReach (f (owner t)) (L (owner t)) (openCornerTurnAxis (axis t)) : ℤ) + fat
      (∀ v j, (M : ℕ) ∣ L v j ∧ f v j + fat ≤ L v j ∧ f v j + collarReserve ≤ L v j) ∧
      (∀ v, (F v).IsNestedIn (G v) ∧ (G v).IsNestedIn ambient) ∧
      Pairwise (fun v w => Disjoint (G v).cells (G w).cells) ∧
      (∀ v j, (F v).lower j - (G v).lower j ≤ (radius : ℤ) ∧
        (G v).upper j - (F v).upper j ≤ (radius : ℤ)) ∧
      (∀ v j, let a := openCornerAnchor (F v) (s v)
        openCornerAmbientLo a (s v) (G v) j = 0 ∨
        openCornerAmbientLo a (s v) (G v) j ≤ -(fat : ℤ) - (M : ℕ)) ∧
      (∀ v j, (openCornerReach (f v) (L v) j : ℤ) + (extra : ℤ) + 2 * (fat : ℤ) + (M : ℕ) +
        (if j = 2 then (receiverHeight : ℤ) + capDepth else 0) ≤
        openCornerAmbientHi (openCornerAnchor (F v) (s v)) (s v) (G v) j) ∧
      ∃ X : ∀ t, FixedApertureBentExit I banned T pad fat fat extra
          (F (owner t)) (f (owner t)) (L (owner t)) (s (owner t)) (axis t) (cut t),
        (∀ j ≠ (2 : Fin 3), Function.Injective fun t => (X t).far j) ∧
        (∀ t j, j ≠ (2 : Fin 3) → (X t).far j ∉ banned j) ∧
        (∀ t, (X t).turn + 3 * T ≤ extra) := by
  classical
  intro nodeCount tagCount width
  let near := fat + (M : ℕ)
  let extra := max requiredWidth (fat + (nodeCount * width + tagCount + 1) * (4 * T) + 3 * T)
  let margin := max fat collarReserve
  let radius := 2 * width + margin + (M : ℕ) + extra + 2 * fat + (M : ℕ) + receiverHeight + capDepth + near
  refine ⟨radius, extra, le_max_left _ _, ?_⟩
  intro V I _ _ ambient F f owner axis hV hI hAxis hF hSizes hWidth hAmbient hGap hSep banned
  have hTpos : 0 < T := hFat.trans_le hT
  choose L hL using fun v : V => exists_openCorner_periodicLengths M (f v) margin
  let reach (v : V) (j : Fin 3) := openCornerReach (f v) (L v) j + extra + 2 * fat + (M : ℕ) +
    if j = 2 then receiverHeight + capDepth else 0
  have hReach_eq (v : V) (j : Fin 3) :
      openCornerReach (f v) (L v) j = L v j + (if j = 1 then f v j else 0) := by
    fin_cases j <;> simp [openCornerReach]
  have hReach (v : V) (j : Fin 3) : f v j < reach v j := by
    have h := (hL v j).2.1
    dsimp only [reach]
    rw [hReach_eq]
    omega
  have hReachRadius (v : V) (j : Fin 3) : reach v j ≤ radius := by
    have hW := (hWidth v j).2
    have hU := (hL v j).2.2
    dsimp only [reach, radius]
    rw [hReach_eq]
    split <;> split <;> omega
  have hR (v : V) (j : Fin 3) :
      2 * (reach v j : ℤ) - (f v j : ℤ) ≤ ambient.upper j - ambient.lower j := by
    have h₁ : (reach v j : ℤ) ≤ radius := Int.ofNat_le.mpr (hReachRadius v j)
    have h₂ := hAmbient j
    have h₃ : (0 : ℤ) ≤ f v j := Int.natCast_nonneg _
    omega
  have hNearRadius : near ≤ radius := by dsimp only [radius]; omega
  choose s G hFG hGA hNear hFar hHalo using fun v : V =>
    exists_inwardNativeGuard ambient (F v) (f v) (reach v) near radius
      (hF v) (hSizes v) (hReach v) (hReachRadius v) hNearRadius (hR v) (hGap v)
  let cut (t : I) := (openCornerReach (f (owner t)) (L (owner t)) (openCornerTurnAxis (axis t)) : ℤ) + fat
  have hBlocked (j : Fin 3) : (banned j).card ≤ nodeCount * width := by
    exact ((blockedCohortMeshLabels_card_le Finset.univ F T width j
      (fun v _ => (hSizes v j).trans_le (Int.ofNat_le.mpr (hWidth v j).2))).trans (by
      simpa only [Finset.card_univ] using Nat.mul_le_mul_right width hV))
  have hBound (j : Fin 3) : fat + ((banned j).card + Fintype.card I + 1) * (4 * T) + 3 * T ≤ extra := by
    have hh := Nat.mul_le_mul_right (4 * T) (show (banned j).card + Fintype.card I + 1 ≤
      nodeCount * width + tagCount + 1 by have := hBlocked j; omega)
    exact (Nat.add_le_add_right (Nat.add_le_add_left hh fat) (3 * T)).trans (le_max_right _ _)
  have hCut (t : I) :
      (f (owner t) (openCornerTurnAxis (axis t)) : ℤ) ≤ cut t := by
    let j := openCornerTurnAxis (axis t)
    have h₁ : f (owner t) j ≤ L (owner t) j := (Nat.le_add_right _ _).trans (hL (owner t) j).2.1
    have h₂ : f (owner t) j ≤ openCornerReach (f (owner t)) (L (owner t)) j := by
      rw [hReach_eq]
      exact h₁.trans (Nat.le_add_right _ _)
    have hn : (0 : ℤ) ≤ fat := Int.natCast_nonneg _
    change (f (owner t) j : ℤ) ≤ (openCornerReach (f (owner t)) (L (owner t)) j : ℤ) + fat
    exact (Int.ofNat_le.mpr h₂).trans (by omega)
  have hFit (t : I) (j : Fin 3) (_ : j ≠ axis t) :
      openCornerNativeOffset T pad (axis t) j + 7 * T + pad ≤ f (owner t) j := by
    have h := (hWidth (owner t) j).1
    unfold openCornerNativeOffset
    split <;> omega
  obtain ⟨X, hInj, hSafe⟩ := exists_fixedApertureBentExitFamily banned T pad fat fat extra hTpos
    (F ∘ owner) (f ∘ owner) (L ∘ owner) (s ∘ owner) axis cut hAxis hCut (fun t => hBound (axis t)) hFit
  refine ⟨L, s, G, (fun v j => ⟨(hL v j).1,
      (Nat.add_le_add_left (le_max_left _ _) _).trans (hL v j).2.1,
      (Nat.add_le_add_left (le_max_right _ _) _).trans (hL v j).2.1⟩), (fun v => ⟨hFG v, hGA v⟩), ?_, ?_, ?_, ?_,
    X, hInj, hSafe, ?_⟩
  · intro v w hvw
    apply nativeGuards_disjoint_of_raw_separation (F v) (F w) (G v) (G w) radius radius (hHalo v) (hHalo w)
    simpa only [two_mul] using hSep hvw
  · intro v j
    obtain ⟨hl, hu⟩ := hHalo v j
    exact ⟨by omega, by omega⟩
  · intro v j
    rcases hNear v j with h | h
    · exact Or.inl h
    · exact Or.inr (by rw [h]; dsimp only [near]; push_cast; omega)
  · intro v j
    rw [hFar v j]
    by_cases hj : j = 2 <;> simp [reach, hj, Nat.cast_add, Nat.cast_mul]
  · intro t
    have h := (X t).turn_lt
    have hb := hBound (openCornerTurnAxis (axis t))
    omega

/-- The initial aperture is fixed before all family sizes. A larger
number of physical requests only increases the outer guard travel
radius. The guards, physical signs, regular labels and literal
F/G lengths are all chosen inside the supplied ambient. -/
theorem exists_jointNativeRelayGuards
    (M : ℕ+) (T fat pad requiredWidth receiverHeight capDepth : ℕ)
    (hFat : 0 < fat) (hT : fat ≤ T) (_hPad : fat ≤ pad) :
    ∀ (nodeCount tagCount width : ℕ),
    ∃ radius extra : ℕ, requiredWidth ≤ extra ∧
    ∀ {V I : Type} [Fintype V] [Fintype I]
      (ambient : HalfOpenLatticeBox 3) (F : V → HalfOpenLatticeBox 3)
      (f : V → Fin 3 → ℕ) (owner : I → V) (axis : I → Fin 3),
    Fintype.card V ≤ nodeCount → Fintype.card I ≤ tagCount → (∀ t, axis t ≠ 2) →
    (∀ v, (F v).IsNestedIn ambient) →
    (∀ v j, (F v).upper j - (F v).lower j = (f v j : ℤ)) →
    (∀ v j, 14 * T + 3 * pad ≤ f v j ∧ f v j ≤ width) →
    (∀ j, 2 * (radius : ℤ) ≤ ambient.upper j - ambient.lower j) →
    (∀ v j,
      ((F v).lower j = ambient.lower j ∨ ((fat + M : ℕ) : ℤ) ≤ (F v).lower j - ambient.lower j) ∧
      ((F v).upper j = ambient.upper j ∨ ((fat + M : ℕ) : ℤ) ≤ ambient.upper j - (F v).upper j)) →
    (Pairwise fun v w => (F v).SeparatedBy (F w) (2 * (radius : ℤ))) →
    let banned := blockedCohortMeshLabels (Finset.univ : Finset V) F T
    ∃ (L : V → Fin 3 → ℕ) (s : V → Fin 3 → Bool) (G : V → HalfOpenLatticeBox 3),
      let cut (t : I) := (openCornerReach (f (owner t)) (L (owner t)) (openCornerTurnAxis (axis t)) : ℤ) + fat
      (∀ v j, (M : ℕ) ∣ L v j ∧ f v j + fat ≤ L v j) ∧
      (∀ v, (F v).IsNestedIn (G v) ∧ (G v).IsNestedIn ambient) ∧
      Pairwise (fun v w => Disjoint (G v).cells (G w).cells) ∧
      (∀ v j, (F v).lower j - (G v).lower j ≤ (radius : ℤ) ∧
        (G v).upper j - (F v).upper j ≤ (radius : ℤ)) ∧
      (∀ v j, let a := openCornerAnchor (F v) (s v)
        openCornerAmbientLo a (s v) (G v) j = 0 ∨
        openCornerAmbientLo a (s v) (G v) j ≤ -(fat : ℤ) - (M : ℕ)) ∧
      (∀ v j, (openCornerReach (f v) (L v) j : ℤ) + (extra : ℤ) + 2 * (fat : ℤ) + (M : ℕ) +
        (if j = 2 then (receiverHeight : ℤ) + capDepth else 0) ≤
        openCornerAmbientHi (openCornerAnchor (F v) (s v)) (s v) (G v) j) ∧
      ∃ X : ∀ t, FixedApertureBentExit I banned T pad fat fat extra
          (F (owner t)) (f (owner t)) (L (owner t)) (s (owner t)) (axis t) (cut t),
        (∀ j ≠ (2 : Fin 3), Function.Injective fun t => (X t).far j) ∧
        (∀ t j, j ≠ (2 : Fin 3) → (X t).far j ∉ banned j) ∧
        (∀ t, (X t).turn + 3 * T ≤ extra) := by
  intro nodeCount tagCount width
  obtain ⟨radius, extra, hExtra, place⟩ :=
    exists_jointNativeRelayGuards_withCollarReserve M T fat pad 0 requiredWidth receiverHeight capDepth
      hFat hT _hPad nodeCount tagCount width
  refine ⟨radius, extra, hExtra, ?_⟩
  intro V I _ _ ambient F f owner axis hV hI hAxis hF hSizes hWidth hAmbient hGap hSep banned
  obtain ⟨L, s, G, hL, hFG, hPair, hGrowth, hNear, hFar, X, hInjective, hBanned, hTurn⟩ :=
    place ambient F f owner axis hV hI hAxis hF hSizes hWidth hAmbient hGap hSep
  exact ⟨L, s, G, fun v j => ⟨(hL v j).1, (hL v j).2.1⟩, hFG, hPair, hGrowth,
    hNear, hFar, X, hInjective, hBanned, hTurn⟩

end ContinuousRectangleTilings
