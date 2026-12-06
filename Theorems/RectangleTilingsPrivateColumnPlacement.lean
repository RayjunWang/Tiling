import Theorems.RectangleTilingsTerminalEscapes

/-!
# Inward private-column placement with short-coordinate exclusions

Each transverse coordinate has its own finite forbidden interval list.
Thus a long rod is excluded using its bounded short coordinate, without
bounding its length. All chosen columns are separated in both coordinates.
-/

set_option autoImplicit false
set_option maxHeartbeats 1600000
noncomputable section

namespace ContinuousRectangleTilings.PrivateColumnPlacement

open SparseDetours

def lookupWidth (N K M width a gap : ℕ) : ℕ :=
  endpointAvoidanceWidth (K + N) M (width + a + gap)

private theorem clamp_near (lo hi anchor margin baseLo baseHi : ℤ) (a : ℕ)
    (hMargin : 0 ≤ margin) (hlo : lo = baseLo + margin) (hhi : hi = baseHi - a - margin)
    (hRange : lo ≤ hi) (hAnchor : baseLo ≤ anchor ∧ anchor + (a : ℤ) ≤ baseHi) :
    lo ≤ max lo (min hi anchor) ∧ max lo (min hi anchor) ≤ hi ∧
      |max lo (min hi anchor) - anchor| ≤ margin := by
  by_cases hL : anchor < lo
  · have hAH : anchor ≤ hi := by omega
    rw [min_eq_right hAH, max_eq_left hL.le]
    exact ⟨le_rfl, hRange, abs_le.mpr (by constructor <;> omega)⟩
  by_cases hH : hi < anchor
  · rw [min_eq_left hH.le, max_eq_right hRange]
    exact ⟨hRange, le_rfl, abs_le.mpr (by constructor <;> omega)⟩
  · rw [min_eq_right (by omega), max_eq_right (by omega)]
    exact ⟨by omega, by omega, by simp; exact hMargin⟩

private theorem exists_inward_endpoints {ι κ : Type} (requests : Finset κ) (I : Finset ι)
    (lower upper : ι → ℤ) (N K M width a gap : ℕ) (hM : 0 < M)
    (hN : requests.card ≤ N) (hK : I.card ≤ K)
    (hWidth : ∀ i ∈ I, upper i - lower i ≤ (width : ℤ))
    (lo hi : ℤ) (anchor residue : κ → ℤ)
    (hAnchor : ∀ t ∈ requests, lo ≤ anchor t ∧ anchor t ≤ hi)
    (hRoom : 2 * (lookupWidth N K M width a gap : ℤ) ≤ hi - lo) :
    ∃ position : κ → ℤ,
      (∀ t ∈ requests, lo ≤ position t ∧ position t ≤ hi ∧
        |position t - anchor t| ≤ (lookupWidth N K M width a gap : ℤ) ∧
        Int.ModEq (M : ℤ) (position t) (residue t) ∧
        ∀ i ∈ I, position t + (a : ℤ) + gap ≤ lower i ∨ upper i + (gap : ℤ) ≤ position t) ∧
      ∀ s ∈ requests, ∀ t ∈ requests, s ≠ t →
        position s + (a : ℤ) + gap ≤ position t ∨ position t + (a : ℤ) + gap ≤ position s := by
  classical
  let W := (lookupWidth N K M width a gap : ℤ)
  have hW : 0 ≤ W := Int.natCast_nonneg _
  let start (t : κ) := if anchor t + W ≤ hi then anchor t else anchor t - W
  have hStart (t : κ) (ht : t ∈ requests) : lo ≤ start t ∧ start t + W ≤ hi := by
    have htA := hAnchor t ht
    by_cases hf : anchor t + W ≤ hi
    · simp only [start, if_pos hf]
      exact ⟨htA.1, hf⟩
    · simp only [start, if_neg hf]
      change 2 * W ≤ hi - lo at hRoom
      omega
  let levels := I.image lower
  have hLevels : levels.card ≤ K := Finset.card_image_le.trans hK
  obtain ⟨z, hz, hPair⟩ := exists_residueCorrect_separated_endpoints requests levels N K M
    (width + a + gap) start residue hN hLevels hM
  refine ⟨z, ?_, ?_⟩
  · intro t ht
    obtain ⟨hzLo, hzHi, hzMod, hzClear⟩ := hz t ht
    have hs := hStart t ht
    change start t ≤ z t at hzLo
    change z t < start t + W at hzHi
    have hNear : |z t - anchor t| ≤ W := by
      apply abs_le.mpr
      by_cases hf : anchor t + W ≤ hi <;> simp only [start, hf, if_true, if_false] at hzLo hzHi <;> omega
    refine ⟨by omega, by omega, hNear, hzMod, ?_⟩
    intro i hiI
    have hc := hzClear (lower i) (Finset.mem_image.mpr ⟨i, hiI, rfl⟩)
    have hw := hWidth i hiI
    push_cast at hc
    rcases le_total (z t) (lower i) with hl | hl
    · rw [abs_of_nonpos (by omega)] at hc
      left
      omega
    · rw [abs_of_nonneg (by omega)] at hc
      right
      omega
  · intro s hs t ht hst
    have hc := hPair s hs t ht hst
    push_cast at hc
    rcases le_total (z s) (z t) with hl | hl
    · rw [abs_of_nonpos (by omega)] at hc
      left
      omega
    · rw [abs_of_nonneg (by omega)] at hc
      right
      omega

/-- All private column footprints are actually selected within uniformly
bounded distance of their terminal anchors. Exclusions are supplied only
in the short coordinates of rods; different coordinate lists are allowed.
The positive boundary margin is obtained even for boundary terminals. -/
theorem exists_private_columns {ι κ : Type} (requests : Finset κ)
    (forbidden : Fin 2 → Finset ι) (O : ι → HalfOpenLatticeBox 2)
    (N K M width a gap margin : ℕ) (hM : 0 < M)
    (hN : requests.card ≤ N) (hK : ∀ j, (forbidden j).card ≤ K)
    (hWidth : ∀ j, ∀ i ∈ forbidden j, (O i).upper j - (O i).lower j ≤ (width : ℤ))
    (B : HalfOpenLatticeBox 2) (anchor residue : κ → Site 2)
    (hAnchor : ∀ t ∈ requests, ∀ j, B.lower j ≤ anchor t j ∧ anchor t j + (a : ℤ) ≤ B.upper j)
    (hRoom : ∀ j, 2 * (lookupWidth N K M width a gap : ℤ) + a + 2 * margin ≤ B.upper j - B.lower j) :
    ∃ column : κ → Site 2,
      (∀ t ∈ requests, ∀ j, B.lower j + (margin : ℤ) ≤ column t j ∧
        column t j + (a : ℤ) + margin ≤ B.upper j ∧
        |column t j - anchor t j| ≤ (lookupWidth N K M width a gap : ℤ) + margin ∧
        Int.ModEq (M : ℤ) (column t j) (residue t j) ∧
        ∀ i ∈ forbidden j, corridorClear a gap (O i) j (column t j)) ∧
      ∀ s ∈ requests, ∀ t ∈ requests, s ≠ t → ∀ j,
        column s j + (a : ℤ) + gap ≤ column t j ∨
          column t j + (a : ℤ) + gap ≤ column s j := by
  classical
  let lo (j : Fin 2) := B.lower j + (margin : ℤ)
  let hi (j : Fin 2) := B.upper j - (a : ℤ) - margin
  let center (t : κ) (j : Fin 2) := max (lo j) (min (hi j) (anchor t j))
  have hClamp (t : κ) (ht : t ∈ requests) (j : Fin 2) :
      lo j ≤ center t j ∧ center t j ≤ hi j ∧ |center t j - anchor t j| ≤ (margin : ℤ) := by
    apply clamp_near _ _ _ _ _ _ a (Int.natCast_nonneg _) rfl rfl ?_ (hAnchor t ht j)
    have hr := hRoom j
    have hw := Int.natCast_nonneg (lookupWidth N K M width a gap)
    omega
  have hChoose (j : Fin 2) : ∃ position : κ → ℤ,
      (∀ t ∈ requests, lo j ≤ position t ∧ position t ≤ hi j ∧
        |position t - center t j| ≤ (lookupWidth N K M width a gap : ℤ) ∧
        Int.ModEq (M : ℤ) (position t) (residue t j) ∧
        ∀ i ∈ forbidden j, position t + (a : ℤ) + gap ≤ (O i).lower j ∨
          (O i).upper j + (gap : ℤ) ≤ position t) ∧
      ∀ s ∈ requests, ∀ t ∈ requests, s ≠ t →
        position s + (a : ℤ) + gap ≤ position t ∨ position t + (a : ℤ) + gap ≤ position s := by
    apply exists_inward_endpoints requests (forbidden j) (fun i => (O i).lower j)
      (fun i => (O i).upper j) N K M width a gap hM hN (hK j) (hWidth j)
      (lo j) (hi j) (fun t => center t j) (fun t => residue t j)
    · intro t ht
      exact ⟨(hClamp t ht j).1, (hClamp t ht j).2.1⟩
    · have hr := hRoom j
      dsimp [lo, hi]
      omega
  choose position hPosition using hChoose
  refine ⟨fun t j => position j t, ?_, ?_⟩
  · intro t ht j
    change B.lower j + (margin : ℤ) ≤ position j t ∧
      position j t + (a : ℤ) + margin ≤ B.upper j ∧
      |position j t - anchor t j| ≤ (lookupWidth N K M width a gap : ℤ) + margin ∧
      Int.ModEq (M : ℤ) (position j t) (residue t j) ∧
      ∀ i ∈ forbidden j, corridorClear a gap (O i) j (position j t)
    obtain ⟨hl, hu, hn, hm, hc⟩ := (hPosition j).1 t ht
    have hTri := abs_sub_le (position j t) (center t j) (anchor t j)
    have hC := (hClamp t ht j).2.2
    refine ⟨hl, ?_, by omega, hm, hc⟩
    change position j t ≤ B.upper j - (a : ℤ) - margin at hu
    omega
  · intro s hs t ht hst j
    exact (hPosition j).2 s hs t ht hst

end ContinuousRectangleTilings.PrivateColumnPlacement
