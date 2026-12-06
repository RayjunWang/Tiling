import Theorems.RectangleTilingsMarkedNativeEscapes
import Theorems.RectangleTilingsPrivateColumnComb

/-! Select a true common spine band against the complete rod inventory. -/

set_option autoImplicit false
set_option maxHeartbeats 2200000
noncomputable section

namespace ContinuousRectangleTilings.PrivateSpinePlacement

open SparseDetours TerminalEscapes RodPrivateColumns

def searchRadius (N K M width a gap : ℕ) : ℤ := reach (N + K) M (width + a) a gap

/-- The common movie interval avoids all non-target-normal rods. The
remaining target-normal rods are excluded by their bounded y intervals,
while the actual retained x clearances certify every straight stem. -/
theorem exists_spine_avoiding_complete_rods {κ ι : Type} (I : Finset κ) (J : Finset ι)
    (q : κ → Site 2) (R : ι → HalfOpenLatticeBox 3) (normal : ι → Fin 3)
    (B : HalfOpenLatticeBox 2) (N K M width a gap margin : ℕ)
    (hM : 0 < M) (hN : I.card ≤ N) (hK : J.card ≤ K)
    (hRodWidth : ∀ r ∈ J, normal r = 0 → (R r).upper 2 - (R r).lower 2 ≤ (width : ℤ))
    (hRoom : 2 * searchRadius N K M width a gap + a + 2 * margin ≤ B.upper 1 - B.lower 1)
    (hShortX : ∀ t ∈ I, ∀ r ∈ J, normal r = 0 → corridorClear a gap (transverse (R r)) 0 (q t 0))
    (level : ℤ) (length : ℕ) (left right : ℤ)
    (hNonTarget : ∀ r ∈ J, normal r ≠ 0 → level + (length : ℤ) + gap ≤ (R r).lower 0 ∨
      (R r).upper 0 + (gap : ℤ) ≤ level) :
    ∃ s : ℤ, B.lower 1 + (margin : ℤ) ≤ s ∧ s + (a : ℤ) + margin ≤ B.upper 1 ∧
      |s - (B.lower 1 + (margin : ℤ))| ≤ searchRadius N K M width a gap ∧
      Int.ModEq (M : ℤ) s (B.lower 1 + (margin : ℤ)) ∧
      (∀ t ∈ I, q t 1 + (a : ℤ) + gap ≤ s ∨ s + (a : ℤ) + gap ≤ q t 1) ∧
      (∀ r ∈ J, normal r = 0 → corridorClear a gap (transverse (R r)) 1 s) ∧
      (∀ t ∈ I, ∀ r ∈ J,
        (tailPrismBox level length (PrivateColumnComb.stem a (q t) s)).SeparatedBy (R r) gap) ∧
      ∀ r ∈ J, (tailPrismBox level length (PrivateColumnComb.spine a left right s)).SeparatedBy (R r) gap := by
  classical
  let F := I.disjSum (J.filter fun r => normal r = 0)
  let O : κ ⊕ ι → HalfOpenLatticeBox 2 := Sum.elim (fun t => square a (q t)) (fun r => transverse (R r))
  have hCount : F.card ≤ N + K := by
    dsimp [F]
    rw [Finset.card_disjSum]
    exact Nat.add_le_add hN ((Finset.card_le_card (Finset.filter_subset _ _)).trans hK)
  have hWidth (r : κ ⊕ ι) (hr : r ∈ F) : (O r).upper 1 - (O r).lower 1 ≤ ((width + a : ℕ) : ℤ) := by
    cases r with
    | inl t =>
      change q t 1 + (a : ℤ) - q t 1 ≤ ((width + a : ℕ) : ℤ)
      push_cast
      omega
    | inr r =>
      have hh := Finset.mem_filter.mp (Finset.inr_mem_disjSum.mp hr)
      have hw := hRodWidth r hh.1 hh.2
      change (R r).upper 2 - (R r).lower 2 ≤ ((width + a : ℕ) : ℤ)
      push_cast
      omega
  have hReach : 0 ≤ searchRadius N K M width a gap := reach_nonneg _ _ _ _ _ hM
  have hAnchor : B.lower 1 + (margin : ℤ) ≤ B.upper 1 - (a : ℤ) - margin := by omega
  obtain ⟨s, hsLo, hsHi, hsNear, hsPhase, hsClear⟩ := exists_corridor_near F O (N + K) M (width + a) a gap hM
    1 hCount hWidth (B.lower 1 + margin) (B.upper 1 - a - margin) (B.lower 1 + margin)
    ⟨le_rfl, hAnchor⟩ (by change 2 * searchRadius N K M width a gap ≤ _; omega)
  have hRodY (r : ι) (hr : r ∈ J) (hn : normal r = 0) : corridorClear a gap (transverse (R r)) 1 s :=
    hsClear (.inr r) (Finset.inr_mem_disjSum.mpr (Finset.mem_filter.mpr ⟨hr, hn⟩))
  refine ⟨s, hsLo, by omega, hsNear, hsPhase, ?_, hRodY, ?_, ?_⟩
  · intro t ht
    exact (hsClear (.inl t) (Finset.inl_mem_disjSum.mpr ht)).symm
  · intro t ht r hr
    by_cases hn : normal r = 0
    · refine ⟨1, ?_⟩
      have hx := hShortX t ht r hr hn
      by_cases h : q t 1 + (a : ℤ) ≤ s
      · simpa only [PrivateColumnComb.stem, h, if_true, TerminalEscapePartition.rectangle,
          Matrix.cons_val_zero] using hx
      · simpa only [PrivateColumnComb.stem, h, if_false, TerminalEscapePartition.rectangle,
          Matrix.cons_val_zero] using hx
    · exact ⟨0, hNonTarget r hr hn⟩
  · intro r hr
    by_cases hn : normal r = 0
    · exact ⟨2, hRodY r hr hn⟩
    · exact ⟨0, hNonTarget r hr hn⟩

end ContinuousRectangleTilings.PrivateSpinePlacement
