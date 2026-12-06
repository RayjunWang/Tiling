import Theorems.RectangleTilingsMixedProducerGuardAssembly
import Theorems.RectangleTilingsProducerSeedExpansion

/-! A native prism inactive in a cap may share that cap's lateral corner.
The complete native/cap guard therefore permits either a literal lateral
envelope gap or a normal gap from the whole reserved cap interval. -/

set_option autoImplicit false
set_option maxHeartbeats 800000
noncomputable section

namespace ContinuousRectangleTilings

theorem producerWindowSeed_normal_bounds
    {P : Finset (Box 3)} {M a K gap : ℕ} (E : HalfOpenLatticeBox 3) (W : HalfOpenLatticeBox 2)
    (X : ExteriorReceiver P M a K gap E) (hE : E.lower 0 ≤ E.upper 0)
    (hW : W.IsNestedIn (RodPrivateColumns.transverse E)) :
    E.lower 0 - ((a * M + gap : ℕ) : ℤ) ≤ (producerWindowSeed X W).lower 0 ∧
      (producerWindowSeed X W).upper 0 ≤ E.upper 0 + ((a * M + gap : ℕ) : ℤ) := by
  have h := producerWindowSeed_endpoint_expansion E E W 0 X hE hW (fun _ => ⟨by simp, by simp⟩) 0
  constructor <;> omega

theorem capNative_lateral_or_normal_guard_matrix {κ τ : Type}
    (native nativeSeed : κ → HalfOpenLatticeBox 3) (depth : κ → ℤ)
    (capSeed : τ → HalfOpenLatticeBox 3) (capCell : τ → Fin 4 → HalfOpenLatticeBox 3)
    (envelope : τ → HalfOpenLatticeBox 2) (capLower capUpper : τ → ℤ) (guard : ℤ)
    (hDepth : ∀ i, 0 ≤ depth i)
    (hNativeSeed : ∀ i, (RodPrivateColumns.transverse (nativeSeed i)).IsNestedIn (RodPrivateColumns.transverse (native i)))
    (hNativeNormal : ∀ i, (native i).lower 0 - depth i ≤ (nativeSeed i).lower 0 ∧
      (nativeSeed i).upper 0 ≤ (native i).upper 0 + depth i)
    (hCapSeed : ∀ i, (RodPrivateColumns.transverse (capSeed i)).IsNestedIn (envelope i))
    (hCapSeedNormal : ∀ i, capLower i ≤ (capSeed i).lower 0 ∧ (capSeed i).upper 0 ≤ capUpper i)
    (hCapCell : ∀ i v, (RodPrivateColumns.transverse (capCell i v)).IsNestedIn (envelope i))
    (hCapCellNormal : ∀ i v, capLower i ≤ (capCell i v).lower 0 ∧ (capCell i v).upper 0 ≤ capUpper i)
    (hApart : ∀ i j,
      (envelope i).SeparatedBy (RodPrivateColumns.transverse (native j)) guard ∨
      capUpper i + guard + depth j ≤ (native j).lower 0 ∨
      (native j).upper 0 + guard + depth j ≤ capLower i) :
    ∀ i j,
      (nativeSeed i).SeparatedBy (capSeed j) guard ∧
      (∀ v, (nativeSeed i).SeparatedBy (capCell j v) guard) ∧
      (capSeed j).SeparatedBy (native i) guard ∧
      (∀ v, (native i).SeparatedBy (capCell j v) guard) := by
  have hGuarded (i : κ) (j : τ) (U V : HalfOpenLatticeBox 3)
      (hU : (RodPrivateColumns.transverse U).IsNestedIn (RodPrivateColumns.transverse (native i)))
      (hUN : (native i).lower 0 - depth i ≤ U.lower 0 ∧ U.upper 0 ≤ (native i).upper 0 + depth i)
      (hV : (RodPrivateColumns.transverse V).IsNestedIn (envelope j))
      (hVN : capLower j ≤ V.lower 0 ∧ V.upper 0 ≤ capUpper j) : U.SeparatedBy V guard := by
    rcases hApart j i with hL | hN | hN
    · exact separatedBy_of_transverse_envelopes U V _ _ guard hU hV hL.symm
    · exact ⟨0, Or.inr (by omega)⟩
    · exact ⟨0, Or.inl (by omega)⟩
  intro i j
  have hN : (RodPrivateColumns.transverse (native i)).IsNestedIn (RodPrivateColumns.transverse (native i)) := by
    intro k
    have hs := hNativeSeed i k
    exact ⟨le_rfl, hs.1.trans (hs.2.1.trans hs.2.2), le_rfl⟩
  have hNN : (native i).lower 0 - depth i ≤ (native i).lower 0 ∧
      (native i).upper 0 ≤ (native i).upper 0 + depth i := by
    have hd := hDepth i
    constructor <;> omega
  exact ⟨hGuarded i j _ _ (hNativeSeed i) (hNativeNormal i) (hCapSeed j) (hCapSeedNormal j),
    fun v => hGuarded i j _ _ (hNativeSeed i) (hNativeNormal i) (hCapCell j v) (hCapCellNormal j v),
    (hGuarded i j _ _ hN hNN (hCapSeed j) (hCapSeedNormal j)).symm,
    fun v => hGuarded i j _ _ hN hNN (hCapCell j v) (hCapCellNormal j v)⟩

end ContinuousRectangleTilings
