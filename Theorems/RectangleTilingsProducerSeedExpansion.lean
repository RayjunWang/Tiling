import Theorems.RectangleTilingsProducerWindowGeometry
import Theorems.RectangleTilingsForeignPaddingSeparation

/-! Full native host growth bounds imply source-seed growth bounds.
Actual original physical separation then supplies every native guard
needed by the second selected collector. -/

set_option autoImplicit false
set_option maxHeartbeats 900000
noncomputable section

namespace ContinuousRectangleTilings

theorem producerWindowSeed_endpoint_expansion
    {P : Finset (Box 3)} {M a K gap : ℕ} (physical E : HalfOpenLatticeBox 3)
    (W : HalfOpenLatticeBox 2) (expansion : ℤ)
    (X : ExteriorReceiver P M a K gap E) (hE : E.lower 0 ≤ E.upper 0)
    (hW : W.IsNestedIn (RodPrivateColumns.transverse E))
    (hGrow : ∀ j, physical.lower j - E.lower j ≤ expansion ∧ E.upper j - physical.upper j ≤ expansion) :
    ∀ j, physical.lower j - (producerWindowSeed X W).lower j ≤ expansion + ((a * M + gap : ℕ) : ℤ) ∧
      (producerWindowSeed X W).upper j - physical.upper j ≤ expansion + ((a * M + gap : ℕ) : ℤ) := by
  have hd : (0 : ℤ) ≤ ((a * M + gap : ℕ) : ℤ) := Int.natCast_nonneg _
  intro j
  refine Fin.cases ?_ (fun k => ?_) j
  · have hg := hGrow 0
    cases hr : X.reflected <;>
      simp [producerWindowSeed, hr, tailPrismBox, Nat.cast_add, Nat.cast_mul] <;>
      push_cast at hd <;> omega
  · have hg := hGrow k.succ
    have hw := hW k
    change E.lower k.succ ≤ W.lower k ∧ W.lower k ≤ W.upper k ∧ W.upper k ≤ E.upper k.succ at hw
    change _ - W.lower k ≤ _ ∧ W.upper k - _ ≤ _
    omega

theorem nativeProducer_seed_guards {κ ι : Type} {P : Finset (Box 3)} {M a : ℕ}
    (physical E : κ → HalfOpenLatticeBox 3) (W : κ → HalfOpenLatticeBox 2)
    (K gap : κ → ℕ) (X : ∀ i, ExteriorReceiver P M a (K i) (gap i) (E i))
    (J : Finset ι) (foreign : ι → HalfOpenLatticeBox 3) (expansion seedDepth : ℕ) (guard : ℤ)
    (hE : ∀ i, (E i).lower 0 ≤ (E i).upper 0)
    (hW : ∀ i, (W i).IsNestedIn (RodPrivateColumns.transverse (E i)))
    (hGrow : ∀ i j, (physical i).lower j - (E i).lower j ≤ (expansion : ℤ) ∧
      (E i).upper j - (physical i).upper j ≤ (expansion : ℤ))
    (hDepth : ∀ i, a * M + gap i ≤ seedDepth)
    (hPhysicalPair : Pairwise fun i j => (physical i).SeparatedBy (physical j)
      (guard + 2 * ((expansion + seedDepth : ℕ) : ℤ)))
    (hPhysicalForeign : ∀ i r, r ∈ J → (physical i).SeparatedBy (foreign r)
      (guard + ((expansion + seedDepth : ℕ) : ℤ))) :
    let seed := fun i => producerWindowSeed (X i) (W i)
    (Pairwise fun i j => (seed i).SeparatedBy (seed j) guard) ∧
    (Pairwise fun i j => (E i).SeparatedBy (E j) guard) ∧
    (∀ i j, j ≠ i → (seed i).SeparatedBy (E j) guard) ∧
    (∀ i r, r ∈ J → (seed i).SeparatedBy (foreign r) guard) := by
  intro seed
  let δ : ℤ := ((expansion + seedDepth : ℕ) : ℤ)
  have hSeed (i : κ) (j : Fin 3) : (physical i).lower j - (seed i).lower j ≤ δ ∧
      (seed i).upper j - (physical i).upper j ≤ δ := by
    dsimp only [seed]
    have he := producerWindowSeed_endpoint_expansion (physical i) (E i) (W i) (expansion : ℤ)
      (X i) (hE i) (hW i) (hGrow i) j
    have hd : ((a * M + gap i : ℕ) : ℤ) ≤ seedDepth := Int.ofNat_le.mpr (hDepth i)
    dsimp only [δ]
    push_cast
    constructor <;> omega
  have hHost (i : κ) (j : Fin 3) : (physical i).lower j - (E i).lower j ≤ δ ∧
      (E i).upper j - (physical i).upper j ≤ δ := by
    have hg := hGrow i j
    have hd : (0 : ℤ) ≤ seedDepth := Int.natCast_nonneg _
    dsimp only [δ]
    push_cast
    constructor <;> omega
  have hOld (i j : κ) (hij : i ≠ j) : (physical i).SeparatedBy (physical j) (guard + δ + δ) := by
    simpa only [δ, two_mul, ← add_assoc] using hPhysicalPair hij
  refine ⟨?_, ?_, ?_, ?_⟩
  · intro i j hij
    exact (hOld i j hij).of_bounded_expansions (hSeed i) (hSeed j)
  · intro i j hij
    exact (hOld i j hij).of_bounded_expansions (hHost i) (hHost j)
  · intro i j hji
    exact (hOld i j (Ne.symm hji)).of_bounded_expansions (hSeed i) (hHost j)
  · intro i r hr
    have hF : (physical i).SeparatedBy (foreign r) (guard + δ + 0) := by
      simpa only [δ, add_zero] using hPhysicalForeign i r hr
    exact hF.of_bounded_expansions (hSeed i) (fun _ => ⟨by simp, by simp⟩)

end ContinuousRectangleTilings
