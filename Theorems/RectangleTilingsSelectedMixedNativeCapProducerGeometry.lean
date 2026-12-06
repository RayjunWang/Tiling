import Theorems.RectangleTilingsSelectedLiteralProducerOuterGeometry
import Theorems.RectangleTilingsMixedProducerRegistryBounds

/-! Construct the second collector on the actual mixed native/cap
registry. Every foreign carrier and every literal cap topology entry is
registered, and only the actual host is excluded from each seed guard. -/

set_option autoImplicit false
set_option maxHeartbeats 1800000
noncomputable section

namespace ContinuousRectangleTilings

open SparseDetours TerminalEscapes TerminalEscapePartition PrivateColumnPlacement RodTerminalEscapes
open scoped Classical

def mixedProducerReceiver {ι κ τ : Type} {P : Finset (Box 3)} {M a : ℕ}
    (foreign : ι → HalfOpenLatticeBox 3) (native : κ → HalfOpenLatticeBox 3)
    (cap : τ → Fin 4 → HalfOpenLatticeBox 3) (nativeK nativeGap : κ → ℕ) (capK capGap : τ → ℕ)
    (nativeX : ∀ i, ExteriorReceiver P M a (nativeK i) (nativeGap i) (native i))
    (capX : ∀ i, ExteriorReceiver P M a (capK i) (capGap i) (cap i 3)) :
    ∀ i : κ ⊕ τ, ExteriorReceiver P M a (Sum.elim nativeK capK i) (Sum.elim nativeGap capGap i)
      (mixedProducerCarrier foreign native cap (mixedProducerOwn i)) := by
  intro i
  cases i with
  | inl i => exact nativeX i
  | inr i => exact capX i

section

variable {ι κ τ : Type} [Fintype κ] [Fintype τ]
  {P : Finset (Box 3)} {M a : ℕ}
  (foreignIndex : Finset ι) (foreign : ι → HalfOpenLatticeBox 3) (foreignNormal : ι → Fin 3)
  (native : κ → HalfOpenLatticeBox 3) (cap : τ → Fin 4 → HalfOpenLatticeBox 3)
  (nativeK nativeGap : κ → ℕ) (capK capGap : τ → ℕ)
  (nativeX : ∀ i, ExteriorReceiver P M a (nativeK i) (nativeGap i) (native i))
  (capX : ∀ i, ExteriorReceiver P M a (capK i) (capGap i) (cap i 3))
  (nativeWindow : κ → HalfOpenLatticeBox 2) (capWindow : τ → HalfOpenLatticeBox 2)

local notation "Jmix" => mixedProducerRegistrySet (κ := κ) (τ := τ) foreignIndex
local notation "Rmix" => mixedProducerCarrier foreign native cap
local notation "normalMix" => mixedProducerNormal (κ := κ) (τ := τ) foreignNormal
local notation "ownMix" => mixedProducerOwn (ι := ι) (κ := κ) (τ := τ)
local notation "Xmix" => mixedProducerReceiver foreign native cap nativeK nativeGap capK capGap nativeX capX
local notation "windowMix" => Sum.elim nativeWindow capWindow
local notation "nativeSeed" => fun i => producerWindowSeed (nativeX i) (nativeWindow i)
local notation "capSeed" => fun i => producerWindowSeed (capX i) (capWindow i)

theorem exists_selectedMixedNativeCapProducerGeometry
    (mesh : ℕ+) (frameBound rodBound height N K gap margin length guard : ℕ)
    (A B : HalfOpenLatticeBox 2) (lower upper phase : ℤ)
    (hBase : B.IsNestedIn A) (hInset : ∀ j, A.lower j < B.lower j ∧ B.upper j < A.upper j)
    (hAxis : ∀ i, (Xmix i).axis = 0)
    (hWindowPositive : ∀ i j, (windowMix i).lower j < (windowMix i).upper j)
    (hFrameBound : ∀ i j, (windowMix i).upper j - (windowMix i).lower j ≤ (frameBound : ℤ))
    (hN : Fintype.card (κ ⊕ τ) ≤ N) (hK : (Jmix).card ≤ K)
    (hLength : (mesh : ℕ) ∣ length) (hMargin : (mesh : ℕ) ≤ margin)
    (hMarginPeriod : (mesh : ℕ) ∣ margin) (hGap : 1 ≤ gap) (hGuard : 0 < guard)
    (hSourceNormal : ∀ i, lower ≤ (Xmix i).sourceCollarStart height ∧
      (Xmix i).sourceCollarStart height + (height : ℤ) ≤ upper)
    (hWindowInside : ∀ i, (windowMix i).IsNestedIn B)
    (hRodWidth : ∀ r ∈ Jmix, ∀ j, j ≠ normalMix r → (Rmix r).upper j - (Rmix r).lower j ≤ (rodBound : ℤ))
    (hColumnRoom : ∀ j, 2 * (lookupWidth N (N + K) mesh
      (frameBound + 4 * (mesh : ℕ) + rodBound) mesh gap : ℤ) + mesh + 2 * margin ≤ B.upper j - B.lower j)
    (hEscapeRoom : 2 * reach N mesh mesh mesh gap + mesh ≤ B.upper 1 - B.lower 1)
    (hSpineRoom : 2 * PrivateSpinePlacement.searchRadius N K mesh
      (frameBound + 4 * (mesh : ℕ) + rodBound) mesh gap + mesh + 2 * margin ≤ B.upper 1 - B.lower 1)
    (hGuardSeed : radius N K mesh (frameBound + 4 * (mesh : ℕ) + rodBound) mesh gap margin +
      gap + ((height + 2 * (mesh : ℕ) : ℕ) : ℤ) ≤ (guard : ℤ))
    (hGuardPair : 2 * radius N K mesh (frameBound + 4 * (mesh : ℕ) + rodBound) mesh gap margin +
      gap + 2 * ((height + 2 * (mesh : ℕ) : ℕ) : ℤ) ≤ (guard : ℤ))
    (hMovieRoom : (PrivateCommonInterval.budget N K mesh length (height + rodBound) gap : ℤ) + mesh + 2 * margin ≤ upper - lower)
    (hEndRoom : ((2 * margin + 5 * (mesh : ℕ) : ℕ) : ℤ) ≤ B.upper 0 - B.lower 0)
    (hLateral : ∀ j, ((frameBound + 4 * (mesh : ℕ) + rodBound : ℕ) : ℤ) +
      2 * radius N K mesh (frameBound + 4 * (mesh : ℕ) + rodBound) mesh gap margin < B.upper j - B.lower j)
    (hBackboneRoom : ∀ j, 2 * reach (N + 1) 1
      (PrivateWrapper.selectedHullBound N K mesh (frameBound + 4 * (mesh : ℕ) + rodBound) mesh gap margin) 1 0 + 1 ≤ B.upper j - B.lower j)
    (nativeProducer : κ → LiteralProducer A) (capProducer : τ → LiteralProducer A)
    (hNativeRegistry : ∀ i, (nativeProducer i).registry = {native i})
    (hCapRegistry : ∀ i, (capProducer i).registry = Finset.univ.image (cap i))
    (hNativeSeedPair : Pairwise fun i j => (nativeSeed i).SeparatedBy (nativeSeed j) (guard : ℤ))
    (hNativePair : Pairwise fun i j => (native i).SeparatedBy (native j) (guard : ℤ))
    (hNativeOwn : ∀ i j, j ≠ i → (nativeSeed i).SeparatedBy (native j) (guard : ℤ))
    (hNativeForeign : ∀ i r, r ∈ foreignIndex → (nativeSeed i).SeparatedBy (foreign r) (guard : ℤ))
    (hCapSeedPair : Pairwise fun i j => (capSeed i).SeparatedBy (capSeed j) (guard : ℤ))
    (hCapPair : ∀ i j, i ≠ j → ∀ v w, (cap i v).SeparatedBy (cap j w) (guard : ℤ))
    (hCapOther : ∀ i j, i ≠ j → ∀ v, (capSeed i).SeparatedBy (cap j v) (guard : ℤ))
    (hCapOwn : ∀ i v, v ≠ 3 → (capSeed i).SeparatedBy (cap i v) (guard : ℤ))
    (hCapForeign : ∀ i r, r ∈ foreignIndex → (capSeed i).SeparatedBy (foreign r) (guard : ℤ))
    (hMixed : ∀ i j,
      (nativeSeed i).SeparatedBy (capSeed j) (guard : ℤ) ∧
      (∀ v, (nativeSeed i).SeparatedBy (cap j v) (guard : ℤ)) ∧
      (capSeed j).SeparatedBy (native i) (guard : ℤ) ∧
      (∀ v, (native i).SeparatedBy (cap j v) (guard : ℤ))) :
    ∃ T : κ ⊕ τ → HalfOpenLatticeBox 2,
      (∀ i, HasRegularEndpoints B mesh (T i)) ∧ (∀ i, (windowMix i).IsNestedIn (T i)) ∧
      let start := fun i => (Xmix i).sourceCollarStart height
      let producer := Sum.elim nativeProducer capProducer
    ∃ (q : κ ⊕ τ → Site 2) (y : κ ⊕ τ → ℤ) (level spineY left right : ℤ),
      PrivateWrapper.SelectedPlacement Jmix T Rmix normalMix ownMix start (fun _ => height) B lower upper phase
        N K mesh (frameBound + 4 * (mesh : ℕ) + rodBound) mesh gap margin length q y level spineY ∧
      (∀ i v, v ∈ live mesh (T i) (q i) (y i) → ∀ j,
        (mesh : ℤ) ≤ (primitive mesh (T i) (q i) (y i) v).upper j - (primitive mesh (T i) (q i) (y i) v).lower j) ∧
      RegularCutAt B mesh 0 left ∧ RegularCutAt B mesh 0 right ∧
      PrivateWrapper.leftEdge B margin ≤ left ∧ right ≤ PrivateWrapper.rightEdge B margin ∧
      (mesh : ℤ) ≤ right - left ∧ (∀ i, left ≤ q i 0 ∧ q i 0 + (mesh : ℤ) ≤ right) ∧
      (∀ v, HasRegularEndpoints B mesh (RodPrivateColumns.transverse
        (PrivateWrapper.cell mesh T q y start (fun _ => height) level length left right spineY v))) ∧
      (∀ u ∈ PrivateWrapper.arena mesh T q y start (fun _ => height) level length left right spineY,
        lower ≤ u 0 ∧ u 0 < upper) ∧
      Disjoint (PrivateWrapper.arena mesh T q y start (fun _ => height) level length left right spineY)
        ((Jmix).biUnion fun r => (Rmix r).finsetCells) ∧
      ∀ z, RegionPathConnected LatticeUnitAdjacent
        (A.cells \ {p | liftSite z p ∈ PrivateWrapper.arena mesh T q y start (fun _ => height) level length left right spineY ∪
          Finset.univ.biUnion (fun i => (producer i).cells)}) ∧
        (A.cells \ {p | liftSite z p ∈ PrivateWrapper.arena mesh T q y start (fun _ => height) level length left right spineY ∪
          Finset.univ.biUnion (fun i => (producer i).cells)}).Nonempty := by
  obtain ⟨hPair, hCarrier, hRegistryPair⟩ := mixedProducer_complete_guards foreignIndex foreign native nativeSeed
    capSeed cap (guard : ℤ) hNativeSeedPair hNativePair hNativeOwn hNativeForeign hCapSeedPair hCapPair
    hCapOther hCapOwn hCapForeign hMixed
  have hSeedEq (i : κ ⊕ τ) : producerWindowSeed (Xmix i) (windowMix i) = Sum.elim nativeSeed capSeed i := by
    cases i <;> rfl
  let producer := Sum.elim nativeProducer capProducer
  have hRegistryEq (i : κ ⊕ τ) : (producer i).registry = mixedProducerBoxRegistry native cap i := by
    cases i with
    | inl i => exact hNativeRegistry i
    | inr i => exact hCapRegistry i
  have hReg : ∀ i ∈ (Finset.univ : Finset (κ ⊕ τ)), ∀ Q ∈ (producer i).registry,
      ∃ r ∈ Jmix, Rmix r = Q := by
    intro i _ Q hQ
    rw [hRegistryEq] at hQ
    exact mixedProducerBoxRegistry_registered foreignIndex foreign native cap i Q hQ
  have hProducerPair : ∀ i ∈ (Finset.univ : Finset (κ ⊕ τ)), ∀ j ∈ Finset.univ, i ≠ j →
      ∀ Q ∈ (producer i).registry, ∀ U ∈ (producer j).registry, Q.SeparatedBy U 1 := by
    intro i _ j _ hij Q hQ U hU
    rw [hRegistryEq] at hQ hU
    exact (hRegistryPair i j hij Q hQ U hU).weaken_gap (by exact_mod_cast hGuard)
  refine exists_selectedLiteralProducerOuterGeometry Jmix Rmix normalMix ownMix Xmix windowMix mesh frameBound rodBound
    height N K gap margin length A B lower upper phase hBase hInset hAxis hWindowPositive hFrameBound hN hK
    hLength hMargin hMarginPeriod hGap hSourceNormal hWindowInside hRodWidth hColumnRoom hEscapeRoom hSpineRoom
    ?_ ?_ hMovieRoom hEndRoom hLateral hBackboneRoom Finset.univ producer hReg hProducerPair
  · intro i r hr hne
    rw [hSeedEq]
    exact (hCarrier i r hr hne).weaken_gap hGuardSeed
  · intro i j hij
    rw [hSeedEq, hSeedEq]
    exact (hPair hij).weaken_gap hGuardPair

end

end ContinuousRectangleTilings
