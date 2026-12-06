import Theorems.RectangleTilingsNativeCapRawAllocation
import Theorems.RectangleTilingsNativeProducerGuards
import Theorems.RectangleTilingsRegisteredRibSliceExterior

/-! The actual selected first native producers supply the cap enclosure
geometry. Cap-contact pairs really share a normal lattice layer, so
their original physical separation projects to the lateral plane. -/

set_option autoImplicit false
set_option maxHeartbeats 950000
noncomputable section

namespace ContinuousRectangleTilings

open TerminalEscapes SparseDetours

def nativeCapContacts {κ : Type} [Fintype κ] (physical : κ → HalfOpenLatticeBox 3)
    (ambient : HalfOpenLatticeBox 3) (side : Bool) : Finset κ := by
  classical
  exact Finset.univ.filter fun i => if side then (physical i).upper 0 = ambient.upper 0
    else (physical i).lower 0 = ambient.lower 0

theorem nativeCapContacts_common_layer {κ : Type} [Fintype κ]
    (physical : κ → HalfOpenLatticeBox 3) (ambient : HalfOpenLatticeBox 3) (side : Bool)
    (i : κ) (hi : i ∈ nativeCapContacts physical ambient side)
    (hPos : (physical i).lower 0 < (physical i).upper 0) :
    (physical i).lower 0 ≤ (if side then ambient.upper 0 - 1 else ambient.lower 0) ∧
      (if side then ambient.upper 0 - 1 else ambient.lower 0) < (physical i).upper 0 := by
  classical
  simp only [nativeCapContacts, Finset.mem_filter, Finset.mem_univ, true_and] at hi
  cases side <;> simp only [Bool.false_eq_true, if_false, if_true] at hi ⊢ <;> omega

theorem PrivateWrapper.SelectedPlacement.native_hull_nested {κ ι : Type} [Fintype κ]
    {J : Finset ι} {T : κ → HalfOpenLatticeBox 2} {R : ι → HalfOpenLatticeBox 3}
    {normal : ι → Fin 3} {own : κ → ι} {start : κ → ℤ} {height : κ → ℕ}
    {B : HalfOpenLatticeBox 2} {lower upper phase : ℤ} {N K M width a gap margin length : ℕ}
    {q : κ → Site 2} {y : κ → ℤ} {level spineY : ℤ}
    (S : PrivateWrapper.SelectedPlacement J T R normal own start height B lower upper phase
      N K M width a gap margin length q y level spineY) (ha : 0 < a) (i : κ) :
    (hull a (T i) (q i) (y i)).IsNestedIn B := by
  apply hull_nested a (T i) B (q i) (y i) ha (S.sourceInside i)
  · intro j
    have hh := S.native.columns i (Finset.mem_univ _) j
    omega
  · exact S.native.escape.inside i (Finset.mem_univ _) 1 1

section Selected

variable {κ ι : Type} [Fintype κ]
  {mesh : ℕ+} {bound capDepth normalPeriod : ℕ} {ambient : HalfOpenLatticeBox 3}
  {physical room : κ → HalfOpenLatticeBox 3} {lo hi phase : ℤ}
  (G : RawWholeFingerGeometry mesh bound capDepth ambient physical room lo hi phase normalPeriod)
  {J : Finset ι} {R : ι → HalfOpenLatticeBox 3} {normal : ι → Fin 3} {own : κ → ι}
  {N K gap margin length : ℕ} {q : κ → Site 2} {y : κ → ℤ} {level spineY : ℤ}
  (S : PrivateWrapper.SelectedPlacement J (nativeRoomBase room) R normal own
    (nativeRoomStart room) (nativeRoomHeight room) (RodPrivateColumns.transverse ambient) lo hi phase
    N K mesh (wholeFingerWidth bound mesh capDepth) mesh gap margin length q y level spineY)

include G S

theorem RawWholeFingerGeometry.physical_nested_native_hull (i : κ) :
    (RodPrivateColumns.transverse (physical i)).IsNestedIn
      (hull mesh (nativeRoomBase room i) (q i) (y i)) := by
  intro j
  have hp := G.contains i j.succ
  have ht := (S.sourceInside i j).2.1
  fin_cases j <;> dsimp [RodPrivateColumns.transverse, hull, nativeRoomBase] at hp ht ⊢ <;> omega

theorem RawWholeFingerGeometry.exists_selectedCapLateEnclosures
    (capSide : Bool) (coarse side guard : ℕ) (clear : ℤ)
    (hCoarse : 0 < coarse) (hDiv : (mesh : ℕ) ∣ coarse)
    (hSide : 2 * (side + guard) ≤ coarse) (hClear : 0 ≤ clear) :
    let active := nativeCapContacts physical ambient capSide
    let B := RodPrivateColumns.transverse ambient
    let H := fun i => hull mesh (nativeRoomBase room i) (q i) (y i)
    let expansion := 3 * (wholeFingerExpansion mesh capDepth : ℤ) +
      RodTerminalEscapes.radius N K mesh (wholeFingerWidth bound mesh capDepth) mesh gap margin
    (∀ j, (coarse : ℤ) ≤ B.upper j - B.lower j) →
    (∀ j, (bound : ℤ) + 2 * expansion < B.upper j - B.lower j) →
    (∀ i ∈ active, (physical i).lower 0 < (physical i).upper 0) →
    (∀ i ∈ active, ∀ j : Fin 2, (physical i).upper j.succ - (physical i).lower j.succ ≤ (bound : ℤ)) →
    (∀ i ∈ active, ∀ j : Fin 2, (physical i).lower j.succ = B.lower j ∨
      (coarse : ℤ) + expansion ≤ (physical i).lower j.succ - B.lower j) →
    (∀ i ∈ active, ∀ j : Fin 2, (physical i).upper j.succ = B.upper j ∨
      (coarse : ℤ) + expansion ≤ B.upper j - (physical i).upper j.succ) →
    ((active : Set κ).Pairwise fun i k => (physical i).SeparatedBy (physical k)
      (2 * expansion + 6 * (coarse : ℤ) + clear)) →
    ∃ (E : κ → HalfOpenLatticeBox 2) (levels : Fin 2 → Finset ℤ),
      (∀ i ∈ active, (H i).IsNestedIn (E i) ∧ (E i).IsNestedIn B) ∧
      (∀ i ∈ active, HasRegularEndpoints B mesh (E i) ∧ HasRegularEndpoints B coarse (E i)) ∧
      (∀ i ∈ active, ∀ j, (H i).upper j - (H i).lower j + 2 * ((side + guard : ℕ) : ℤ) ≤ (E i).upper j - (E i).lower j) ∧
      (∀ j, (levels j).card ≤ 2 * active.card + 2 ∧ B.lower j ∈ levels j ∧ B.upper j ∈ levels j) ∧
      (∀ i ∈ active, ∀ j, (E i).lower j ∈ levels j ∧ (E i).upper j ∈ levels j) ∧
      (∀ j x z, x ∈ levels j → z ∈ levels j → x < z → (coarse : ℤ) ≤ z - x) ∧
      (∀ i ∈ active, ∀ j, (E i).upper j - (H i).upper j ≤ 3 * (coarse : ℤ) ∧
        (H i).lower j - (E i).lower j ≤ 3 * (coarse : ℤ)) ∧
      ((active : Set κ).Pairwise fun i k => (E i).SeparatedBy (E k) clear) ∧
      (∀ i ∈ active, ∀ (W : HalfOpenLatticeBox 2) (g : ℤ),
        (H i).SeparatedBy W (3 * (coarse : ℤ) + g) → (E i).SeparatedBy W g) ∧
      ∃ corner : κ → Fin 2 → Bool, ∀ i ∈ active, ∀ j,
        if corner i j then (E i).lower j + ((side + guard : ℕ) : ℤ) ≤ (H i).lower j
        else (H i).upper j + ((side + guard : ℕ) : ℤ) ≤ (E i).upper j := by
  classical
  intro active B H expansion hB hRoom hPos hBound hLower hUpper hPair
  have he : 0 ≤ expansion := by
    dsimp [expansion]
    rw [← S.radiusNat_cast]
    positivity
  have hProjectedPair : (active : Set κ).Pairwise fun i k =>
      (RodPrivateColumns.transverse (physical i)).SeparatedBy (RodPrivateColumns.transverse (physical k))
        (2 * expansion + 6 * (coarse : ℤ) + clear) := by
    intro i hiI k hkI hik
    exact projected_separation_of_common_normal (physical i) (physical k) _
      (if capSide then ambient.upper 0 - 1 else ambient.lower 0) (by positivity)
      (nativeCapContacts_common_layer physical ambient capSide i hiI (hPos i hiI))
      (nativeCapContacts_common_layer physical ambient capSide k hkI (hPos k hkI)) (hPair hiI hkI hik)
  have hExpand (i : κ) (_hiI : i ∈ active) (j : Fin 2) :
      (RodPrivateColumns.transverse (physical i)).lower j - (H i).lower j ≤ expansion ∧
        (H i).upper j - (RodPrivateColumns.transverse (physical i)).upper j ≤ expansion := by
    have he := G.nativeProducer_physical_expansion S i j.succ
    exact ⟨he.2, he.1⟩
  exact exists_capLateEnclosures_of_raw_expansion mesh coarse side guard mesh.pos hCoarse hDiv hSide
    B active active (fun i => RodPrivateColumns.transverse (physical i)) H (fun _ h => h) bound expansion clear
    hB (fun i _ => S.native_hull_nested mesh.pos i) (fun i _ => G.physical_nested_native_hull S i)
    hExpand hBound hRoom hLower hUpper hProjectedPair

end Selected

end ContinuousRectangleTilings
