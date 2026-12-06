import Theorems.RectangleTilingsProtectedPalettes

/-!
# Constructing protected cores with literal corrections

Private palette placement is derived from endpoint room.  The result retains
the signed physical moves, their sweep boxes, both endpoint runs, and their
boundary padding.
-/

set_option autoImplicit false
noncomputable section

namespace ContinuousRectangleTilings

open scoped BigOperators Classical

theorem signedCompactPaletteStage_padded {d : ℕ} (B stratum : HalfOpenLatticeBox d)
    (z : Site d) (padding : ℤ) (hB : BoxEndpointsPadded B stratum padding)
    (hLast : BoxEndpointsPadded (B.translate z) stratum padding) (k : ℕ) :
    BoxEndpointsPadded (signedCompactPaletteStage B z k) stratum padding := by
  intro i
  by_cases hi : i.val < k
  · simpa only [signedCompactPaletteStage, HalfOpenLatticeBox.translate, Pi.add_apply,
      if_pos hi] using hLast i
  · simpa only [signedCompactPaletteStage, HalfOpenLatticeBox.translate, Pi.add_apply,
      if_neg hi, zero_add] using hB i

structure ProtectedCoreRelocation (M : ℕ) (B stratum : HalfOpenLatticeBox 4)
    (center : Site 4) (extent pitch clearance padding : ℤ)
    (cuts : Finset (Fin 4)) (slot : ℕ) where
  shift : Site 4
  fixed : ∀ i ∈ cuts, shift i = 0
  period : ∀ i, (M : ℤ) ∣ shift i
  nested : (B.translate shift).IsNestedIn stratum
  palette : ProtectedCorePalette (B.translate shift) center extent pitch clearance cuts slot
  padded : BoxEndpointsPadded (B.translate shift) stratum padding
  move : Fin 4 → SignedCompactMove 4
  axis : ∀ i, (move i).axis = i
  distance : ∀ i, (move i).distance = (shift i).natAbs
  source : ∀ i, (move i).source = signedCompactPaletteStage B shift i.val
  target : ∀ i, (move i).target = signedCompactPaletteStage B shift (i.val + 1)
  sweep : ∀ i, (move i).hull.IsNestedIn stratum
  correction_nested : ∀ i upper, ((move i).endpointRun upper).IsNestedIn stratum
  correction_padded : ∀ i upper, BoxEndpointsPadded ((move i).endpointRun upper) stratum padding

theorem ProtectedCoreRelocation.exact_owner_vector {M nearFactor gap : ℕ}
    {B stratum : HalfOpenLatticeBox 4} {center : Site 4} {extent pitch clearance padding : ℤ}
    {cuts : Finset (Fin 4)} {slot : ℕ}
    (T : ProtectedCoreRelocation M B stratum center extent pitch clearance padding cuts slot)
    (F : RegulatedFaceFamily 4 nearFactor gap) (x : FreeBinaryShift 4) (P : Finset (Box 4))
    (hB : B.IsNestedIn stratum) (H : HalfOpenLatticeBox 4) :
    actualCarrierVector F x P (runGeometryCells (B.translate T.shift)) H +
      (∑ i : Fin 4, (T.move i).correction F x P H) =
        actualCarrierVector F x P (runGeometryCells B) H :=
  signedCompactPaletteChain_exact_owner_vector F x P B stratum T.shift hB T.nested
    T.move T.source T.target H

theorem ProtectedCoreRelocation.tiling {M : ℕ} {P : Finset (Box 4)}
    {B stratum : HalfOpenLatticeBox 4} {center : Site 4} {extent pitch clearance padding : ℤ}
    {cuts : Finset (Fin 4)} {slot : ℕ}
    (T : ProtectedCoreRelocation M B stratum center extent pitch clearance padding cuts slot)
    (h : FiniteRegionTiling P (runGeometryCells B)) :
    FiniteRegionTiling P (runGeometryCells (B.translate T.shift)) :=
  signedCompactPalettePlacement_tiling B T.shift h

theorem ProtectedCoreRelocation.cut_endpoints {M : ℕ}
    {B stratum : HalfOpenLatticeBox 4} {center : Site 4} {extent pitch clearance padding : ℤ}
    {cuts : Finset (Fin 4)} {slot : ℕ}
    (T : ProtectedCoreRelocation M B stratum center extent pitch clearance padding cuts slot)
    (i : Fin 4) (hi : i ∈ cuts) :
    (B.translate T.shift).lower i = B.lower i ∧ (B.translate T.shift).upper i = B.upper i := by
  simp only [HalfOpenLatticeBox.translate, Pi.add_apply, T.fixed i hi, zero_add, and_self]

theorem exists_protectedCoreRelocation (M : ℕ) (hM : 0 < M)
    (B stratum : HalfOpenLatticeBox 4) (center : Site 4) (cuts : Finset (Fin 4))
    (extent pitch clearance padding : ℤ) (slot : ℕ) (side : Fin 4 → Bool)
    (hB : B.IsNestedIn stratum) (hPad : BoxEndpointsPadded B stratum padding) (hp : 0 ≤ padding)
    (hTube : ∀ i ∈ cuts, center i - extent ≤ B.lower i ∧ B.upper i ≤ center i + extent)
    (hWidth : ∀ i ∉ cuts, B.upper i - B.lower i + (M : ℤ) + padding ≤ pitch)
    (hLower : ∀ i ∉ cuts, stratum.lower i + padding ≤
      protectedLaneLower (center i) pitch clearance slot (side i))
    (hUpper : ∀ i ∉ cuts,
      protectedLaneLower (center i) pitch clearance slot (side i) + pitch ≤ stratum.upper i) :
    Nonempty (ProtectedCoreRelocation M B stratum center extent pitch clearance padding cuts slot) := by
  let origin : Site 4 := fun i => protectedLaneLower (center i) pitch clearance slot (side i)
  obtain ⟨z, hfixed, hperiod, hnested, hfree, move, hmove, hsweep⟩ :=
    exists_signedCompactPalettePlacement M hM B stratum cuts hB origin pitch padding 0 hp
      hWidth (by simpa using hLower) (by simpa using hUpper)
  have hLane (i : Fin 4) (hi : i ∉ cuts) :
      origin i ≤ (B.translate z).lower i ∧ (B.translate z).upper i + padding ≤ origin i + pitch := by
    simpa only [Nat.cast_zero, zero_mul, add_zero, zero_add, one_mul] using (hfree i hi).2
  have hPadded : BoxEndpointsPadded (B.translate z) stratum padding := by
    intro i
    by_cases hi : i ∈ cuts
    · simpa only [HalfOpenLatticeBox.translate, Pi.add_apply, hfixed i hi, zero_add] using hPad i
    · have hl := hLower i hi
      have hu := hUpper i hi
      have hw := (hnested i).2.1
      have hf := hLane i hi
      change stratum.lower i + padding ≤ origin i at hl
      change origin i + pitch ≤ stratum.upper i at hu
      exact ⟨⟨Or.inr (by omega), Or.inr (by omega)⟩,
        ⟨Or.inr (by omega), Or.inr (by omega)⟩⟩
  have hPalette : ProtectedCorePalette (B.translate z) center extent pitch clearance cuts slot := by
    refine ⟨side, ?_, ?_⟩
    · intro i hi
      simpa only [HalfOpenLatticeBox.translate, Pi.add_apply, hfixed i hi, zero_add] using hTube i hi
    · intro i hi
      have hf := hLane i hi
      change origin i ≤ (B.translate z).lower i ∧ (B.translate z).upper i ≤ origin i + pitch
      exact ⟨hf.1, by omega⟩
  refine ⟨⟨z, hfixed, hperiod, hnested, hPalette, hPadded,
    move, fun i => (hmove i).1, fun i => (hmove i).2.1,
    fun i => (hmove i).2.2.1, fun i => (hmove i).2.2.2,
    fun i => (hsweep i).1, fun i => (hsweep i).2, ?_⟩⟩
  intro i upper
  have hs : BoxEndpointsPadded (move i).source stratum padding := by
    rw [(hmove i).2.2.1]
    exact signedCompactPaletteStage_padded B stratum z padding hPad hPadded i.val
  have ht : BoxEndpointsPadded (move i).target stratum padding := by
    rw [(hmove i).2.2.2]
    exact signedCompactPaletteStage_padded B stratum z padding hPad hPadded (i.val + 1)
  exact (move i).endpointRun_padded stratum padding hs ht upper

end ContinuousRectangleTilings
