import Theorems.RectangleTilingsOpenCornerPatchAttachment
import Theorems.RectangleTilingsPatchChargeOutlet

/-! Positive charge transfer from an actual reflected native F/G chart. -/

set_option autoImplicit false
set_option maxHeartbeats 1600000
noncomputable section

namespace ContinuousRectangleTilings

def ExteriorFatChart.weakenFat {g h : ℤ} {U : Finset (Site 3)} (A : ExteriorFatChart g U)
    (hg : h ≤ g) : ExteriorFatChart h U :=
  ⟨A.count, A.cell, A.root, A.cover, A.disjoint, fun v j => hg.trans (A.width v j),
    fun v => Relation.ReflTransGen.mono (fun _ _ ⟨j, hcut, hw⟩ =>
      ⟨j, hcut, fun k hk => hg.trans (hw k hk)⟩) (A.connected v)⟩

/-- A single literal exterior patch, including one or both narrow exit
stubs, admits a positive outlet at its free far face. The local aperture
and packet sizes have no dependence on the number of exterior patches. -/
theorem TwoAxisCondition.exists_positiveLocalOpenCornerOutlet {P : Finset (Box 3)}
    (hP : TwoAxisCondition P) :
    ∃ D : ℕ, 0 < D ∧ ∀ (M : ℕ+) (_hM : ∀ R ∈ P, ∀ j, (R j : ℕ) ∣ (M : ℕ)),
      D ≤ (M : ℕ) → ∃ a K gap cellFat patchFat : ℕ, 0 < patchFat ∧
      ∀ (mode : OpenCornerExteriorMode) (origin : Site 3) (s : Fin 3 → Bool) (f L : Fin 3 → ℕ)
        (T : ℕ) (lo hi : Site 3) (S : Finset (Fin 3)) (q : Fin 3 → Fin 3 → ℕ) (phase : Site 3),
      patchFat ≤ T →
      (∀ j, lo j = 0 ∨ lo j + (patchFat : ℤ) ≤ 0) →
      (∀ j, patchFat ≤ f j) → (∀ j, f j + patchFat ≤ L j) →
      (∀ j, (openCornerReach f L j : ℤ) + (patchFat : ℤ) ≤ hi j) →
      (∀ i ∈ S, mode.hasExit i) →
      (∀ i ∈ S, ∀ j ≠ i, (patchFat : ℤ) ≤ (q i j : ℤ) ∧
        (q i j : ℤ) + 3 * (T : ℤ) + (patchFat : ℤ) ≤ (f j : ℤ)) →
      (∀ i ∈ S, ∀ j ≠ i, (T : ℤ) ∣ (q i j : ℤ) - phase j) →
      ∀ (B : HalfOpenLatticeBox 3),
        let E := openCornerBox origin s lo hi
        let U := E.finsetCells \ (mode.nativeObstacle origin s f L ∪
          S.biUnion (fun i => (localExitBox origin s f L hi i (q i) T 0).finsetCells))
        Disjoint U B.finsetCells →
        (∀ j, (patchFat : ℤ) ≤ B.upper j - B.lower j) →
        (if s 2 then E.lower 2 = B.upper 2 else E.upper 2 = B.lower 2) →
        (∀ j ≠ (2 : Fin 3), (((10 * 10) ^ 3 * patchFat : ℕ) : ℤ) <
          min (E.upper j) (B.upper j) - max (E.lower j) (B.lower j)) →
        ∃ (A : ExteriorFatChart cellFat U) (v : Fin A.count)
          (W : OrientedFatFaceFrame (A.withReceiver B) (a * M + gap) none (some v))
          (packet : DirectedFacePacket (K := K) P (W.trim (a * M) gap le_rfl) (finiteRegionCharge P U) gap),
          A.count ≤ (10 * 10) ^ 3 ∧
          FiniteRegionTiling P (U \ packet.region) ∧ FiniteRegionTiling P packet.region ∧
          finiteRegionCharge P (B.finsetCells ∩ packet.region) = -finiteRegionCharge P U := by
  obtain ⟨D, hD, fill⟩ := hP.exists_filledFatChart_chargeOutlet
  refine ⟨D, hD, fun M hM hDM => ?_⟩
  obtain ⟨a, K, gap, cellFat, _, fill⟩ := fill M hM hDM ((10 * 10) ^ 3)
  let depth := a * M + gap
  let span := 2 * gap + K * (a * M + M + gap)
  let patchFat := cellFat + 2 * depth + span + 1
  have hG : (cellFat : ℤ) ≤ patchFat := by dsimp [patchFat]; omega
  have hDep : (depth : ℤ) ≤ patchFat := by dsimp [patchFat]; omega
  have hSpan : (span : ℤ) ≤ (patchFat : ℤ) - 2 * (depth : ℤ) := by
    dsimp only [patchFat]
    push_cast
    omega
  refine ⟨a, K, gap, cellFat, patchFat, by dsimp [patchFat]; omega, ?_⟩
  intro mode origin s f L T lo hi S q phase hT hLo hf hL hHi hAxis hOffset hPhase B E U hD hB hMeet hWindow
  obtain ⟨A, hN, v, hContact⟩ := exists_attachedLocalOpenCornerExitExterior_fatChart mode origin s f L
    T patchFat lo hi S q phase (by dsimp [patchFat]; omega) hT hLo hf hL hHi hAxis hOffset hPhase B hMeet hWindow
  let Y := A.weakenFat hG
  have hc : FatRectangularFaceAdjacent patchFat (Y.withReceiver B none)
      (Y.withReceiver B (some v)) := hContact
  obtain ⟨W, hW⟩ := exists_orientedFatFaceFrame_of_contact (Y.withReceiver B) depth patchFat hc
    (fun j => ⟨hDep.trans (hB j), hDep.trans (A.width v j)⟩)
  have hw : ∀ j ≠ W.frame.axis,
      2 * (gap : ℤ) + ((K * (a * M + M + gap) : ℕ) : ℤ) ≤
      W.frame.box.upper j - W.frame.box.lower j := by
    intro j hj
    simpa only [span, Nat.cast_add, Nat.cast_mul, Nat.cast_ofNat] using hSpan.trans (hW j hj)
  obtain ⟨packet, hPatch, hPacket, hCharge⟩ := fill Y hN B hD
    (fun j => hG.trans (hB j)) v W hw
  exact ⟨Y, v, W, packet, hN, hPatch, hPacket, hCharge⟩

end ContinuousRectangleTilings
