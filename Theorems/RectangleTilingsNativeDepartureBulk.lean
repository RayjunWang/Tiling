import Theorems.RectangleTilingsNativeDepartureInventories

/-! Positive late comb bulk around the actual unchanged native outlet packets. -/

set_option autoImplicit false
set_option maxHeartbeats 4000000
noncomputable section

namespace ContinuousRectangleTilings

theorem TwoAxisCondition.exists_nativeDepartureBulk_fill_three
    {P : Finset (Box 3)} (hP : TwoAxisCondition P) :
    ∃ D : ℕ, 0 < D ∧ ∀ (M : ℕ+) (_hM : ∀ R ∈ P, ∀ j, (R j : ℕ) ∣ (M : ℕ)),
      D ≤ (M : ℕ) → ∃ minimum : ℕ, 0 < minimum ∧
      ∀ a N K : ℕ, minimum ≤ a → ∃ fat clear : ℕ, 0 < fat ∧ 0 < clear ∧
      ∀ (mesh : ℕ+) (packetGap : ℕ), fat ≤ mesh → clear ≤ packetGap →
      ∀ {κ ι : Type} [Fintype κ] {ambient : HalfOpenLatticeBox 3}
        {physical room : κ → HalfOpenLatticeBox 3} {bound capDepth normalPeriod : ℕ} {lo hi phase : ℤ}
        (G : RawWholeFingerGeometry mesh bound capDepth ambient physical room lo hi phase normalPeriod)
        {J : Finset ι} {R : ι → HalfOpenLatticeBox 3} {normal : ι → Fin 3} {own : κ → ι}
        {rodCount gap margin length : ℕ} {q : κ → Site 2} {y : κ → ℤ} {level spineY : ℤ}
        (S : PrivateWrapper.SelectedPlacement J (nativeRoomBase room) R normal own
          (nativeRoomStart room) (nativeRoomHeight room) (RodPrivateColumns.transverse ambient) lo hi phase
          N rodCount mesh (wholeFingerWidth bound mesh capDepth) mesh gap margin length q y level spineY)
        (X : ∀ i, ExteriorReceiver P M a K packetGap (wholeNativeEnclosure mesh room q y i)),
      (mesh : ℕ) ≤ length → (mesh : ℕ) ≤ gap →
      (∀ i, (X i).axis = 0) →
      (∀ i, (X i).reflected = decide (level + (length : ℤ) ≤ nativeRoomStart room i)) →
      (∀ i, (X i).height ≤ gap) →
      (∀ i j, q i j ≤ (X i).frame.frame.box.lower j.succ ∧
        (X i).frame.frame.box.upper j.succ ≤ q i j + (mesh : ℤ)) →
      let remainder := PrivateWrapper.arena mesh (nativeRoomBase room) q y (nativeRoomStart room)
        (nativeRoomHeight room) level length (PrivateWrapper.leftEdge (RodPrivateColumns.transverse ambient) margin)
        (PrivateWrapper.rightEdge (RodPrivateColumns.transverse ambient) margin) spineY \
          Finset.univ.biUnion (PrivateWrapper.localArena mesh (nativeRoomBase room) q y
            (nativeRoomStart room) (nativeRoomHeight room))
      finiteRegionCharge P (remainder \ Finset.univ.biUnion (fun i => (X i).output)) = 0 →
      FiniteRegionTiling P (remainder \ Finset.univ.biUnion (fun i => (X i).output)) := by
  classical
  obtain ⟨D, hD, fill⟩ := hP.exists_positiveMarkedFaceHoleFamilies_three
  refine ⟨D, hD, fun M hM hDM => ?_⟩
  obtain ⟨minimum, hMin, fill⟩ := fill M hM hDM
  refine ⟨minimum, hMin, fun a N K ha => ?_⟩
  obtain ⟨fat, clear, hFat, hClear, fill⟩ := fill (2 * N + 1) K (2 * (a * M))
  refine ⟨fat, clear, hFat, hClear, ?_⟩
  intro mesh packetGap hMesh hPacketGap κ ι inst ambient physical room bound capDepth normalPeriod lo hi phase
    G J R normal own rodCount gap margin length q y level spineY S X hLength hGap hAxis hReflected hHeight hFrame
    remainder hZero
  have haPos : 0 < a := hMin.trans_le ha
  obtain ⟨A₀, mark, hInjective, hCount, hCell⟩ :=
    S.exists_remainderChart (fun i j => (G.inside i j.succ).2.1) hLength hGap
  let A := A₀.lowerFat fat (Int.ofNat_le.mpr hMesh)
  have hCells (i : κ) : A.cell (mark i) = nativeDepartureColumn mesh room q level length i := hCell i
  choose H hLiteral hNested hWidths hHoleClear hSeparated using fun i =>
    G.outlet_inventory_in_remainderChart S A (Int.natCast_pos.mpr hFat) i (mark i) (hCells i)
      (X i) haPos (hAxis i) (hReflected i) (hHeight i) hPacketGap (hFrame i)
  have hExact : (Finset.univ.biUnion fun i => Finset.univ.biUnion fun p => (H i p).finsetCells) =
      Finset.univ.biUnion (fun i => (X i).output) :=
    Finset.biUnion_congr rfl (fun i _ => hLiteral i)
  have hFill := fill A mark (fun i => (X i).packet.count) H hInjective hCount
    (fun i => (X i).packet.count_le) hNested
    (fun i p j => ⟨(Int.ofNat_le.mpr ha).trans (hWidths i p j).1,
      by simpa only [Nat.cast_mul] using (hWidths i p j).2⟩) hHoleClear hSeparated
  rw [hExact] at hFill
  exact hFill hZero

end ContinuousRectangleTilings
