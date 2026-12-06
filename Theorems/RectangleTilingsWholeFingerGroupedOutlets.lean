import Theorems.RectangleTilingsWholeFingerPositiveOutlets
import Theorems.RectangleTilingsFinitePhysicalWindowOutlet
import Theorems.RectangleTilingsWholeFingerGroupedClearance

/-! A whole native branch can carry a fixed finite old receiver inventory.
This keeps a cap's early fragment gap separate from later global source
counts: all old fragments belong to one source cell and one branch. -/

set_option autoImplicit false
set_option maxHeartbeats 6200000
noncomputable section

namespace ContinuousRectangleTilings

open SparseDetours TerminalEscapes

theorem TwoAxisCondition.exists_wholeFingerGroupedOutlets_three
    {P : Finset (Box 3)} (hP : TwoAxisCondition P) :
    ∃ D : ℕ, 0 < D ∧ ∀ (M : ℕ+) (_hM : ∀ R ∈ P, ∀ j, (R j : ℕ) ∣ (M : ℕ)),
      D ≤ (M : ℕ) → ∃ minimum : ℕ, 0 < minimum ∧
      ∀ a : ℕ, minimum ≤ a → Nat.ModEq (M : ℕ) a 1 →
      ∀ oldCount oldBound : ℕ, ∃ K fat clear : ℕ, 0 < fat ∧ 0 < clear ∧
      ∀ (packetGap packetHeight : ℕ) (mesh : ℕ+),
      clear ≤ packetGap → a * M + packetGap ≤ packetHeight → fat ≤ mesh → clear ≤ mesh →
      a * M + packetGap ≤ mesh →
      2 * (a * M + packetGap) + 2 * packetGap + K * (a * M + M + packetGap) ≤ mesh →
      ∀ {κ ι : Type} [Fintype κ] {ambient : HalfOpenLatticeBox 3}
        {physical room : κ → HalfOpenLatticeBox 3} {roomBound capDepth normalPeriod : ℕ} {lo hi phase : ℤ}
        (G : RawWholeFingerGeometry mesh roomBound capDepth ambient physical room lo hi phase normalPeriod)
        {J : Finset ι} {R : ι → HalfOpenLatticeBox 3} {normal : ι → Fin 3} {own : κ → ι}
        {N rodCount gap margin length : ℕ} {q : κ → Site 2} {y : κ → ℤ} {level spineY : ℤ}
        (S : PrivateWrapper.SelectedPlacement J (nativeRoomBase room) R normal own
          (nativeRoomStart room) (nativeRoomHeight room) (RodPrivateColumns.transverse ambient) lo hi phase
          N rodCount mesh (wholeFingerWidth roomBound mesh capDepth) mesh gap margin length q y level spineY),
      (mesh : ℕ) ≤ gap → ambient.lower 0 ≤ lo → hi ≤ ambient.upper 0 →
      ∀ (oldN : κ → ℕ) (old : ∀ i, Fin (oldN i) → HalfOpenLatticeBox 3),
      (∀ i, oldN i ≤ oldCount) →
      (∀ i p, (old i p).IsNestedIn (physical i)) →
      (∀ i p j, (physical i).lower j = ambient.lower j → (old i p).lower j = (physical i).lower j) →
      (∀ i p j, (physical i).upper j = ambient.upper j → (old i p).upper j = (physical i).upper j) →
      (∀ i p j, (minimum : ℤ) ≤ (old i p).upper j - (old i p).lower j ∧
        (old i p).upper j - (old i p).lower j ≤ (oldBound : ℤ)) →
      (∀ i, Pairwise fun p q => (old i p).SeparatedBy (old i q) (clear : ℤ)) →
      ∀ (i : κ) (reflected : Bool),
      ∃ X : ExteriorReceiver P M a K packetGap (wholeNativeEnclosure mesh room q y i),
        X.source = tailPrismBox (nativeRoomStart room i) (nativeRoomHeight room i) (square mesh (q i)) ∧
        X.axis = 0 ∧ X.reflected = reflected ∧ X.height = packetHeight ∧
        (∀ j : Fin 2, q i j ≤ X.frame.frame.box.lower j.succ ∧
          X.frame.frame.box.upper j.succ ≤ q i j + (mesh : ℤ)) ∧
        FiniteRegionTiling P ((PrivateWrapper.localArena mesh (nativeRoomBase room) q y
          (nativeRoomStart room) (nativeRoomHeight room) i \ Finset.univ.biUnion (fun p => (old i p).finsetCells)) ∪ X.output) ∧
        finiteRegionCharge P X.output = -finiteRegionCharge P
          (PrivateWrapper.localArena mesh (nativeRoomBase room) q y (nativeRoomStart room)
            (nativeRoomHeight room) i \ Finset.univ.biUnion (fun p => (old i p).finsetCells)) := by
  classical
  obtain ⟨D, hD, init⟩ := hP.exists_positiveFinitePhysicalWindowOutlet_three
  refine ⟨D, hD, fun M hM hDM => ?_⟩
  obtain ⟨minimum, hMinimum, init⟩ := init M hM hDM
  refine ⟨minimum, hMinimum, fun a ha haM oldCount oldBound => ?_⟩
  obtain ⟨K, fat, clear, hFat, hClear, init⟩ := init a ha haM 7 oldCount oldBound
  refine ⟨K, fat, clear, hFat, hClear, ?_⟩
  intro packetGap packetHeight mesh hPacketGap hPacketHeight hFatMesh hClearMesh hDepthMesh hWidthMesh
    κ ι _ ambient physical room roomBound capDepth normalPeriod lo hi phase G J R normal own
    N rodCount gap margin length q y level spineY S hGap hLo hHi oldN old hCount hOldNest
    hOldLower hOldUpper hOldWidth hOldSep i reflected
  obtain ⟨A₀, src, dst, hA, hSrc, hDst, hNe⟩ := G.exists_nativeChart S hGap i
  let U := PrivateWrapper.localArena mesh (nativeRoomBase room) q y (nativeRoomStart room) (nativeRoomHeight room) i
  let E := wholeNativeEnclosure mesh room q y i
  let A := A₀.lowerFat fat (Int.ofNat_le.mpr hFatMesh)
  have hUInside : U ⊆ ambient.finsetCells :=
    (PrivateWrapper.local_subset_arena mesh (nativeRoomBase room) q y (nativeRoomStart room)
      (nativeRoomHeight room) level length (PrivateWrapper.leftEdge (RodPrivateColumns.transverse ambient) margin)
      (PrivateWrapper.rightEdge (RodPrivateColumns.transverse ambient) margin) spineY
      (fun i j => (G.inside i j.succ).2.1) S.sourceX i).trans (G.selected_arena_inside S hLo hHi)
  have hUE : U ⊆ E.finsetCells := by
    intro u hu
    obtain ⟨hl, hh, hp⟩ := (mem_tailPrismCells _ _ _ u).mp hu
    change u ∈ (tailPrismBox (nativeRoomStart room i) (nativeRoomHeight room i)
      (hull mesh (nativeRoomBase room i) (q i) (y i))).finsetCells
    rw [← tailPrismCells_box]
    exact (mem_tailPrismCells _ _ _ u).mpr ⟨hl, hh, hull_contains mesh (nativeRoomBase room i) (q i) (y i) hp⟩
  have hPos (j : Fin 3) : (A.cell dst).lower j < (A.cell dst).upper j := by
    have hw := A.width dst j
    have hf := Int.natCast_pos.mpr hFat
    omega
  have hTargetIn : (A.cell dst).IsNestedIn E := by
    have hb := HalfOpenLatticeBox.endpoint_bounds_of_finset_subset hPos ((A.cell_subset dst).trans hUE)
    exact fun j => ⟨(hb j).1, (hPos j).le, (hb j).2⟩
  have hNest (p : Fin (oldN i)) : (old i p).IsNestedIn (A.cell src) := by
    change (old i p).IsNestedIn (A₀.cell src)
    rw [hSrc]
    exact fun j => ⟨(G.contains i j).1.trans (hOldNest i p j).1,
      (hOldNest i p j).2.1, (hOldNest i p j).2.2.trans (G.contains i j).2.2⟩
  have hOldClear (p : Fin (oldN i)) : A.HoleClear clear src (old i p) :=
    G.subholeClear_in_markedChart A (Int.natCast_pos.mpr hFat) hUInside i src hSrc
      (old i p) (hOldNest i p) (hOldLower i p) (hOldUpper i p) clear hClearMesh
  have hFace : if reflected then (A.cell dst).lower 0 = E.lower 0 else (A.cell dst).upper 0 = E.upper 0 := by
    change if reflected then (A₀.cell dst).lower 0 = E.lower 0 else (A₀.cell dst).upper 0 = E.upper 0
    rw [hDst]
    cases reflected <;> rfl
  have hDepth : ((a * M + packetGap : ℕ) : ℤ) ≤ (A.cell dst).upper 0 - (A.cell dst).lower 0 := by
    change _ ≤ (A₀.cell dst).upper 0 - (A₀.cell dst).lower 0
    rw [hDst]
    change _ ≤ nativeRoomStart room i + (nativeRoomHeight room i : ℤ) - nativeRoomStart room i
    rw [G.source_height_cast]
    have hm := Int.ofNat_le.mpr hDepthMesh
    have hf := G.fat i 0
    omega
  have hWidth (j : Fin 3) (hj : j ≠ 0) :
      2 * ((a * M + packetGap : ℕ) : ℤ) + 2 * (packetGap : ℤ) +
        ((K * (a * M + M + packetGap) : ℕ) : ℤ) ≤ (A.cell dst).upper j - (A.cell dst).lower j := by
    change _ ≤ (A₀.cell dst).upper j - (A₀.cell dst).lower j
    rw [hDst]
    have hm := Int.ofNat_le.mpr hWidthMesh
    push_cast at hm
    fin_cases j
    · exact (hj rfl).elim
    · change _ ≤ q i 0 + (mesh : ℤ) - q i 0
      omega
    · change _ ≤ q i 1 + (mesh : ℤ) - q i 1
      omega
  obtain ⟨X, hSource, hAxis, hReflected, hHeight, hFrame, hPositive, hCharge⟩ :=
    init packetGap packetHeight hPacketGap hPacketHeight E A src dst (oldN i) (old i) (A.cell dst) 0 reflected
      hNe (hCount i) hA hUE hNest (hOldWidth i) hOldClear (hOldSep i) hTargetIn
      (fun j => ⟨le_rfl, (hPos j).le, le_rfl⟩) hFace hDepth hWidth
  refine ⟨X, hSource.trans hDst, hAxis, hReflected, hHeight, ?_, hPositive, hCharge⟩
  intro j
  have hh := hFrame j.succ (Fin.succ_ne_zero j)
  change (A₀.cell dst).lower j.succ ≤ X.frame.frame.box.lower j.succ ∧
    X.frame.frame.box.upper j.succ ≤ (A₀.cell dst).upper j.succ at hh
  rw [hDst] at hh
  exact hh

end ContinuousRectangleTilings
