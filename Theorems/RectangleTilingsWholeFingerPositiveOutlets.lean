import Theorems.RectangleTilingsWholeFingerNativeCharts
import Theorems.RectangleTilingsPhysicalWindowOutlet

/-! Actual positive outlets from selected whole native fingers. -/

set_option autoImplicit false
set_option maxHeartbeats 4500000
noncomputable section

namespace ContinuousRectangleTilings

open SparseDetours TerminalEscapes

def ExteriorFatChart.lowerFat {fat : ℤ} {region : Finset (Site 3)}
    (A : ExteriorFatChart fat region) (small : ℤ) (h : small ≤ fat) : ExteriorFatChart small region :=
  ⟨A.count, A.cell, A.root, A.cover, A.disjoint, fun v j => h.trans (A.width v j), fun v =>
    (A.connected v).mono (fun _ _ he => by
      obtain ⟨axis, hf, hw⟩ := he
      exact ⟨axis, hf, fun j hj => h.trans (hw j hj)⟩)⟩

def wholeNativeEnclosure {κ : Type} (mesh : ℕ) (room : κ → HalfOpenLatticeBox 3)
    (q : κ → Site 2) (y : κ → ℤ) (i : κ) : HalfOpenLatticeBox 3 :=
  tailPrismBox (nativeRoomStart room i) (nativeRoomHeight room i)
    (hull mesh (nativeRoomBase room i) (q i) (y i))

/-- Choose the physical minimum before all source counts and late gaps.
The construction then discovers the actual native chart and retains the
original old box, including all cap-straddling parts, in one source cell. -/
theorem TwoAxisCondition.exists_wholeFingerPositiveOutlets_three
    {P : Finset (Box 3)} (hP : TwoAxisCondition P) :
    ∃ D : ℕ, 0 < D ∧ ∀ (M : ℕ+) (_hM : ∀ R ∈ P, ∀ j, (R j : ℕ) ∣ (M : ℕ)),
      D ≤ (M : ℕ) → ∃ minimum : ℕ, 0 < minimum ∧
      ∀ a : ℕ, minimum ≤ a → Nat.ModEq (M : ℕ) a 1 →
      ∀ oldBound : ℕ, ∃ K fat clear : ℕ, 0 < fat ∧ 0 < clear ∧
      ∀ (packetGap packetHeight : ℕ) (mesh : ℕ+),
      clear ≤ packetGap → a * M + packetGap ≤ packetHeight → fat ≤ mesh → clear ≤ mesh →
      a * M + packetGap ≤ mesh →
      2 * (a * M + packetGap) + 2 * packetGap + K * (a * M + M + packetGap) ≤ mesh →
      ∀ {κ ι : Type} [Fintype κ] {ambient : HalfOpenLatticeBox 3}
        {physical room : κ → HalfOpenLatticeBox 3} {capDepth normalPeriod : ℕ} {lo hi phase : ℤ}
        (G : RawWholeFingerGeometry mesh oldBound capDepth ambient physical room lo hi phase normalPeriod)
        {J : Finset ι} {R : ι → HalfOpenLatticeBox 3} {normal : ι → Fin 3} {own : κ → ι}
        {N rodCount gap margin length : ℕ} {q : κ → Site 2} {y : κ → ℤ} {level spineY : ℤ}
        (S : PrivateWrapper.SelectedPlacement J (nativeRoomBase room) R normal own
          (nativeRoomStart room) (nativeRoomHeight room) (RodPrivateColumns.transverse ambient) lo hi phase
          N rodCount mesh (wholeFingerWidth oldBound mesh capDepth) mesh gap margin length q y level spineY),
      (mesh : ℕ) ≤ gap → ambient.lower 0 ≤ lo → hi ≤ ambient.upper 0 →
      (∀ i j, (minimum : ℤ) ≤ (physical i).upper j - (physical i).lower j ∧
        (physical i).upper j - (physical i).lower j ≤ (oldBound : ℤ)) →
      ∀ (i : κ) (reflected : Bool),
      ∃ X : ExteriorReceiver P M a K packetGap (wholeNativeEnclosure mesh room q y i),
        X.source = tailPrismBox (nativeRoomStart room i) (nativeRoomHeight room i) (square mesh (q i)) ∧
        X.axis = 0 ∧ X.reflected = reflected ∧ X.height = packetHeight ∧
        (∀ j : Fin 2, q i j ≤ X.frame.frame.box.lower j.succ ∧
          X.frame.frame.box.upper j.succ ≤ q i j + (mesh : ℤ)) ∧
        FiniteRegionTiling P ((PrivateWrapper.localArena mesh (nativeRoomBase room) q y
          (nativeRoomStart room) (nativeRoomHeight room) i \ (physical i).finsetCells) ∪ X.output) ∧
        finiteRegionCharge P X.output = -finiteRegionCharge P
          (PrivateWrapper.localArena mesh (nativeRoomBase room) q y (nativeRoomStart room)
            (nativeRoomHeight room) i \ (physical i).finsetCells) := by
  classical
  obtain ⟨D, hD, fill⟩ := hP.exists_positivePhysicalWindowOutlet_three
  refine ⟨D, hD, fun M hM hDM => ?_⟩
  obtain ⟨minimum, hMin, fill⟩ := fill M hM hDM
  refine ⟨minimum, hMin, fun a hMinA haM oldBound => ?_⟩
  obtain ⟨K, fat, clear, hFat, hClear, fill⟩ := fill a hMinA haM 7 oldBound
  refine ⟨K, fat, clear, hFat, hClear, ?_⟩
  intro packetGap packetHeight mesh hPacketGap hPacketHeight hFatMesh hClearMesh hDepthMesh hWidthMesh
    κ ι inst ambient physical room capDepth normalPeriod lo hi phase G J R normal own
    N rodCount gap margin length q y level spineY S hGap hLo hHi hOld i reflected
  obtain ⟨A₀, src, dst, hCount, hSrc, hDst, hNe⟩ := G.exists_nativeChart S hGap i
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
    have hh := A.width dst j
    have hp : (0 : ℤ) < fat := Int.natCast_pos.mpr hFat
    omega
  have hTargetIn : (A.cell dst).IsNestedIn E := by
    have hh := HalfOpenLatticeBox.endpoint_bounds_of_finset_subset hPos ((A.cell_subset dst).trans hUE)
    exact fun j => ⟨(hh j).1, (hPos j).le, (hh j).2⟩
  have hOldNest : (physical i).IsNestedIn (A.cell src) := by
    change (physical i).IsNestedIn (A₀.cell src)
    rw [hSrc]
    exact G.contains i
  have hOldClear : A.HoleClear clear src (physical i) := by
    apply A.holeClear_of_ambient_margins (Int.natCast_pos.mpr hFat) ambient hUInside clear src (physical i)
    · intro j
      change ((physical i).lower j = (A₀.cell src).lower j ∧ (A₀.cell src).lower j = ambient.lower j) ∨
        (clear : ℤ) ≤ (physical i).lower j - (A₀.cell src).lower j
      rw [hSrc]
      exact (G.lowerClear i j).imp id (fun hh => (Int.ofNat_le.mpr hClearMesh).trans hh)
    · intro j
      change ((physical i).upper j = (A₀.cell src).upper j ∧ (A₀.cell src).upper j = ambient.upper j) ∨
        (clear : ℤ) ≤ (A₀.cell src).upper j - (physical i).upper j
      rw [hSrc]
      exact (G.upperClear i j).imp id (fun hh => (Int.ofNat_le.mpr hClearMesh).trans hh)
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
    fill packetGap packetHeight hPacketGap hPacketHeight E A src dst (physical i) (A.cell dst) 0 reflected
      hNe hCount hUE hOldNest (hOld i) hOldClear hTargetIn
      (fun j => ⟨le_rfl, (hPos j).le, le_rfl⟩) hFace hDepth hWidth
  refine ⟨X, hSource.trans hDst, hAxis, hReflected, hHeight, ?_, hPositive, hCharge⟩
  intro j
  have hh := hFrame j.succ (Fin.succ_ne_zero j)
  change (A₀.cell dst).lower j.succ ≤ X.frame.frame.box.lower j.succ ∧
    X.frame.frame.box.upper j.succ ≤ (A₀.cell dst).upper j.succ at hh
  rw [hDst] at hh
  exact hh

end ContinuousRectangleTilings
