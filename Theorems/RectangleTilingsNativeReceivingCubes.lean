import Theorems.RectangleTilingsNativeCentralGeometry
import Theorems.RectangleTilingsWholeFingerRemainderGeometry
import Theorems.RectangleTilingsDepartureReceivers

/-! Literal coarse receiving cubes beyond the native source faces. -/

set_option autoImplicit false
set_option maxHeartbeats 3400000
noncomputable section

namespace ContinuousRectangleTilings

def nativeReceivingStart {κ : Type} (mesh : ℕ) (room : κ → HalfOpenLatticeBox 3)
    (level : ℤ) (length : ℕ) (i : κ) : ℤ :=
  if level + (length : ℤ) ≤ (room i).lower 0 then (room i).lower 0 - mesh else (room i).upper 0

def nativeReceivingCube {κ : Type} (mesh : ℕ) (room : κ → HalfOpenLatticeBox 3)
    (q : κ → Site 2) (level : ℤ) (length : ℕ) (i : κ) : HalfOpenLatticeBox 3 :=
  tailPrismBox (nativeReceivingStart mesh room level length i) mesh (SparseDetours.square mesh (q i))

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

theorem RawWholeFingerGeometry.nativeReceiving_guards
    (hGap : (mesh : ℕ) ≤ gap) (i : κ) :
    (level + (length : ℤ) ≤ (room i).lower 0 → level + (length : ℤ) + gap ≤ (room i).lower 0) ∧
      (¬level + (length : ℤ) ≤ (room i).lower 0 → (room i).upper 0 + (gap : ℤ) ≤ level) := by
  have hEnd : nativeRoomStart room i + (nativeRoomHeight room i : ℤ) = (room i).upper 0 := by
    rw [G.source_height_cast]
    dsimp only [nativeRoomStart]
    omega
  have hStart : nativeRoomStart room i = (room i).lower 0 := rfl
  have hCommon := S.commonNative i
  rw [hEnd, hStart] at hCommon
  have hFat := G.fat i 0
  have hm : (0 : ℤ) < mesh := Int.natCast_pos.mpr mesh.pos
  have hg : (mesh : ℤ) ≤ gap := Int.ofNat_le.mpr hGap
  constructor <;> intro hh <;> rcases hCommon with ha | hb <;> omega

theorem RawWholeFingerGeometry.nativeReceiving_normal_bounds
    (hGap : (mesh : ℕ) ≤ gap) (hMargin : (mesh : ℕ) ≤ margin) (i : κ) :
    lo < (nativeReceivingCube mesh room q level length i).lower 0 ∧
      (nativeReceivingCube mesh room q level length i).upper 0 < hi ∧
      (nativeReceivingCube mesh room q level length i).lower 0 + 2 * (mesh : ℤ) ≤ hi := by
  have hGuards := G.nativeReceiving_guards S hGap i
  have hDepth := G.innerDepth i
  have hMax := le_max_left lo ((room i).lower 0)
  have hMin := min_le_left hi ((room i).upper 0)
  have hMaxRoom := le_max_right lo ((room i).lower 0)
  have hMinRoom := min_le_right hi ((room i).upper 0)
  have hLo := S.commonLower
  have hHi := S.commonUpper
  have hm : (0 : ℤ) < mesh := Int.natCast_pos.mpr mesh.pos
  have hg : (mesh : ℤ) ≤ gap := Int.ofNat_le.mpr hGap
  have hMargin' : (mesh : ℤ) ≤ margin := Int.ofNat_le.mpr hMargin
  simp only [nativeReceivingCube, tailPrismBox, Fin.cons_zero]
  by_cases hc : level + (length : ℤ) ≤ (room i).lower 0
  · have hh := hGuards.1 hc
    simp only [nativeReceivingStart, if_pos hc]
    exact ⟨by omega, by omega, by omega⟩
  · have hh := hGuards.2 hc
    simp only [nativeReceivingStart, if_neg hc]
    exact ⟨by omega, by omega, by omega⟩

theorem RawWholeFingerGeometry.nativeReceiving_subset_departureColumn
    (hGap : (mesh : ℕ) ≤ gap) (i : κ) :
    (nativeReceivingCube mesh room q level length i).finsetCells ⊆
      (nativeDepartureColumn mesh room q level length i).finsetCells := by
  have hGuards := G.nativeReceiving_guards S hGap i
  have hEnd : nativeRoomStart room i + (nativeRoomHeight room i : ℤ) = (room i).upper 0 := by
    rw [G.source_height_cast]
    dsimp only [nativeRoomStart]
    omega
  have hStart : nativeRoomStart room i = (room i).lower 0 := rfl
  have hHeight : 0 < nativeRoomHeight room i := by
    have hFat := G.fat i 0
    have hm : (0 : ℤ) < mesh := Int.natCast_pos.mpr mesh.pos
    have hh : (0 : ℤ) < (nativeRoomHeight room i : ℤ) := by
      rw [G.source_height_cast]
      omega
    exact_mod_cast hh
  have hFit := PrivateWrapper.departure_interval_fits (nativeRoomStart room i) level
    (nativeRoomHeight room i) length gap mesh hHeight hGap (S.commonNative i)
  dsimp only at hFit
  intro u hu
  have hU := ((nativeReceivingCube mesh room q level length i).mem_finsetCells_iff u).mp hu
  apply ((nativeDepartureColumn mesh room q level length i).mem_finsetCells_iff u).mpr
  intro j
  refine Fin.cases ?_ (fun k => ?_) j
  · have hn := hU 0
    simp only [nativeReceivingCube, tailPrismBox, Fin.cons_zero] at hn
    change PrivateWrapper.columnStart (fun k : κ => PrivateWrapper.departure
      (nativeRoomStart room k) (nativeRoomHeight room k) level length) level i ≤ u 0 ∧
      u 0 < PrivateWrapper.columnStart (fun k : κ => PrivateWrapper.departure
        (nativeRoomStart room k) (nativeRoomHeight room k) level length) level i +
        (PrivateWrapper.columnHeight (fun k : κ => PrivateWrapper.departure
          (nativeRoomStart room k) (nativeRoomHeight room k) level length) (fun _ => 0) level length i : ℤ)
    by_cases hc : level + (length : ℤ) ≤ (room i).lower 0
    · simp only [hStart, decide_eq_true hc, if_true] at hFit
      simp only [nativeReceivingStart, if_pos hc, sub_add_cancel] at hn
      exact ⟨hFit.1.trans hn.1, hn.2.trans_le hFit.2.1⟩
    · have hEnd' : (room i).lower 0 + (nativeRoomHeight room i : ℤ) = (room i).upper 0 := by
        simpa only [hStart] using hEnd
      simp only [hStart, decide_eq_false hc, Bool.false_eq_true, if_false, hEnd'] at hFit
      simp only [nativeReceivingStart, if_neg hc] at hn
      exact ⟨hFit.1.trans hn.1, hn.2.trans_le hFit.2.1⟩
  · simpa only [nativeReceivingCube, nativeDepartureColumn, tailPrismBox, Fin.cons_succ] using hU k.succ

theorem RawWholeFingerGeometry.nativeReceiving_subset_remainder
    (hGap : (mesh : ℕ) ≤ gap) (i : κ) :
    (nativeReceivingCube mesh room q level length i).finsetCells ⊆
      PrivateWrapper.arena mesh (nativeRoomBase room) q y (nativeRoomStart room) (nativeRoomHeight room)
        level length (PrivateWrapper.leftEdge (RodPrivateColumns.transverse ambient) margin)
        (PrivateWrapper.rightEdge (RodPrivateColumns.transverse ambient) margin) spineY \
          Finset.univ.biUnion (PrivateWrapper.localArena mesh (nativeRoomBase room) q y
            (nativeRoomStart room) (nativeRoomHeight room)) := by
  classical
  rw [S.arena_sdiff_native (fun i j => (G.inside i j.succ).2.1)]
  intro u hu
  exact Finset.mem_biUnion.mpr ⟨.inl i, Finset.mem_univ _, G.nativeReceiving_subset_departureColumn S hGap i hu⟩

end ContinuousRectangleTilings
