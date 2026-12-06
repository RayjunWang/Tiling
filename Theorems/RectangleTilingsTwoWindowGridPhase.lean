import Theorems.RectangleTilingsPlaneGridWallCuts
import Theorems.RectangleTilingsEndpointAvoidance

/-! Choose a common fixed mesh phase before rounding any stationary
ribs. Only two literal endpoint windows enter the exclusion catalogue,
so the numerical mesh requirement is independent of channel count. -/

set_option autoImplicit false
set_option maxHeartbeats 3500000
noncomputable section

namespace ContinuousRectangleTilings

open scoped Classical

def twoWindowGridPhaseWidth (period bound depth : ℕ) : ℕ :=
  endpointAvoidanceWidth 6 period (bound + depth)

theorem exists_twoWindowGridPhase (period mesh bound depth : ℕ) (hPeriod : 0 < period)
    (hMesh : twoWindowGridPhaseWidth period bound depth ≤ mesh)
    (lower upper : Bool → ℤ) (residue : ℤ)
    (hWidth : ∀ w, upper w - lower w ≤ (bound : ℤ)) :
    ∃ phase : ℤ, 0 ≤ phase ∧ phase < (mesh : ℤ) ∧ phase ≡ residue [ZMOD (period : ℤ)] ∧
      ∀ w (k : ℤ), phase + k * (mesh : ℤ) ≤ lower w - (depth : ℤ) ∨
        upper w + (depth : ℤ) ≤ phase + k * (mesh : ℤ) := by
  classical
  let radius := bound + depth
  have hSize : radius < mesh := by
    dsimp only [twoWindowGridPhaseWidth, endpointAvoidanceWidth, radius] at *
    omega
  have hMeshPos : (0 : ℤ) < mesh := Int.natCast_pos.mpr (by omega)
  let rem (w : Bool) := lower w % (mesh : ℤ)
  let forbidden := (Finset.univ : Finset Bool).biUnion fun w =>
    (Finset.univ : Finset (Fin 3)).image fun t => rem w + ((t.val : ℤ) - 1) * (mesh : ℤ)
  have hCard : forbidden.card ≤ 6 := by
    calc
      forbidden.card ≤ ∑ w : Bool, ((Finset.univ : Finset (Fin 3)).image
          (fun t => rem w + ((t.val : ℤ) - 1) * (mesh : ℤ))).card := Finset.card_biUnion_le
      _ ≤ ∑ _ : Bool, 3 := Finset.sum_le_sum fun w _ => by
        exact Finset.card_image_le.trans (by simp)
      _ = 6 := by simp
  obtain ⟨phase, hLo, hHi, hPhase, hAvoid⟩ := exists_residueCorrect_avoiding_endpoints forbidden 6 period radius
    0 residue hCard hPeriod
  have hPhaseMesh : phase < (mesh : ℤ) := by
    have hs := Int.ofNat_le.mpr hMesh
    change phase < 0 + (twoWindowGridPhaseWidth period bound depth : ℤ) at hHi
    omega
  refine ⟨phase, hLo, hPhaseMesh, hPhase, ?_⟩
  intro w k
  by_contra! hBad
  have hRemLo : 0 ≤ rem w := Int.emod_nonneg _ hMeshPos.ne'
  have hRemHi : rem w < (mesh : ℤ) := Int.emod_lt_of_pos _ hMeshPos
  let c := k - lower w / (mesh : ℤ)
  have hEuclid : rem w + (mesh : ℤ) * (lower w / (mesh : ℤ)) = lower w :=
    Int.emod_add_mul_ediv _ _
  have hDelta : phase + k * (mesh : ℤ) - lower w = phase - rem w + c * (mesh : ℤ) := by
    dsimp only [c]
    linear_combination hEuclid
  have hRadius : ((radius : ℕ) : ℤ) < (mesh : ℤ) := Int.ofNat_lt.mpr hSize
  have hDeltaBounds : -(radius : ℤ) ≤ phase + k * (mesh : ℤ) - lower w ∧
      phase + k * (mesh : ℤ) - lower w ≤ (radius : ℤ) := by
    have hw := hWidth w
    dsimp only [radius]
    push_cast
    constructor <;> omega
  have hcLower : -1 ≤ c := by
    by_contra! hc
    have hp := mul_le_mul_of_nonneg_right (by omega : c ≤ -2) hMeshPos.le
    nlinarith
  have hcUpper : c ≤ 1 := by
    by_contra! hc
    have hp := mul_le_mul_of_nonneg_right (by omega : 2 ≤ c) hMeshPos.le
    nlinarith
  let t : Fin 3 := ⟨(1 - c).toNat, by omega⟩
  have ht : (t.val : ℤ) - 1 = -c := by
    change (((1 - c).toNat : ℕ) : ℤ) - 1 = -c
    rw [Int.toNat_of_nonneg (by omega)]
    omega
  have hMem : rem w + ((t.val : ℤ) - 1) * (mesh : ℤ) ∈ forbidden :=
    Finset.mem_biUnion.mpr ⟨w, Finset.mem_univ _, Finset.mem_image.mpr ⟨t, Finset.mem_univ _, rfl⟩⟩
  have h := hAvoid _ hMem
  have hEq : phase - (rem w + ((t.val : ℤ) - 1) * (mesh : ℤ)) =
      phase + k * (mesh : ℤ) - lower w := by rw [ht, hDelta]; ring
  rw [hEq] at h
  exact (not_lt_of_ge (abs_le.mpr hDeltaBounds)) h

theorem exists_twoWindowPlaneGridPhase (period mesh bound depth : ℕ) (hPeriod : 0 < period)
    (hMesh : twoWindowGridPhaseWidth period bound depth ≤ mesh)
    (window : Bool → HalfOpenLatticeBox 2) (residue : Site 2)
    (hWidth : ∀ w j, (window w).upper j - (window w).lower j ≤ (bound : ℤ)) :
    ∃ phase : Site 2, (∀ j, 0 ≤ phase j ∧ phase j < (mesh : ℤ) ∧
      phase j ≡ residue j [ZMOD (period : ℤ)]) ∧
      ∀ w j (k : ℤ), phase j + k * (mesh : ℤ) ≤ (window w).lower j - (depth : ℤ) ∨
        (window w).upper j + (depth : ℤ) ≤ phase j + k * (mesh : ℤ) := by
  choose phase hLo hHi hResidue hAvoid using fun j : Fin 2 =>
    exists_twoWindowGridPhase period mesh bound depth hPeriod hMesh
      (fun w => (window w).lower j) (fun w => (window w).upper j) (residue j) (fun w => hWidth w j)
  exact ⟨phase, fun j => ⟨hLo j, hHi j, hResidue j⟩, fun w j k => hAvoid j w k⟩

end ContinuousRectangleTilings
