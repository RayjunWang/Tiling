import Theorems.RectangleTilingsPositiveSingleMoveChart
import Theorems.RectangleTilingsFullHeightParkingFrames

/-! Fill a period-height exterior around the actual stationary ribs.
The only old omissions in a normal block are the two original ports
of the moving channel, if its literal interval meets that block. -/

set_option autoImplicit false
set_option maxHeartbeats 6500000
noncomputable section

namespace ContinuousRectangleTilings

open scoped Classical

theorem TwoAxisCondition.exists_singleMoveExterior_three {Q : Finset (Box 3)}
    (hQ : TwoAxisCondition Q) :
    ∃ D : ℕ, 0 < D ∧ ∀ (M : ℕ+) (_hM : ∀ R ∈ Q, ∀ j, (R j : ℕ) ∣ (M : ℕ)),
    D ≤ (M : ℕ) → ∃ minimum a : ℕ,
    0 < minimum ∧ minimum ≤ a ∧ Nat.ModEq (M : ℕ) a 1 ∧
    ∀ oldBound : ℕ, ∃ gap depth mesh : ℕ, 0 < mesh ∧
    ∀ {region : Finset (Site 3)} (A : ExteriorFatChart (mesh : ℤ) region)
      (movie : Fin 3) (time : ℤ) (height : ℕ)
      (input output : HalfOpenLatticeBox 3) (start finish : Fin A.count) (active : Prop),
    let H := fun b : Bool => if b then output else input
    let both := if active then input.finsetCells ∪ output.finsetCells else ∅
    (M : ℕ) ∣ height →
    (∀ v, (A.cell v).lower movie = time ∧ (A.cell v).upper movie = time + (height : ℤ)) →
    (active → finiteRegionCharge Q input.finsetCells + finiteRegionCharge Q output.finsetCells = 0) →
    input.SeparatedBy output (gap : ℤ) →
    (∀ b : Bool, active →
      let B := A.cell (if b then finish else start)
      (H b).IsNestedIn B ∧
      (∀ j, (minimum : ℤ) ≤ (H b).upper j - (H b).lower j ∧
        (H b).upper j - (H b).lower j ≤ (oldBound : ℤ)) ∧
      (((H b).lower movie = B.lower movie ∨ (gap : ℤ) ≤ (H b).lower movie - B.lower movie) ∧
        ((H b).upper movie = B.upper movie ∨ (gap : ℤ) ≤ B.upper movie - (H b).upper movie)) ∧
      (∀ j ≠ movie, B.lower j + (depth : ℤ) ≤ (H b).lower j ∧
        (H b).upper j + (depth : ℤ) ≤ B.upper j)) →
    FiniteRegionTiling Q (region \ both) := by
  classical
  obtain ⟨D, hD, select⟩ := hQ.exists_positiveSingleMoveChart_three
  refine ⟨D, hD, fun M hM hDM => ?_⟩
  obtain ⟨minimum, a, hMin, hMinA, haM, select⟩ := select M hM hDM
  refine ⟨minimum, a, hMin, hMinA, haM, fun oldBound => ?_⟩
  obtain ⟨K, gap, room, hroom, fill⟩ := select oldBound
  let depth := a * M + gap
  let mesh := room + 2 * depth + 2 * gap + K * (a * M + M + gap) + 1
  have hMesh : 0 < mesh := by dsimp only [mesh]; omega
  have hDepth : depth ≤ mesh := by dsimp only [mesh]; omega
  have hRoom : room ≤ mesh := by dsimp only [mesh]; omega
  have hGap : gap ≤ depth := by dsimp only [depth]; omega
  refine ⟨gap, depth, mesh, hMesh, ?_⟩
  intro region A movie time height input output start finish active H both hPeriod hFull hCancel hSep hEnd
  have hMpos := Int.ofNat_lt.mpr hMesh
  obtain ⟨frame, _, hWidth, hAvoid⟩ := A.exists_fullHeightParking_frames hMpos movie time
    (time + (height : ℤ)) hFull depth (Int.ofNat_le.mpr hDepth)
  have hMoviePeriod (v : Fin A.count) : (M : ℤ) ∣ (A.cell v).upper movie - (A.cell v).lower movie := by
    rw [(hFull v).1, (hFull v).2, add_sub_cancel_left]
    exact Int.natCast_dvd_natCast.mpr hPeriod
  have hEndOld (b : Bool) (h : active) :
      let B := A.cell (if b then finish else start)
      (H b).IsNestedIn B ∧
      (∀ j, (minimum : ℤ) ≤ (H b).upper j - (H b).lower j ∧
        (H b).upper j - (H b).lower j ≤ (oldBound : ℤ)) ∧
      (∀ j, ((H b).lower j = B.lower j ∨ (gap : ℤ) ≤ (H b).lower j - B.lower j) ∧
        ((H b).upper j = B.upper j ∨ (gap : ℤ) ≤ B.upper j - (H b).upper j)) := by
    intro B
    obtain ⟨hn, hw, ht, hLat⟩ := hEnd b h
    refine ⟨hn, hw, ?_⟩
    intro j
    by_cases he : j = movie
    · subst j
      exact ht
    · obtain ⟨hl, hu⟩ := hLat j he
      have hg := Int.ofNat_le.mpr hGap
      dsimp only [B]
      exact ⟨Or.inr (by omega), Or.inr (by omega)⟩
  have hTile := fill A.cell (A.faceGraph hMpos) start finish movie input output active
    (A.faceGraph_preconnected hMpos start finish) A.disjoint hMoviePeriod
    (fun v j => (Int.ofNat_le.mpr hRoom).trans (A.width v j)) hCancel hSep hEndOld frame
    (fun u v hu ha j hj => by
      have h := hWidth u v hu ha j hj
      have hk : 2 * (gap : ℤ) + ((K * (a * M + M + gap) : ℕ) : ℤ) ≤
          (mesh : ℤ) - 2 * (depth : ℤ) := by
        dsimp only [mesh]
        push_cast
        omega
      exact hk.trans h)
    (fun u v hu ha => by
      by_cases h : active
      · change Disjoint (frame u v hu ha).frame.box.finsetCells both
        rw [show both = input.finsetCells ∪ output.finsetCells from if_pos h]
        exact Finset.disjoint_union_right.mpr
          ⟨hAvoid u v hu ha start input (hEnd false h).1 (hEnd false h).2.2.2,
            hAvoid u v hu ha finish output (hEnd true h).1 (hEnd true h).2.2.2⟩
      · change Disjoint (frame u v hu ha).frame.box.finsetCells both
        rw [show both = ∅ from if_neg h]
        simp)
  rwa [A.cover] at hTile

end ContinuousRectangleTilings
