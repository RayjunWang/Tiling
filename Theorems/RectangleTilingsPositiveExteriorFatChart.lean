import Theorems.RectangleTilingsAttachExteriorCharts

/-! Positive filling of a checked fat chart with zero total charge. -/

set_option autoImplicit false
set_option maxHeartbeats 2400000
noncomputable section

namespace ContinuousRectangleTilings

theorem TwoAxisCondition.exists_positiveExteriorFatChart_three {P : Finset (Box 3)}
    (hP : TwoAxisCondition P) (N : ℕ) :
    ∃ fat : ℕ, 0 < fat ∧ ∀ {region : Finset (Site 3)} (A : ExteriorFatChart fat region),
      A.count ≤ N → finiteRegionCharge P region = 0 → FiniteRegionTiling P region := by
  classical
  obtain ⟨D, _, fill⟩ := hP.exists_routedFatComplex_physicalHole_fill_three
  obtain ⟨M₀, hM₀, hSides⟩ := exists_pos_common_side_multiple P
  let M : ℕ+ := ⟨M₀ * (D + 1), Nat.mul_pos hM₀ (Nat.succ_pos _)⟩
  have hDM : D ≤ (M : ℕ) := by
    have h := Nat.mul_le_mul_right (D + 1) hM₀
    simp only [Nat.one_mul] at h
    change D ≤ M₀ * (D + 1)
    omega
  have hM : ∀ R ∈ P, ∀ j, (R j : ℕ) ∣ (M : ℕ) :=
    fun R hR j => (hSides R hR j).trans (dvd_mul_right M₀ (D + 1))
  obtain ⟨minimum, a, _, _, _, fill⟩ := fill M hM hDM
  obtain ⟨K, gap, room, fill⟩ := fill N 0 0 (boxChargeCatalogueThree P M)
  let depth := a * M + gap
  let span := 2 * gap + K * (a * M + M + gap)
  let fat := room + 2 * depth + span + 1
  refine ⟨fat, by dsimp [fat]; omega, ?_⟩
  intro region A hCount hZero
  let cell := A.cell
  let adj (v w : Fin A.count) := FatRectangularFaceAdjacent fat (cell v) (cell w)
  let old (_ : Fin A.count) : Finset Unit := ∅
  let hole (_ : Fin A.count) (_ : Unit) := cell A.root
  have hDepth : (depth : ℤ) ≤ fat := by dsimp [fat]; omega
  have hSpan : (span : ℤ) ≤ (fat : ℤ) - 2 * (depth : ℤ) := by dsimp only [fat]; push_cast; omega
  have make (u v : Fin A.count) (h : adj u v) :=
    exists_orientedFatFaceFrame_of_contact cell depth fat h
      (fun j => ⟨hDepth.trans (A.width u j), hDepth.trans (A.width v j)⟩)
  let F (u v : Fin A.count) (_ : u < v) (h : adj u v) := Classical.choose (make u v h)
  have hFrame (u v : Fin A.count) (huv : u < v) (h : adj u v) (j : Fin 3)
      (hj : j ≠ (F u v huv h).frame.axis) :
      2 * (gap : ℤ) + ((K * (a * M + M + gap) : ℕ) : ℤ) ≤
        (F u v huv h).frame.box.upper j - (F u v huv h).frame.box.lower j := by
    have hS : 2 * (gap : ℤ) + ((K * (a * M + M + gap) : ℕ) : ℤ) = (span : ℤ) := by
      simp [span, Nat.cast_add, Nat.cast_mul]
    rw [hS]
    exact hSpan.trans (Classical.choose_spec (make u v h) j hj)
  have hRoom : (room : ℤ) ≤ fat := by dsimp [fat]; omega
  have hCharge (v : Fin A.count) : finiteRegionCharge P ((cell v).finsetCells \
      (old v).biUnion (fun p => (hole v p).finsetCells)) ∈ boxChargeCatalogueThree P M := by
    simpa [old] using hP.latticeBoxCharge_mem_catalogue_three M M.pos hM (cell v)
  have hZ : finiteRegionCharge P (Finset.univ.biUnion (fun v =>
      (cell v).finsetCells \ (old v).biUnion (fun p => (hole v p).finsetCells))) = 0 := by
    simpa [old, cell, A.cover] using hZero
  have hFill := fill cell old hole (by simpa only [Fintype.card_fin] using hCount)
    A.disjoint (fun v j => hRoom.trans (A.width v j)) (by simp [old]) (by simp [old])
    (by simp [old]) (by simp [old]) (by simp [old]) adj A.root
    (fun _ _ h => fatRectangularFaceAdjacent_symm fat h) A.connected hCharge hZ F hFrame (by simp [old])
  simpa [old, cell, A.cover] using hFill

end ContinuousRectangleTilings
