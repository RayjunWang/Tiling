import Theorems.RectangleTilingsTerminalCapThree
import Theorems.RectangleTilingsPuncturedBackground

/-! A cap room allowing literal side and corner contacts. -/

set_option autoImplicit false
noncomputable section

namespace ContinuousRectangleTilings

private theorem regularCut_periodic {d : ℕ} (B : HalfOpenLatticeBox d) (M mesh : ℕ)
    (hB : ∀ i, (mesh : ℤ) ≤ B.upper i - B.lower i) (hMesh : M ∣ mesh)
    (i : Fin d) (hwidth : (M : ℤ) ∣ B.upper i - B.lower i) (k : ℕ) :
    (M : ℤ) ∣ regularIntervalCut (B.lower i) (regularBoxWidth B i) mesh k - B.lower i := by
  unfold regularIntervalCut
  split
  · rw [add_sub_cancel_left]
    exact_mod_cast dvd_mul_of_dvd_right hMesh k
  · rw [add_sub_cancel_left, regularBoxWidth_cast B mesh hB i]
    exact hwidth

/-- Positively tile the remaining part of a two-periodic cap room after
removing finite two-periodic carriers, including those on its boundary. -/
theorem TwoAxisCondition.exists_periodicPuncturedCapRoom_three {P : Finset (Box 3)}
    (hP : TwoAxisCondition P) (M : ℕ) (hM : ∀ R ∈ P, ∀ i, (R i : ℕ) ∣ M) :
    ∃ C : ℕ, ∀ {ι : Type} (B : HalfOpenLatticeBox 2) (T : Finset ι)
      (H : ι → HalfOpenLatticeBox 2) (mesh : ℕ), 0 < mesh → C ≤ mesh → M ∣ mesh →
      (∀ j, (mesh : ℤ) ≤ B.upper j - B.lower j ∧ (M : ℤ) ∣ B.upper j - B.lower j) →
      (∀ t ∈ T, (H t).IsNestedIn B) →
      (∀ t ∈ T, ∀ j, (C : ℤ) ≤ (H t).upper j - (H t).lower j ∧
        (M : ℤ) ∣ (H t).upper j - (H t).lower j) →
      (∀ t ∈ T, ∀ j, (H t).lower j = B.lower j ∨ (mesh : ℤ) ≤ (H t).lower j - B.lower j) →
      (∀ t ∈ T, ∀ j, (H t).upper j = B.upper j ∨ (mesh : ℤ) ≤ B.upper j - (H t).upper j) →
      (∀ t ∈ T, ∀ s ∈ T, t ≠ s → (H t).SeparatedBy (H s) (6 * (mesh : ℤ))) →
      ∀ (start : ℤ) (height : ℕ), C ≤ height →
        FiniteRegionTiling P (tailPrismCells start height
          (B.finsetCells \ T.biUnion (fun t => (H t).finsetCells))) := by
  obtain ⟨Croom, hRoom⟩ := hP.exists_terminalCap_periodicRoom_threshold_three M hM
  obtain ⟨Cshell, hShell⟩ := hP.exists_terminalCap_topArenaShell_threshold_three M hM
  let C := max Croom Cshell
  refine ⟨C, ?_⟩
  intro ι B T H mesh hm hCm hMd hB hH hthick hl hr hsep start height ht
  have hBr (j : Fin 2) : (mesh : ℤ) ≤ B.upper j - B.lower j := (hB j).1
  obtain ⟨lo, hi, hlo, hhi, hNest, hLeft, hRight, hDis⟩ :=
    exists_regularPunctureEnclosures hm B T H hBr hH hl hr hsep
  let E (t : ι) := regularBoxEnclosure B mesh (lo t) (hi t)
  have hMeshShell : Cshell ≤ mesh := (le_max_right _ _).trans hCm
  have hShellHeight : Cshell ≤ height := (le_max_right _ _).trans ht
  have hc (x : ℤ) : (mesh : ℤ) ≤ x → (Cshell : ℤ) ≤ x :=
    (Int.ofNat_le.mpr hMeshShell).trans
  refine finiteRegionTiling_capRoom_assemble T B.finsetCells (fun t => (E t).finsetCells)
    (fun t => (H t).finsetCells) hDis
    (fun t _ => regularBoxEnclosure_subset B mesh hm hBr (lo t) (hi t) (hlo t) (hhi t))
    (fun t ht => (hNest t ht).finsetCells_subset) start height ?_ ?_
  · exact hRoom T B mesh lo hi hm ((le_max_left _ _).trans hCm) hMd hBr ⟨0, (hB 0).2⟩
      (fun t _ => hlo t) (fun t _ => hhi t) start height ((le_max_left _ _).trans ht)
  · intro t hT
    refine hShell (E t) (H t) (hNest t hT) ?_ ?_
      (fun j => (hLeft t hT j).imp id (hc _)) (fun j => (hRight t hT j).imp id (hc _))
      start height hShellHeight
    · intro j
      have hn := hNest t hT j
      change (E t).lower j ≤ (H t).lower j ∧ (H t).lower j ≤ (H t).upper j ∧
        (H t).upper j ≤ (E t).upper j at hn
      have hh : (Cshell : ℤ) ≤ (H t).upper j - (H t).lower j :=
        (Int.ofNat_le.mpr (le_max_right _ _)).trans (hthick t hT j).1
      constructor
      · omega
      · change (M : ℤ) ∣
          regularIntervalCut (B.lower j) (regularBoxWidth B j) mesh (hi t j) -
          regularIntervalCut (B.lower j) (regularBoxWidth B j) mesh (lo t j)
        have hsub := dvd_sub (regularCut_periodic B M mesh hBr hMd j (hB j).2 (hi t j))
          (regularCut_periodic B M mesh hBr hMd j (hB j).2 (lo t j))
        rwa [sub_sub_sub_cancel_right] at hsub
    · exact fun j => ⟨(Int.ofNat_le.mpr (le_max_right _ _)).trans (hthick t hT j).1,
        (hthick t hT j).2⟩

end ContinuousRectangleTilings
