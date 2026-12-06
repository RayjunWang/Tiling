import Theorems.RectangleTilingsUniformArrayTrackBudget

/-! The uniform positive array budget uses endpoint residues. -/

set_option autoImplicit false
set_option maxHeartbeats 2500000
noncomputable section

namespace ContinuousRectangleTilings.ProjectedArray

variable {P : Finset (Box 4)}

theorem Atom.heightResidue_idempotent (M : ℕ+) (a : Atom P) :
    (a.heightResidue M).heightResidue M = a.heightResidue M := by
  apply Atom.ext
  · rfl
  · rfl
  · exact Nat.mod_mod _ _

theorem Atom.charge_sub_heightResidue_mem (M : ℕ+) (i : Fin 4)
    (hM : ∀ R ∈ P, ∀ j, (R j : ℕ) ∣ (M : ℕ)) (a : Atom P) :
    atomCharge M i a - atomCharge M i (a.heightResidue M) ∈ relationIdeal P M i := by
  let residue := a.heightResidue M
  let width := (a.tile.val i : ℕ)
  let step (n : ℕ) : Atom P := { residue with height := residue.height + n * width }
  have hp : (M : ℕ) ∣ a.height - a.height % (M : ℕ) := by
    refine ⟨a.height / (M : ℕ), ?_⟩
    have hn := Nat.mod_add_div a.height (M : ℕ)
    omega
  obtain ⟨n, hn⟩ := (hM a.tile.val a.tile.property i).trans hp
  have hLast : step n = a := by
    apply Atom.ext
    · rfl
    · rfl
    · change a.height % (M : ℕ) + n * width = a.height
      have hr := Nat.mod_le a.height (M : ℕ)
      change a.height - a.height % (M : ℕ) = width * n at hn
      rw [mul_comm] at hn
      omega
  have hMany (m : ℕ) : atomCharge M i (step m) - atomCharge M i residue ∈ relationIdeal P M i := by
    induction m with
    | zero =>
      have he : step 0 = residue := by simp [step]
      simp [he]
    | succ m ih =>
      have hEq : heightUpdate i (step m) = step (m + 1) := by
        apply Atom.ext
        · rfl
        · rfl
        · change residue.height + m * width + width = residue.height + (m + 1) * width
          rw [Nat.add_mul, Nat.one_mul, add_assoc]
      have h := atomCharge_heightUpdate_sub_mem M i (step m)
      rw [hEq] at h
      convert (relationIdeal P M i).add_mem h ih using 1 <;> abel
  simpa only [hLast] using hMany n

theorem inventoryCharge_sub_heightResidue_mem (M : ℕ+) (i : Fin 4)
    (hM : ∀ R ∈ P, ∀ j, (R j : ℕ) ∣ (M : ℕ)) (s : Multiset (Atom P)) :
    inventoryCharge M i s - inventoryCharge M i (s.map (Atom.heightResidue M)) ∈ relationIdeal P M i := by
  induction s using Multiset.induction_on with
  | empty => simp
  | cons a s ih =>
    rw [← Multiset.singleton_add, Multiset.map_add, map_add, map_add, Multiset.map_singleton]
    have h : inventoryCharge M i ({a} : Multiset (Atom P)) -
        inventoryCharge M i ({a.heightResidue M} : Multiset (Atom P)) ∈ relationIdeal P M i := by
      simpa only [inventoryCharge, multisetInventoryCharge_singleton] using a.charge_sub_heightResidue_mem M i hM
    convert (relationIdeal P M i).add_mem h ih using 1 <;> abel

theorem HeightGroupedArrayPath.charge_difference_mem {M : ℕ+} {i : Fin 4} {s t : Multiset (Atom P)}
    (h : HeightGroupedArrayPath M i s t) :
    inventoryCharge M i t - inventoryCharge M i s ∈ relationIdeal P M i := by
  have hStep {a b : Multiset (Atom P)} (step : HeightGroupedArrayStep M i a b) :
      inventoryCharge M i b - inventoryCharge M i a ∈ relationIdeal P M i := by
    cases step with
    | birth context row k hh hZero => simp [map_add, hZero]
    | death context row k hh hZero => simp [map_add, hZero]
    | upward context a =>
      rw [map_add, map_add, add_sub_add_left_eq_sub]
      simpa only [inventoryCharge, multisetInventoryCharge_singleton] using atomCharge_heightUpdate_sub_mem M i a
  induction h with
  | refl => simp
  | tail _ step ih =>
    convert (relationIdeal P M i).add_mem (hStep step) ih using 1 <;> abel

theorem HeightGroupedArrayPath.heightResidues {M : ℕ+} {i : Fin 4} {s t : Multiset (Atom P)}
    (h : HeightGroupedArrayPath M i s t) (hM : ∀ R ∈ P, ∀ j, (R j : ℕ) ∣ (M : ℕ)) :
    HeightGroupedArrayPath M i (s.map (Atom.heightResidue M)) (t.map (Atom.heightResidue M)) := by
  apply ArrayPath.to_heightGrouped
  apply (arrayPath_iff_mem_relationIdeal M i hM _ _).mpr
  have hs := inventoryCharge_sub_heightResidue_mem M i hM s
  have ht := inventoryCharge_sub_heightResidue_mem M i hM t
  have hMem := (relationIdeal P M i).sub_mem ((relationIdeal P M i).add_mem h.charge_difference_mem hs) ht
  convert hMem using 1 <;> abel

/-- Count and geometric clearance can be chosen before any elapsed
movie lengths. Only the endpoint track counts and the fixed period enter
the catalogue, while the physical endpoint anchors remain literal. -/
theorem exists_uniform_parallelArrayTrackBound_of_endpoint_counts
    (M : ℕ+) (i : Fin 4) (hM : ∀ R ∈ P, ∀ j, (R j : ℕ) ∣ (M : ℕ)) (N : ℕ) :
    ∃ K : ℕ, ∀ s t : Multiset (Atom P), s.card ≤ N → t.card ≤ N →
      HeightGroupedArrayPath M i s t →
      ∃ T : Multiset (ArrayTrack P), T.card ≤ K ∧
        ArrayTrack.inputInventory T = s.map (Atom.heightResidue M) ∧
        ArrayTrack.outputInventory T M i = t.map (Atom.heightResidue M) ∧
        (∀ p ∈ T, p.source.height < (M : ℕ) ∧ (p.after i).height < 2 * (M : ℕ)) ∧
        (∀ k : Fin (M : ℕ),
          inventoryCharge M i (phaseHeightRow M (ArrayTrack.birthInventory T) k) = 0 ∧
          inventoryCharge M i (phaseHeightRow M (ArrayTrack.deathInventory T M i) k) = 0) := by
  obtain ⟨K, build⟩ := exists_uniform_parallelArrayTrackBound M i hM N (M : ℕ)
  refine ⟨K, ?_⟩
  intro s t hs ht h
  have hHeight (U : Multiset (Atom P)) (p : Atom P) (hp : p ∈ U.map (Atom.heightResidue M)) :
      p.height ≤ (M : ℕ) := by
    obtain ⟨q, _, rfl⟩ := Multiset.mem_map.mp hp
    exact (Nat.mod_lt q.height M.pos).le
  obtain ⟨T, hK, hS, hT, hWidths, hNeutral⟩ := build
    (s.map (Atom.heightResidue M)) (t.map (Atom.heightResidue M))
    (by simpa only [Multiset.card_map] using hs) (by simpa only [Multiset.card_map] using ht)
    (hHeight s) (hHeight t) (h.heightResidues hM)
  simp only [Multiset.map_map, Function.comp_def, Atom.heightResidue_idempotent] at hS hT
  exact ⟨T, hK, hS, hT, hWidths, hNeutral⟩

end ContinuousRectangleTilings.ProjectedArray

