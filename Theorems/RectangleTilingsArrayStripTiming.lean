import Theorems.RectangleTilingsArrayTrackUpdateBoundary

/-! Literal phase representatives for both orientations of the array room. -/

set_option autoImplicit false
noncomputable section

namespace ContinuousRectangleTilings.ProjectedArray

variable {P : Finset (Box 4)}

def parallelArrayStripMode (M : ℕ+) (literal : ℕ → ℕ) : Fin ((M : ℕ) + 1) → Option ℕ :=
  Fin.cases none (fun j => some (if j.val = 0 then 0 else literal j.val))

theorem parallelArrayStripMode_zero (M : ℕ+) (literal : ℕ → ℕ) :
    parallelArrayStripMode M literal 0 = none := by simp [parallelArrayStripMode]

theorem parallelArrayStripMode_succ (M : ℕ+) (literal : ℕ → ℕ) (r : Fin (M : ℕ)) :
    parallelArrayStripMode M literal r.succ = some (if r.val = 0 then 0 else literal r.val) := by
  simp [parallelArrayStripMode]

theorem ArrayTrack.birthMode_height_phase (M : ℕ+) (t : ArrayTrack P) (offset : ℕ)
    (hOffset : (M : ℕ) ∣ offset) (hHeight : t.source.height < (M : ℕ)) :
    Nat.ModEq (M : ℕ) ((parallelArrayStripMode M (offset + ·) (t.birthRow M)).getD t.source.height)
      t.source.height := by
  by_cases hInput : t.kind = .input
  · rw [(t.birthRow_eq_zero_iff M).mpr hInput, parallelArrayStripMode_zero]
    exact Nat.ModEq.refl _
  · let r : Fin (M : ℕ) := ⟨t.source.height, hHeight⟩
    have hr : t.birthRow M = r.succ := (t.birthRow_eq_succ_iff M r hHeight).mpr ⟨hInput, rfl⟩
    rw [hr, parallelArrayStripMode_succ]
    change Nat.ModEq (M : ℕ) (if t.source.height = 0 then 0 else offset + t.source.height) t.source.height
    by_cases h : t.source.height = 0
    · simp [h, Nat.ModEq.refl]
    · rw [if_neg h]
      simpa only [zero_add] using hOffset.modEq_zero_nat.add (Nat.ModEq.refl t.source.height)

theorem ArrayTrack.deathMode_height_phase (M : ℕ+) (i : Fin 4) (t : ArrayTrack P) (offset H : ℕ)
    (hOff : (M : ℕ) ∣ offset) (hH : (M : ℕ) ∣ H) (hRange : offset + (M : ℕ) ≤ H) :
    let residue := (t.after i).height % (M : ℕ)
    let mirrored := (parallelArrayStripMode M (fun r => H - (offset + r)) (t.deathColumn M i)).getD
      (H - residue)
    Nat.ModEq (M : ℕ) (H - mirrored) (t.after i).height := by
  intro residue mirrored
  have hr : residue < (M : ℕ) := Nat.mod_lt _ M.pos
  have he : Nat.ModEq (M : ℕ) residue (t.after i).height := Nat.mod_mod _ _
  by_cases hOut : t.kind = .output
  · have ho := (t.deathColumn_eq_zero_iff M i).mpr hOut
    have hRead : mirrored = H - residue := by simp only [mirrored, ho, parallelArrayStripMode_zero, Option.getD_none]
    rw [hRead, Nat.sub_sub_self (by omega)]
    exact he
  · let r : Fin (M : ℕ) := ⟨residue, hr⟩
    have hs : t.deathColumn M i = r.succ := (t.deathColumn_eq_succ_iff M i r).mpr ⟨hOut, rfl⟩
    by_cases hz : residue = 0
    · have hRead : mirrored = 0 := by
        simp only [mirrored, hs, parallelArrayStripMode_succ, r, hz, if_true, Option.getD_some]
      rw [hRead, Nat.sub_zero]
      exact hH.modEq_zero_nat.trans (hz ▸ he)
    · have hRead : mirrored = H - (offset + residue) := by
        simp only [mirrored, hs, parallelArrayStripMode_succ, r, hz, if_false, Option.getD_some]
      rw [hRead, Nat.sub_sub_self (by omega)]
      exact (by simpa only [zero_add] using hOff.modEq_zero_nat.add (Nat.ModEq.refl residue) :
        Nat.ModEq (M : ℕ) (offset + residue) residue).trans he

end ContinuousRectangleTilings.ProjectedArray

