import Theorems.RectangleTilingsArithmetic
import Theorems.RectangleTilingsLayer
import Mathlib.Algebra.BigOperators.Fin

set_option autoImplicit false

namespace ContinuousRectangleTilings

@[simp] theorem padBox_castAdd {r k : ℕ} (R : Box r) (i : Fin r) :
    padBox (k := k) R (i.castAdd k) = R i :=
  Fin.append_left _ _ _

@[simp] theorem padBox_natAdd {r k : ℕ} (R : Box r) (i : Fin k) :
    padBox (k := k) R (i.natAdd r) = 1 :=
  Fin.append_right _ _ _

private theorem mem_padPalette_of_mem {r : ℕ} {P : Finset (Box r)}
    {R : Box r} (hR : R ∈ P) (k : ℕ) :
    padBox (k := k) R ∈ padPalette P k :=
  Finset.mem_map_of_mem _ hR

@[simp] theorem padPalette_nonempty {r k : ℕ} {P : Finset (Box r)} :
    (padPalette P k).Nonempty ↔ P.Nonempty :=
  Finset.map_nonempty

@[simp] theorem volume_padBox {r k : ℕ} (R : Box r) :
    volume (padBox (k := k) R) = volume R := by
  unfold volume
  rw [Fin.prod_univ_add]
  simp

@[simp] theorem volumeGCDOne_padPalette {r k : ℕ} {P : Finset (Box r)} :
    VolumeGCDOne (padPalette P k) ↔ VolumeGCDOne P := by
  have h : (padPalette P k).gcd volume = P.gcd volume := by
    apply Nat.dvd_antisymm
    · apply Finset.dvd_gcd
      intro R hR
      simpa using Finset.gcd_dvd (f := volume) (mem_padPalette_of_mem hR k)
    · apply Finset.dvd_gcd
      intro R hR
      obtain ⟨A, hA, rfl⟩ := Finset.mem_map.mp hR
      change P.gcd volume ∣ volume (padBox (k := k) A)
      simpa using Finset.gcd_dvd (f := volume) hA
  simp [VolumeGCDOne, h]

/-- Adding unit sides preserves the two-axis criterion under the volume condition. -/
theorem TwoAxisCondition.padPalette {r : ℕ} {P : Finset (Box r)}
    (hP : TwoAxisCondition P) (hne : P.Nonempty) (hV : VolumeGCDOne P) (k : ℕ) :
    TwoAxisCondition (ContinuousRectangleTilings.padPalette P k) := by
  intro i j
  refine Fin.addCases (fun i => ?_) (fun i => ?_) i
  · refine Fin.addCases (fun j => ?_) (fun j => ?_) j
    · intro hij p q hp hq
      have hdiff : i ≠ j := fun h => hij (congrArg (Fin.castAdd k) h)
      obtain ⟨R, hR, hip, hjq⟩ := hP i j hdiff p q hp hq
      exact ⟨padBox R, mem_padPalette_of_mem hR k, by simpa using hip,
        by simpa using hjq⟩
    · intro _ p q hp hq
      obtain ⟨R, hR, hip⟩ := hV.exists_axis_not_dvd i hp
      exact ⟨padBox R, mem_padPalette_of_mem hR k, by simpa using hip,
        by simpa using hq.not_dvd_one⟩
  · refine Fin.addCases (fun j => ?_) (fun j => ?_) j
    · intro _ p q hp hq
      obtain ⟨R, hR, hjq⟩ := hV.exists_axis_not_dvd j hq
      exact ⟨padBox R, mem_padPalette_of_mem hR k, by simpa using hp.not_dvd_one,
        by simpa using hjq⟩
    · intro _ p q hp hq
      obtain ⟨R, hR⟩ := hne
      exact ⟨padBox R, mem_padPalette_of_mem hR k, by simpa using hp.not_dvd_one,
        by simpa using hq.not_dvd_one⟩

/-- The sufficient direction in dimension four implies it throughout dimensions one to four. -/
theorem sufficient_through_four_of_four
    (hfour : ∀ P : Finset (Box 4),
      P.Nonempty → VolumeGCDOne P → TwoAxisCondition P → HasContinuousTiling P)
    {d : ℕ} (hd : 1 ≤ d) (hd4 : d ≤ 4) {P : Finset (Box d)} (hne : P.Nonempty)
    (hV : VolumeGCDOne P) (hP : TwoAxisCondition P) : HasContinuousTiling P := by
  have href (n : ℕ) (hn : n = 4) : ∀ Q : Finset (Box n),
      Q.Nonempty → VolumeGCDOne Q → TwoAxisCondition Q → HasContinuousTiling Q := by
    subst n
    exact hfour
  have hdim : d + (4 - d) = 4 := Nat.add_sub_of_le hd4
  apply hasContinuousTiling_of_padPalette (k := 4 - d) hd
  exact href _ hdim (padPalette P (4 - d)) (padPalette_nonempty.mpr hne)
    (volumeGCDOne_padPalette.mpr hV) (hP.padPalette hne hV _)

end ContinuousRectangleTilings
