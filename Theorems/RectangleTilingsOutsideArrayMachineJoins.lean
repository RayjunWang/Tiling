import Theorems.RectangleTilingsOutsideArrayEndpoints

/-! Exact joins from the fixed periodic machine to the actual outside arrays. -/

set_option autoImplicit false
set_option maxHeartbeats 2300000
noncomputable section

namespace ContinuousRectangleTilings.ProjectedArray

open scoped Classical

variable {P : Finset (Box 4)} {movie : Fin 4} {scale : ℕ}

/-- Match the literal outside keys after any period-divisible height shift. -/
theorem outsideArrayMachine_phaseMatched_of_shift (M : ℕ+) (n shift : ℕ) (hShift : (M : ℕ) ∣ shift)
    (t : Fin n → ArrayTrack P) (a : Fin n → Atom P)
    (A B L R : ArrayBoundary P movie scale)
    (hInput : ArrayTrack.inputInventory ((Finset.univ : Finset (Fin n)).val.map t) = A.residueInventory M)
    (hOutput : ArrayTrack.outputInventory ((Finset.univ : Finset (Fin n)).val.map t) M movie = B.residueInventory M)
    (hHeight : ∀ j, (t j).source.height < (M : ℕ))
    (hFixed : ∀ j, (t j).kind = .input ∨ (t j).kind = .output → a j = (t j).source)
    (hInputKeys : ((Finset.univ.filter fun j => (t j).kind = .input).image fun j => (a j).carrier) = A.carriers)
    (hOutputKeys : ((Finset.univ.filter fun j => (t j).kind = .output).image fun j => (a j).carrier) = B.carriers)
    (hL : L.carriers = ((Finset.univ.filter fun j => (t j).kind = .input).image fun j => (a j).carrier))
    (hR : R.carriers = ((Finset.univ.filter fun j => (t j).kind = .output).image fun j => (a j).carrier))
    (hLH : ∀ j, (t j).kind = .input → L.height (a j).carrier = (t j).source.height)
    (hRH : ∀ j, (t j).kind = .output →
      R.height (a j).carrier = shift + (((t j).after movie).height % (M : ℕ))) :
    ArrayBoundary.PhaseMatched (M : ℕ) A L ∧ ArrayBoundary.PhaseMatched (M : ℕ) R B := by
  have hLA : L.carriers = A.carriers := hL.trans hInputKeys
  have hRB : R.carriers = B.carriers := hR.trans hOutputKeys
  constructor
  · refine ⟨hLA.symm, ?_⟩
    intro p hp
    have hpL : p ∈ L.carriers := by rw [hLA]; exact hp
    rw [hL] at hpL
    obtain ⟨j, hj, hKey⟩ := Finset.mem_image.mp hpL
    have hi := (Finset.mem_filter.mp hj).2
    have hRead := ArrayTrack.input_source_readback M A Finset.univ t hInput j (Finset.mem_univ _) hi
    have hSourceKey : (t j).source.carrier = p :=
      (congrArg Atom.carrier (hFixed j (Or.inl hi))).symm.trans hKey
    have hh := congrArg Atom.height hRead.2
    change (t j).source.height = A.height (t j).source.carrier % (M : ℕ) at hh
    rw [hSourceKey] at hh
    have hPlaced := hLH j hi
    rw [hKey] at hPlaced
    rw [hPlaced, hh]
    simp only [Nat.ModEq, Nat.mod_mod]
  · refine ⟨hRB, ?_⟩
    intro p hp
    rw [hR] at hp
    obtain ⟨j, hj, hKey⟩ := Finset.mem_image.mp hp
    have ho := (Finset.mem_filter.mp hj).2
    have hRead := ArrayTrack.output_source_readback M B Finset.univ t hOutput j (Finset.mem_univ _) ho (hHeight j)
    have hSourceKey : (t j).source.carrier = p :=
      (congrArg Atom.carrier (hFixed j (Or.inr ho))).symm.trans hKey
    have hh := congrArg Atom.height hRead.2
    change (t j).source.height = B.height (t j).source.carrier % (M : ℕ) at hh
    rw [hSourceKey] at hh
    have hPlaced := hRH j ho
    rw [hKey] at hPlaced
    rw [hPlaced]
    have hAfter : (t j).after movie = (t j).source := by simp only [ArrayTrack.after, ho, reduceCtorEq, if_false]
    have hResidue : Nat.ModEq (M : ℕ) (((t j).after movie).height % (M : ℕ)) (B.height p) := by
      rw [hAfter, hh]
      simp only [Nat.ModEq, Nat.mod_mod]
    have hPeriod : Nat.ModEq (M : ℕ) shift 0 := (Nat.modEq_zero_iff_dvd).mpr hShift
    simpa only [zero_add] using hPeriod.add hResidue

/-- The grid compiler's external states join to the literal outside
arrays. The outgoing `(H+H)` time shift is retained and its period is
used explicitly; external anchors are never replaced by phase residues. -/
theorem outsideArrayMachine_phaseMatched (M : ℕ+) (n H : ℕ) (hH : (M : ℕ) ∣ H)
    (t : Fin n → ArrayTrack P) (a : Fin n → Atom P)
    (A B L R : ArrayBoundary P movie scale)
    (hInput : ArrayTrack.inputInventory ((Finset.univ : Finset (Fin n)).val.map t) = A.residueInventory M)
    (hOutput : ArrayTrack.outputInventory ((Finset.univ : Finset (Fin n)).val.map t) M movie = B.residueInventory M)
    (hHeight : ∀ j, (t j).source.height < (M : ℕ))
    (hFixed : ∀ j, (t j).kind = .input ∨ (t j).kind = .output → a j = (t j).source)
    (hInputKeys : ((Finset.univ.filter fun j => (t j).kind = .input).image fun j => (a j).carrier) = A.carriers)
    (hOutputKeys : ((Finset.univ.filter fun j => (t j).kind = .output).image fun j => (a j).carrier) = B.carriers)
    (hL : L.carriers = ((Finset.univ.filter fun j => (t j).kind = .input).image fun j => (a j).carrier))
    (hR : R.carriers = ((Finset.univ.filter fun j => (t j).kind = .output).image fun j => (a j).carrier))
    (hLH : ∀ j, (t j).kind = .input → L.height (a j).carrier = (t j).source.height)
    (hRH : ∀ j, (t j).kind = .output →
      R.height (a j).carrier = (H + H) + (((t j).after movie).height % (M : ℕ))) :
    ArrayBoundary.PhaseMatched (M : ℕ) A L ∧ ArrayBoundary.PhaseMatched (M : ℕ) R B := by
  exact outsideArrayMachine_phaseMatched_of_shift M n (H + H) (dvd_add hH hH) t a A B L R
    hInput hOutput hHeight hFixed hInputKeys hOutputKeys hL hR hLH hRH

end ContinuousRectangleTilings.ProjectedArray
