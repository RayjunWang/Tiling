import Theorems.RectangleTilingsLongHoleExitFrame
import Theorems.RectangleTilingsSingleHoleContraction
import Theorems.RectangleTilingsExactRegionStretch
import Theorems.RectangleTilingsFaceFragmentBoxes

/-! Long-hole wrappers with clearance independent of the physical side bound. -/

set_option autoImplicit false
set_option maxHeartbeats 2700000
noncomputable section

namespace ContinuousRectangleTilings

private theorem stretch_extrudedBox (i : Fin 4) (φ : Fin 3 → ℤ → ℤ)
    (start : ℤ) (length : ℕ) (B : HalfOpenLatticeBox 3) :
    stretchedLatticeBox (Fin.insertNth (α := fun _ : Fin 4 => ℤ → ℤ) i id φ)
      (extrudedBox i start length B) = extrudedBox i start length (stretchedLatticeBox φ B) := by
  apply HalfOpenLatticeBox.ext <;> funext j <;>
    obtain he | ⟨k, rfl⟩ := Fin.eq_self_or_eq_succAbove i j
  · subst j
    simp [stretchedLatticeBox, extrudedBox_normal_lower]
  · simp [stretchedLatticeBox, extrudedBox_transverse_lower]
  · subst j
    simp [stretchedLatticeBox, extrudedBox_normal_upper]
  · simp [stretchedLatticeBox, extrudedBox_transverse_upper]

private theorem interval_le_stretched (φ : ℤ → ℤ) (hφ : StrictMono φ) {a b : ℤ} (hab : a ≤ b) :
    b - a ≤ φ b - φ a := by
  apply Int.leInduction (m := a) (motive := fun u _ => u - a ≤ φ u - φ a) ?_ ?_ b hab
  · simp
  · intro u _ ih
    have h := hφ (show u < u + 1 by omega)
    omega

/-- The physical hole may have arbitrarily large sides in the
projected box. The width and clearance thresholds are fixed before
those sides are given. The original long coordinate is kept literal. -/
theorem TwoAxisCondition.exists_uniform_longHoleWrapper_four {P : Finset (Box 4)}
    (hP : TwoAxisCondition P) (i : Fin 4) :
    ∃ D : ℕ, 0 < D ∧ ∀ (M : ℕ+) (hM : ∀ R ∈ P, ∀ j, (R j : ℕ) ∣ (M : ℕ)),
      D ≤ (M : ℕ) → ∃ minimum a K room gap : ℕ, 0 < minimum ∧ minimum ≤ a ∧
      ∀ (B physical : HalfOpenLatticeBox 3) (periodAxis exitAxis : Fin 3),
      physical.IsNestedIn B →
      (∀ j, (minimum : ℤ) ≤ physical.upper j - physical.lower j) →
      (∀ j, (room : ℤ) ≤ (physical.lower j - B.lower j) + (B.upper j - physical.upper j)) →
      ((M : ℕ) : ℤ) ∣ B.upper periodAxis - B.lower periodAxis →
      (∀ j, (physical.lower j = B.lower j ∨ (gap : ℤ) ≤ physical.lower j - B.lower j) ∧
        (physical.upper j = B.upper j ∨ (gap : ℤ) ≤ B.upper j - physical.upper j)) →
      physical.upper exitAxis + ((a * (M : ℕ) + gap : ℕ) : ℤ) ≤ B.upper exitAxis →
      ∀ (start : ℤ) (length : ℕ), 0 < length → (M : ℕ) ∣ length →
      ∃ (r : ℕ) (ports : Fin r → HalfOpenLatticeBox 4),
        let hole := extrudedRegion i start length physical.finsetCells
        let full := extrudedRegion i start length B.finsetCells
        let reserved := (Finset.univ : Finset (Fin r)).biUnion (fun p => (ports p).finsetCells)
        r ≤ K ∧
        (∀ p, (ports p).lower i = start ∧ (ports p).upper i = start + (length : ℤ) ∧
          (ports p).upper (i.succAbove exitAxis) = B.upper exitAxis ∧
          ∀ j ≠ i, (a : ℤ) ≤ (ports p).upper j - (ports p).lower j) ∧
        Pairwise (fun p q => Disjoint (ports p).finsetCells (ports q).finsetCells) ∧
        Disjoint hole reserved ∧ hole ∪ reserved ⊆ full ∧
        FiniteRegionTiling P (full \ (hole ∪ reserved)) := by
  classical
  obtain ⟨D, hD, build⟩ := hP.exists_filled_longHoleExport_at_upperFace_four i
  refine ⟨D, hD, fun M hM hDM => ?_⟩
  obtain ⟨minimum, a, K, hMin, hA, build⟩ := build M hM hDM
  obtain ⟨room, gap, build⟩ := build (minimum + (M : ℕ))
  refine ⟨minimum, a, K, room, gap, hMin, hA, ?_⟩
  intro B physical periodAxis exitAxis hNest hMinWidth hRoom hPeriod hBoundary hClear start length hLen hL
  obtain ⟨C⟩ := exists_singleHoleContraction B physical M minimum hMin hNest hMinWidth
  have hWide (j : Fin 3) : (room : ℤ) ≤ C.base.upper j - C.base.lower j := by
    have h₁ := C.lower_gap j
    have h₂ := C.upper_gap j
    have h₃ := (C.hole_width j).1
    have h₄ := hRoom j
    omega
  have hGap (j : Fin 3) :
      (C.hole.lower j = C.base.lower j ∨ (gap : ℤ) ≤ C.hole.lower j - C.base.lower j) ∧
      (C.hole.upper j = C.base.upper j ∨ (gap : ℤ) ≤ C.base.upper j - C.hole.upper j) := by
    have h₁ := C.lower_gap j
    have h₂ := C.upper_gap j
    obtain ⟨h₃, h₄⟩ := hBoundary j
    exact ⟨h₃.imp (fun _ => by omega) (fun h => h₁.symm ▸ h),
      h₄.imp (fun _ => by omega) (fun h => h₂.symm ▸ h)⟩
  have hPer : (M : ℤ) ∣ C.base.upper periodAxis - C.base.lower periodAxis := by
    have hEq : C.stretch periodAxis (C.base.upper periodAxis) - C.stretch periodAxis (C.base.lower periodAxis) =
        B.upper periodAxis - B.lower periodAxis := by
      change (stretchedLatticeBox C.stretch C.base).upper periodAxis -
        (stretchedLatticeBox C.stretch C.base).lower periodAxis = _
      rw [C.ambient_exact]
    have h := (C.admissible periodAxis).interval_modEq (C.base.lower periodAxis) (C.base.upper periodAxis)
    rw [hEq] at h
    exact Int.modEq_zero_iff_dvd.mp (h.symm.trans (Int.modEq_zero_iff_dvd.mpr hPeriod))
  have hEdge : C.hole.upper exitAxis + ((a * (M : ℕ) + gap : ℕ) : ℤ) ≤ C.base.upper exitAxis := by
    have h := C.upper_gap exitAxis
    omega
  obtain ⟨cap, W, hAxis, hLevel, T, _, hDis, hSub, hFill⟩ :=
    build C.base C.hole periodAxis exitAxis hWide hPer C.nested
      (fun j => ⟨(C.hole_width j).1, (C.hole_width j).2.le⟩) hGap hEdge start length hL
  let V := W.trim (a * (M : ℕ)) gap le_rfl
  have hLowerOwner : W.frame.lowerCell = false := by
    rcases W.incident with h | h
    · exact h.1
    · have hh := W.frame.upperFace
      rw [h.2, hAxis, hLevel] at hh
      simp only [Bool.false_eq_true, if_false] at hh
      have h₁ := (C.hole_width exitAxis).1
      have h₂ := C.nested exitAxis
      have hm : (0 : ℤ) < minimum := by exact_mod_cast hMin
      omega
  let fragments (j : Fin T.count) := clipBoxAtFace (T.boxes j) V.frame.axis V.frame.level false
  obtain ⟨hFrag, hWidth, hPair, _⟩ := T.literalFragments false
  change ((if V.frame.lowerCell then cap else C.base).finsetCells ∩ T.region =
    Finset.univ.biUnion (fun j => (fragments j).finsetCells)) at hFrag
  rw [show V.frame.lowerCell = false from hLowerOwner] at hFrag
  simp only [Bool.false_eq_true, if_false] at hFrag
  let φ := Fin.insertNth (α := fun _ : Fin 4 => ℤ → ℤ) i id C.stretch
  have hMono (j : Fin 4) : StrictMono (φ j) := by
    obtain he | ⟨k, rfl⟩ := Fin.eq_self_or_eq_succAbove i j
    · subst j
      simpa only [φ, Fin.insertNth_apply_same] using (strictMono_id : StrictMono (id : ℤ → ℤ))
    · simpa only [φ, Fin.insertNth_apply_succAbove] using C.increasing k
  have hPhase (j : Fin 4) : AdmissibleChargeMesh (M : ℕ) (φ j) := by
    obtain he | ⟨k, rfl⟩ := Fin.eq_self_or_eq_succAbove i j
    · subst j
      simp only [φ, Fin.insertNth_apply_same, AdmissibleChargeMesh, id_eq, add_sub_cancel_left, Int.ModEq.refl, implies_true]
    · simpa only [φ, Fin.insertNth_apply_succAbove] using C.admissible k
  let ports (j : Fin T.count) := extrudedBox i start length (stretchedLatticeBox C.stretch (fragments j))
  -- The compressed union stretches to the same number of literal output boxes.
  have hPorts : stretchFiniteRegion φ (extrudedRegion i start length (C.base.finsetCells ∩ T.region)) =
      Finset.univ.biUnion (fun j => (ports j).finsetCells) := by
    rw [hFrag, extrudedRegion_biUnion, stretchFiniteRegion_biUnion]
    apply Finset.biUnion_congr rfl
    intro j _
    rw [extrudedRegion_box, stretchFiniteRegion_box _ hMono, stretch_extrudedBox]
  have hWhole : stretchFiniteRegion φ (extrudedRegion i start length C.base.finsetCells) =
      extrudedRegion i start length B.finsetCells := by
    rw [extrudedRegion_box, stretchFiniteRegion_box _ hMono, stretch_extrudedBox, C.ambient_exact, extrudedRegion_box]
  have hHole : stretchFiniteRegion φ (extrudedRegion i start length C.hole.finsetCells) =
      extrudedRegion i start length physical.finsetCells := by
    rw [extrudedRegion_box, stretchFiniteRegion_box _ hMono, stretch_extrudedBox, C.physical_exact, extrudedRegion_box]
  refine ⟨T.count, ports, T.count_le, ?_, ?_, ?_, ?_, ?_⟩
  · intro p
    refine ⟨extrudedBox_normal_lower _ _ _ _, extrudedBox_normal_upper _ _ _ _, ?_, ?_⟩
    · have hp : (fragments p).upper exitAxis = C.base.upper exitAxis := by
        simp only [fragments, clipBoxAtFace, Bool.false_eq_true, if_false]
        rw [show V.frame.axis = exitAxis from hAxis, Function.update_self]
        exact hLevel
      change (extrudedBox i start length (stretchedLatticeBox C.stretch (fragments p))).upper
        (i.succAbove exitAxis) = B.upper exitAxis
      rw [extrudedBox_transverse_upper]
      change C.stretch exitAxis ((fragments p).upper exitAxis) = B.upper exitAxis
      rw [hp]
      change (stretchedLatticeBox C.stretch C.base).upper exitAxis = B.upper exitAxis
      rw [C.ambient_exact]
    · intro j hj
      obtain ⟨k, rfl⟩ := Fin.exists_succAbove_eq hj
      have hf : (a : ℤ) ≤ (fragments p).upper k - (fragments p).lower k := (hWidth p k).1
      have hw : (fragments p).lower k ≤ (fragments p).upper k := by omega
      change (a : ℤ) ≤ (extrudedBox i start length (stretchedLatticeBox C.stretch (fragments p))).upper
        (i.succAbove k) - (extrudedBox i start length (stretchedLatticeBox C.stretch (fragments p))).lower (i.succAbove k)
      rw [extrudedBox_transverse_upper, extrudedBox_transverse_lower]
      exact hf.trans (interval_le_stretched _ (C.increasing k) hw)
  · intro p q hpq
    have h := stretchFiniteRegion_disjoint C.increasing (hPair hpq)
    rw [stretchFiniteRegion_box _ C.increasing, stretchFiniteRegion_box _ C.increasing] at h
    rw [show (ports p).finsetCells = _ from (extrudedRegion_box _ _ _ _).symm,
      show (ports q).finsetCells = _ from (extrudedRegion_box _ _ _ _).symm]
    exact extrudedRegion_disjoint _ _ _ h
  · rw [← hHole, ← hPorts]
    exact stretchFiniteRegion_disjoint hMono hDis
  · rw [← hHole, ← hPorts, ← stretchFiniteRegion_union, ← hWhole]
    exact stretchFiniteRegion_mono φ hSub
  · have h := hFill.stretchFiniteRegion (M : ℕ) hM φ hMono hPhase
    rw [stretchFiniteRegion_sdiff φ hMono, stretchFiniteRegion_union, hWhole, hHole, hPorts] at h
    exact h

end ContinuousRectangleTilings
