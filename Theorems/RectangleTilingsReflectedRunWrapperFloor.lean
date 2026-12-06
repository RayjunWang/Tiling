import Theorems.RectangleTilingsReflectedStationaryCollars
import Theorems.RectangleTilingsDirectionalRunWrapperFloor
import Theorems.RectangleTilingsDirectionalAdmissibility
import Theorems.RectangleTilingsDirectionalRunWrapper
import Theorems.RectangleTilingsReflectedOuterCap

/-! Long physical runs adjoining the final cap emit inward. -/

set_option autoImplicit false
set_option maxHeartbeats 2600000
noncomputable section

namespace ContinuousRectangleTilings

/-- The lower-facing wrapper can include the actual final cap and its
adjoining event band. It leaves the original long run unchanged. -/
theorem TwoAxisCondition.exists_lower_directionalRunWrapper_four_withFloor_and_bound_and_transverseClearance {P : Finset (Box 4)}
    (hP : TwoAxisCondition P) (movie normal : Fin 4) (hne : normal ≠ movie) :
    ∃ threshold : ℕ, 0 < threshold ∧
      ∀ (M : ℕ+) (_hM : ∀ R ∈ P, ∀ j, (R j : ℕ) ∣ (M : ℕ)),
      threshold ≤ (M : ℕ) → ∀ floor : ℕ, ∃ minimum a K : ℕ, 0 < minimum ∧ floor ≤ minimum ∧ minimum ≤ a ∧
      ∀ gapFloor : ℕ, ∃ padding : ℕ,
      ∀ basePadding margin bound clearance : ℕ, padding ≤ basePadding →
      basePadding + (M : ℕ) + margin ≤ clearance →
      ∀ (ambient hole : HalfOpenLatticeBox 4),
      DirectionalHoleAdmissible ambient hole movie (M : ℕ) minimum bound clearance (.baseRun normal hne) →
      (∀ j ≠ normal, j ≠ movie → (bound : ℤ) < ambient.upper j - ambient.lower j) →
      ∀ (start finish : ℤ),
      ambient.lower movie ≤ start →
      start + (padding : ℤ) ≤ hole.lower movie →
      (finish = hole.upper movie ∨ hole.upper movie + (padding : ℤ) ≤ finish) →
      finish ≤ ambient.upper movie →
      ∃ (wrapper : HalfOpenLatticeBox 4) (r : ℕ) (ports : Fin r → HalfOpenLatticeBox 4),
        let reserved := (Finset.univ : Finset (Fin r)).biUnion (fun p => (ports p).finsetCells)
        wrapper.IsNestedIn ambient ∧ hole.IsNestedIn wrapper ∧
        wrapper.lower movie = start ∧ wrapper.upper movie = finish ∧
        wrapper.lower normal = hole.lower normal ∧ wrapper.upper normal = hole.upper normal ∧
        (∀ j ≠ movie, (M : ℤ) ∣ wrapper.upper j - wrapper.lower j) ∧
        (∀ j ≠ movie, j ≠ normal → wrapper.upper j - wrapper.lower j ≤
          ((bound + 2 * basePadding + (M : ℕ) : ℕ) : ℤ)) ∧
        r ≤ K ∧
        (∀ p, (ports p).lower normal = hole.lower normal ∧ (ports p).upper normal = hole.upper normal ∧
          (ports p).lower movie = start ∧ ∀ j ≠ normal, (a : ℤ) ≤ (ports p).upper j - (ports p).lower j) ∧
        (∀ p j, j ≠ normal → (ports p).upper j - (ports p).lower j ≤
          2 * ((a * (M : ℕ) : ℕ) : ℤ)) ∧
        (Pairwise fun p q => (ports p).SeparatedBy (ports q) (gapFloor : ℤ)) ∧
        (∀ p j, j ≠ normal → j ≠ movie →
          (gapFloor : ℤ) ≤ (ports p).lower j - ambient.lower j ∧
          (gapFloor : ℤ) ≤ ambient.upper j - (ports p).upper j) ∧
        (∀ p q j, j ≠ normal → j ≠ movie →
          (ports p).upper j - (ports q).lower j ≤ (padding : ℤ)) ∧
        Pairwise (fun p q => Disjoint (ports p).finsetCells (ports q).finsetCells) ∧
        Disjoint hole.finsetCells reserved ∧ hole.finsetCells ∪ reserved ⊆ wrapper.finsetCells ∧
        FiniteRegionTiling P (wrapper.finsetCells \ (hole.finsetCells ∪ reserved)) := by
  obtain ⟨threshold, hThreshold, compile⟩ := hP.exists_upper_directionalRunWrapper_four_withFloor_and_bound_and_transverseClearance movie normal hne
  refine ⟨threshold, hThreshold, fun M hM hLarge floor => ?_⟩
  obtain ⟨minimum, a, K, hMin, hFloor, hA, compile⟩ := compile M hM hLarge floor
  refine ⟨minimum, a, K, hMin, hFloor, hA, fun gapFloor => ?_⟩
  obtain ⟨padding, compile⟩ := compile gapFloor
  refine ⟨padding, ?_⟩
  intro basePadding margin bound clearance hBP hG ambient hole hGeom hWide start finish hStart hFront hBack hFinish
  let c := start + finish
  let A := ambient.reflect movie c
  let F := hole.reflect movie c
  have hLoOf (B : HalfOpenLatticeBox 4) : (B.reflect movie c).lower movie = c - B.upper movie := Function.update_self _ _ _
  have hHiOf (B : HalfOpenLatticeBox 4) : (B.reflect movie c).upper movie = c - B.lower movie := Function.update_self _ _ _
  have hWideA (j : Fin 4) (hj : j ≠ normal) (hj' : j ≠ movie) :
      (bound : ℤ) < A.upper j - A.lower j := by
    change (bound : ℤ) < (ambient.reflect movie c).upper j - (ambient.reflect movie c).lower j
    rw [ambient.reflect_width_eq movie c j]
    exact hWide j hj hj'
  have hStartA : A.lower movie ≤ start := by
    change (ambient.reflect movie c).lower movie ≤ start
    rw [hLoOf]
    dsimp only [c]
    omega
  have hStartF : start = F.lower movie ∨ start + (padding : ℤ) ≤ F.lower movie := by
    change start = (hole.reflect movie c).lower movie ∨ start + (padding : ℤ) ≤ (hole.reflect movie c).lower movie
    rw [hLoOf]
    dsimp only [c]
    exact hBack.imp (fun h => by omega) (fun h => by omega)
  have hEndF : F.upper movie + (padding : ℤ) ≤ finish := by
    change (hole.reflect movie c).upper movie + (padding : ℤ) ≤ finish
    rw [hHiOf]
    dsimp only [c]
    omega
  have hEndA : finish ≤ A.upper movie := by
    change finish ≤ (ambient.reflect movie c).upper movie
    rw [hHiOf]
    dsimp only [c]
    omega
  obtain ⟨W, r, raw, hW, hF, hLo, hHi, hNLo, hNHi, hPeriod, hBound, hr, hPorts, hPortBound, hProtected, hWall, hSpread,
    hPair, hSep, hSub, hFill⟩ :=
    compile basePadding margin bound clearance hBP hG A F (hGeom.reflect movie c)
      hWideA start finish hStartA hStartF hEndF hEndA
  let wrapper := W.reflect movie c
  let ports (p : Fin r) := (raw p).reflect movie c
  let old := Finset.univ.biUnion fun p => (raw p).finsetCells
  let new := Finset.univ.biUnion fun p => (ports p).finsetCells
  have hAmbient : A.reflect movie c = ambient := HalfOpenLatticeBox.axisReflection_involutive movie c ambient
  have hHole : F.reflect movie c = hole := HalfOpenLatticeBox.axisReflection_involutive movie c hole
  have hRead : reflectRegion movie c old = new := reflectRegion_biUnion_boxes _ _ _ _
  have hRawHole : reflectRegion movie c F.finsetCells = hole.finsetCells := by rw [reflectRegion_box, hHole]
  have hRawWrapper : reflectRegion movie c W.finsetCells = wrapper.finsetCells := reflectRegion_box _ _ _
  have hAt (B : HalfOpenLatticeBox 4) : (B.reflect movie c).lower normal = B.lower normal ∧
      (B.reflect movie c).upper normal = B.upper normal := by
    simp only [HalfOpenLatticeBox.reflect, Function.update_of_ne hne, and_self]
  refine ⟨wrapper, r, ports, ?_, ?_, ?_, ?_, (hAt W).1.trans (hNLo.trans (hAt hole).1),
    (hAt W).2.trans (hNHi.trans (hAt hole).2), ?_, ?_, hr, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · have h := hW.axisReflect movie c
    rw [hAmbient] at h
    exact h
  · have h := hF.axisReflect movie c
    rw [hHole] at h
    exact h
  · change (W.reflect movie c).lower movie = start
    rw [hLoOf, hHi]
    dsimp only [c]
    omega
  · change (W.reflect movie c).upper movie = finish
    rw [hHiOf, hLo]
    dsimp only [c]
    omega
  · intro j hj
    exact (W.reflect_width_eq movie c j).symm ▸ hPeriod j hj
  · intro j hj hm
    exact (W.reflect_width_eq movie c j).symm ▸ hBound j hj hm
  · intro p
    obtain ⟨hl, hh, hTop, hSide⟩ := hPorts p
    refine ⟨(hAt (raw p)).1.trans (hl.trans (hAt hole).1), (hAt (raw p)).2.trans (hh.trans (hAt hole).2), ?_,
      fun j hj => ((raw p).reflect_width_eq movie c j).symm ▸ hSide j hj⟩
    change ((raw p).reflect movie c).lower movie = start
    rw [hLoOf, hTop]
    dsimp only [c]
    omega
  · intro p j hj
    change ((raw p).reflect movie c).upper j - ((raw p).reflect movie c).lower j ≤
      2 * ((a * (M : ℕ) : ℕ) : ℤ)
    rw [(raw p).reflect_width_eq]
    exact hPortBound p j hj
  · intro p q hpq
    exact (hProtected hpq).reflect_same movie c
  · intro p j hn hm
    change (gapFloor : ℤ) ≤ ((raw p).reflect movie c).lower j - ambient.lower j ∧
      (gapFloor : ℤ) ≤ ambient.upper j - ((raw p).reflect movie c).upper j
    have h := hWall p j hn hm
    dsimp only [A] at h
    simpa only [HalfOpenLatticeBox.reflect, Function.update_of_ne hm] using h
  · intro p q j hn hm
    change ((raw p).reflect movie c).upper j - ((raw q).reflect movie c).lower j ≤ (padding : ℤ)
    simpa only [HalfOpenLatticeBox.reflect, Function.update_of_ne hm] using hSpread p q j hn hm
  · intro p q hn
    apply Finset.disjoint_left.mpr
    intro u hu hv
    change u ∈ ((raw p).reflect movie c).finsetCells at hu
    change u ∈ ((raw q).reflect movie c).finsetCells at hv
    rw [← reflectRegion_box, mem_reflectRegion] at hu hv
    exact Finset.disjoint_left.mp (hPair hn) hu hv
  · change Disjoint hole.finsetCells new
    rw [← hRawHole, ← hRead]
    apply Finset.disjoint_left.mpr
    intro v hv hw
    exact Finset.disjoint_left.mp hSep ((mem_reflectRegion _ _ _ _).mp hv) ((mem_reflectRegion _ _ _ _).mp hw)
  · change hole.finsetCells ∪ new ⊆ wrapper.finsetCells
    rw [← hRawHole, ← hRead, ← reflectRegion_union, ← hRawWrapper]
    intro v hv
    exact (mem_reflectRegion _ _ _ _).mpr (hSub ((mem_reflectRegion _ _ _ _).mp hv))
  · have h := hFill.reflect movie c
    change FiniteRegionTiling P (reflectRegion movie c (W.finsetCells \ (F.finsetCells ∪ old))) at h
    rw [reflectRegion_sdiff, reflectRegion_union, hRawWrapper, hRawHole, hRead] at h
    exact h

theorem TwoAxisCondition.exists_lower_directionalRunWrapper_four_withFloor_and_bound {P : Finset (Box 4)}
    (hP : TwoAxisCondition P) (movie normal : Fin 4) (hne : normal ≠ movie) :
    ∃ threshold : ℕ, 0 < threshold ∧
      ∀ (M : ℕ+) (_hM : ∀ R ∈ P, ∀ j, (R j : ℕ) ∣ (M : ℕ)),
      threshold ≤ (M : ℕ) → ∀ floor : ℕ, ∃ minimum a K : ℕ, 0 < minimum ∧ floor ≤ minimum ∧ minimum ≤ a ∧
      ∀ gapFloor : ℕ, ∃ padding : ℕ,
      ∀ basePadding margin bound clearance : ℕ, padding ≤ basePadding →
      basePadding + (M : ℕ) + margin ≤ clearance →
      ∀ (ambient hole : HalfOpenLatticeBox 4),
      DirectionalHoleAdmissible ambient hole movie (M : ℕ) minimum bound clearance (.baseRun normal hne) →
      (∀ j ≠ normal, j ≠ movie → (bound : ℤ) < ambient.upper j - ambient.lower j) →
      ∀ (start finish : ℤ),
      ambient.lower movie ≤ start →
      start + (padding : ℤ) ≤ hole.lower movie →
      (finish = hole.upper movie ∨ hole.upper movie + (padding : ℤ) ≤ finish) →
      finish ≤ ambient.upper movie →
      ∃ (wrapper : HalfOpenLatticeBox 4) (r : ℕ) (ports : Fin r → HalfOpenLatticeBox 4),
        let reserved := (Finset.univ : Finset (Fin r)).biUnion (fun p => (ports p).finsetCells)
        wrapper.IsNestedIn ambient ∧ hole.IsNestedIn wrapper ∧
        wrapper.lower movie = start ∧ wrapper.upper movie = finish ∧
        wrapper.lower normal = hole.lower normal ∧ wrapper.upper normal = hole.upper normal ∧
        (∀ j ≠ movie, (M : ℤ) ∣ wrapper.upper j - wrapper.lower j) ∧
        (∀ j ≠ movie, j ≠ normal → wrapper.upper j - wrapper.lower j ≤
          ((bound + 2 * basePadding + (M : ℕ) : ℕ) : ℤ)) ∧
        r ≤ K ∧
        (∀ p, (ports p).lower normal = hole.lower normal ∧ (ports p).upper normal = hole.upper normal ∧
          (ports p).lower movie = start ∧ ∀ j ≠ normal, (a : ℤ) ≤ (ports p).upper j - (ports p).lower j) ∧
        (∀ p j, j ≠ normal → (ports p).upper j - (ports p).lower j ≤
          2 * ((a * (M : ℕ) : ℕ) : ℤ)) ∧
        (Pairwise fun p q => (ports p).SeparatedBy (ports q) (gapFloor : ℤ)) ∧
        (∀ p q j, j ≠ normal → j ≠ movie →
          (ports p).upper j - (ports q).lower j ≤ (padding : ℤ)) ∧
        Pairwise (fun p q => Disjoint (ports p).finsetCells (ports q).finsetCells) ∧
        Disjoint hole.finsetCells reserved ∧ hole.finsetCells ∪ reserved ⊆ wrapper.finsetCells ∧
        FiniteRegionTiling P (wrapper.finsetCells \ (hole.finsetCells ∪ reserved)) := by
  obtain ⟨D, hD, make⟩ := hP.exists_lower_directionalRunWrapper_four_withFloor_and_bound_and_transverseClearance movie normal hne
  refine ⟨D, hD, fun M hM hDM floor => ?_⟩
  obtain ⟨minimum, a, K, hMin, hFloor, hA, make⟩ := make M hM hDM floor
  refine ⟨minimum, a, K, hMin, hFloor, hA, fun gapFloor => ?_⟩
  obtain ⟨padding, make⟩ := make gapFloor
  refine ⟨padding, ?_⟩
  intro basePadding margin bound clearance hPad hClear A B hGeom hWide start finish hStart hLo hHi hFinish
  obtain ⟨W, r, ports, hW, hB, hL, hU, hNL, hNU, hPeriod, hWidth, hr, hPorts, hBound,
    hPairGap, _, hSpread, hPair, hDis, hFit, hPositive⟩ :=
    make basePadding margin bound clearance hPad hClear A B hGeom hWide start finish hStart hLo hHi hFinish
  exact ⟨W, r, ports, hW, hB, hL, hU, hNL, hNU, hPeriod, hWidth, hr, hPorts, hBound,
    hPairGap, hSpread, hPair, hDis, hFit, hPositive⟩

theorem TwoAxisCondition.exists_lower_directionalRunWrapper_four_withFloor {P : Finset (Box 4)}
    (hP : TwoAxisCondition P) (movie normal : Fin 4) (hne : normal ≠ movie) :
    ∃ threshold : ℕ, 0 < threshold ∧
      ∀ (M : ℕ+) (_hM : ∀ R ∈ P, ∀ j, (R j : ℕ) ∣ (M : ℕ)),
      threshold ≤ (M : ℕ) → ∀ floor : ℕ, ∃ minimum padding a K : ℕ, 0 < minimum ∧ floor ≤ minimum ∧ minimum ≤ a ∧
      ∀ basePadding margin bound clearance : ℕ, padding ≤ basePadding →
      basePadding + (M : ℕ) + margin ≤ clearance →
      ∀ (ambient hole : HalfOpenLatticeBox 4),
      DirectionalHoleAdmissible ambient hole movie (M : ℕ) minimum bound clearance (.baseRun normal hne) →
      (∀ j ≠ normal, j ≠ movie → (bound : ℤ) < ambient.upper j - ambient.lower j) →
      ∀ (start finish : ℤ),
      ambient.lower movie ≤ start →
      start + (padding : ℤ) ≤ hole.lower movie →
      (finish = hole.upper movie ∨ hole.upper movie + (padding : ℤ) ≤ finish) →
      finish ≤ ambient.upper movie →
      ∃ (wrapper : HalfOpenLatticeBox 4) (r : ℕ) (ports : Fin r → HalfOpenLatticeBox 4),
        let reserved := (Finset.univ : Finset (Fin r)).biUnion (fun p => (ports p).finsetCells)
        wrapper.IsNestedIn ambient ∧ hole.IsNestedIn wrapper ∧
        wrapper.lower movie = start ∧ wrapper.upper movie = finish ∧
        wrapper.lower normal = hole.lower normal ∧ wrapper.upper normal = hole.upper normal ∧
        (∀ j ≠ movie, (M : ℤ) ∣ wrapper.upper j - wrapper.lower j) ∧
        (∀ j ≠ movie, j ≠ normal → wrapper.upper j - wrapper.lower j ≤
          ((bound + 2 * basePadding + (M : ℕ) : ℕ) : ℤ)) ∧
        r ≤ K ∧
        (∀ p, (ports p).lower normal = hole.lower normal ∧ (ports p).upper normal = hole.upper normal ∧
          (ports p).lower movie = start ∧ ∀ j ≠ normal, (a : ℤ) ≤ (ports p).upper j - (ports p).lower j) ∧
        Pairwise (fun p q => Disjoint (ports p).finsetCells (ports q).finsetCells) ∧
        Disjoint hole.finsetCells reserved ∧ hole.finsetCells ∪ reserved ⊆ wrapper.finsetCells ∧
        FiniteRegionTiling P (wrapper.finsetCells \ (hole.finsetCells ∪ reserved)) := by
  obtain ⟨D, hD, make⟩ := hP.exists_lower_directionalRunWrapper_four_withFloor_and_bound movie normal hne
  refine ⟨D, hD, fun M hM hDM floor => ?_⟩
  obtain ⟨minimum, a, K, hMin, hFloor, hA, make⟩ := make M hM hDM floor
  obtain ⟨padding, make⟩ := make floor
  refine ⟨minimum, padding, a, K, hMin, hFloor, hA, ?_⟩
  intro basePadding margin bound clearance hPad hClear ambient hole hGeom hWide start finish hStart hLo hHi hFinish
  obtain ⟨W, r, ports, hW, hH, hL, hU, hNL, hNU, hPeriod, hWidth, hr, hPorts, _, _, _, hPair, hDis, hFit, hPositive⟩ :=
    make basePadding margin bound clearance hPad hClear ambient hole hGeom hWide start finish hStart hLo hHi hFinish
  exact ⟨W, r, ports, hW, hH, hL, hU, hNL, hNU, hPeriod, hWidth, hr, hPorts, hPair, hDis, hFit, hPositive⟩

end ContinuousRectangleTilings
