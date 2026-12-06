import Theorems.RectangleTilingsAllocatedDirectionalRuns
import Theorems.RectangleTilingsCapForeignRunGeometry
import Theorems.RectangleTilingsScheduledRunFootprint

/-! Extract the exact mixed projected cap inventory from its physical
slice and the complete scheduled wrappers. -/

set_option autoImplicit false
set_option maxHeartbeats 5000000

noncomputable section

namespace ContinuousRectangleTilings

noncomputable def physicalCapInventory {ι : Type} (I : Finset ι) (A : HalfOpenLatticeBox 4)
    (B : ι → HalfOpenLatticeBox 4) (movie : Fin 4) (upper : Bool) : Finset ι := by
  classical
  exact I.filter (fun p => if upper then (B p).upper movie = A.upper movie
    else (B p).lower movie = A.lower movie)

theorem mem_physicalCapInventory {ι : Type} (I : Finset ι) (A : HalfOpenLatticeBox 4)
    (B : ι → HalfOpenLatticeBox 4) (movie : Fin 4) (upper : Bool) (p : ι) :
    p ∈ physicalCapInventory I A B movie upper ↔ p ∈ I ∧
      (if upper then (B p).upper movie = A.upper movie else (B p).lower movie = A.lower movie) := by
  classical
  simp only [physicalCapInventory, Finset.mem_filter]

theorem exists_scheduledCapInputFootprints_of_geometry_four {P : Finset (Box 4)} (hP : TwoAxisCondition P)
    (M : ℕ+) (hM : ∀ R ∈ P, ∀ j, (R j : ℕ) ∣ (M : ℕ))
    {ι β : Type} (I : Finset ι) (A : HalfOpenLatticeBox 4) (B : ι → HalfOpenLatticeBox 4)
    (movie : Fin 4) (kind : ι → DirectionalHoleKind movie) (assign : PhysicalRunIndex I kind → β)
    (band : β → EventInterval) (g0 B0 G bottom top expansion separation shortGap : ℕ)
    (pack : ∀ p : PhysicalRunIndex I kind,
      ScheduledRunFootprint A (B p.val) movie (physicalRunAxis p).val M bottom top expansion (band (assign p)))
    (hPhys : ∀ p ∈ I, DirectionalHoleAdmissible A (B p) movie M g0 B0 G (kind p))
    (hSep : (I : Set ι).Pairwise fun p q => (B p).SeparatedBy (B q) (G : ℤ))
    (hZero : finiteRegionCharge P (A.finsetCells \ I.biUnion (fun p => (B p).finsetCells)) = 0)
    (hSepBudget : separation + 2 * expansion ≤ G) (hShortBudget : shortGap + expansion ≤ G)
    (upper : Bool) (height : ℕ) (hHeight : height < g0) (z : ℤ)
    (hInside : A.lower movie ≤ z ∧ z < A.upper movie)
    (hz : if upper then A.upper movie - (height : ℤ) ≤ z ∧ z < A.upper movie
      else A.lower movie ≤ z ∧ z < A.lower movie + (height : ℤ)) :
    let J := physicalCapInventory I A B movie upper
    let ambient := projectedLatticeBox A movie
    ∃ Q : ι → HalfOpenLatticeBox 3, ∃ normal : ι → Fin 3,
      (∀ p ∈ J, (Q p).IsNestedIn ambient) ∧
      (∀ p ∈ J, ∀ j, (g0 : ℤ) ≤ (Q p).upper j - (Q p).lower j) ∧
      ((J : Set ι).Pairwise fun p q => (Q p).SeparatedBy (Q q) (separation : ℤ)) ∧
      finiteRegionCharge (deleteAxisPalette P movie) (ambient.finsetCells \ J.biUnion (fun p => (Q p).finsetCells)) = 0 ∧
      (∀ p ∈ J, (kind p).isBaseRun = false → Q p = projectedLatticeBox (B p) movie) ∧
      (∀ p (hpJ : p ∈ J) (hp : (kind p).isBaseRun = true), let r : PhysicalRunIndex I kind :=
          ⟨p, ((mem_physicalCapInventory I A B movie upper p).mp hpJ).1, hp⟩
        Q p = projectedLatticeBox (pack r).reserve movie ∧
        movie.succAbove (normal p) = (physicalRunAxis r).val ∧
        (∀ j, (M : ℤ) ∣ (Q p).upper j - (Q p).lower j) ∧
        (∀ j ≠ normal p, (Q p).upper j - (Q p).lower j ≤ (expansion : ℤ)) ∧
        ∀ j, let need : ℤ := ((if j = normal p then g0 else shortGap : ℕ) : ℤ)
          ((Q p).lower j = ambient.lower j ∨ need ≤ (Q p).lower j - ambient.lower j) ∧
          ((Q p).upper j = ambient.upper j ∨ need ≤ ambient.upper j - (Q p).upper j)) := by
  classical
  intro J ambient
  let W (p : ι) := if hp : p ∈ I ∧ (kind p).isBaseRun = true then (pack ⟨p, hp⟩).reserve else B p
  let Q (p : ι) := projectedLatticeBox (W p) movie
  let normal (p : ι) : Fin 3 := if hp : p ∈ I ∧ (kind p).isBaseRun = true then
     (Fin.exists_succAbove_eq (physicalRunAxis (⟨p, hp⟩ : PhysicalRunIndex I kind)).property).choose else 0
  have info (p : ι) (hp : p ∈ J) := (mem_physicalCapInventory I A B movie upper p).mp hp
  have hBN (p : ι) (hp : p ∈ I) : (projectedLatticeBox (B p) movie).IsNestedIn ambient :=
    fun j => (hPhys p hp).nested (movie.succAbove j)
  have hW (p : ι) (hp : p ∈ I) (hRun : (kind p).isBaseRun = true) :
      W p = (pack ⟨p, hp, hRun⟩).reserve := dif_pos ⟨hp, hRun⟩
  have hNo (p : ι) (h : (kind p).isBaseRun = false) : W p = B p := by
    simp [W, h]
  have hN (p : ι) (hp : p ∈ I) : (Q p).IsNestedIn ambient := by
    cases h : (kind p).isBaseRun
    · simpa only [Q, hNo p h] using hBN p hp
    · simpa only [Q, hW p hp h] using (pack ⟨p, hp, h⟩).geometry.projected_nested
  have hIn (p : ι) (hp : p ∈ I) :
      (projectedLatticeBox (B p) movie).IsNestedIn (Q p) := by
    cases h : (kind p).isBaseRun
    · rw [show Q p = projectedLatticeBox (B p) movie from congrArg (fun T => projectedLatticeBox T movie) (hNo p h)]
      exact fun j => ⟨le_rfl, (hBN p hp j).2.1, le_rfl⟩
    · rw [show Q p = projectedLatticeBox (pack ⟨p, hp, h⟩).reserve movie from
        congrArg (fun T => projectedLatticeBox T movie) (hW p hp h)]
      exact fun j => (pack ⟨p, hp, h⟩).geometry.contains_hole (movie.succAbove j)
  have hGrowth (p : ι) (hp : p ∈ I) (j : Fin 3) :
      (projectedLatticeBox (B p) movie).lower j - (Q p).lower j ≤ (expansion : ℤ) ∧
      (Q p).upper j - (projectedLatticeBox (B p) movie).upper j ≤ (expansion : ℤ) := by
    cases h : (kind p).isBaseRun
    · simp [Q, hNo p h]
    · simpa only [Q, hW p hp h] using
        (pack ⟨p, hp, h⟩).geometry.transverse_expansion (movie.succAbove j) (Fin.succAbove_ne _ _)
  have hRawSep : (J : Set ι).Pairwise fun p q => (projectedLatticeBox (B p) movie).SeparatedBy
      (projectedLatticeBox (B q) movie) (G : ℤ) := by
    intro p hp q hq hne
    obtain ⟨j, hj⟩ := hSep (info p hp).1 (info q hq).1 hne
    obtain he | ⟨l, rfl⟩ := Fin.eq_self_or_eq_succAbove movie j
    · subst j
      have hPz := ((hPhys p (info p hp).1).cap_active_iff upper height hHeight z hz).mpr (info p hp).2
      have hQz := ((hPhys q (info q hq).1).cap_active_iff upper height hHeight z hz).mpr (info q hq).2
      have hG := Int.natCast_nonneg G
      rcases hj with h | h <;> omega
    · exact ⟨l, hj⟩
  have hGuard : (J : Set ι).Pairwise fun p q => (Q p).SeparatedBy (Q q) (separation : ℤ) := by
    intro p hp q hq hne
    have h := hRawSep hp hq hne
    have hGap : (separation : ℤ) + expansion + expansion ≤ G := by
      have hh := Int.ofNat_le.mpr hSepBudget
      push_cast at hh
      omega
    exact (h.lower_gap hGap).expanded_both (hGrowth p (info p hp).1) (hGrowth q (info q hq).1)
  let palette := ContinuousRectangleTilings.deleteAxisPalette P movie
  have hPM (R : Box 3) (hR : R ∈ palette) (j : Fin 3) : (R j : ℕ) ∣ (M : ℕ) := by
    obtain ⟨T, hT, rfl⟩ := Finset.mem_image.mp hR
    exact hM T hT (movie.succAbove j)
  have dir (p : ι) (hp : p ∈ I) (hr : (kind p).isBaseRun = true) :
      movie.succAbove (normal p) = (physicalRunAxis (⟨p, hp, hr⟩ : PhysicalRunIndex I kind)).val := by
    have h := (Fin.exists_succAbove_eq
      (physicalRunAxis (⟨p, hp, hr⟩ : PhysicalRunIndex I kind)).property).choose_spec
    simpa only [normal, dif_pos (And.intro hp hr)] using h
  have hEach (p : ι) (hp : p ∈ J) : finiteRegionCharge palette (Q p).finsetCells =
      finiteRegionCharge palette (projectedLatticeBox (B p) movie).finsetCells := by
    have hpI := (info p hp).1
    cases h : (kind p).isBaseRun
    · simp only [Q, hNo p h]
    · let r : PhysicalRunIndex I kind := ⟨p, hpI, h⟩
      have hpGeo := hPhys p hpI
      have hk := physicalRunAxis_kind r
      change kind p = _ at hk
      rw [hk] at hpGeo
      have hRawZero := (hP.deleteAxisPalette movie).finiteRegionCharge_periodicSide_three M hPM
        (projectedLatticeBox (B p) movie) (fun j => (hBN p hpI j).2.1) (normal p)
        (by
          have hr := hpGeo.side_condition.1
          change (M : ℤ) ∣ (B p).upper (movie.succAbove (normal p)) -
            (B p).lower (movie.succAbove (normal p))
          rw [dir p hpI h]
          exact hr)
      change finiteRegionCharge palette _ = 0 at hRawZero
      rw [hRawZero]
      simpa only [Q, hW p hpI h] using (pack r).projected_neutral hP hM
  have hCharge := directionalCap_projected_neutral A I B movie M g0 B0 G kind hPhys hZero
    upper height hHeight z hInside hz
  have hEq := charge_sdiff_projected_wrapperFamily ambient.finsetCells J
    (fun p => (projectedLatticeBox (B p) movie).finsetCells) (fun p => (Q p).finsetCells)
    (fun p hp => (hBN p (info p hp).1).finsetCells_subset)
    (fun p hp => (hN p (info p hp).1).finsetCells_subset)
    (fun _ hp _ hq hn => (hRawSep hp hq hn).disjoint_finsetCells (Int.natCast_nonneg G))
    (fun _ hp _ hq hn => (hGuard hp hq hn).disjoint_finsetCells (Int.natCast_nonneg separation)) hEach
  refine ⟨Q, normal, (fun p hp => hN p (info p hp).1), ?_, hGuard, hEq.trans hCharge,
    (fun p _ h => congrArg (fun T => projectedLatticeBox T movie) (hNo p h)), ?_⟩
  · intro p hp j
    have hh := (hPhys p (info p hp).1).minimum_width (movie.succAbove j)
    have ⟨hl, _, hu⟩ := hIn p (info p hp).1 j
    change (g0 : ℤ) ≤ (projectedLatticeBox (B p) movie).upper j -
      (projectedLatticeBox (B p) movie).lower j at hh
    omega
  · intro p hp hr r
    have hQ : Q p = projectedLatticeBox (pack r).reserve movie := by
      exact congrArg (fun T => projectedLatticeBox T movie) (hW p (info p hp).1 hr)
    have hn := dir p (info p hp).1 hr
    have hpGeo := hPhys p (info p hp).1
    have hk := physicalRunAxis_kind r
    change kind p = _ at hk
    rw [hk] at hpGeo
    refine ⟨hQ, hn, ?_, ?_, ?_⟩
    · intro j
      rw [hQ]
      exact (pack r).periodic_base (movie.succAbove j) (Fin.succAbove_ne _ _)
    · intro j hj
      rw [hQ]
      exact (pack r).geometry.transverse_width (movie.succAbove j) (Fin.succAbove_ne _ _)
        (fun e => hj (Fin.succAbove_right_injective (e.trans hn.symm)))
    · intro j need
      by_cases hj : j = normal p
      · subst j
        have h := hpGeo.boundary_gaps (physicalRunAxis r).val
        simp only [DirectionalHoleKind.requiredGap, if_neg (physicalRunAxis r).property] at h
        have hN := (pack r).geometry.normal_exact
        have hn' : movie.succAbove (normal p) = (physicalRunAxis r).val := hn
        have hNeed : need = (g0 : ℤ) := by simp [need]
        rw [hQ]
        change (((pack r).reserve.lower (movie.succAbove (normal p)) = A.lower (movie.succAbove (normal p))) ∨
            need ≤ (pack r).reserve.lower (movie.succAbove (normal p)) - A.lower (movie.succAbove (normal p))) ∧
          (((pack r).reserve.upper (movie.succAbove (normal p)) = A.upper (movie.succAbove (normal p))) ∨
            need ≤ A.upper (movie.succAbove (normal p)) - (pack r).reserve.upper (movie.succAbove (normal p)))
        rw [hn', hN.1, hN.2, hNeed]
        simpa using h
      · rw [hQ]
        have h := (pack r).geometry.projected_short_axis_gaps (physicalRunAxis r).property hpGeo
          hShortBudget j (fun e => hj (Fin.succAbove_right_injective (e.trans hn.symm)))
        simpa only [need, if_neg hj] using h

theorem exists_scheduledCapInputFootprints_four {P : Finset (Box 4)} (hP : TwoAxisCondition P)
    (M : ℕ+) (hM : ∀ R ∈ P, ∀ j, (R j : ℕ) ∣ (M : ℕ))
    {ι β : Type} (I : Finset ι) (A : HalfOpenLatticeBox 4) (B : ι → HalfOpenLatticeBox 4)
    (movie : Fin 4) (kind : ι → DirectionalHoleKind movie) (assign : PhysicalRunIndex I kind → β)
    (band : β → EventInterval) (g0 B0 G bottom top expansion a K separation shortGap : ℕ)
    (pack : ∀ p : PhysicalRunIndex I kind,
      ScheduledRunPacket P A (B p.val) movie (physicalRunAxis p).val M bottom top expansion a K (band (assign p)))
    (hPhys : ∀ p ∈ I, DirectionalHoleAdmissible A (B p) movie M g0 B0 G (kind p))
    (hSep : (I : Set ι).Pairwise fun p q => (B p).SeparatedBy (B q) (G : ℤ))
    (hZero : finiteRegionCharge P (A.finsetCells \ I.biUnion (fun p => (B p).finsetCells)) = 0)
    (hSepBudget : separation + 2 * expansion ≤ G) (hShortBudget : shortGap + expansion ≤ G)
    (upper : Bool) (height : ℕ) (hHeight : height < g0) (z : ℤ)
    (hInside : A.lower movie ≤ z ∧ z < A.upper movie)
    (hz : if upper then A.upper movie - (height : ℤ) ≤ z ∧ z < A.upper movie
      else A.lower movie ≤ z ∧ z < A.lower movie + (height : ℤ)) :
    let J := physicalCapInventory I A B movie upper
    let ambient := projectedLatticeBox A movie
    ∃ Q : ι → HalfOpenLatticeBox 3, ∃ normal : ι → Fin 3,
      (∀ p ∈ J, (Q p).IsNestedIn ambient) ∧
      (∀ p ∈ J, ∀ j, (g0 : ℤ) ≤ (Q p).upper j - (Q p).lower j) ∧
      ((J : Set ι).Pairwise fun p q => (Q p).SeparatedBy (Q q) (separation : ℤ)) ∧
      finiteRegionCharge (deleteAxisPalette P movie) (ambient.finsetCells \ J.biUnion (fun p => (Q p).finsetCells)) = 0 ∧
      (∀ p ∈ J, (kind p).isBaseRun = false → Q p = projectedLatticeBox (B p) movie) ∧
      (∀ p (hpJ : p ∈ J) (hp : (kind p).isBaseRun = true), let r : PhysicalRunIndex I kind :=
          ⟨p, ((mem_physicalCapInventory I A B movie upper p).mp hpJ).1, hp⟩
        Q p = projectedLatticeBox (pack r).reserve movie ∧
        movie.succAbove (normal p) = (physicalRunAxis r).val ∧
        (∀ j, (M : ℤ) ∣ (Q p).upper j - (Q p).lower j) ∧
        (∀ j ≠ normal p, (Q p).upper j - (Q p).lower j ≤ (expansion : ℤ)) ∧
        ∀ j, let need : ℤ := ((if j = normal p then g0 else shortGap : ℕ) : ℤ)
          ((Q p).lower j = ambient.lower j ∨ need ≤ (Q p).lower j - ambient.lower j) ∧
          ((Q p).upper j = ambient.upper j ∨ need ≤ ambient.upper j - (Q p).upper j)) := by
  exact exists_scheduledCapInputFootprints_of_geometry_four hP M hM I A B movie kind assign band g0 B0 G
    bottom top expansion separation shortGap (fun p => (pack p).toRunFootprint)
    hPhys hSep hZero hSepBudget hShortBudget upper height hHeight z hInside hz

end ContinuousRectangleTilings

