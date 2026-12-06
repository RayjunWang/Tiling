import Theorems.RectangleTilingsWallProtectedNativeBandWidth
import Theorems.RectangleTilingsJointCompiledLiteralCohorts

/-! Glue every positive ordinary lower and upper piece with its actual protected streams. -/
set_option autoImplicit false
set_option maxHeartbeats 5200000
set_option maxRecDepth 14000
noncomputable section

namespace ContinuousRectangleTilings

open ProjectedArray

/-- The normal interval either meets a literal wall or has reserve, and it
has reserve at at least one end. The two lateral coordinates stay inset. -/
structure EventStreamProtection (B : HalfOpenLatticeBox 3) (movie : Fin 4)
    (Q : HalfOpenLatticeBox 4) (normal : Fin 4) (buffer : ℕ) (guard : ℤ) : Prop where
  normalWalls : ∀ j, movie.succAbove j = normal →
    (Q.lower normal = B.lower j ∨ (buffer : ℤ) ≤ Q.lower normal - B.lower j) ∧
    (Q.upper normal = B.upper j ∨ (buffer : ℤ) ≤ B.upper j - Q.upper normal)
  oneFarEnd : ∀ j, movie.succAbove j = normal →
    (buffer : ℤ) ≤ Q.lower normal - B.lower j ∨ (buffer : ℤ) ≤ B.upper j - Q.upper normal
  transverseInset : ∀ j, movie.succAbove j ≠ normal →
    guard ≤ Q.lower (movie.succAbove j) - B.lower j ∧ guard ≤ B.upper j - Q.upper (movie.succAbove j)
  contactWidth : ∀ j, movie.succAbove j = normal →
    (projectedLatticeBox Q movie).NormalContactWidth B j buffer

/-- Select the upper streams once across all actual ordinary cut cohorts.
The original lower cores and the selected physical arrays are retained. -/
theorem TwoAxisCondition.exists_wallCompiledLiteralCohorts_four {P : Finset (Box 4)}
    (hP : TwoAxisCondition P) (M : ℕ+) (hM : ∀ R ∈ P, ∀ j, (R j : ℕ) ∣ (M : ℕ))
    (movie : Fin 4) (width : ℕ) (hW : 0 < width) (retile : PrimitiveWindowRetiler P M width) (guard : ℤ) (hGuard : 0 ≤ guard) :
    ∃ lower transverse : ℕ, 0 < lower ∧ 0 < transverse ∧
    let upper := 2 * width + (M : ℕ)
    ∀ {κ : Type} [Fintype κ] (B : HalfOpenLatticeBox 3) (buffer : ℕ) (start : ℤ) (height scale bound : ℕ)
      (cut : κ → ℤ) (input core : κ → Finset (Site 3))
      (count : κ → ℕ) (a : ∀ c, Fin (count c) → Atom P),
      let arena (c : κ) := input c ∪ core c
      let arrays (c : κ) := arrayRowBase movie scale (a c)
      (∀ c, start + (lower : ℤ) ≤ cut c ∧ cut c + (upper : ℤ) ≤ start + (height : ℤ)) →
      (Pairwise fun c d => Disjoint (arena c) (arena d)) → (∀ c, Disjoint (input c) (core c)) →
      (∀ c, (arena c) ⊆ B.finsetCells) →
      (∀ c, arrays c ⊆ arena c) → (∀ c j, (a c j).height = (cut c - start).toNat) →
      (∀ c, Pairwise fun j k => Disjoint (arrayFootprint movie (a c j) scale).finsetCells
        (arrayFootprint movie (a c k) scale).finsetCells) →
      (∀ c, CohortCoreCover M lower (core c)) →
      ∀ (C : ∀ c, AuxiliaryBasePrimitiveCover M transverse bound (arena c \ arrays c)),
      0 < buffer → (∀ j, 4 * (buffer : ℤ) + (M : ℤ) ≤ B.upper j - B.lower j) →
      (∀ c p, ((C c).box p).NormalWallMargins B ((C c).normal p) buffer ∧
        ((C c).box p).NormalContactWidth B ((C c).normal p) buffer) →
      ∃ X : ∀ c, LiteralCohortStageCertificate P M movie scale (width + M) (2 * bound) start (cut c) height
          (arena c) (input c) (a c),
        (∀ c t j, j ≠ (X c).streams.normal t →
          (width : ℤ) ≤ ((X c).streams.box t).upper j - ((X c).streams.box t).lower j) ∧
        (∀ c p, EventStreamProtection B movie ((X c).streams.box p) ((X c).streams.normal p) buffer guard) ∧
        (Pairwise fun p q : Σ c, Fin (X c).streams.count =>
          ((X p.1).streams.footprint p.2).SeparatedBy ((X q.1).streams.footprint q.2) guard) ∧
        ∃ source : ∀ c, Fin (X c).streams.count → Fin (C c).count,
          ∀ c p,
            let j := (C c).normal (source c p)
            let Q := ((X c).streams.box p)
            (X c).streams.normal p = movie.succAbove j ∧
            ((C c).box (source c p)).lower j ≤ Q.lower (movie.succAbove j) ∧
            Q.upper (movie.succAbove j) ≤ ((C c).box (source c p)).upper j ∧
            Q.lower (movie.succAbove j) ≡ ((C c).box (source c p)).lower j [ZMOD (M : ℤ)] := by
  obtain ⟨lower, hLow, fillLower⟩ := CohortCoreCover.exists_originalPrefix_threshold hP
  obtain ⟨transverse, hTrans, emit⟩ :=
    exists_wallProtectedNativeBandSources_of_fixedRetiler_four M width hW retile guard hGuard
  refine ⟨lower, transverse, hLow, hTrans, ?_⟩
  intro upper κ _ B buffer start height scale bound cut input core count a arena arrays
    hTime hApart hIn hB hArray hHeights hArrayDisj hCore C hBuffer hRoom hMargins
  let top := start + (height : ℤ)
  let front (c : κ) := (cut c - start).toNat
  let rear (c : κ) := (top - cut c).toNat
  have hFits (c : κ) : start ≤ cut c ∧ cut c ≤ top := by
    have h := hTime c
    have hl := Int.natCast_nonneg lower
    have hu := Int.natCast_nonneg upper
    dsimp only [top]
    omega
  have hFront (c : κ) : (front c : ℤ) = cut c - start := Int.toNat_of_nonneg (sub_nonneg.mpr (hFits c).1)
  have hRear (c : κ) : (rear c : ℤ) = top - cut c := Int.toNat_of_nonneg (sub_nonneg.mpr (hFits c).2)
  have hStart (c : κ) : start + (front c : ℤ) = cut c := by rw [hFront]; omega
  have hTop (c : κ) : cut c + (rear c : ℤ) = top := by rw [hRear]; omega
  have hSum (c : κ) : front c + rear c = height := by
    apply Int.ofNat_inj.mp
    rw [Nat.cast_add, hFront, hRear]
    dsimp only [top]
    omega
  have hMinFront (c : κ) : lower ≤ front c := by
    apply Int.ofNat_le.mp
    rw [hFront]
    have h := (hTime c).1
    omega
  have hMinRear (c : κ) : upper ≤ rear c := by
    apply Int.ofNat_le.mp
    rw [hRear]
    have h := (hTime c).2
    dsimp only [top]
    omega
  obtain ⟨region, ports, origin, hLocal, hSource, hTransverse, hWidth, hPair⟩ :=
    emit B (fun c => arena c \ arrays c) (fun _ => bound) C movie cut rear buffer hBuffer hRoom hMargins
      (fun c => Finset.sdiff_subset.trans (hB c)) hMinRear
      (fun _ _ he => (hApart he).mono Finset.sdiff_subset Finset.sdiff_subset)
  let fixed (c : κ) : LiteralMoviePorts M movie top (width + M) (2 * bound) true (region c) := {
    count := (ports c).count
    count_le := (ports c).count_le
    box := (ports c).box
    normal := (ports c).normal
    normal_ne := (ports c).normal_ne
    normal_pos := (ports c).normal_pos
    periodic := (ports c).periodic
    transverse := (ports c).transverse
    on_face := fun p => (ports c).on_face p |>.trans (hTop c)
    disjoint := (ports c).disjoint
    cover := (ports c).cover }
  let X (c : κ) : LiteralCohortStageCertificate P M movie scale (width + M) (2 * bound) start (cut c) height
      (arena c) (input c) (a c) := by
    have hl : FiniteRegionTiling P (extrudedRegion movie start (front c) (arena c \ input c)) := by
      change FiniteRegionTiling P (extrudedRegion movie start (front c) ((input c ∪ core c) \ input c))
      rw [Finset.union_sdiff_cancel_left (hIn c)]
      exact fillLower M hM (core c) (hCore c) movie start (front c) (hMinFront c)
    have hEmpty : extrudedRegion movie start (front c + rear c) (arena c \ arena c) = ∅ := by
      ext u
      simp [mem_extrudedRegion]
    have he : FiniteRegionTiling P (extrudedRegion movie start (front c + rear c) (arena c \ arena c)) := by
      rw [hEmpty]
      exact FiniteRegionTiling.empty P
    have hs := (hLocal c).1
    have hu := (hLocal c).2.1
    have hc := networkPrefix_assemble_with_exports movie start (front c) (rear c) (arena c) (arena c)
      (input c) (arrays c) (region c) Finset.Subset.rfl Finset.subset_union_left (hArray c)
      (by rw [hStart]; exact hs) he hl (by rw [hStart]; exact hu)
    rw [hSum, hStart] at hc
    refine ⟨hFits c, Finset.subset_union_left, hArray c, hHeights c, hArrayDisj c, region c, fixed c, ?_, hc⟩
    exact hs
  have hEndpoints (c : κ) (p : Fin (ports c).count) :
      let Z := (ports c).asPeriodicMovieClip p
      Z.normalStart = ((ports c).box p).lower ((ports c).normal p) ∧
      Z.normalStart + (Z.normalLength : ℤ) = ((ports c).box p).upper ((ports c).normal p) := by
    intro Z
    have hAxis := (ports c).clipNormal_eq p
    unfold PeriodicMovieClip.normalStart
    change ((ports c).box p).lower (movie.succAbove ((ports c).clipNormal p)) = _ ∧
      ((ports c).box p).lower (movie.succAbove ((ports c).clipNormal p)) + (Z.normalLength : ℤ) = _
    rw [Z.normalLength_cast]
    change _ ∧ ((ports c).box p).lower (movie.succAbove ((ports c).clipNormal p)) +
      (((ports c).box p).upper (movie.succAbove ((ports c).clipNormal p)) -
        ((ports c).box p).lower (movie.succAbove ((ports c).clipNormal p))) = _
    rw [hAxis, add_sub_cancel]
    exact ⟨rfl, rfl⟩
  refine ⟨X, hWidth, ?_, hPair, origin, ?_⟩
  · intro c p
    have hPrim := hSource c p
    have hEnd := hEndpoints c p
    let Z := (ports c).asPeriodicMovieClip p
    have hAxis : movie.succAbove Z.normal = (ports c).normal p := (ports c).clipNormal_eq p
    have hWall := hPrim.2.2.2.2.1
    unfold PeriodicMovieClip.NormalWallMargins at hWall
    dsimp only at hWall
    have hFar := hPrim.2.2.2.2.2.1
    refine ⟨?_, ?_, ?_, ?_⟩
    · intro j hj
      have hJ : Z.normal = j := Fin.succAbove_right_injective (hAxis.trans hj.symm)
      have hAxJ : ((ports c).asPeriodicMovieClip p).axis = movie.succAbove j := congrArg movie.succAbove hJ
      rw [hAxJ, extrudedBox_transverse_lower, extrudedBox_transverse_upper, hEnd.2, hEnd.1] at hWall
      exact hWall
    · intro j hj
      have he : (C c).normal (origin c p) = j :=
        hPrim.1.symm.trans (Fin.succAbove_right_injective (hAxis.trans hj.symm))
      rw [← hEnd.1, ← hEnd.2, ← he]
      exact hFar
    · intro j hj
      exact hTransverse c p j (fun he => hj ((congrArg movie.succAbove he).trans hAxis))
    · intro j hj
      have hJ : Z.normal = j := Fin.succAbove_right_injective (hAxis.trans hj.symm)
      subst j
      exact hPrim.2.2.2.2.2.2
  · intro c p j Q
    have hRead := hSource c p
    have he := hEndpoints c p
    have hNormal : ((X c).streams.normal p) = movie.succAbove j :=
      ((ports c).clipNormal_eq p).symm.trans (congrArg movie.succAbove hRead.1)
    refine ⟨hNormal, ?_, ?_, ?_⟩
    · rw [← hNormal, ← he.1]
      exact hRead.2.1
    · rw [← hNormal, ← he.2]
      exact hRead.2.2.1
    · rw [← hNormal, ← he.1]
      exact hRead.2.2.2.1

end ContinuousRectangleTilings
