import Theorems.RectangleTilingsShoulderedUpperPrimitives
import Theorems.RectangleTilingsWallCompiledLiteralCohorts

/-! Emit every native and shoulder primitive on one common literal face. -/
set_option autoImplicit false
set_option maxHeartbeats 11000000
set_option maxRecDepth 16000
noncomputable section

namespace ContinuousRectangleTilings

open ProjectedArray

theorem TwoAxisCondition.exists_shoulderedLiteralCohortCompiler_four {P : Finset (Box 4)}
    (hP : TwoAxisCondition P) (M : ℕ+) (hM : ∀ R ∈ P, ∀ j, (R j : ℕ) ∣ (M : ℕ))
    (movie : Fin 4) (width : ℕ) (hW : 0 < width) (retile : PrimitiveWindowRetiler P M width)
    (guard : ℤ) (hGuard : 0 ≤ guard) :
    ∃ (lower : ℕ) (radius : ℤ), 0 < lower ∧ 0 < radius ∧
    let upper := 2 * width + (M : ℕ)
    ∀ {κ : Type} [Fintype κ] (B : HalfOpenLatticeBox 3) (buffer : ℕ) (start : ℤ) (height scale bound : ℕ)
      (space : ℤ) (cut : κ → ℤ) (input core : κ → Finset (Site 3))
      (count : κ → ℕ) (a : ∀ c, Fin (count c) → Atom P),
    let top := start + (height : ℤ)
    let arena (c : κ) := input c ∪ core c
    let arrays (c : κ) := arrayRowBase movie scale (a c)
    let atom (c : κ) (p : Fin (count c)) := arrayFootprint movie (a c p) scale
    (∀ c, start + (lower : ℤ) ≤ cut c ∧ cut c + (upper : ℤ) ≤ top) →
    (Pairwise fun c d => Disjoint (arena c) (arena d)) → (∀ c, Disjoint (input c) (core c)) →
    (∀ c, arrays c ⊆ arena c) → (∀ c j, (a c j).height = (cut c - start).toNat) →
    (∀ c, Pairwise fun j k => Disjoint (atom c j).finsetCells (atom c k).finsetCells) →
    (∀ c, CohortCoreCover M lower (core c)) →
    ∀ C : ∀ c, ShoulderedUpperPrimitives P M movie B (cut c) (top - cut c).toNat buffer bound radius space (arena c) (atom c),
    ∃ X : ∀ c, LiteralCohortStageCertificate P M movie scale (width + M) bound start (cut c) height
      (arena c) (input c) (a c),
      (∀ c p j, j ≠ (X c).streams.normal p →
        (width : ℤ) ≤ ((X c).streams.box p).upper j - ((X c).streams.box p).lower j) ∧
      (∀ c p, EventStreamProtection B movie ((X c).streams.box p) ((X c).streams.normal p) buffer guard) ∧
      (Pairwise fun p q : Σ c, Fin (X c).streams.count =>
        ((X p.1).streams.footprint p.2).SeparatedBy ((X q.1).streams.footprint q.2) guard) ∧
      (∀ c p q, ((X c).streams.footprint p).SeparatedBy (atom c q) space) ∧
      ∃ source : ∀ c, Fin (X c).streams.count → Fin (C c).count,
        ∀ c p,
          let j := (C c).normal (source c p)
          let Q := ((X c).streams.box p)
          (X c).streams.normal p = movie.succAbove j ∧
          Q.lower (movie.succAbove j) = ((C c).box (source c p)).lower j ∧
          Q.upper (movie.succAbove j) = ((C c).box (source c p)).upper j := by
  classical
  obtain ⟨lower, hLow, fillLower⟩ := CohortCoreCover.exists_originalPrefix_threshold hP
  obtain ⟨radius, hRadius, emit⟩ := exists_primitiveBaselineExports_of_fixedRetiler_four M width hW retile guard hGuard
  refine ⟨lower, radius, hLow, hRadius, ?_⟩
  intro upper κ _ B buffer start height scale bound space cut input core count a top arena arrays atom
    hTime hApart hIn hArray hHeight hArrayDisj hCore C
  let front (c : κ) := (cut c - start).toNat
  let rear (c : κ) := (top - cut c).toNat
  have hFits (c : κ) : start ≤ cut c ∧ cut c ≤ top := by
    have h := hTime c
    have hl := Int.natCast_nonneg lower
    have hu := Int.natCast_nonneg upper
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
    omega
  let Key := Σ c, Fin (C c).count
  let primitive (p : Key) := (C p.1).box p.2
  let normal (p : Key) := (C p.1).normal p.2
  let baseline (p : Key) := (C p.1).baseline p.2
  have hPrim (c : κ) (p : Fin (C c).count) : ((C c).box p).finsetCells ⊆ arena c \ arrays c := by
    intro u hu
    rw [show arena c \ arrays c = _ from (C c).cover.symm]
    exact Finset.mem_union_left _ (Finset.mem_biUnion.mpr ⟨p, Finset.mem_univ _, hu⟩)
  have hPairPrim : Pairwise fun p q : Key => Disjoint (primitive p).finsetCells (primitive q).finsetCells := by
    rintro ⟨c, p⟩ ⟨d, q⟩ h
    by_cases he : c = d
    · subst d
      exact (C c).disjoint (fun hp => h (congrArg (Sigma.mk c) hp))
    · exact (hApart he).mono ((hPrim c p).trans Finset.sdiff_subset) ((hPrim d q).trans Finset.sdiff_subset)
  have hPrimCells : ((Finset.univ : Finset Key) : Set Key).PairwiseDisjoint (fun p => (primitive p).cells) := by
    intro p _ q _ hn
    exact Set.disjoint_left.mpr fun u hp hq => Finset.disjoint_left.mp (hPairPrim hn)
      (((primitive p).mem_finsetCells_iff u).mpr hp) (((primitive q).mem_finsetCells_iff u).mpr hq)
  obtain ⟨Q, hQ, hPair, hTrans⟩ := emit Finset.univ primitive normal baseline movie
    (fun p => cut p.1) (fun p => rear p.1) hPrimCells (fun p _ => (C p.1).baselines p.2)
    (fun p _ => (C p.1).normal_pos p.2) (fun p _ => (C p.1).periodic p.2) (fun p _ => hMinRear p.1)
  let box (c : κ) (p : Fin (C c).count) := Q ⟨c, p⟩
  let region (c : κ) := Finset.univ.biUnion fun p => (box c p).finsetCells
  let room (c : κ) (p : Fin (C c).count) := extrudedRegion movie (cut c) (rear c) ((C c).box p).finsetCells
  have hAt (c : κ) (p : Fin (C c).count) := hQ ⟨c, p⟩ (Finset.mem_univ _)
  have hRoomSub (c : κ) (p : Fin (C c).count) : (box c p).finsetCells ⊆ room c p := (hAt c p).2.2.2.2.1
  have hRoomPair (c : κ) : Pairwise fun p q => Disjoint (room c p) (room c q) :=
    fun _ _ h => extrudedRegion_disjoint _ _ _ ((C c).disjoint h)
  have hFillLocal (c : κ) (p : Fin (C c).count) : FiniteRegionTiling P (room c p \ (box c p).finsetCells) :=
    (hAt c p).2.2.2.2.2.1
  have hReadPort (c : κ) : region c ⊆ extrudedRegion movie (cut c) (rear c) (arena c \ arrays c) := by
    apply Finset.biUnion_subset.mpr
    intro p _ u hu
    obtain ⟨hL, hU, hProj⟩ := (mem_extrudedRegion _ _ _ _ _).mp (hRoomSub c p hu)
    exact (mem_extrudedRegion _ _ _ _ _).mpr ⟨hL, hU, hPrim c p hProj⟩
  have hRearPositive (c : κ) : FiniteRegionTiling P
      (extrudedRegion movie (cut c) (rear c) (arena c \ arrays c) \ region c) := by
    let full := Finset.univ.biUnion (room c)
    let direct := extrudedRegion movie (cut c) (rear c) (C c).direct
    have hDirect : Disjoint full direct := by
      change Disjoint (Finset.univ.biUnion (room c)) _
      rw [show (Finset.univ.biUnion (room c)) = extrudedRegion movie (cut c) (rear c)
        (Finset.univ.biUnion fun p => ((C c).box p).finsetCells) from (extrudedRegion_biUnion _ _ _ _ _).symm]
      exact extrudedRegion_disjoint _ _ _ (C c).directDisjoint
    have hTotal : full ∪ direct = extrudedRegion movie (cut c) (rear c) (arena c \ arrays c) := by
      dsimp only [full, direct, room]
      rw [← extrudedRegion_biUnion, show arena c \ arrays c = _ from (C c).cover.symm]
      ext u
      simp only [Finset.mem_union, mem_extrudedRegion]
      tauto
    have hSub : region c ⊆ full := Finset.biUnion_mono (fun p _ => hRoomSub c p)
    have h := FiniteRegionTiling.biUnion_relative (Finset.univ : Finset (Fin (C c).count)) (room c)
      (fun p => (box c p).finsetCells) (fun _ _ _ _ hn => hRoomPair c hn)
      (fun p _ => hRoomSub c p) (fun p _ => hFillLocal c p)
    change FiniteRegionTiling P (full \ region c) at h
    have hFix : direct \ region c = direct := by
      ext u
      exact ⟨fun hz => (Finset.mem_sdiff.mp hz).1,
        fun hz => Finset.mem_sdiff.mpr ⟨hz, fun hp => Finset.disjoint_left.mp hDirect (hSub hp) hz⟩⟩
    rw [← hTotal, Finset.union_sdiff_distrib, hFix]
    exact h.union (C c).positive (hDirect.mono_left Finset.sdiff_subset)
  let S (c : κ) : LiteralMoviePorts M movie top (width + M) bound true (region c) :=
    { count := (C c).count
      count_le := (C c).count_le
      box := box c
      normal := fun p => movie.succAbove ((C c).normal p)
      normal_ne := fun p => Fin.succAbove_ne movie ((C c).normal p)
      normal_pos := fun p => by
        rw [(hAt c p).1, (hAt c p).2.1]
        exact (C c).normal_pos p
      periodic := fun p => by
        rw [(hAt c p).1, (hAt c p).2.1]
        exact (C c).periodic p
      transverse := fun p j hj => by
        obtain ⟨hl, hu⟩ := (hAt c p).2.2.2.1 j hj
        exact ⟨(Int.natCast_pos.mpr hW).trans_le hl, by push_cast; exact hu.le⟩
      on_face := fun p => (hAt c p).2.2.1.trans (hTop c)
      disjoint := fun _ _ h => (hRoomPair c h).mono (hRoomSub c _) (hRoomSub c _)
      cover := rfl }
  let X (c : κ) : LiteralCohortStageCertificate P M movie scale (width + M) bound start (cut c) height
      (arena c) (input c) (a c) := by
    have hl : FiniteRegionTiling P (extrudedRegion movie start (front c) (arena c \ input c)) := by
      change FiniteRegionTiling P (extrudedRegion movie start (front c) ((input c ∪ core c) \ input c))
      rw [Finset.union_sdiff_cancel_left (hIn c)]
      exact fillLower M hM (core c) (hCore c) movie start (front c) (hMinFront c)
    have he : FiniteRegionTiling P (extrudedRegion movie start (front c + rear c) (arena c \ arena c)) := by
      rw [show extrudedRegion movie start (front c + rear c) (arena c \ arena c) = ∅ from by
        ext u; simp [mem_extrudedRegion]]
      exact FiniteRegionTiling.empty P
    have hb := networkPrefix_assemble_with_exports movie start (front c) (rear c) (arena c) (arena c)
      (input c) (arrays c) (region c) Finset.Subset.rfl Finset.subset_union_left (hArray c)
      (by rw [hStart]; exact hReadPort c) he hl (by rw [hStart]; exact hRearPositive c)
    rw [hSum, hStart] at hb
    exact ⟨hFits c, Finset.subset_union_left, hArray c, hHeight c, hArrayDisj c, region c, S c, hReadPort c, hb⟩
  refine ⟨X, fun c p j h => ((hAt c p).2.2.2.1 j h).1, ?_, ?_, ?_, fun _ p => p, ?_⟩
  · intro c p
    have h := (C c).wall p
    have hEnds := And.intro (hAt c p).1 (hAt c p).2.1
    have hT := hTrans (⟨c, p⟩ : Key) (Finset.mem_univ _)
    refine ⟨?_, ?_, ?_, ?_⟩
    · intro j hj
      have he : j = (C c).normal p := Fin.succAbove_right_injective hj
      subst j
      change (((box c p).lower _ = B.lower _ ∨ _) ∧ ((box c p).upper _ = B.upper _ ∨ _))
      rw [hEnds.1, hEnds.2]
      exact h.1
    · intro j hj
      have he : j = (C c).normal p := Fin.succAbove_right_injective hj
      subst j
      change _ ≤ (box c p).lower _ - _ ∨ _ ≤ _ - (box c p).upper _
      rw [hEnds.1, hEnds.2]
      exact h.2.1
    · intro j hj
      have hh := hT j (fun he => hj (congrArg movie.succAbove he))
      have hn := (C c).ambient p j
      change (B.lower j ≤ ((C c).box p).lower j) ∧ _ ∧ (((C c).box p).upper j ≤ B.upper j) at hn
      change guard ≤ (box c p).lower (movie.succAbove j) - B.lower j ∧
        guard ≤ B.upper j - (box c p).upper (movie.succAbove j)
      change ((C c).box p).lower j + guard ≤ (box c p).lower (movie.succAbove j) ∧
        (box c p).upper (movie.succAbove j) + guard ≤ ((C c).box p).upper j at hh
      exact ⟨by omega, by omega⟩
    · intro j hj
      have he : j = (C c).normal p := Fin.succAbove_right_injective hj
      subst j
      unfold HalfOpenLatticeBox.NormalContactWidth
      change ((box c p).lower _ = B.lower _ ∨ (box c p).upper _ = B.upper _) → _ ≤ (box c p).upper _ - (box c p).lower _
      rw [hEnds.1, hEnds.2]
      exact h.2.2
  · intro p q h
    exact hPair (x := (⟨p.1, p.2⟩ : Key)) (y := ⟨q.1, q.2⟩) (Finset.mem_univ _) (Finset.mem_univ _) h
  · intro c p q
    let R := projectedLatticeBox (box c p) movie
    have ht := ((hAt c p).2.2.2.1 movie (Fin.succAbove_ne _ _).symm).1
    have hTimePos : (box c p).lower movie < (box c p).upper movie :=
      sub_pos.mp ((Int.natCast_pos.mpr hW).trans_le ht)
    have hPos (j : Fin 3) : R.lower j < R.upper j := by
      by_cases h : j = (C c).normal p
      · subst j
        change (box c p).lower _ < (box c p).upper _
        rw [(hAt c p).1, (hAt c p).2.1]
        exact (C c).normal_pos p
      · exact sub_pos.mp ((Int.natCast_pos.mpr hW).trans_le
          (((hAt c p).2.2.2.1 (movie.succAbove j)
            (fun he => h (Fin.succAbove_right_injective he))).1))
    have hSub := projectedLatticeBox_cells_subset_of_extruded movie (cut c) (rear c)
      ((C c).box p).finsetCells hTimePos (hRoomSub c p)
    exact (C c).clear p q R (HalfOpenLatticeBox.isNestedIn_of_positive_cells_subset hPos hSub) hPos
      (hAt c p).2.2.2.2.2.2.2
  · intro c p
    exact ⟨rfl, (hAt c p).1, (hAt c p).2.1⟩

end ContinuousRectangleTilings
