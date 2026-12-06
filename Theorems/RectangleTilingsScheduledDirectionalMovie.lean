import Theorems.RectangleTilingsDirectionalMovieSchedule
import Theorems.RectangleTilingsAllocatedDirectionalRuns
import Theorems.RectangleTilingsActualDirectionalMovieChronology
import Theorems.RectangleTilingsBottomPeriodicArrayStage

/-! The real chronology, exact top residue, and run packets are chosen
jointly from the original directional input. -/

set_option autoImplicit false
set_option maxHeartbeats 5300000

noncomputable section

namespace ContinuousRectangleTilings

theorem exists_topCap_of_fixed_bottom (M : ℕ+) (bottom floor needed height : ℕ)
    (hHeight : bottom + floor + (M : ℕ) + needed ≤ height) :
    ∃ top : ℕ, floor ≤ top ∧ top < floor + (M : ℕ) ∧
      bottom + top + needed ≤ height ∧ (M : ℕ) ∣ height - (bottom + top) := by
  let remainder := (height - (bottom + floor)) % (M : ℕ)
  let top := floor + remainder
  have hRem : remainder < (M : ℕ) := Nat.mod_lt _ M.pos
  have hDiv := Nat.mod_add_div (height - (bottom + floor)) (M : ℕ)
  change remainder + (M : ℕ) * ((height - (bottom + floor)) / (M : ℕ)) =
    height - (bottom + floor) at hDiv
  refine ⟨top, Nat.le_add_right _ _, by dsimp [top]; omega, by dsimp [top]; omega, ?_⟩
  refine ⟨(height - (bottom + floor)) / (M : ℕ), ?_⟩
  dsimp only [top]
  omega

/-- Every record is tied to the original input and retains both the
event order and the exact literal run assignments. -/
structure ScheduledDirectionalMovie {ι : Type} [DecidableEq ι] (P : Finset (Box 4))
    (A : HalfOpenLatticeBox 4) (I : Finset ι) (B : ι → HalfOpenLatticeBox 4)
    (movie : Fin 4) (M : ℕ+) (kind : ι → DirectionalHoleKind movie)
    (bottom top length gap countBound maxWidth expansion a K : ℕ) where
  events : Finset (PhysicalMovieEvent ι)
  clusters : Finset (Finset (PhysicalMovieEvent ι))
  ordered : List (Finset (PhysicalMovieEvent ι))
  band : Finset (PhysicalMovieEvent ι) → EventInterval
  partition : IsEventPartition events clusters
  count : clusters.card ≤ 3 * countBound
  order_nodup : ordered.Nodup
  order_cover : ordered.toFinset = clusters
  order_separated : ordered.Pairwise (fun C D => (band C).upper < (band D).lower)
  band_bounds : ∀ C ∈ clusters, A.lower movie + (bottom : ℤ) ≤ (band C).lower ∧
    (band C).lower < (band C).upper ∧ (band C).upper ≤ A.upper movie - (top : ℤ) ∧
    (band C).width ≤ maxWidth
  padding : ℕ
  padding_positive : 0 < padding
  recodingHeight : ℕ
  recoding_periodic : (M : ℕ) ∣ recodingHeight
  recoding_fits_collector_gap : recodingHeight ≤ gap
  order_recoding_separated : ordered.Pairwise (fun C D =>
    (band C).upper + 2 * (recodingHeight : ℤ) < (band D).lower)
  run_events : ∀ p ∈ I, (kind p).isBaseRun = true → ∃ C ∈ clusters, Sum.inr p ∈ C ∧
    (if (B p).lower movie = A.lower movie then (band C).lower = A.lower movie + (bottom : ℤ)
      else (band C).lower + (padding : ℤ) ≤ (B p).lower movie) ∧
    (if (B p).upper movie = A.upper movie then (band C).upper = A.upper movie - (top : ℤ)
      else (B p).upper movie + (padding : ℤ) ≤ (band C).upper)
  regular_events : ∀ p ∈ I, (kind p).isBaseRun = false →
    (((B p).lower movie ≠ A.lower movie) → ∃ C ∈ clusters, Sum.inl (p, false) ∈ C ∧
      (band C).lower + (padding : ℤ) ≤ (B p).lower movie ∧
        (B p).lower movie + (padding : ℤ) ≤ (band C).upper) ∧
    (((B p).upper movie ≠ A.upper movie) → ∃ C ∈ clusters, Sum.inl (p, true) ∈ C ∧
      (band C).lower + (padding : ℤ) ≤ (B p).upper movie ∧
        (B p).upper movie + (padding : ℤ) ≤ (band C).upper)
  time : ActualDirectionalMovieChronology P A I B movie M kind clusters band bottom top length gap countBound
  assign : PhysicalRunIndex I kind → Finset (PhysicalMovieEvent ι)
  packet : ∀ p : PhysicalRunIndex I kind,
    ScheduledRunPacket P A (B p.val) movie (physicalRunAxis p).val M bottom top expansion a K (band (assign p))
  assigned : ∀ p, assign p ∈ ordered
  run_disjoint : Pairwise fun p q => Disjoint (packet p).reserve.finsetCells (packet q).reserve.finsetCells
  run_avoids_physical : ∀ p q, q ∈ I → p.val ≠ q → Disjoint (packet p).reserve.finsetCells (B q).finsetCells

theorem TwoAxisCondition.exists_scheduledDirectionalMovie_with_recodingGaps_and_padding_four
    {P : Finset (Box 4)}
    (hP : TwoAxisCondition P) (movie : Fin 4) :
    ∃ D : ℕ, 0 < D ∧ ∀ (M : ℕ+) (_hM : ∀ R ∈ P, ∀ j, (R j : ℕ) ∣ (M : ℕ)), D ≤ (M : ℕ) →
    ∀ earlyPadding : ℕ, ∃ runPad a K : ℕ, earlyPadding ≤ runPad ∧ 0 < a ∧
    ∀ bottom topFloor : ℕ, ∃ g0 : ℕ, 0 < g0 ∧ bottom < g0 ∧ topFloor + (M : ℕ) ≤ g0 ∧
    ∀ (countBound B0 basePadding margin length gap collar : ℕ) (work : ℕ → ℕ),
      runPad ≤ basePadding → collar ≤ gap → (M : ℕ) ∣ collar → 0 < length → (M : ℕ) ∣ length → 0 < gap → Monotone work →
    let maxWidth := eventClusterWorkBound B0 (runPad + collar) M work (3 * countBound)
    let expansion := B0 + 2 * basePadding + (M : ℕ)
    ∃ G L : ℕ, g0 ≤ G ∧ 0 < L ∧ B0 + 1 ≤ L ∧
    basePadding + (M : ℕ) + margin ≤ G ∧ maxWidth + bottom + (topFloor + (M : ℕ)) ≤ G ∧
    1 + 2 * expansion ≤ G ∧
    ∀ {ι : Type} [DecidableEq ι] (A : HalfOpenLatticeBox 4) (I : Finset ι)
      (B : ι → HalfOpenLatticeBox 4) (kind : ι → DirectionalHoleKind movie),
    I.card ≤ countBound → (∀ j, (L : ℤ) ≤ A.upper j - A.lower j) →
    (∀ p ∈ I, DirectionalHoleAdmissible A (B p) movie M g0 B0 G (kind p)) →
    ((I : Set ι).Pairwise fun p q => (B p).SeparatedBy (B q) (G : ℤ)) →
    finiteRegionCharge P (A.finsetCells \ I.biUnion (fun p => (B p).finsetCells)) = 0 →
    ∃ top : ℕ, topFloor ≤ top ∧ top < topFloor + (M : ℕ) ∧
      ∃ S : ScheduledDirectionalMovie P A I B movie M kind bottom top length gap countBound maxWidth expansion a K,
        S.padding = runPad ∧ S.recodingHeight = collar := by
  obtain ⟨D, hD, allocate⟩ := hP.exists_allocatedScheduledRuns_four movie
  refine ⟨D, hD, ?_⟩
  intro M hM hDM earlyPadding
  obtain ⟨minimum, padding, a, K, hMinimum, hA, allocate⟩ := allocate M hM hDM
  let runPad := max (max 1 earlyPadding) padding
  have hPad : padding ≤ runPad := le_max_right _ _
  have hPadPos : 0 < runPad := Nat.zero_lt_one.trans_le ((le_max_left _ _).trans (le_max_left _ _))
  refine ⟨runPad, a, K, (le_max_right _ _).trans (le_max_left _ _), hA, ?_⟩
  intro bottom topFloor
  let upperTop := topFloor + (M : ℕ)
  let g0 := max minimum (max bottom upperTop + runPad + 1)
  have hG0 : max bottom upperTop + runPad + 1 ≤ g0 := le_max_right _ _
  refine ⟨g0, hMinimum.trans_le (le_max_left _ _), ?_, ?_, ?_⟩
  · have h := le_max_left bottom upperTop
    omega
  · have h := le_max_right bottom upperTop
    omega
  intro countBound B0 basePadding margin length gap collar work hBase hCollarGap hCollar hLen hPer hGap hWork maxWidth expansion
  let needed := max (2 * runPad) (collectorMiddleBudget countBound length maxWidth gap M)
  let G := max g0 (max (basePadding + (M : ℕ) + margin)
    (max (maxWidth + bottom + upperTop) (1 + 2 * expansion)))
  let L := max (B0 + 1) (bottom + upperTop + needed)
  have hG0G : g0 ≤ G := le_max_left _ _
  have hPosL : 0 < L := (Nat.zero_lt_succ _).trans_le (le_max_left _ _)
  have hLargeTime : bottom + upperTop + needed ≤ L := le_max_right _ _
  have hClearance : basePadding + (M : ℕ) + margin ≤ G :=
    (le_max_left _ _).trans (le_max_right _ _)
  have hShortBound : maxWidth + bottom + upperTop ≤ G :=
    (le_max_left _ _).trans ((le_max_right _ _).trans (le_max_right _ _))
  have hPair : 1 + 2 * expansion ≤ G := (le_max_right _ _).trans ((le_max_right _ _).trans (le_max_right _ _))
  refine ⟨G, L, hG0G, hPosL, le_max_left _ _, hClearance, hShortBound, hPair, ?_⟩
  intro ι inst A I B kind hCount hLarge hGeom hSep hZero
  let H := (A.upper movie - A.lower movie).toNat
  have hHL : (L : ℤ) ≤ A.upper movie - A.lower movie := hLarge movie
  have hH : (H : ℤ) = A.upper movie - A.lower movie :=
    Int.toNat_of_nonneg ((Int.natCast_nonneg L).trans hHL)
  have hHL' : L ≤ H := by exact_mod_cast (hH ▸ hHL : (L : ℤ) ≤ (H : ℤ))
  obtain ⟨top, hTop, hTopMax, hRest, hRestPeriod⟩ := exists_topCap_of_fixed_bottom M bottom topFloor needed H
    (by have hh := hLargeTime.trans hHL'; dsimp only [upperTop] at hh; omega)
  have hPhase : (M : ℤ) ∣ (A.upper movie - A.lower movie) - ((bottom + top : ℕ) : ℤ) := by
    rw [← hH, ← Int.ofNat_sub (by omega : bottom + top ≤ H)]
    exact_mod_cast hRestPeriod
  have hNeeded : ((bottom + top + 2 * runPad : ℕ) : ℤ) ≤ A.upper movie - A.lower movie := by
    have h := le_max_left (2 * runPad) (collectorMiddleBudget countBound length maxWidth gap M)
    rw [← hH]
    exact_mod_cast (show bottom + top + 2 * runPad ≤ H by omega)
  have hCnt : max bottom top + runPad ≤ g0 :=
    (Nat.add_le_add_right (max_le_max_left bottom (Nat.le_of_lt hTopMax)) _).trans (by omega)
  obtain ⟨events, clusters, ordered, band, hPart, hCards, hNodup, hOrdered, hRecoding, hBands, hRuns, hEnds⟩ :=
    exists_directionalMovieSchedule_with_clearance A I B movie M kind g0 B0 G bottom top runPad collar countBound work
      hCollar hWork hCount hCnt hNeeded hGeom hPhase
  have hOrder : ordered.Pairwise (fun C D => (band C).upper < (band D).lower) := by
    apply hRecoding.imp
    intro C D h
    omega
  have hBandWidth (C : Finset (PhysicalMovieEvent ι)) (hC : C ∈ clusters) :
      A.lower movie + (bottom : ℤ) ≤ (band C).lower ∧ (band C).lower < (band C).upper ∧
        (band C).upper ≤ A.upper movie - (top : ℤ) ∧ (band C).width ≤ maxWidth := by
    have h := hBands C hC
    have hw := (band C).width_cast
    have hp : 0 < (band C).width := by have hh := h.2.2.2.2.2; omega
    have hp' : (0 : ℤ) < (band C).width := by exact_mod_cast hp
    exact ⟨h.1, by omega, h.2.1, h.2.2.2.2.1⟩
  have hMem (C : Finset (PhysicalMovieEvent ι)) : C ∈ ordered ↔ C ∈ clusters := by
    rw [← hOrdered, List.mem_toFinset]
  have hBounds (C : Finset (PhysicalMovieEvent ι)) (hC : C ∈ ordered) :
      A.lower movie + (bottom : ℤ) ≤ (band C).lower ∧
        (band C).upper ≤ A.upper movie - (top : ℤ) ∧ (band C).width ≤ maxWidth := by
    have h := hBandWidth C ((hMem C).mp hC)
    exact ⟨h.1, h.2.2.1, h.2.2.2⟩
  have hSmall : ∀ j, (B0 : ℤ) < A.upper j - A.lower j := by
    intro j
    have h₁ : B0 + 1 ≤ L := le_max_left _ _
    have h₂ := hLarge j
    have h₃ : ((B0 + 1 : ℕ) : ℤ) ≤ L := Int.ofNat_le.mpr h₁
    push_cast at h₃
    omega
  have hShort : maxWidth + bottom + top ≤ G :=
    (Nat.add_le_add_left hTopMax.le _).trans hShortBound
  obtain ⟨assign, packet, hOwner, hDis, hClear⟩ :=
    allocate I ordered A B kind bottom top basePadding margin B0 maxWidth G band (hPad.trans hBase)
      hClearance hShort hPair hSmall (fun p hp => (hGeom p hp).weaken_minimum_and_gap (le_max_left _ _) le_rfl)
      hSep hOrder hBounds (by
        intro p hp hr
        obtain ⟨C, hC, _, hLo, hHi⟩ := hRuns p hp hr
        refine ⟨C, (hMem C).mpr hC, ?_, ?_⟩
        · by_cases he : (B p).lower movie = A.lower movie
          · simpa only [if_pos he] using hLo
          · rw [if_neg he] at hLo ⊢
            have hh : (padding : ℤ) ≤ runPad := Int.ofNat_le.mpr hPad
            omega
        · by_cases he : (B p).upper movie = A.upper movie
          · simpa only [if_pos he] using hHi
          · rw [if_neg he] at hHi ⊢
            have hh : (padding : ℤ) ≤ runPad := Int.ofNat_le.mpr hPad
            omega)
  have hFinish : A.upper movie - (top : ℤ) ≡ A.lower movie + (bottom : ℤ) [ZMOD (M : ℤ)] := by
    apply Int.modEq_iff_dvd.mpr
    have hSize : A.upper movie - (top : ℤ) - (A.lower movie + (bottom : ℤ)) =
        (A.upper movie - A.lower movie) - ((bottom + top : ℕ) : ℤ) := by push_cast; ring
    rw [← neg_sub, hSize]
    exact dvd_neg.mpr hPhase
  have hFree : ((bottom + top + collectorMiddleBudget countBound length maxWidth gap M : ℕ) : ℤ) ≤
      A.upper movie - A.lower movie := by
    have h := le_max_right (2 * runPad) (collectorMiddleBudget countBound length maxWidth gap M)
    rw [← hH]
    exact_mod_cast (show bottom + top + collectorMiddleBudget countBound length maxWidth gap M ≤ H by omega)
  obtain ⟨C⟩ := exists_actualDirectionalMovieChronology (P := P) A I B movie M g0 B0 G kind clusters band
    bottom top runPad maxWidth length gap countBound hGeom hSep hZero hLen hPer hGap hCards hFree hFinish
    hBandWidth (fun C hC => ⟨(hBands C hC).2.2.1, (hBands C hC).2.2.2.1⟩)
    (by
      intro C hC V hV hn
      exact distinct_movieBand_order ordered band hOrder ((hMem C).mpr hC) ((hMem V).mpr hV) hn)
    (fun p hp hr => by
      obtain ⟨C, hC, _, hLo, hHi⟩ := hRuns p hp hr
      exact ⟨C, hC, hLo, hHi⟩)
    (by
      intro p hp hr
      constructor
      · intro he
        obtain ⟨C, hC, _, hl, hu⟩ := (hEnds p hp hr).1 he
        exact ⟨C, hC, by omega, by omega⟩
      · intro he
        obtain ⟨C, hC, _, hl, hu⟩ := (hEnds p hp hr).2 he
        exact ⟨C, hC, by omega, by omega⟩)
  exact ⟨top, hTop, hTopMax, ⟨events, clusters, ordered, band, hPart, hCards, hNodup, hOrdered, hOrder,
    hBandWidth, runPad, hPadPos, collar, hCollar, hCollarGap, hRecoding, hRuns, hEnds,
    C, assign, packet, hOwner, hDis, hClear⟩, rfl, rfl⟩

theorem TwoAxisCondition.exists_scheduledDirectionalMovie_with_recodingGaps_four {P : Finset (Box 4)}
    (hP : TwoAxisCondition P) (movie : Fin 4) :
    ∃ D : ℕ, 0 < D ∧ ∀ (M : ℕ+) (_hM : ∀ R ∈ P, ∀ j, (R j : ℕ) ∣ (M : ℕ)), D ≤ (M : ℕ) →
    ∃ runPad a K : ℕ, 0 < a ∧
    ∀ bottom topFloor : ℕ, ∃ g0 : ℕ, 0 < g0 ∧ bottom < g0 ∧ topFloor + (M : ℕ) ≤ g0 ∧
    ∀ (countBound B0 basePadding margin length gap collar : ℕ) (work : ℕ → ℕ),
      runPad ≤ basePadding → collar ≤ gap → (M : ℕ) ∣ collar → 0 < length → (M : ℕ) ∣ length → 0 < gap → Monotone work →
    let maxWidth := eventClusterWorkBound B0 (runPad + collar) M work (3 * countBound)
    let expansion := B0 + 2 * basePadding + (M : ℕ)
    ∃ G L : ℕ, g0 ≤ G ∧ 0 < L ∧
    ∀ {ι : Type} [DecidableEq ι] (A : HalfOpenLatticeBox 4) (I : Finset ι)
      (B : ι → HalfOpenLatticeBox 4) (kind : ι → DirectionalHoleKind movie),
    I.card ≤ countBound → (∀ j, (L : ℤ) ≤ A.upper j - A.lower j) →
    (∀ p ∈ I, DirectionalHoleAdmissible A (B p) movie M g0 B0 G (kind p)) →
    ((I : Set ι).Pairwise fun p q => (B p).SeparatedBy (B q) (G : ℤ)) →
    finiteRegionCharge P (A.finsetCells \ I.biUnion (fun p => (B p).finsetCells)) = 0 →
    ∃ top : ℕ, topFloor ≤ top ∧ top < topFloor + (M : ℕ) ∧
      Nonempty (ScheduledDirectionalMovie P A I B movie M kind bottom top length gap countBound maxWidth expansion a K) := by
  obtain ⟨D, hD, select⟩ := hP.exists_scheduledDirectionalMovie_with_recodingGaps_and_padding_four movie
  refine ⟨D, hD, fun M hM hMD => ?_⟩
  obtain ⟨runPad, a, K, _, ha, select⟩ := select M hM hMD 0
  refine ⟨runPad, a, K, ha, fun bottom floor => ?_⟩
  obtain ⟨g0, hg0, hBottom, hTop, select⟩ := select bottom floor
  refine ⟨g0, hg0, hBottom, hTop, ?_⟩
  intro count B0 basePadding margin len gap collar work hBase hCollarGap hCollar hLen hLenPeriod hGap hWork
  obtain ⟨G, L, hG, hL, _, _, _, _, select⟩ :=
    select count B0 basePadding margin len gap collar work hBase hCollarGap hCollar hLen hLenPeriod hGap hWork
  refine ⟨G, L, hG, hL, ?_⟩
  intro ι inst A I B kind hCount hSize hGeom hSep hZero
  obtain ⟨top, hFloor, hCeiling, S, _, _⟩ := select A I B kind hCount hSize hGeom hSep hZero
  exact ⟨top, hFloor, hCeiling, ⟨S⟩⟩

theorem TwoAxisCondition.exists_scheduledDirectionalMovie_four {P : Finset (Box 4)}
    (hP : TwoAxisCondition P) (movie : Fin 4) :
    ∃ D : ℕ, 0 < D ∧ ∀ (M : ℕ+) (_hM : ∀ R ∈ P, ∀ j, (R j : ℕ) ∣ (M : ℕ)), D ≤ (M : ℕ) →
    ∃ runPad a K : ℕ, 0 < a ∧
    ∀ bottom topFloor : ℕ, ∃ g0 : ℕ, 0 < g0 ∧ bottom < g0 ∧ topFloor + (M : ℕ) ≤ g0 ∧
    ∀ (countBound B0 basePadding margin length gap : ℕ) (work : ℕ → ℕ),
      runPad ≤ basePadding → 0 < length → (M : ℕ) ∣ length → 0 < gap → Monotone work →
    let maxWidth := eventClusterWorkBound B0 runPad M work (3 * countBound)
    let expansion := B0 + 2 * basePadding + (M : ℕ)
    ∃ G L : ℕ, g0 ≤ G ∧ 0 < L ∧
    ∀ {ι : Type} [DecidableEq ι] (A : HalfOpenLatticeBox 4) (I : Finset ι)
      (B : ι → HalfOpenLatticeBox 4) (kind : ι → DirectionalHoleKind movie),
    I.card ≤ countBound → (∀ j, (L : ℤ) ≤ A.upper j - A.lower j) →
    (∀ p ∈ I, DirectionalHoleAdmissible A (B p) movie M g0 B0 G (kind p)) →
    ((I : Set ι).Pairwise fun p q => (B p).SeparatedBy (B q) (G : ℤ)) →
    finiteRegionCharge P (A.finsetCells \ I.biUnion (fun p => (B p).finsetCells)) = 0 →
    ∃ top : ℕ, topFloor ≤ top ∧ top < topFloor + (M : ℕ) ∧
      Nonempty (ScheduledDirectionalMovie P A I B movie M kind bottom top length gap countBound maxWidth expansion a K) := by
  obtain ⟨D, hD, plan⟩ := hP.exists_scheduledDirectionalMovie_with_recodingGaps_four movie
  refine ⟨D, hD, ?_⟩
  intro M hM hDM
  obtain ⟨runPad, a, K, hA, plan⟩ := plan M hM hDM
  refine ⟨runPad, a, K, hA, ?_⟩
  intro bottom topFloor
  obtain ⟨g0, hg0, hBot, hTop, plan⟩ := plan bottom topFloor
  refine ⟨g0, hg0, hBot, hTop, ?_⟩
  intro countBound B0 basePadding margin length gap work hBase hLen hPer hGap hWork
  simpa only [Nat.add_zero] using plan countBound B0 basePadding margin length gap 0 work hBase
    (Nat.zero_le _) (dvd_zero _) hLen hPer hGap hWork

end ContinuousRectangleTilings
