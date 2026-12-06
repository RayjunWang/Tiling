import Theorems.RectangleTilingsVariableSidePortEmission

/-!
# Finite side-port absorption schedule

The schedule clusters the original literal height intervals. A rounded
work envelope contains each positive absorption stage and reserves an
explicit amount of time afterward for dispersal or subsequent work.
-/

set_option autoImplicit false
noncomputable section

namespace ContinuousRectangleTilings

open ParticleBoundaryStages TypedParticle SparseDetours

def sidePortAbsorptionInterval (M : ℕ+) (padding : ℕ) (hull : EventInterval) : EventInterval :=
  eventWorkEnvelope M padding (fun _ => 0) M.pos hull

def sidePortWorkInterval (M : ℕ+) (padding : ℕ) (work : ℕ → ℕ) (hull : EventInterval) : EventInterval :=
  eventWorkEnvelope M padding (fun D => work D + M) M.pos hull

def sidePortWorkBound (M : ℕ+) (initial padding : ℕ) (work : ℕ → ℕ) (N : ℕ) : ℕ :=
  eventClusterWorkBound initial padding M (fun D => work D + M) N

def sidePortSeparationBound (M : ℕ+) (initial padding cutoff a : ℕ)
    (work : ℕ → ℕ) (N : ℕ) : ℕ :=
  max (eventClusterHullBound initial padding M (fun D => work D + M) N + 1)
    (6 * cutoff + 2 * (a * (3 * M)))

def absoluteSidePortHoles {ι : Type*} (ports : Finset ι) (F : ι → HalfOpenLatticeBox 2)
    (level : ι → ℤ) (depth : ι → ℕ) : Finset (Site 3) :=
  ports.biUnion fun p => tailPrismCells (level p) (depth p) (F p).finsetCells

/-- One extra period in the rounded work band leaves the entire
prescribed suffix after the exact absorption interval. -/
theorem sidePortAbsorptionInterval_reserved_work (M : ℕ+) (padding : ℕ) (work : ℕ → ℕ)
    (hull : EventInterval) :
    let S := sidePortAbsorptionInterval M padding hull
    let E := sidePortWorkInterval M padding work hull
    S.lower = E.lower ∧ S.upper + (work hull.width : ℤ) ≤ E.upper := by
  let S := sidePortAbsorptionInterval M padding hull
  let E := sidePortWorkInterval M padding work hull
  have hS := (roundUpMultiple_spec M.pos (hull.upper + (padding : ℤ))).2.2
  have hE := (eventWorkEnvelope_pad (M : ℕ) padding (fun D => work D + M) M.pos hull).2
  change hull.upper + ((work hull.width + (M : ℕ) : ℕ) : ℤ) + (padding : ℤ) ≤ E.upper at hE
  have hS' : S.upper < hull.upper + (padding : ℤ) + (M : ℕ) := by
    unfold S sidePortAbsorptionInterval eventWorkEnvelope
    dsimp only
    simpa only [Nat.cast_zero, add_zero] using hS
  push_cast at hE
  change S.lower = E.lower ∧ S.upper + (work hull.width : ℤ) ≤ E.upper
  exact ⟨rfl, by omega⟩

theorem sidePortAbsorptionInterval_spec {ι : Type*} (M : ℕ+) (padding : ℕ) (ports : Finset ι)
    (level : ι → ℤ) (depth : ι → ℕ) :
    let hull := eventPhysicalHull (fun p => sidePortEvent (level p) (depth p)) ports
    let S := sidePortAbsorptionInterval M padding hull
    (M : ℤ) ∣ S.lower ∧ (M : ℕ) ∣ S.width ∧
      S.width ≤ hull.width + 2 * padding + 2 * M ∧
      ∃ front : ι → ℕ, ∀ p ∈ ports, S.lower + (front p : ℤ) = level p ∧
        padding ≤ front p ∧ front p + depth p + padding ≤ S.width := by
  let source (p : ι) := sidePortEvent (level p) (depth p)
  let hull := eventPhysicalHull source ports
  let S := sidePortAbsorptionInterval M padding hull
  obtain ⟨hl, hu⟩ := eventWorkEnvelope_dvd (M : ℕ) padding (fun _ => 0) M.pos hull
  have hw : (M : ℕ) ∣ S.width := by
    apply Int.natCast_dvd_natCast.mp
    rw [S.width_cast]
    exact dvd_sub hu hl
  have hSize : S.width ≤ hull.width + 2 * padding + 2 * M := by
    simpa only [Nat.add_zero] using eventWorkEnvelope_width_le (M : ℕ) padding (fun _ => 0) M.pos hull
  let front (p : ι) := (level p - S.lower).toNat
  refine ⟨hl, hw, hSize, front, ?_⟩
  intro p hp
  have hPad := eventWorkEnvelope_member_padding source hp M padding (fun _ => 0) M.pos
  change S.lower + (padding : ℤ) ≤ level p ∧ level p + (depth p : ℤ) + (padding : ℤ) ≤ S.upper at hPad
  obtain ⟨hleft, hright⟩ := hPad
  have hPadNonneg : (0 : ℤ) ≤ padding := Int.natCast_nonneg _
  have hFront : (front p : ℤ) = level p - S.lower := Int.toNat_of_nonneg (by omega)
  have hWidth := S.width_cast
  change S.lower + (front p : ℤ) = level p ∧
    padding ≤ front p ∧ front p + depth p + padding ≤ S.width
  refine ⟨by omega, Int.ofNat_le.mp (by omega), Int.ofNat_le.mp ?_⟩
  push_cast
  omega

/-- The geometric work schedule is independent of the source clearance
parameter. Endpoint buffers use the resulting uniform work bound. -/
theorem exists_sidePortWorkSchedule {ι : Type*} [DecidableEq ι] (M : ℕ+)
    (initial padding : ℕ) (work : ℕ → ℕ) (hWork : Monotone work)
    (events : Finset ι) (level : ι → ℤ) (depth : ι → ℕ) (ambient : EventInterval)
    (hDepth : ∀ p ∈ events, depth p ≤ initial)
    (hMargin : ∀ p ∈ events,
      ambient.lower + (sidePortWorkBound M initial padding work events.card : ℤ) ≤ level p ∧
        level p + (depth p : ℤ) + (sidePortWorkBound M initial padding work events.card : ℤ) ≤ ambient.upper) :
    let hull := fun C => eventPhysicalHull (fun p => sidePortEvent (level p) (depth p)) C
    let env := fun C => sidePortWorkInterval M padding work (hull C)
    ∃ clusters : Finset (Finset ι),
      IsEventPartition events clusters ∧ clusters.card ≤ events.card ∧
      (∀ C ∈ clusters, (hull C).width ≤ eventClusterHullBound initial padding M
        (fun D => work D + M) events.card) ∧
      (∀ C ∈ clusters, (env C).width ≤ sidePortWorkBound M initial padding work events.card ∧
        (env C).IsInside ambient) ∧
      ∀ A ∈ clusters, ∀ B ∈ clusters, A ≠ B → (env A).Separated (env B) := by
  let source (p : ι) := sidePortEvent (level p) (depth p)
  let hull (C : Finset ι) := eventPhysicalHull source C
  let env (C : Finset ι) := sidePortWorkInterval M padding work (hull C)
  let reserve (D : ℕ) := work D + (M : ℕ)
  have hMono : Monotone reserve := fun _ _ h => Nat.add_le_add_right (hWork h) _
  have hInitial (p : ι) (hp : p ∈ events) : (source p).width ≤ initial := by
    apply Int.ofNat_le.mp
    rw [EventInterval.width_cast]
    change level p + (depth p : ℤ) - level p ≤ (initial : ℤ)
    rw [add_sub_cancel_left]
    exact Int.ofNat_le.mpr (hDepth p hp)
  obtain ⟨clusters, hPart, hCard, hHull, hWidth, hSep⟩ :=
    exists_separated_eventWorkEnvelopes events source initial padding M reserve hMono M.pos hInitial
  refine ⟨clusters, hPart, hCard, ?_, ?_, hSep⟩
  · intro C hC
    exact (hHull C hC).trans
      (eventClusterHullBound_mono initial padding M reserve (Finset.card_le_card (hPart.members_subset hC)))
  · intro C hC
    have hW : (env C).width ≤ sidePortWorkBound M initial padding work events.card := hWidth C hC
    obtain ⟨p, hp⟩ := hPart.nonempty C hC
    have hP : (source p).IsInside (env C) :=
      (inside_eventPhysicalHull source hp).trans (inside_eventWorkEnvelope M padding reserve M.pos (hull C))
    exact ⟨hW, hP.container_inside_of_ambient_buffer _ hW (hMargin p (hPart.members_subset hC hp))⟩

theorem IsEventPartition.absoluteSidePortHoles {ι : Type*} [DecidableEq ι]
    {events : Finset ι} {clusters : Finset (Finset ι)} (h : IsEventPartition events clusters)
    (F : ι → HalfOpenLatticeBox 2) (level : ι → ℤ) (depth : ι → ℕ) :
    clusters.biUnion (fun C => absoluteSidePortHoles C F level depth) =
      absoluteSidePortHoles events F level depth := by
  ext u
  simp only [ContinuousRectangleTilings.absoluteSidePortHoles, Finset.mem_biUnion]
  constructor
  · rintro ⟨C, hC, p, hp, hu⟩
    exact ⟨p, h.members_subset hC hp, hu⟩
  · rintro ⟨p, hp, hu⟩
    obtain ⟨C, hC, hp⟩ := Finset.mem_biUnion.mp (h.cover.symm ▸ hp)
    exact ⟨C, hC, p, hp, hu⟩

/-- Order the disjoint work bands for a bottom-to-top stage chain. -/
theorem EventInterval.exists_chronological_list {α : Type*} [DecidableEq α]
    (blocks : Finset α) (band : α → EventInterval)
    (hSep : ∀ A ∈ blocks, ∀ B ∈ blocks, A ≠ B → (band A).Separated (band B)) :
    ∃ ordered : List α, ordered.Nodup ∧ ordered.toFinset = blocks ∧
      ordered.Pairwise (fun A B => (band A).upper < (band B).lower) := by
  let r (A B : α) := (band A).lower ≤ (band B).lower
  letI : DecidableRel r := fun A B => Int.decLe (band A).lower (band B).lower
  letI : Std.Total r := ⟨fun A B => le_total (band A).lower (band B).lower⟩
  letI : IsTrans α r := ⟨fun _ _ _ h k => le_trans h k⟩
  let ordered := blocks.toList.mergeSort (fun A B => decide (r A B))
  have hPerm : ordered.Perm blocks.toList := List.mergeSort_perm _ _
  have hN : ordered.Nodup := hPerm.nodup_iff.mpr blocks.nodup_toList
  have hMem (A : α) : A ∈ ordered ↔ A ∈ blocks := by
    rw [hPerm.mem_iff, Finset.mem_toList]
  have hLower : ordered.Pairwise r := List.pairwise_mergeSort' r _
  refine ⟨ordered, hN, ?_, List.pairwise_iff_getElem.mpr ?_⟩
  · ext A
    exact List.mem_toFinset.trans (hMem A)
  · intro i j hi hj hlt
    have hneq : ordered[i] ≠ ordered[j] := fun he => (Nat.ne_of_lt hlt) (hN.getElem_inj_iff.mp he)
    have hse := hSep ordered[i] ((hMem _).mp (List.getElem_mem hi))
      ordered[j] ((hMem _).mp (List.getElem_mem hj)) hneq
    have hl : (band ordered[i]).lower ≤ (band ordered[j]).lower :=
      List.pairwise_iff_getElem.mp hLower i j hi hj hlt
    exact hse.resolve_right (not_lt_of_ge (hl.trans (band ordered[j]).ordered))

set_option maxHeartbeats 1000000 in
/-- Schedule all physical side ports in bounded and separated work
envelopes. At every chosen cluster, any eligible parked input gives an
actual positive absorption stage. The reserved suffix is available for
the chosen post-absorption work. -/
theorem TwoAxisCondition.exists_physicalSidePortSchedule_three {P : Finset (Box 3)}
    (hP : TwoAxisCondition P) (M : ℕ+) (hM : ∀ R ∈ P, ∀ i, (R i : ℕ) ∣ (M : ℕ)) :
    ∃ cutoff : ℕ, 0 < cutoff ∧
      ∀ {ι : Type} [DecidableEq ι] (events : Finset ι) (base : HalfOpenLatticeBox 2)
        (F : ι → HalfOpenLatticeBox 2) (normal : ι → Fin 2) (upper : ι → Bool)
        (count : ι → Fin 2 → ℕ) (level : ι → ℤ) (depth : ι → ℕ)
        (a initial padding : ℕ) (work : ℕ → ℕ) (ambient : EventInterval) (G : ℤ),
        0 < a → cutoff ≤ padding → Monotone work → Nat.ModEq (M : ℕ) a 1 →
        (∀ p ∈ events, depth p ≤ initial) →
        (∀ p ∈ events,
          ambient.lower + (sidePortWorkBound M initial padding work events.card : ℤ) ≤ level p ∧
            level p + (depth p : ℤ) + (sidePortWorkBound M initial padding work events.card : ℤ) ≤ ambient.upper) →
        (∀ p ∈ events, ∀ i, count p i ≤ M) →
        (∀ p ∈ events, ∀ i, (F p).upper i - (F p).lower i = ((a * count p i : ℕ) : ℤ)) →
        (∀ p ∈ events, SidePortOnFace base (F p) (normal p) (upper p)) →
        (∀ i, ((a * (3 * M) : ℕ) : ℤ) + (cutoff : ℤ) ≤ base.upper i - base.lower i) →
        (∀ p ∈ events, ∀ i ≠ normal p,
          base.lower i + ((a * M : ℕ) : ℤ) + (cutoff : ℤ) ≤ (F p).lower i ∧
          (F p).upper i + 2 * ((a * M : ℕ) : ℤ) + (cutoff : ℤ) ≤ base.upper i) →
        cutoff ≤ a * (3 * M) →
        (sidePortSeparationBound M initial padding cutoff a work events.card : ℤ) ≤ G →
        (∀ p ∈ events, ∀ q ∈ events, p ≠ q →
          sourceWindowsClear G (tailPrismBox (level p) (depth p) (F p))
            (tailPrismBox (level q) (depth q) (F q))) →
        let hull := fun C => eventPhysicalHull (fun p => sidePortEvent (level p) (depth p)) C
        let env := fun C => sidePortWorkInterval M padding work (hull C)
        let absorption := fun C => sidePortAbsorptionInterval M padding (hull C)
        let carrier := fun p => sidePortCarrier base (F p) a M (normal p) (upper p)
        ∃ clusters : Finset (Finset ι),
          IsEventPartition events clusters ∧ clusters.card ≤ events.card ∧
          clusters.biUnion (fun C => absoluteSidePortHoles C F level depth) = absoluteSidePortHoles events F level depth ∧
          (∀ C ∈ clusters, (env C).width ≤ sidePortWorkBound M initial padding work events.card ∧
            (env C).IsInside ambient ∧ (absorption C).lower = (env C).lower ∧
              (absorption C).upper + (work (hull C).width : ℤ) ≤ (env C).upper) ∧
          (∀ A ∈ clusters, ∀ B ∈ clusters, A ≠ B → (env A).Separated (env B)) ∧
          ∀ C ∈ clusters, ∀ passive : Boundary a,
            BottomPortClearance cutoff base passive.anchors (square a) →
            (∀ x ∈ passive.anchors, passive.height x ≤ padding) →
            (∀ p ∈ C, ∀ x ∈ passive.anchors,
              sourceWindowsClear (6 * (cutoff : ℤ) + ((a * (3 * M) : ℕ) : ℤ)) (F p) (square a x)) →
            ∃ (front : ι → ℕ) (active : Boundary a) (hCross : Disjoint passive.footprints active.footprints),
              let S := absorption C
              let output := passive.append active hCross
              let holes := absoluteSidePortHoles C F level depth
              S.lower ≡ 0 [ZMOD (M : ℕ)] ∧ (M : ℕ) ∣ S.width ∧
              (∀ p ∈ C, S.lower + (front p : ℤ) = level p ∧
                padding ≤ front p ∧ front p + depth p + padding ≤ S.width) ∧
              active.footprints = C.biUnion (fun p => (carrier p).finsetCells) ∧
              (∀ x ∈ active.anchors, ∃ p ∈ C,
                (square a x).finsetCells ⊆ (carrier p).finsetCells ∧
                active.height x =
                  if (square a x).finsetCells ⊆ (F p).finsetCells then front p + depth p else front p) ∧
              (∀ x ∈ passive.anchors, x ∈ output.anchors ∧ output.height x = passive.height x) ∧
              PositiveBoundaryStage P base.finsetCells passive output holes S.lower S.width ∧
              Ideal.Quotient.mk (rectangleChargeIdeal P) (inventoryPolynomial M (output.inventory M)) =
                Ideal.Quotient.mk (rectangleChargeIdeal P) (inventoryPolynomial M (passive.inventory M)) +
                  finiteRegionCharge P holes := by
  obtain ⟨cutoff, hCutoff, hEmit⟩ := hP.exists_variableSidePortBoundaryStage_threshold_three M hM
  refine ⟨cutoff, hCutoff, ?_⟩
  intro ι inst events base F normal upper count level depth a initial padding work ambient G ha hPad hMono
    hPhase hDepth hMargin hCount hF hFace hB hTang hFat hGap hSep
  let hull (C : Finset ι) := eventPhysicalHull (fun p => sidePortEvent (level p) (depth p)) C
  let env (C : Finset ι) := sidePortWorkInterval M padding work (hull C)
  let absorption (C : Finset ι) := sidePortAbsorptionInterval M padding (hull C)
  obtain ⟨clusters, hPart, hCard, hHull, hEnvelope, hApart⟩ :=
    exists_sidePortWorkSchedule M initial padding work hMono events level depth ambient hDepth hMargin
  refine ⟨clusters, hPart, hCard, hPart.absoluteSidePortHoles F level depth, ?_, hApart, ?_⟩
  · intro C hC
    obtain ⟨hw, hIn⟩ := hEnvelope C hC
    obtain ⟨hl, hr⟩ := sidePortAbsorptionInterval_reserved_work M padding work (hull C)
    exact ⟨hw, hIn, hl, hr⟩
  · intro C hC passive hPass hParking hSparse
    let S := absorption C
    let A (p : ι) := sidePortCarrier base (F p) a M (normal p) (upper p)
    let origin (p : ι) := sidePortCarrierOrigin base (F p) a M (normal p) (upper p)
    let lo (p : ι) := sidePortCutLower M (normal p) (upper p) (count p)
    let hi (p : ι) := sidePortCutUpper M (normal p) (upper p) (count p)
    have hMem : C ⊆ events := hPart.members_subset hC
    let maxHull := eventClusterHullBound initial padding M (fun D => work D + M) events.card
    have hWide : ((hull C).width : ℤ) < G := by
      have hh : (hull C).width ≤ maxHull := hHull C hC
      have hb : ((maxHull + 1 : ℕ) : ℤ) ≤ G :=
        (Int.ofNat_le.mpr (le_max_left _ _)).trans hGap
      exact (Int.ofNat_lt.mpr (Nat.lt_succ_of_le hh)).trans_le hb
    have hHoriz : 6 * (cutoff : ℤ) + 2 * ((a * (3 * M) : ℕ) : ℤ) ≤ G := by
      have hh := (Int.ofNat_le.mpr (le_max_right (maxHull + 1) (6 * cutoff + 2 * (a * (3 * M))))).trans hGap
      exact_mod_cast hh
    obtain ⟨hTagged, hlo, hhi, hGrid, hPeriodic, _⟩ :=
      sidePort_prepare_cluster C base F normal upper count level depth a cutoff M ha passive G hPass
        (fun p hp => hCount p (hMem hp)) (fun p hp => hF p (hMem hp)) (fun p hp => hFace p (hMem hp))
        hB (fun p hp => hTang p (hMem hp)) hFat hWide hHoriz
        (fun p hp q hq he => hSep p (hMem hp) q (hMem hq) he) hSparse
    obtain ⟨hStartDiv, hHDiv, _, front, hTimes⟩ := sidePortAbsorptionInterval_spec M padding C level depth
    have hStart : S.lower ≡ 0 [ZMOD (M : ℕ)] := Int.modEq_zero_iff_dvd.mpr hStartDiv
    have hHeight : padding ≤ S.width := by
      obtain ⟨p, hp⟩ := hPart.nonempty C hC
      exact (Nat.le_add_left _ _).trans (hTimes p hp).2.2
    have hFits : passive.Fits base.finsetCells S.width :=
      fun x hx => ⟨(hParking x hx).trans hHeight, (hPass.nested x hx).finsetCells_subset⟩
    obtain ⟨active, hCross, hFoot, hTypes, hKeep, hStage, _, hCharge⟩ :=
      hEmit base C origin (fun _ => sidePortGridSize M) lo hi depth a ha passive S.lower front S.width
        hTagged hlo hhi (fun p hp => ⟨0, hPeriodic p hp 0⟩)
        (fun p hp => (Nat.le_add_right _ _).trans (hTimes p hp).2.2)
        (fun p hp => Or.inr (hPad.trans (hTimes p hp).2.1))
        (hPad.trans hHeight) hHDiv hFits hPhase hStart
    let physical (p : ι) := (regularBoxEnclosure (A p) a (lo p) (hi p)).finsetCells
    let relativeHoles := C.biUnion (fun p => tailPrismCells (S.lower + (front p : ℤ)) (depth p) (physical p))
    have he : relativeHoles = absoluteSidePortHoles C F level depth := by
      apply Finset.biUnion_congr rfl
      intro p hp
      dsimp only [physical]
      rw [(hTimes p hp).1, hGrid p hp]
    let output := passive.append active hCross
    have hStage' : PositiveBoundaryStage P base.finsetCells passive output relativeHoles S.lower S.width := hStage
    have hCharge' : Ideal.Quotient.mk (rectangleChargeIdeal P) (inventoryPolynomial M (output.inventory M)) =
        Ideal.Quotient.mk (rectangleChargeIdeal P) (inventoryPolynomial M (passive.inventory M)) +
          finiteRegionCharge P relativeHoles := hCharge
    rw [he] at hStage' hCharge'
    refine ⟨front, active, hCross, hStart, hHDiv, hTimes, hFoot, ?_, hKeep, hStage', hCharge'⟩
    intro x hx
    obtain ⟨p, hp, hSub, hh⟩ := hTypes x hx
    change active.height x = (if (square a x).finsetCells ⊆ physical p then front p + depth p else front p) at hh
    have hPhysical : physical p = (F p).finsetCells := congrArg HalfOpenLatticeBox.finsetCells (hGrid p hp)
    refine ⟨p, hp, hSub, ?_⟩
    by_cases h : (square a x).finsetCells ⊆ (F p).finsetCells
    · have h' : (square a x).finsetCells ⊆ physical p := hPhysical.symm ▸ h
      simpa only [if_pos h, if_pos h'] using hh
    · have h' : ¬ (square a x).finsetCells ⊆ physical p := fun hh' => h (hPhysical ▸ hh')
      simpa only [if_neg h, if_neg h'] using hh

end ContinuousRectangleTilings

