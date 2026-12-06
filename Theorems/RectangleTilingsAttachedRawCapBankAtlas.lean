import Theorems.RectangleTilingsRawCapOrdinaryAtlas
import Theorems.RectangleTilingsActualOrdinaryMasksFromStock
import Theorems.RectangleTilingsPreparedPriorBankAtlas
import Theorems.RectangleTilingsOrdinaryStationaryAtlasMesh

/-! While the attached event is born, cap outlets are still at their
literal raw locations. Their positive shells and the empty fine slots
share one stationary registry. -/
set_option autoImplicit false
set_option maxHeartbeats 12000000
noncomputable section

namespace ContinuousRectangleTilings.LiteralCohortTags

open ProjectedArray
open scoped Classical

variable {Q : Finset (Box 3)} {M : ℕ+} {movie : Fin 4} {α τ : Type}
  {base : HalfOpenLatticeBox 3} {phase : Site 3} {mesh fat width : ℕ}
  (clip : α → PeriodicMovieClip M movie) (normal : τ → Fin 3)

abbrev rawCapBankOccupancy : (α ⊕ τ) → Option (PeriodicMovieClip M movie) :=
  Sum.elim (fun p => some (clip p)) (fun _ => none)

def OrdinaryStationaryAtlas.with_rawCap
    (cap : OrdinaryStationaryAtlas Q base phase mesh fat width
      (fun p => (clip p).footprint.finsetCells) (fun p => (clip p).normal))
    (bank : OrdinaryStationaryAtlas Q base phase mesh fat width (fun _ : τ => ∅) normal)
    (hApart : ∀ p q, (cap.box p).SeparatedBy (bank.box q) 1) :
    OrdinaryStationaryAtlas Q base phase mesh fat width
      (fun p => PreselectedTransverseLanes.occupiedFootprint (rawCapBankOccupancy (τ := τ) clip p))
      (Sum.elim (fun p => (clip p).normal) normal) := by
  let combined := cap.append bank hApart
  exact {
    combined with
    contains := by rintro (p | p); exacts [cap.contains p, bank.contains p]
    tiling := by rintro (p | p); exacts [cap.tiling p, bank.tiling p] }

theorem rawCapBankOccupancy_union [Fintype α] [Fintype τ] :
    (Finset.univ : Finset (α ⊕ τ)).biUnion
      (fun p => PreselectedTransverseLanes.occupiedFootprint (rawCapBankOccupancy (τ := τ) clip p)) =
      Finset.univ.biUnion (fun p : α => (clip p).footprint.finsetCells) := by
  ext u
  simp only [Finset.mem_biUnion, Finset.mem_univ, true_and]
  constructor
  · rintro ⟨p, hp⟩
    cases p with
    | inl p => exact ⟨p, hp⟩
    | inr p => exact (Finset.notMem_empty _ hp).elim
  · rintro ⟨p, hp⟩
    exact ⟨Sum.inl p, hp⟩

end ContinuousRectangleTilings.LiteralCohortTags

namespace ContinuousRectangleTilings.ActualDirectionalMoviePlan.Prepared

open ProjectedArray LiteralCohortTags

variable {P : Finset (Box 4)} {M : ℕ+} {movie : Fin 4}
  {U : ActualDirectionalMovieStartup P M movie} {R : ActualDirectionalPlanRequests} {K B0 : ℕ}
  {L : ActualDirectionalMoviePlan U R K B0}
  {ι α : Type} [DecidableEq ι] {A : HalfOpenLatticeBox 4} {I : Finset ι}
  {B : ι → HalfOpenLatticeBox 4} {kind : ι → DirectionalHoleKind movie} {top : ℕ}
  {S : ScheduledDirectionalMovie P A I B movie M kind U.floor.bottom top L.ScheduledLength
    (L.machine.schedule.gap K) K (L.machine.schedule.maxWidth K B0) (L.machine.schedule.expansion B0)
    U.early.oldSide U.early.oldCount}
  {W : ScheduledMovieRealization S} {phase : Site 3} {clearance size : ℕ}
  (V : L.Prepared W phase clearance size)

theorem rawCapAtlas_avoids_fineBank
    (clip : α → PeriodicMovieClip M movie)
    (enclosure : α → HalfOpenLatticeBox 3)
    (hGrow : ∀ p j, (clip p).footprint.lower j - (enclosure p).lower j ≤ 4 * (L.ordinary.mesh : ℤ) ∧
      (enclosure p).upper j - (clip p).footprint.upper j ≤ 4 * (L.ordinary.mesh : ℤ))
    (hRaw : ∀ p j, (clip p).footprint.SeparatedBy (V.macroBank.box ((), j)) (1 + 4 * (L.ordinary.mesh : ℤ))) :
    ∀ p (q : L.BankKey × Fin 3), (enclosure p).SeparatedBy (V.bank.box q) 1 := by
  intro p q
  have hs : (enclosure p).SeparatedBy (V.macroBank.box ((), q.2)) 1 := by
    apply HalfOpenLatticeBox.SeparatedBy.of_bounded_expansions
      (B := (clip p).footprint) (C := V.macroBank.box ((), q.2))
      (budgetB := 4 * (L.ordinary.mesh : ℤ)) (budgetC := 0) _ (hGrow p) (fun j => by simp)
    simpa only [add_zero] using hRaw p q.2
  exact (hs.symm.mono_endpoints (fun j => ⟨(V.bank_nested q j).1, (V.bank_nested q j).2.2⟩)).symm


theorem exists_attached_raw_bank_atlas
    (hP : TwoAxisCondition P) (hM : ∀ Q ∈ P, ∀ j, (Q j : ℕ) ∣ (M : ℕ))
    (V : L.Prepared W 0 clearance size) [Fintype α]
    (hBank : (PriorBankStock.exists_uniform_ordinaryAtlas_from_prior_three hP movie).choose = U.bankMinimum)
    (clip : α → PeriodicMovieClip M movie) (helper : α → Fin 3)
    {ν : Type} (native : ν → HalfOpenLatticeBox 3) (nativeGap : ℤ) :
    let cutoff := (exists_rawCapOrdinaryAtlas_four hP movie).choose
    let base := projectedLatticeBox A movie
    let slots := ↥((Finset.univ : Finset L.BankKey).product (Finset.univ : Finset (Fin 3)))
    let occupied := rawCapBankOccupancy (τ := slots) clip
    cutoff ≤ (M : ℕ) →
    (∀ p, StationaryUnaryRod base (clip p) cutoff U.machine.rawBound cutoff) →
    (∀ p, 4 * (L.ordinary.mesh : ℤ) ≤ (clip p).footprint.lower (helper p) - base.lower (helper p) ∧
      4 * (L.ordinary.mesh : ℤ) ≤ base.upper (helper p) - (clip p).footprint.upper (helper p)) →
    (Pairwise fun p q => (clip p).footprint.SeparatedBy (clip q).footprint (1 + 8 * (L.ordinary.mesh : ℤ))) →
    (∀ q p, (native q).SeparatedBy (clip p).footprint (nativeGap + 4 * (L.ordinary.mesh : ℤ))) →
    (∀ p j, (clip p).footprint.SeparatedBy (V.macroBank.box ((), j)) (1 + 4 * (L.ordinary.mesh : ℤ))) →
    ∃ atlas : OrdinaryStationaryAtlas (deleteAxisPalette P movie) base 0 L.ordinary.mesh L.ordinary.chartFat
        (L.machine.spatial.bankSide + 2) (fun p => PreselectedTransverseLanes.occupiedFootprint (occupied p))
        (Sum.elim (fun p => (clip p).normal) (fun s => s.val.2)),
      (∀ p, (clip p).footprint.IsNestedIn (atlas.box (.inl p))) ∧
      (∀ q : slots, atlas.box (.inr q) = V.bank.box q.val) ∧
      (∀ p j, (clip p).footprint.lower j - (atlas.box (.inl p)).lower j ≤ 4 * (L.ordinary.mesh : ℤ) ∧
        (atlas.box (.inl p)).upper j - (clip p).footprint.upper j ≤ 4 * (L.ordinary.mesh : ℤ)) ∧
      (∀ q p, (native q).SeparatedBy (atlas.box (.inl p)) nativeGap) ∧
      Finset.univ.biUnion (fun p => PreselectedTransverseLanes.occupiedFootprint (occupied p)) =
        Finset.univ.biUnion fun p => (clip p).footprint.finsetCells := by
  classical
  intro cutoff base slots occupied hCutoff hRod hHelp hPair hNative hMacro
  let emptyStock : PriorBankStock V.localBank L.machine.spatial.slack (L.sourceStock U.bankMinimum base) ∅ :=
    PriorBankStock.empty
  obtain ⟨minimum, _, hFixed, select⟩ := exists_preparedPriorBankAtlas_three hP movie
  obtain ⟨fixed, _, hOccupied, _, emptyFine, hFine⟩ :=
    select M hM (hFixed.trans hBank) V ∅ emptyStock
  have hNone (p : slots) : fixed p = none := by
    cases hp : fixed p with
    | none => rfl
    | some X => obtain ⟨empty, _⟩ := (hOccupied p X).mp hp; exact Empty.elim empty
  let emptyAtlas : OrdinaryStationaryAtlas (deleteAxisPalette P movie) base 0 L.ordinary.mesh L.ordinary.chartFat
      (L.machine.spatial.bankSide + 2) (fun _ : slots => ∅) (fun s => s.val.2) :=
    { emptyFine with
      contains := fun _ => Finset.empty_subset _
      tiling := fun p => by simpa only [hNone, PreselectedTransverseLanes.occupiedFootprint] using emptyFine.tiling p }
  have hRoom (j : Fin 3) : (U.machine.rawBound : ℤ) + 8 * (L.ordinary.mesh : ℤ) < base.upper j - base.lower j := by
    have hAvail := (Int.ofNat_le.mpr (L.raw_atlas_ambient.trans (L.machine.scheduleAmbient.trans V.size_le))).trans
      (V.ambient (movie.succAbove j))
    push_cast at hAvail
    exact lt_of_lt_of_le (Int.lt_add_one_iff.mpr le_rfl) hAvail
  have hMesh : cutoff ≤ L.ordinary.mesh :=
    hCutoff.trans (Nat.le_of_dvd (L.ordinaryFat_pos.trans_le (L.ordinary.hChart.trans L.ordinary.hMeshChart))
      L.ordinary.hMeshM)
  have make := (exists_rawCapOrdinaryAtlas_four hP movie).choose_spec.2
  obtain ⟨cap, hNest, hGrow, hClear⟩ :=
    make M hM base L.ordinary.mesh L.ordinary.chartFat U.machine.rawBound cutoff cutoff clip helper native nativeGap
      hMesh L.ordinary.hMeshChart L.ordinary.hMeshM le_rfl le_rfl hRoom hRod hHelp hPair hNative
  let capAtlas := cap.weakenWidth (Nat.add_le_add_right L.raw_atlas_width 2)
  have hApart (p : α) (q : slots) : (capAtlas.box p).SeparatedBy (emptyAtlas.box q) 1 := by
    change (cap.box p).SeparatedBy (emptyFine.box q) 1
    rw [hFine]
    exact V.rawCapAtlas_avoids_fineBank clip cap.box hGrow hMacro p q.val
  let atlas := OrdinaryStationaryAtlas.with_rawCap clip (fun s : slots => s.val.2) capAtlas emptyAtlas hApart
  exact ⟨atlas, hNest, congrFun hFine, hGrow, hClear, rawCapBankOccupancy_union clip⟩

end ContinuousRectangleTilings.ActualDirectionalMoviePlan.Prepared
