import Theorems.RectangleTilingsFixedTrackCoreStretch
import Theorems.RectangleTilingsFlexibleCapCollarPrimitives
import Theorems.RectangleTilingsGuardedStationaryColumnExports
import Theorems.RectangleTilingsGuardedNeutralRowTail

/-! Guarded row tails with an export bound fixed before the late track
clearance. All prescribed raw track cut coordinates are preserved. -/

set_option autoImplicit false
set_option maxHeartbeats 9000000
noncomputable section

namespace ContinuousRectangleTilings
open ProjectedArray StationaryColumnCollar
open scoped Classical

theorem TwoAxisCondition.exists_guardedNeutralRowTail_countFirst_four {P : Finset (Box 4)}
    (hP : TwoAxisCondition P) (M : ℕ+) (hM : ∀ R ∈ P, ∀ j, (R j : ℕ) ∣ (M : ℕ)) (floor : ℕ) :
    ∃ C : ℕ, 0 < C ∧ floor ≤ C ∧ ∀ (guard : ℤ), 0 ≤ guard →
    ∃ minSide minHeight : ℕ, 0 < minSide ∧ 0 < minHeight ∧
    ∀ countBound bound : ℕ, ∃ portBound : ℕ,
    ∀ space : ℕ, ∃ gap room : ℕ,
    ∀ {ι : Type} (I : Finset ι) (B : HalfOpenLatticeBox 3) (F : ι → HalfOpenLatticeBox 3)
      (movie : Fin 4) (start : ℤ) (height : ℕ), I.card ≤ countBound → minHeight ≤ height →
      (∀ j, (room : ℤ) ≤ B.upper j - B.lower j) →
      (∀ p ∈ I, (F p).IsNestedIn B) →
      (∀ p ∈ I, ∀ j, (minSide : ℤ) ≤ (F p).upper j - (F p).lower j ∧ (F p).upper j - (F p).lower j ≤ (bound : ℤ)) →
      (∀ p ∈ I, ∀ j, B.lower j + (gap : ℤ) ≤ (F p).lower j ∧ (F p).upper j + (gap : ℤ) ≤ B.upper j) →
      ((I : Set ι).Pairwise fun p q => (F p).SeparatedBy (F q) (gap : ℤ)) →
      let free := B.finsetCells \ I.biUnion (fun p => (F p).finsetCells)
      finiteRegionCharge (periodPalette M) free = 0 →
      ∃ U : Finset (Site 4), ∃ S : LiteralMoviePorts M movie (start + (height : ℤ))
        (C + (M : ℕ)) portBound true U,
        (∀ p j, j ≠ S.normal p → (C : ℤ) ≤ (S.box p).upper j - (S.box p).lower j ∧
          (S.box p).upper j - (S.box p).lower j < (C : ℤ) + (M : ℤ)) ∧
        Pairwise (fun p q => (S.footprint p).SeparatedBy (S.footprint q) guard) ∧
        (∀ p q, q ∈ I → (S.footprint p).SeparatedBy (F q) (space : ℤ)) ∧
        U ⊆ extrudedRegion movie start height free ∧
        FiniteRegionTiling P (extrudedRegion movie start height free \ U) := by
  obtain ⟨C, hC, hFloor, ports⟩ := hP.exists_guardedStationaryColumnExports_widthFirst_four M hM floor
  refine ⟨C, hC, hFloor, ?_⟩
  intro guard hGuard
  obtain ⟨ht, width, radius, hRadius, ports⟩ := ports guard hGuard
  obtain ⟨cutoff, collars⟩ := hP.exists_flexibleCapCollarPrimitives_four M hM radius hRadius.le
  let need := (2 * radius + (M : ℤ)).toNat + 1
  let minSide := max cutoff need
  let minHeight := max ht (max cutoff 1)
  have hNeed : 2 * radius + (M : ℤ) < need := by
    have hNonneg : 0 ≤ 2 * radius + (M : ℤ) := by positivity
    dsimp only [need]
    rw [Nat.cast_add, Int.toNat_of_nonneg hNonneg]
    omega
  obtain ⟨c, d, _, hcd, _, _, hc, hd, _, _, _⟩ := exists_auxiliaryBarScales M (width + 1)
  refine ⟨minSide, minHeight, (Nat.succ_pos _).trans_le (le_max_right _ _),
    Nat.zero_lt_one.trans_le ((le_max_right _ _).trans (le_max_right _ _)), ?_⟩
  intro countBound bound
  obtain ⟨limit, core⟩ := exists_countedFixedTrackCore M c d hcd (width + 1) (Nat.succ_pos _) hc hd countBound bound
  refine ⟨limit + 6 * countBound, ?_⟩
  intro space
  let W := space + minSide
  have hW : (cutoff : ℤ) ≤ W := Int.ofNat_le.mpr ((le_max_left _ _).trans (Nat.le_add_left _ _))
  have hWide : (space : ℤ) + 2 * radius + (M : ℤ) < W := by
    have hMin : (need : ℤ) ≤ minSide := Int.ofNat_le.mpr (le_max_right _ _)
    dsimp only [W]
    push_cast
    omega
  have hWpos : 0 < (W : ℤ) := by
    have hSpace : (0 : ℤ) ≤ space := Int.natCast_nonneg _
    have hPeriod : (0 : ℤ) ≤ M := Int.natCast_nonneg _
    omega
  obtain ⟨gap, core⟩ := core W
  refine ⟨gap, gap, ?_⟩
  intro ι I B F movie start height hCount hHeight hRoom hNested hSize hWall hSep free hZero
  obtain ⟨E, hNest, hPair, hGrow, fill⟩ := core B I F hCount hRoom hNested (fun p hp j => (hSize p hp j).2) hWall hSep
  have hPos (p : ι) (hp : p ∈ I) (j : Fin 3) : (E p).lower j < (E p).upper j := by
    have h := hGrow p hp j
    have hN := (hNest p hp).1 j
    omega
  have hCollars (p : ↥I) : Nonempty (CapCollarPrimitives P M movie start height radius space (E p.val) (F p.val)) := by
    apply collars (E p.val) (F p.val) W space movie start height (hNest p.val p.property).1
      (fun j => (Int.ofNat_le.mpr (le_max_left _ _)).trans (hSize p.val p.property j).1)
      (fun j => hNeed.trans_le ((Int.ofNat_le.mpr (le_max_right _ _)).trans (hSize p.val p.property j).1))
      _ _ (Int.natCast_nonneg _) hWide hW ((le_max_left _ _).trans ((le_max_right _ _).trans hHeight))
    · intro j b
      cases b
      · exact Or.inr (hGrow p.val p.property j).1
      · exact Or.inr (hGrow p.val p.property j).2
    · intro j
      refine ⟨false, ?_⟩
      simp only [availableFaces, Finset.mem_filter, Finset.mem_univ, true_and, annularGridInterval]
      exact sub_pos.mp (hWpos.trans_le (hGrow p.val p.property j).1.1)
  let collar (p : ↥I) := Classical.choice (hCollars p)
  have hCoreZero : finiteRegionCharge (periodPalette M) (B.finsetCells \ I.biUnion (fun p => (E p).finsetCells)) = 0 :=
    cap_core_projected_zero_of_neutral_collars (periodPalette_twoAxisCondition M) M (periodPalette_side_dvd M) I B.finsetCells
      (fun p => (E p).finsetCells) (fun p => (F p).finsetCells) (fun p hp => (hNest p hp).1.finsetCells_subset)
      (fun p hp => (hNest p hp).2.finsetCells_subset) hPair (fun p hp => (collar ⟨p, hp⟩).charge) hZero
  obtain ⟨cover⟩ := fill hCoreZero
  let cover' : AuxiliaryBasePrimitiveCover M width limit (B.finsetCells \ I.biUnion (fun p => (E p).finsetCells)) :=
    { cover with geometry := fun p => ⟨(cover.geometry p).supportPositive, (cover.geometry p).supportPeriod, fun j hj =>
      (Int.ofNat_le.mpr (Nat.le_succ width)).trans ((cover.geometry p).transverseFat j hj)⟩ }
  have hProtect (p : ι) (hp : p ∈ I) (Q : HalfOpenLatticeBox 3) (_ : Q.IsNestedIn B)
      (_ : ∀ j, Q.lower j < Q.upper j) (hQ : Q.SeparatedBy (E p) 0) : Q.SeparatedBy (F p) (space : ℤ) := by
    obtain ⟨j, h⟩ := hQ
    have h' := hGrow p hp j
    dsimp only [W] at h'
    push_cast at h'
    rcases h with h | h
    · exact ⟨j, Or.inl (by change Q.upper j + 0 ≤ (E p).lower j at h; change Q.upper j + (space : ℤ) ≤ _; omega)⟩
    · exact ⟨j, Or.inr (by change (E p).upper j + 0 ≤ Q.lower j at h; change (F p).upper j + (space : ℤ) ≤ _; omega)⟩
  obtain ⟨U, S, hWidths, hApart, hSafe, hSub, hTile⟩ := ports I B F E movie start height limit (space : ℤ)
    ((le_max_left _ _).trans hHeight) (fun p hp => (hNest p hp).1) (fun p hp => (hNest p hp).2) hPos hPair hProtect
    cover' collar
  let T : LiteralMoviePorts M movie (start + (height : ℤ)) (C + (M : ℕ)) (limit + 6 * countBound) true U :=
    { S with count_le := S.count_le.trans (Nat.add_le_add_left (Nat.mul_le_mul_left 6 hCount) limit) }
  exact ⟨U, T, hWidths, hApart, hSafe, hSub, hTile⟩

end ContinuousRectangleTilings
