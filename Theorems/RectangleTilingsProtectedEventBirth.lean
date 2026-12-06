import Theorems.RectangleTilingsStationaryDuringBirth
import Theorems.RectangleTilingsLiteralMoviePortFootprints
import Theorems.RectangleTilingsRefinedEventCompiler

/-! Replay previously born arrays through the literal new event stage. -/
set_option autoImplicit false
set_option maxHeartbeats 3100000
noncomputable section

namespace ContinuousRectangleTilings.ProjectedArray

namespace PositiveArrayStage

variable {P : Finset (Box 4)} {movie : Fin 4} {scale H : ℕ}

/-- An actual strictly interior birth tail cannot share any footprint
site with a reserved full-height array column. The proof uses the
literal site at the newborn array's actual height. -/
theorem outputFits_away_reservedColumns
    {base W : Finset (Site 3)} {input born : ArrayBoundary P movie scale}
    {keep : Finset (Site 4)} {start : ℤ}
    (S : PositiveArrayStage base input born (keep ∪ extrudedRegion movie start H W) start H)
    (hBefore : ∀ p ∈ born.carriers, born.height p < H) :
    born.Fits (base \ W) H := by
  intro p hp
  obtain ⟨hh, hx⟩ := S.outputFits p hp
  refine ⟨hh, fun x h => Finset.mem_sdiff.mpr ⟨hx h, ?_⟩⟩
  intro hxW
  let u : Site 4 := movie.insertNth (start + (born.height p : ℤ)) x
  have hu : u movie = start + (born.height p : ℤ) := Fin.insertNth_apply_same _ _ _
  have huv : movie.removeNth u = x := Fin.removeNth_insertNth _ _ _
  have hUp : (born.height p : ℤ) < H := Int.ofNat_lt.mpr (hBefore p hp)
  have hz : 0 ≤ (born.height p : ℤ) := Int.natCast_nonneg _
  have hUnder : u ∈ extrudedRegion movie start H W :=
    (mem_extrudedRegion _ _ _ _ _).mpr ⟨by omega, by omega, huv.symm ▸ hxW⟩
  have hAbove : u ∈ born.above start H := by
    apply Finset.mem_biUnion.mpr
    refine ⟨p, hp, ?_⟩
    apply (mem_extrudedRegion _ _ _ _ _).mpr
    have hLength : (0 : ℤ) < ((H - born.height p : ℕ) : ℤ) :=
      Int.natCast_pos.mpr (Nat.sub_pos_of_lt (hBefore p hp))
    exact ⟨by exact hu.ge, by rw [hu]; omega, huv.symm ▸ h⟩
  exact Finset.disjoint_left.mp S.reserveDisjoint (Finset.mem_union_right _ hUnder)
    (Finset.mem_union_right _ hAbove)

/-- Turn a genuine new event into a birth on top of the already held
array inventory. The old carrier phases are retained, each new height is
literal, and the physical holes and open recoder ports remain the exact
reserve of the resulting stage. -/
theorem keepThrough_compiledEventBirth {M : ℕ+} {start : ℤ}
    (stored born : ArrayBoundary P movie scale) (base : Finset (Site 3))
    (physical ports : Finset (Site 4))
    (hM : ∀ R ∈ P, (R movie : ℕ) ∣ (M : ℕ))
    (hScale : 0 < scale) (hPeriod : (M : ℕ) ∣ H) (hHeight : 0 < H)
    (hInside : stored.footprintSupport ⊆ base)
    (hBirth : ∀ p ∈ born.carriers, born.height p < H)
    (hPhysical : Disjoint physical (extrudedRegion movie start H stored.footprintSupport))
    (hPorts : ∀ u ∈ ports, movie.removeNth u ∉ stored.footprintSupport)
    (stage : PositiveArrayStage base (ArrayBoundary.empty P movie scale) born
      ((physical ∪ ports) ∪ extrudedRegion movie start H stored.footprintSupport) start H) :
    ∃ L R : ArrayBoundary P movie scale,
      L.PhaseMatched (M : ℕ) stored ∧
      R.carriers = stored.carriers ∪ born.carriers ∧
      (∀ p ∈ stored.carriers, Nat.ModEq (M : ℕ) (R.height p) (stored.height p)) ∧
      (∀ p ∈ born.carriers, R.height p = born.height p) ∧
      PositiveArrayStage base L R (physical ∪ ports) start H := by
  have hKeep : Disjoint (physical ∪ ports) (extrudedRegion movie start H stored.footprintSupport) := by
    apply Finset.disjoint_union_left.mpr
    exact ⟨hPhysical, Finset.disjoint_left.mpr fun _ hu hv =>
      hPorts _ hu ((mem_extrudedRegion _ _ _ _ _).mp hv).2.2⟩
  exact keepStationaryArraysDuringBirth M hM stored born base start H (physical ∪ ports)
    hScale hPeriod (Nat.le_of_dvd hHeight hPeriod) hInside (stage.outputFits_away_reservedColumns hBirth) hKeep stage

end PositiveArrayStage
end ContinuousRectangleTilings.ProjectedArray
