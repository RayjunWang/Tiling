import Theorems.RectangleTilingsDirectionalRunWindows
import Theorems.RectangleTilingsDirectionalBandFootprints

/-! Literal reservation geometry for the complete family of scheduled runs. -/

set_option autoImplicit false
set_option maxHeartbeats 1900000
noncomputable section

namespace ContinuousRectangleTilings

/-- The maximal movie interval of a whole band together with an adjoining cap. -/
def runBandLower (A : HalfOpenLatticeBox 4) (movie : Fin 4) (bottom : ℕ) (band : EventInterval) : ℤ :=
  if band.lower = A.lower movie + (bottom : ℤ) then A.lower movie else band.lower

def runBandUpper (A : HalfOpenLatticeBox 4) (movie : Fin 4) (top : ℕ) (band : EventInterval) : ℤ :=
  if band.upper = A.upper movie - (top : ℤ) then A.upper movie else band.upper

theorem runBand_width (A : HalfOpenLatticeBox 4) (movie : Fin 4) (bottom top : ℕ) (band : EventInterval) :
    runBandUpper A movie top band - runBandLower A movie bottom band ≤
      ((band.width + bottom + top : ℕ) : ℤ) := by
  have h := band.width_cast
  unfold runBandLower runBandUpper
  push_cast
  split <;> split <;> omega

theorem runBands_ordered (A : HalfOpenLatticeBox 4) (movie : Fin 4) (bottom top : ℕ)
    (B C : EventInterval) (hB : B.upper ≤ A.upper movie - (top : ℤ))
    (hC : A.lower movie + (bottom : ℤ) ≤ C.lower) (h : B.upper < C.lower)
    (hB₁ : A.lower movie + (bottom : ℤ) ≤ B.lower) (hC₂ : C.upper ≤ A.upper movie - (top : ℤ)) :
    runBandUpper A movie top B < runBandLower A movie bottom C := by
  have hoB := B.ordered
  have hoC := C.ordered
  have hl : C.lower ≠ A.lower movie + (bottom : ℤ) := by omega
  have hu : B.upper ≠ A.upper movie - (top : ℤ) := by omega
  simpa [runBandLower, runBandUpper, hl, hu] using h

theorem directionalRunWindow_in_runBand (A B : HalfOpenLatticeBox 4) (movie : Fin 4)
    (bottom top padding : ℕ) (band : EventInterval)
    (hL : A.lower movie + (bottom : ℤ) ≤ band.lower)
    (hU : band.upper ≤ A.upper movie - (top : ℤ))
    (hLow : if B.lower movie = A.lower movie then band.lower = A.lower movie + (bottom : ℤ)
      else band.lower + (padding : ℤ) ≤ B.lower movie)
    (hUp : if B.upper movie = A.upper movie then band.upper = A.upper movie - (top : ℤ)
      else B.upper movie + (padding : ℤ) ≤ band.upper) :
    runBandLower A movie bottom band ≤ directionalRunWindowLower A B movie band ∧
      directionalRunWindowUpper A B movie band ≤ runBandUpper A movie top band := by
  constructor
  · by_cases h : B.lower movie = A.lower movie
    · rw [if_pos h] at hLow
      simp [runBandLower, directionalRunWindowLower, hLow, h]
    · rw [directionalRunWindowLower, if_neg h, runBandLower]
      split <;> omega
  · by_cases h : B.upper movie = A.upper movie
    · rw [if_pos h] at hUp
      simp [runBandUpper, directionalRunWindowUpper, hUp, h]
    · rw [directionalRunWindowUpper, if_neg h, runBandUpper]
      split <;> omega

/-- A literal long-run reserve with bounded transverse expansion. Its
normal interval is the unchanged original long interval. -/
structure ScheduledRunReserve (A B W : HalfOpenLatticeBox 4) (movie normal : Fin 4)
    (bottom top expansion : ℕ) (band : EventInterval) : Prop where
  in_ambient : W.IsNestedIn A
  contains_hole : B.IsNestedIn W
  movie_window : W.lower movie = directionalRunWindowLower A B movie band ∧
    W.upper movie = directionalRunWindowUpper A B movie band
  in_band : runBandLower A movie bottom band ≤ W.lower movie ∧ W.upper movie ≤ runBandUpper A movie top band
  normal_exact : W.lower normal = B.lower normal ∧ W.upper normal = B.upper normal
  transverse_width : ∀ j ≠ movie, j ≠ normal → W.upper j - W.lower j ≤ (expansion : ℤ)

theorem ScheduledRunReserve.transverse_expansion {A B W : HalfOpenLatticeBox 4}
    {movie normal : Fin 4} {bottom top expansion : ℕ} {band : EventInterval}
    (R : ScheduledRunReserve A B W movie normal bottom top expansion band) :
    ∀ j ≠ movie, B.lower j - W.lower j ≤ (expansion : ℤ) ∧
      W.upper j - B.upper j ≤ (expansion : ℤ) := by
  intro j hj
  by_cases he : j = normal
  · subst j
    rw [R.normal_exact.1, R.normal_exact.2]
    simp
  · have hw := R.transverse_width j hj he
    obtain ⟨h₁, h₂, h₃⟩ := R.contains_hole j
    exact ⟨by omega, by omega⟩

/-- Within a short band, the true separation of the physical boxes lies
on a transverse axis, even for runs with different long directions. -/
theorem ScheduledRunReserve.projected_separated_sameBand {A B C W V : HalfOpenLatticeBox 4}
    {movie first second : Fin 4} {bottom top e f clearance margin : ℕ} {band : EventInterval}
    (R : ScheduledRunReserve A B W movie first bottom top e band)
    (S : ScheduledRunReserve A C V movie second bottom top f band)
    (hB : B.lower movie < B.upper movie) (hC : C.lower movie < C.upper movie)
    (hShort : band.width + bottom + top ≤ clearance) (hGap : margin + e + f ≤ clearance)
    (hSep : B.SeparatedBy C (clearance : ℤ)) :
    (projectedLatticeBox W movie).SeparatedBy (projectedLatticeBox V movie) (margin : ℤ) := by
  let lo := runBandLower A movie bottom band
  let hi := runBandUpper A movie top band
  have hwidth : hi - lo ≤ (clearance : ℤ) :=
    (runBand_width A movie bottom top band).trans (Int.ofNat_le.mpr hShort)
  have hBIn : lo ≤ B.lower movie ∧ B.lower movie < hi ∧
      B.lower movie ≤ B.lower movie ∧ B.lower movie < B.upper movie := by
    refine ⟨R.in_band.1.trans (R.contains_hole movie).1, ?_, le_rfl, hB⟩
    exact hB.trans_le ((R.contains_hole movie).2.2.trans R.in_band.2)
  have hCIn : lo ≤ C.lower movie ∧ C.lower movie < hi ∧
      C.lower movie ≤ C.lower movie ∧ C.lower movie < C.upper movie := by
    refine ⟨S.in_band.1.trans (S.contains_hole movie).1, ?_, le_rfl, hC⟩
    exact hC.trans_le ((S.contains_hole movie).2.2.trans S.in_band.2)
  obtain ⟨j, hj⟩ := hSep.projected_of_shortMovieBand movie lo hi _ _ hwidth hBIn hCIn
  have hDecr : ((margin : ℤ) + (e : ℤ) + (f : ℤ)) ≤ (clearance : ℤ) := by exact_mod_cast hGap
  have hCouple : (projectedLatticeBox B movie).SeparatedBy (projectedLatticeBox C movie)
      ((margin : ℤ) + (e : ℤ) + (f : ℤ)) := by
    refine ⟨j, ?_⟩
    rcases hj with hh | hh <;> [left; right] <;> omega
  exact hCouple.expanded_both (fun j => R.transverse_expansion _ (Fin.succAbove_ne _ _))
    (fun j => S.transverse_expansion _ (Fin.succAbove_ne _ _))

/-- A wrapper has no cells in any other physical hole. When the
other hole meets the window, its separating axis stays transverse. -/
theorem ScheduledRunReserve.avoids_otherHole {A B C W : HalfOpenLatticeBox 4}
    {movie normal : Fin 4} {bottom top expansion clearance : ℕ} {band : EventInterval}
    (R : ScheduledRunReserve A B W movie normal bottom top expansion band)
    (hB : B.lower movie < B.upper movie)
    (hShort : band.width + bottom + top ≤ clearance) (hGap : 1 + expansion ≤ clearance)
    (hSep : B.SeparatedBy C (clearance : ℤ)) :
    Disjoint W.finsetCells C.finsetCells := by
  apply Finset.disjoint_left.mpr
  intro x hx hy
  have hx' := (W.mem_finsetCells_iff x).mp hx
  have hy' := (C.mem_finsetCells_iff x).mp hy
  let lo := runBandLower A movie bottom band
  let hi := runBandUpper A movie top band
  have hwidth : hi - lo ≤ (clearance : ℤ) :=
    (runBand_width A movie bottom top band).trans (Int.ofNat_le.mpr hShort)
  have hBIn : lo ≤ B.lower movie ∧ B.lower movie < hi ∧
      B.lower movie ≤ B.lower movie ∧ B.lower movie < B.upper movie := by
    exact ⟨R.in_band.1.trans (R.contains_hole movie).1,
      hB.trans_le ((R.contains_hole movie).2.2.trans R.in_band.2), le_rfl, hB⟩
  obtain ⟨j, hj⟩ := hSep.projected_of_shortMovieBand movie lo hi _ _ hwidth hBIn
    ⟨R.in_band.1.trans (hx' movie).1, (hx' movie).2.trans_le R.in_band.2, (hy' movie).1, (hy' movie).2⟩
  let k := movie.succAbove j
  have hExpand := R.transverse_expansion k (Fin.succAbove_ne _ _)
  have hxk := hx' k
  have hyk := hy' k
  change (B.upper k + (clearance : ℤ) ≤ C.lower k) ∨
    (C.upper k + (clearance : ℤ) ≤ B.lower k) at hj
  have hGap' : (1 : ℤ) + (expansion : ℤ) ≤ (clearance : ℤ) := by exact_mod_cast hGap
  rcases hj with h | h <;> omega

end ContinuousRectangleTilings

