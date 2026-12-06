import Theorems.RectangleTilingsCompartmentParkingBank
import Theorems.RectangleTilingsSharedMovieDimensionsFirst
import Theorems.RectangleTilingsChronologyEndpointPlacement

/-! Choose one shared machine, outer parking compartments, and fine
addresses before the original event sources are revealed. -/

set_option autoImplicit false
set_option maxHeartbeats 7100000
noncomputable section

namespace ContinuousRectangleTilings

open ProjectedArray
open scoped Classical

namespace PreselectedTransverseLanes

variable {τ κ : Type} {mesh : ℕ+} {phase : Site 3} {A : HalfOpenLatticeBox 3}
  {I : Finset τ} {J : Finset κ} {O : κ → HalfOpenLatticeBox 3} {side gap margin : ℕ}

/-- The physical gap needed to select the bank can exceed the slack
used by a specific parking processor. The addresses stay literal. -/
def withLowerGap (L : PreselectedTransverseLanes mesh phase A I J O side gap margin)
    (smaller : ℕ) (h : smaller ≤ gap) : PreselectedTransverseLanes mesh phase A I J O side smaller margin where
  box := L.box
  nested := L.nested
  normal_lower := L.normal_lower
  normal_upper := L.normal_upper
  transverse_width := L.transverse_width
  transverse_phase := L.transverse_phase
  transverse_margin := L.transverse_margin
  clears_obstacles p hp q hq := (L.clears_obstacles p hp q hq).lower_gap (Int.ofNat_le.mpr h)
  separated _ hp _ hq hn := (L.separated hp hq hn).lower_gap (Int.ofNat_le.mpr h)

end PreselectedTransverseLanes

abbrev ScheduledMovieBankKey (events ports capPorts : ℕ) :=
  (Fin events × Fin ports) ⊕ ((Fin events × Fin ports) ⊕ Fin capPorts)

theorem scheduledMovieBankKey_card (events ports capPorts : ℕ) :
    Fintype.card (ScheduledMovieBankKey events ports capPorts) = 2 * (events * ports) + capPorts := by
  simp only [ScheduledMovieBankKey, Fintype.card_sum, Fintype.card_prod, Fintype.card_fin, two_mul, Nat.add_assoc]

theorem exists_realizedMovieRoomBank_dimensionsFirst (M : ℕ+)
    (events bankCount physicalCount physicalBound endpointFloor machineFloor roomMargin : ℕ) :
    ∃ side width depth : ℕ,
      0 < side ∧ 0 < width ∧ 0 < depth ∧ (M : ℕ) ∣ side ∧ (M : ℕ) ∣ width ∧ (M : ℕ) ∣ depth ∧
      endpointFloor ≤ side ∧ machineFloor ≤ width ∧ machineFloor ≤ depth ∧
    ∀ (mesh : ℕ+) (bankSide bankGuard bankMargin outerMargin reserveGap : ℕ),
      (mesh : ℕ) ∣ bankSide →
      let bankRoom := (bankCount + 1) * (bankSide + (mesh : ℕ) * bankGuard)
      let machineBound := ((M : ℕ) + 1) * width + depth
      ∃ ambientNeed : ℕ, 0 < ambientNeed ∧
    ∀ {ι τ : Type} [DecidableEq ι] [Fintype τ] {P : Finset (Box 4)} {A : HalfOpenLatticeBox 4}
      {I : Finset ι} {B : ι → HalfOpenLatticeBox 4} {movie : Fin 4}
      {kind : ι → DirectionalHoleKind movie}
      {bottom top length gap countBound maxWidth oldExpansion oldA oldK : ℕ}
      {S : ScheduledDirectionalMovie P A I B movie M kind bottom top length gap countBound maxWidth oldExpansion oldA oldK}
      (W : ScheduledMovieRealization S) (phase : Site 3) (g0 B0 G₀ : ℕ),
    Fintype.card τ ≤ bankCount → I.card ≤ physicalCount → max B0 W.expansion ≤ physicalBound →
    (∀ p ∈ I, DirectionalHoleAdmissible A (B p) movie M g0 B0 G₀ (kind p)) →
    (∀ j, (ambientNeed : ℤ) ≤ (projectedLatticeBox A movie).upper j - (projectedLatticeBox A movie).lower j) →
    let base := projectedLatticeBox A movie
    let physical (p : ι) := projectedLatticeBox (W.physicalBox p) movie
    ∃ G : SharedMovieEndpointGrid M events base I physical side width depth roomMargin outerMargin reserveGap,
    ∃ outerBank : PreselectedTransverseLanes mesh phase base (Finset.univ : Finset Unit)
      (ScheduledMovieRealization.bankObstacleKeys I) (W.bankObstacle G.machine) bankRoom bankGuard bankMargin,
    ∃ fineBank : PreselectedTransverseLanes mesh phase base (Finset.univ : Finset τ)
      (ScheduledMovieRealization.bankObstacleKeys I) (W.bankObstacle G.machine) bankSide bankGuard bankMargin,
      (∀ p, (fineBank.box p).IsNestedIn (outerBank.box ((), p.2))) ∧
      ∀ j, (machineFloor : ℤ) ≤ G.machine.upper j - G.machine.lower j ∧
        G.machine.upper j - G.machine.lower j ≤ (machineBound : ℤ) := by
  obtain ⟨side, width, depth, hs, hw, hd, hsP, hwP, hdP, hsFloor, hwFloor, hdFloor, makeGrid⟩ :=
    exists_uniform_sharedMovieEndpointGrid_dimensionsFirst M events physicalCount physicalBound endpointFloor machineFloor roomMargin
  refine ⟨side, width, depth, hs, hw, hd, hsP, hwP, hdP, hsFloor, hwFloor, hdFloor, ?_⟩
  intro mesh bankSide bankGuard bankMargin outerMargin reserveGap hSide bankRoom machineBound
  obtain ⟨machineNeed, makeGrid⟩ := makeGrid outerMargin reserveGap
  let bound := max physicalBound machineBound
  obtain ⟨bankNeed, hBankNeed, makeBank⟩ := exists_uniform_movie_compartmentBank mesh bankCount physicalCount
    bankSide bound bankGuard bankMargin hSide
  refine ⟨max machineNeed bankNeed, hBankNeed.trans_le (le_max_right _ _), ?_⟩
  intro ι τ _ _ P A I B movie kind bottom top length gap countBound maxWidth oldExpansion oldA oldK S
    W phase g0 B0 G₀ hKeys hCount hBound hGeom hLarge base physical
  have hOrd (p : ι) (hp : p ∈ I) (j : Fin 3) : (physical p).lower j ≤ (physical p).upper j :=
    (W.physicalBox_nested (fun p hp => (hGeom p hp).nested) p hp (movie.succAbove j)).2.1
  have hShort (p : ι) (hp : p ∈ I) : ∃ j, (physical p).upper j - (physical p).lower j ≤ (physicalBound : ℤ) := by
    obtain ⟨n, hn⟩ := W.physicalBox_projected_short hGeom p hp
    exact ⟨n.succAbove 0, (hn _ (Fin.succAbove_ne _ _)).trans (Int.ofNat_le.mpr hBound)⟩
  obtain ⟨G⟩ := makeGrid base I physical hCount
    (fun j => (Int.ofNat_le.mpr (le_max_left _ _)).trans (hLarge j)) hOrd hShort
  have hMachine (j : Fin 3) : (machineFloor : ℤ) ≤ G.machine.upper j - G.machine.lower j ∧
      G.machine.upper j - G.machine.lower j ≤ (machineBound : ℤ) := by
    by_cases hj : j = 2
    · rw [hj, G.depthSize]
      exact ⟨Int.ofNat_le.mpr hdFloor, Int.ofNat_le.mpr (Nat.le_add_left _ _)⟩
    · rw [G.lateralSize j hj, add_sub_cancel_left]
      have h₁ : width ≤ ((M : ℕ) + 1) * width := Nat.le_mul_of_pos_left _ (Nat.succ_pos _)
      have h₂ : ((M : ℕ) + 1) * width ≤ machineBound := Nat.le_add_right _ _
      exact ⟨by exact_mod_cast hwFloor.trans h₁, by exact_mod_cast h₂⟩
  obtain ⟨outerBank, fineBank, hFine⟩ := makeBank (τ := τ) W G.machine phase g0 B0 G₀ hKeys hCount
    (hBound.trans (le_max_left _ _)) (fun j => (hMachine j).2.trans (Int.ofNat_le.mpr (le_max_right _ _)))
    hGeom (fun j => (Int.ofNat_le.mpr (le_max_right _ _)).trans (hLarge j))
  exact ⟨G, outerBank, fineBank, hFine, hMachine⟩

end ContinuousRectangleTilings
