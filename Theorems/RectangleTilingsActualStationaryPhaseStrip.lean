import Theorems.RectangleTilingsPhaseProjectedStationaryDomain
import Theorems.RectangleTilingsPhaseResolvedTransport
import Theorems.RectangleTilingsPeriodicMovieClip

/-! Assemble an exact four-dimensional phase from its actual projected
regions. The old movie products and the terminal clips keep their cells. -/

set_option autoImplicit false
set_option maxHeartbeats 4250000
noncomputable section

namespace ContinuousRectangleTilings

theorem TwoAxisCondition.tile_literalPhase_of_stationarySlices_four
    {P : Finset (Box 4)} (hP : TwoAxisCondition P) (M : ℕ+)
    (hM : ∀ R ∈ P, ∀ j, (R j : ℕ) ∣ (M : ℕ))
    {ι κ : Type} (I : Finset ι) (C : ι → HalfOpenLatticeBox 3)
    (A : HalfOpenLatticeBox 3) (movie : Fin 4) (axis : Fin 3)
    (time : ℤ) (height : ℕ) (hHeight : (M : ℕ) ∣ height)
    (start : ℤ) (n : ℕ)
    (hStart : A.lower axis ≤ start)
    (hFinish : start + ((n * (M : ℕ) : ℕ) : ℤ) ≤ A.upper axis)
    (S : Finset κ) (clip : κ → PeriodicMovieClip M movie) :
    let target := movie.succAbove axis
    let finish := start + ((n * (M : ℕ) : ℕ) : ℤ)
    let ambient := extrudedBox movie time height A
    let lifted (p : ι) := extrudedBox movie time height (C p)
    let lower (p : ι) := max start ((lifted p).lower target)
    let upper (p : ι) := min finish ((lifted p).upper target)
    let projected (p : ι) := projectedLatticeBox (phaseNormalClip (lifted p) target start finish) target
    let removed := I.biUnion fun p => (C p).finsetCells
    let old := extrudedRegion movie time height removed
    let group := S.filter fun p => (clip p).axis = target ∧ (clip p).normalStart ≡ start [ZMOD (M : ℤ)]
    let terminal := group.biUnion (fun p => extrudedRegion movie (clip p).start (clip p).width (clip p).footprint.finsetCells)
    let z (k : ℕ) := start + ((k * (M : ℕ) : ℕ) : ℤ)
    let oldAt (k : ℕ) := I.filter fun p => lower p ≤ z k ∧ z k + (M : ℤ) ≤ upper p
    let terminalAt (k : ℕ) := group.filter fun p => (clip p).normalStart ≤ z k ∧
      z k < (clip p).normalStart + ((clip p).normalLength : ℤ)
    let free (k : ℕ) := (projectedLatticeBox ambient target).finsetCells \ (oldAt k).biUnion (fun p => (projected p).finsetCells)
    let ports (k : ℕ) := (terminalAt k).biUnion (fun p => (clip p).crossSection)
    (∀ p ∈ I, lower p ≡ start [ZMOD (M : ℤ)] ∧ upper p ≡ start [ZMOD (M : ℤ)]) →
    ((S : Set κ).PairwiseDisjoint fun p => extrudedRegion movie (clip p).start (clip p).width (clip p).footprint.finsetCells) →
    finiteRegionCharge P (S.biUnion fun p => extrudedRegion movie (clip p).start (clip p).width (clip p).footprint.finsetCells) = 0 →
    terminal ⊆ extrudedRegion movie time height (A.finsetCells \ removed) →
    (∀ k < n, finiteRegionCharge (ContinuousRectangleTilings.deleteAxisPalette P target) (free k \ ports k) = 0 →
      FiniteRegionTiling (ContinuousRectangleTilings.deleteAxisPalette P target) (free k \ ports k)) →
    FiniteRegionTiling P
      (extrudedRegion target start (n * (M : ℕ)) (projectedLatticeBox ambient target).finsetCells \
        ((old.filter fun u => start ≤ u target ∧ u target < finish) ∪ terminal)) := by
  classical
  intro target finish ambient lifted lower upper projected removed old group terminal z oldAt terminalAt free ports
    hAligned hApart hZero hFit hFill
  have hBaseAlign (p : ι) (hp : p ∈ I) :
      max start ((C p).lower axis) ≡ start [ZMOD (M : ℤ)] ∧
        min finish ((C p).upper axis) ≡ start [ZMOD (M : ℤ)] := by
    simpa only [lower, upper, lifted, target, extrudedBox_transverse_lower, extrudedBox_transverse_upper]
      using hAligned p hp
  have hT : target ≠ movie := Fin.succAbove_ne _ _
  let J := I.filter fun p => lower p ≤ upper p
  let width (p : ι) := (upper p - lower p).toNat
  obtain ⟨hWidth, _, hRead⟩ :=
    phaseNormalClip_stationaryFamily I C movie target hT time height M hHeight start finish
  change (∀ p ∈ J, lower p + (width p : ℤ) = upper p ∧
    ∃ j, (M : ℤ) ∣ (projected p).upper j - (projected p).lower j) at hWidth
  change
    (J.biUnion fun p => extrudedRegion target (lower p) (width p) (projected p).finsetCells) =
      (I.biUnion fun p => (lifted p).finsetCells).filter (fun u => start ≤ u target ∧ u target < finish) at hRead
  have hLifted : (I.biUnion fun p => (lifted p).finsetCells) = old := by
    simp only [lifted, ← extrudedRegion_box, old, removed, extrudedRegion_biUnion]
  rw [hLifted] at hRead
  have hWindow (k : ℕ) (hk : k < n) : start ≤ z k ∧ z k < finish := by
    have hlo := Int.natCast_nonneg (k * (M : ℕ))
    have hlt : k * (M : ℕ) < n * (M : ℕ) := Nat.mul_lt_mul_of_pos_right hk M.pos
    have hlt' : ((k * (M : ℕ) : ℕ) : ℤ) < ((n * (M : ℕ) : ℕ) : ℤ) := Int.ofNat_lt.mpr hlt
    dsimp only [z, finish]
    omega
  have hLevel (k : ℕ) : z k ≡ start [ZMOD (M : ℤ)] := by
    have hd : (M : ℤ) ∣ ((k * (M : ℕ) : ℕ) : ℤ) := Int.natCast_dvd_natCast.mpr (dvd_mul_left _ _)
    simpa only [z, add_zero] using (Int.ModEq.refl start).add (Int.modEq_zero_iff_dvd.mpr hd)
  have hDom (k : ℕ) (hk : k < n) :
      projectedRegionSlice target (z k) (extrudedRegion movie time height (A.finsetCells \ removed)) = free k ∧
        finiteRegionCharge (ContinuousRectangleTilings.deleteAxisPalette P target) (free k) = 0 :=
    hP.phaseProjectedStationary_domain_readback_four M hM I C A movie axis time height hHeight
      start finish start (z k) hStart hFinish (hWindow k hk) (hLevel k) hBaseAlign
  have hFitAt (k : ℕ) (hk : k < n) : ports k ⊆ free k := by
    intro v hv
    rw [← (hDom k hk).1]
    obtain ⟨p, hp, hv⟩ := Finset.mem_biUnion.mp hv
    obtain ⟨hg, hl, hu⟩ := Finset.mem_filter.mp hp
    have ht : (clip p).axis = target := (Finset.mem_filter.mp hg).2.1
    apply (mem_projectedRegionSlice _ _ _ _).mpr
    apply hFit
    refine Finset.mem_biUnion.mpr ⟨p, hg, ?_⟩
    rw [← (clip p).normalReadback]
    let u : Site 4 := Fin.insertNth (α := fun _ : Fin 4 => ℤ) target (z k) v
    change u ∈ extrudedRegion (clip p).axis (clip p).normalStart (clip p).normalLength (clip p).crossSection
    rw [ht, mem_extrudedRegion]
    simpa only [u, Fin.insertNth_apply_same, Fin.removeNth_insertNth] using And.intro hl (And.intro hu hv)
  have hActive (k : ℕ) : (J.filter fun p => lower p ≤ z k ∧
      z k + (M : ℤ) ≤ lower p + (width p : ℤ)) = oldAt k := by
    ext p
    simp only [Finset.mem_filter, oldAt]
    constructor
    · rintro ⟨hp, hl, hu⟩
      exact ⟨(Finset.mem_filter.mp hp).1, hl, ((hWidth p hp).1 ▸ hu)⟩
    · rintro ⟨hp, hl, hu⟩
      have hm : (0 : ℤ) < (M : ℤ) := by exact_mod_cast M.pos
      have hp' : p ∈ J := Finset.mem_filter.mpr ⟨hp, by omega⟩
      exact ⟨hp', hl, by rw [(hWidth p hp').1]; exact hu⟩
  have hTerminal :
      (group.biUnion fun p => extrudedRegion target (clip p).normalStart (clip p).normalLength (clip p).crossSection) = terminal := by
    apply Finset.biUnion_congr rfl
    intro p hp
    rw [← (Finset.mem_filter.mp hp).2.1]
    exact (clip p).normalReadback
  have hChart := hP.commonTransport_phaseStrip_positive target (M : ℕ) n M.pos hM start
    (projectedLatticeBox ambient target).finsetCells J lower width (fun p => (projected p).finsetCells)
    (fun p hp => (hAligned p (Finset.mem_filter.mp hp).1).1)
    (fun p hp => ((hWidth p hp).1).symm ▸ (hAligned p (Finset.mem_filter.mp hp).1).2)
    S (fun p => (clip p).axis) (fun p => (clip p).normalStart) (fun p => (clip p).normalLength)
    (fun p => (clip p).crossSection) (fun p _ => (clip p).normalLength_dvd)
    (by simpa only [PeriodicMovieClip.normalReadback] using hApart)
    (by simpa only [PeriodicMovieClip.normalReadback] using hZero)
  change
    (∀ k < n, ports k ⊆ (projectedLatticeBox ambient target).finsetCells \
      (J.filter fun p => lower p ≤ z k ∧ z k + (M : ℤ) ≤ lower p + (width p : ℤ)).biUnion
        (fun p => (projected p).finsetCells)) →
    (∀ k < n, finiteRegionCharge (ContinuousRectangleTilings.deleteAxisPalette P target)
      ((projectedLatticeBox ambient target).finsetCells \
        (J.filter fun p => lower p ≤ z k ∧ z k + (M : ℤ) ≤ lower p + (width p : ℤ)).biUnion
          (fun p => (projected p).finsetCells)) = 0) →
    (∀ k < n, finiteRegionCharge (ContinuousRectangleTilings.deleteAxisPalette P target)
      (((projectedLatticeBox ambient target).finsetCells \
        (J.filter fun p => lower p ≤ z k ∧ z k + (M : ℤ) ≤ lower p + (width p : ℤ)).biUnion
          (fun p => (projected p).finsetCells)) \ ports k) = 0 →
      FiniteRegionTiling (ContinuousRectangleTilings.deleteAxisPalette P target)
        (((projectedLatticeBox ambient target).finsetCells \
          (J.filter fun p => lower p ≤ z k ∧ z k + (M : ℤ) ≤ lower p + (width p : ℤ)).biUnion
            (fun p => (projected p).finsetCells)) \ ports k)) →
    FiniteRegionTiling P (extrudedRegion target start (n * (M : ℕ)) (projectedLatticeBox ambient target).finsetCells \
      ((J.biUnion fun p => extrudedRegion target (lower p) (width p) (projected p).finsetCells) ∪
        (group.biUnion fun p => extrudedRegion target (clip p).normalStart (clip p).normalLength (clip p).crossSection))) at hChart
  simp only [hActive, hRead, hTerminal] at hChart
  exact hChart hFitAt (fun k hk => (hDom k hk).2) hFill

end ContinuousRectangleTilings