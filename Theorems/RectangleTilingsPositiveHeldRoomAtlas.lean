import Theorems.RectangleTilingsOrdinaryHeldStationaryRegistry
import Theorems.RectangleTilingsStoredArrayRoomRestore

/-! The actual grouped array rooms become independently positive stationary obstacles. -/
set_option autoImplicit false
set_option maxHeartbeats 4400000
noncomputable section

namespace ContinuousRectangleTilings.LiteralCohortTags

open ProjectedArray

theorem exists_positiveHeldRoomAtlas_three {P : Finset (Box 4)} (hP : TwoAxisCondition P) (movie : Fin 4) :
    ∃ D : ℕ, 0 < D ∧ ∀ (M : ℕ+) (_hM : ∀ R ∈ P, ∀ j, (R j : ℕ) ∣ (M : ℕ)),
      D ≤ (M : ℕ) → ∃ minimum : ℕ, 0 < minimum ∧
      ∀ scale : ℕ, minimum ≤ scale → ∀ bound : ℕ, ∃ gap depth : ℕ,
      ∀ {ι : Type} (B : HalfOpenLatticeBox 3) (phase : Site 3) (mesh fat actualGap : ℕ)
        (room : ι → HalfOpenLatticeBox 3) (array : ι → ArrayBoundary P movie scale)
        (long : ι → Fin 3),
      0 < mesh → fat ≤ mesh → (M : ℕ) ∣ mesh → gap ≤ actualGap → depth ≤ mesh →
      (∀ p, (array p).carriers.card ≤ bound) →
      (∀ p q, q ∈ (array p).carriers → ∀ j,
        (room p).lower j + (actualGap : ℤ) ≤ (arrayFootprint movie ((array p).atom q) scale).lower j ∧
        (arrayFootprint movie ((array p).atom q) scale).upper j + (actualGap : ℤ) ≤ (room p).upper j) →
      (∀ p, ((array p).carriers : Set (ArrayCarrier P)).Pairwise fun q r =>
        (arrayFootprint movie ((array p).atom q) scale).SeparatedBy
          (arrayFootprint movie ((array p).atom r) scale) (actualGap : ℤ)) →
      (∀ p j, (room p).upper j - (room p).lower j = (mesh : ℤ)) →
      (∀ p j, (room p).lower j ≡ phase j [ZMOD (mesh : ℤ)] ∧ (room p).upper j ≡ phase j [ZMOD (mesh : ℤ)]) →
      (∀ p j, B.lower j + (max fat 1 : ℕ) ≤ (room p).lower j ∧
        (room p).upper j + (max fat 1 : ℕ) ≤ B.upper j) →
      (Pairwise fun p q => (room p).SeparatedBy (room q) 1) →
      ∃ R : OrdinaryStationaryAtlas (deleteAxisPalette P movie) B phase mesh fat (mesh + 2)
        (fun p => (array p).footprintSupport) long, R.box = room := by
  obtain ⟨D, hD, build⟩ := hP.exists_positiveStoredArrayRoom_three movie
  refine ⟨D, hD, fun M hM hDM => ?_⟩
  obtain ⟨minimum, hMin, build⟩ := build M hM hDM
  refine ⟨minimum, hMin, fun scale hScale bound => ?_⟩
  obtain ⟨gap, depth, build⟩ := build scale hScale bound
  refine ⟨gap, depth, ?_⟩
  intro ι B phase mesh fat actualGap room array long hMesh hFat hPeriod hGap hDepth
    hCount hClear hPair hWidth hGrid hInset hApart
  have hPos (p : ι) (j : Fin 3) : (room p).lower j < (room p).upper j := by
    have hh := hWidth p j
    have hm := Int.natCast_pos.mpr hMesh
    omega
  have hLo (p : ι) (j : Fin 3) : B.lower j < (room p).lower j := by
    have h := (hInset p j).1
    have h1 : (1 : ℤ) ≤ ((max fat 1 : ℕ) : ℤ) := Int.ofNat_le.mpr (le_max_right _ _)
    omega
  have hHi (p : ι) (j : Fin 3) : (room p).upper j < B.upper j := by
    have h := (hInset p j).2
    have h1 : (1 : ℤ) ≤ ((max fat 1 : ℕ) : ℤ) := Int.ofNat_le.mpr (le_max_right _ _)
    omega
  refine ⟨{
    box := room
    contains := ?_
    nested := fun p j => ⟨(hLo p j).le, (hPos p j).le, (hHi p j).le⟩
    positive := hPos
    nonspanning := fun p => ⟨0, 1, by decide, Or.inl (hLo p 0), Or.inl (hLo p 1)⟩
    cuts := ?_
    short := ?_
    separated := hApart
    tiling := ?_ }, rfl⟩
  · intro p x hx
    obtain ⟨q, hq, hx⟩ := Finset.mem_biUnion.mp hx
    apply ((room p).mem_finsetCells_iff x).mpr
    intro j
    have hp := hClear p q hq j
    have h := ((arrayFootprint movie ((array p).atom q) scale).mem_finsetCells_iff x).mp hx j
    have hNat := Int.natCast_nonneg actualGap
    exact ⟨by omega, by omega⟩
  · intro p j
    have hf : (fat : ℤ) ≤ ((max fat 1 : ℕ) : ℤ) := Int.ofNat_le.mpr (le_max_left _ _)
    have hi := hInset p j
    exact ⟨Or.inr (Or.inr ⟨(hGrid p j).1, by omega, by have h := hPos p j; omega⟩),
      Or.inr (Or.inr ⟨(hGrid p j).2, by have h := hPos p j; omega, by omega⟩)⟩
  · intro p j _
    have he := hWidth p j
    change (room p).upper j + 1 - ((room p).lower j - 1) ≤ ((mesh + 2 : ℕ) : ℤ)
    push_cast
    omega
  · intro p
    apply build (room p) (array p)
    · exact fun j => (Int.ofNat_le.mpr hDepth).trans_eq (hWidth p j).symm
    · intro j
      rw [hWidth p j]
      exact Int.natCast_dvd_natCast.mpr hPeriod
    · exact hCount p
    · intro q hq j
      have h := hClear p q hq j
      have hG := Int.ofNat_le.mpr hGap
      exact ⟨by omega, by omega⟩
    · exact fun _ hq _ hr hne => (hPair p hq hr hne).lower_gap (Int.ofNat_le.mpr hGap)

end ContinuousRectangleTilings.LiteralCohortTags
