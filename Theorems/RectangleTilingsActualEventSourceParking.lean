import Theorems.RectangleTilingsMachineEmitterUnaryGeometry
import Theorems.RectangleTilingsSourceIndependentParking
import Theorems.RectangleTilingsWallCompiledLiteralCohorts

/-! Reveal the actual local event ports in their preselected parking bank. -/

set_option autoImplicit false
set_option maxHeartbeats 3800000
noncomputable section

namespace ContinuousRectangleTilings

open scoped Classical

namespace PreselectedTransverseLanes

variable {ι κ η : Type} {mesh : ℕ+} {phase : Site 3}
    {B : HalfOpenLatticeBox 3} {I : Finset ι} {J : Finset κ}
    {O : κ → HalfOpenLatticeBox 3} {side gap margin : ℕ}

/-- Reveal a local catalogue at injectively assigned global bank keys. -/
def pullback (L : PreselectedTransverseLanes mesh phase B I J O side gap margin)
    (K : Finset η) (key : η ↪ ι) (hKey : ∀ p ∈ K, key p ∈ I) :
    PreselectedTransverseLanes mesh phase B K J O side gap margin where
  box p := L.box (key p.1, p.2)
  nested p hp := L.nested (key p.1, p.2) (hKey p.1 hp)
  normal_lower p hp := L.normal_lower (key p.1, p.2) (hKey p.1 hp)
  normal_upper p hp := L.normal_upper (key p.1, p.2) (hKey p.1 hp)
  transverse_width p hp := L.transverse_width (key p.1, p.2) (hKey p.1 hp)
  transverse_phase p hp := L.transverse_phase (key p.1, p.2) (hKey p.1 hp)
  transverse_margin p hp := L.transverse_margin (key p.1, p.2) (hKey p.1 hp)
  clears_obstacles p hp := L.clears_obstacles (key p.1, p.2) (hKey p.1 hp)
  separated := by
    intro p hp q hq hn
    apply L.separated (Finset.mem_product.mpr ⟨hKey p.1 (Finset.mem_product.mp hp).1, Finset.mem_univ _⟩)
      (Finset.mem_product.mpr ⟨hKey q.1 (Finset.mem_product.mp hq).1, Finset.mem_univ _⟩)
    intro h
    exact hn (Prod.ext (key.injective (congrArg Prod.fst h))
      (congrArg (Prod.snd : ι × Fin 3 → Fin 3) h))

variable (L : PreselectedTransverseLanes mesh phase B I J O side gap margin)

/-- Disjointness from a full-span envelope supplies quantitative separation
from the already revealed parked clip inside it. The separation is on a
short axis of the envelope, so the inner residue slack supplies the gap. -/
theorem avoids_occupiedEnvelope {M : ℕ+} {movie : Fin 4}
    (source : ι → PeriodicMovieClip M movie) (slack width : ℕ) {p : ι} (hp : p ∈ I)
    (hRoom : width + (M : ℕ) + 2 * slack ≤ side)
    (hInside : ∀ q ∈ I, (source q).footprint.IsNestedIn B)
    (hWidth : ∀ q ∈ I, ∀ j ≠ (source q).normal,
      (source q).footprint.upper j - (source q).footprint.lower j ≤ (width : ℤ))
    (X : HalfOpenLatticeBox 3) (hX : X.IsNestedIn B)
    (hPos : ∀ j, X.lower j < X.upper j)
    (hAvoid : Disjoint X.finsetCells (L.box (p, (source p).normal)).finsetCells) :
    X.SeparatedBy ((source p).translateFootprint (L.sourceShift slack source p)).footprint (slack : ℤ) := by
  let n := (source p).normal
  let E := L.box (p, n)
  have hE (j : Fin 3) : E.lower j < E.upper j := by
    by_cases hj : j = n
    · subst j
      change (L.box (p, n)).lower n < (L.box (p, n)).upper n
      rw [L.normal_lower (p, n) hp, L.normal_upper (p, n) hp]
      change B.lower n < B.upper n
      have hx := hX n
      have hw := hPos n
      omega
    · have hw := L.transverse_width (p, n) hp j hj
      have hs : 0 < side := by have hm := M.pos; omega
      exact sub_pos.mp (hw.symm ▸ Int.ofNat_lt.mpr hs)
  have hCells : Disjoint X.cells E.cells := by
    apply Set.disjoint_left.mpr
    intro x hx he
    exact Finset.disjoint_left.mp hAvoid ((X.mem_finsetCells_iff x).mpr hx)
      ((E.mem_finsetCells_iff x).mpr he)
  obtain ⟨j, hj⟩ := HalfOpenLatticeBox.separatedBy_zero_of_cells_disjoint hPos hE hCells
  have hShort : j ≠ n := by
    intro he
    subst j
    change X.upper n + 0 ≤ (L.box (p, n)).lower n ∨ (L.box (p, n)).upper n + 0 ≤ X.lower n at hj
    rw [L.normal_lower (p, n) hp, L.normal_upper (p, n) hp] at hj
    change X.upper n + 0 ≤ B.lower n ∨ B.upper n + 0 ≤ X.lower n at hj
    have hx := hX n
    have hw := hPos n
    rcases hj with hj | hj <;> omega
  obtain ⟨hl, hu⟩ := (L.sourceShift_geometry slack width source hRoom hInside hWidth p hp).2 j hShort
  refine ⟨j, ?_⟩
  change X.upper j + 0 ≤ (L.box (p, (source p).normal)).lower j ∨
    (L.box (p, (source p).normal)).upper j + 0 ≤ X.lower j at hj
  rcases hj with hj | hj
  · exact Or.inl (by omega)
  · exact Or.inr (by omega)

end PreselectedTransverseLanes

namespace ProjectedArray.LiteralMoviePorts

variable {M : ℕ+} {movie : Fin 4} {face : ℤ} {upper bound : ℕ} {forward : Bool}
    {U : Finset (Site 4)} (T : LiteralMoviePorts M movie face upper bound forward U)

theorem orientedParkingClip_positive (p : Fin T.count) (j : Fin 3) :
    (T.orientedParkingClip p).footprint.lower j < (T.orientedParkingClip p).footprint.upper j := by
  by_cases hj : j = (T.orientedParkingClip p).normal
  · subst j
    exact sub_pos.mp ((Int.natCast_pos.mpr M.pos).trans_le (T.orientedParkingClip_normal_lower p))
  · exact sub_pos.mp (T.orientedParkingClip_transverse p j hj).1

/-- A protected event stream has the exact normal wall alternatives and
positive transverse margins required by the stationary-aware unary solver. -/
theorem orientedParkingClip_ordinaryRod
    (B : HalfOpenLatticeBox 3) (minimum shortWidth rawBound clearance reserve : ℕ) (guard : ℤ)
    (hMinM : minimum ≤ (M : ℕ)) (hMinWidth : minimum ≤ shortWidth) (hBound : upper ≤ rawBound)
    (hClearance : clearance ≤ reserve) (hGuard : (clearance : ℤ) ≤ guard) (hReserve : 0 < reserve)
    (hWidth : ∀ p j, j ≠ T.normal p → (shortWidth : ℤ) ≤ (T.box p).upper j - (T.box p).lower j)
    (hProtect : ∀ p, EventStreamProtection B movie (T.box p) (T.normal p) reserve guard)
    (p : Fin T.count) :
    StationaryUnaryRod B (T.orientedParkingClip p) minimum rawBound clearance := by
  let X := T.orientedParkingClip p
  have hAxis : movie.succAbove X.normal = T.normal p := T.clipNormal_eq p
  have hTrans (j : Fin 3) (hj : j ≠ X.normal) :
      B.lower j + (clearance : ℤ) ≤ X.footprint.lower j ∧
      X.footprint.upper j + (clearance : ℤ) ≤ B.upper j := by
    have hAxisNe : movie.succAbove j ≠ T.normal p := fun h => hj (Fin.succAbove_right_injective (h.trans hAxis.symm))
    obtain ⟨hl, hu⟩ := (hProtect p).transverseInset j hAxisNe
    change guard ≤ X.footprint.lower j - B.lower j at hl
    change guard ≤ B.upper j - X.footprint.upper j at hu
    exact ⟨by omega, by omega⟩
  have hWall :
      (X.footprint.lower X.normal = B.lower X.normal ∨ (reserve : ℤ) ≤ X.footprint.lower X.normal - B.lower X.normal) ∧
      (X.footprint.upper X.normal = B.upper X.normal ∨ (reserve : ℤ) ≤ B.upper X.normal - X.footprint.upper X.normal) := by
    change ((T.box p).lower (movie.succAbove X.normal) = B.lower X.normal ∨
      (reserve : ℤ) ≤ (T.box p).lower (movie.succAbove X.normal) - B.lower X.normal) ∧
      ((T.box p).upper (movie.succAbove X.normal) = B.upper X.normal ∨
        (reserve : ℤ) ≤ B.upper X.normal - (T.box p).upper (movie.succAbove X.normal))
    rw [hAxis]
    exact (hProtect p).normalWalls X.normal hAxis
  have hFar : (reserve : ℤ) ≤ X.footprint.lower X.normal - B.lower X.normal ∨
      (reserve : ℤ) ≤ B.upper X.normal - X.footprint.upper X.normal := by
    change (reserve : ℤ) ≤ (T.box p).lower (movie.succAbove X.normal) - B.lower X.normal ∨
      (reserve : ℤ) ≤ B.upper X.normal - (T.box p).upper (movie.succAbove X.normal)
    rw [hAxis]
    exact (hProtect p).oneFarEnd X.normal hAxis
  have hCast : (clearance : ℤ) ≤ reserve := Int.ofNat_le.mpr hClearance
  have hNormal : (X.footprint.lower X.normal = B.lower X.normal ∨
      (clearance : ℤ) ≤ X.footprint.lower X.normal - B.lower X.normal) ∧
      (X.footprint.upper X.normal = B.upper X.normal ∨
      (clearance : ℤ) ≤ B.upper X.normal - X.footprint.upper X.normal) :=
    ⟨hWall.1.imp_right (hCast.trans ·), hWall.2.imp_right (hCast.trans ·)⟩
  have hNest : X.footprint.IsNestedIn B := by
    intro j
    have ho := (T.orientedParkingClip_positive p j).le
    by_cases hj : j = X.normal
    · subst j
      obtain ⟨hl, hu⟩ := hWall
      have hn := Int.natCast_nonneg reserve
      exact ⟨by rcases hl with h | h <;> omega, ho, by rcases hu with h | h <;> omega⟩
    · obtain ⟨hl, hu⟩ := hTrans j hj
      have hn := Int.natCast_nonneg clearance
      exact ⟨by omega, ho, by omega⟩
  refine ⟨hNest, ?_, ?_, hTrans, hNormal, ?_⟩
  · intro j
    by_cases hj : j = X.normal
    · subst j
      exact (Int.ofNat_le.mpr hMinM).trans (T.orientedParkingClip_normal_lower p)
    · exact (Int.ofNat_le.mpr hMinWidth).trans (T.orientedParkingClip_short_lower shortWidth hWidth p j hj)
  · exact fun j hj => (T.orientedParkingClip_transverse p j hj).2.trans (Int.ofNat_le.mpr hBound)
  · have hn := Int.natCast_pos.mpr hReserve
    change B.lower X.normal < X.footprint.lower X.normal ∨ X.footprint.upper X.normal < B.upper X.normal
    exact hFar.imp (by intro h; omega) (by intro h; omega)

theorem orientedParkingClip_contact_width (B : HalfOpenLatticeBox 3) (reserve pad : ℕ) (guard : ℤ)
    (hReserve : pad + (M : ℕ) ≤ reserve)
    (hProtect : ∀ p, EventStreamProtection B movie (T.box p) (T.normal p) reserve guard)
    (p : Fin T.count) :
    (T.orientedParkingClip p).footprint.NormalContactWidth B (T.orientedParkingClip p).normal (pad + (M : ℕ)) := by
  intro hContact
  exact (Int.ofNat_le.mpr hReserve).trans ((hProtect p).contactWidth _ (T.clipNormal_eq p) hContact)

variable {ι κ : Type} {mesh : ℕ+} {phase : Site 3}
    {B : HalfOpenLatticeBox 3} {I : Finset ι} {J : Finset κ}
    {O : κ → HalfOpenLatticeBox 3} {side gap margin : ℕ}
    (L : PreselectedTransverseLanes mesh phase B I J O side gap margin)
    (key : Fin T.count ↪ ι) (hKey : ∀ p, key p ∈ I)
    (slack rawBound : ℕ) (hRoom : rawBound + (M : ℕ) + 2 * slack ≤ side)
    (hSlack : gap ≤ slack) (hBound : upper ≤ rawBound)
    (hNest : ∀ p, (T.footprint p).IsNestedIn B)
    (hAvoid : ∀ p q, q.1 ∈ I → Disjoint (T.footprint p).finsetCells (L.box q).finsetCells)

/-- The actual local ports determine their destinations using only their
assigned keys. The obstacle catalogue and unoccupied envelopes stay fixed. -/
def parkingInBank : FixedRunParking M movie B Finset.univ T.orientedParkingClip J O gap margin :=
  (L.pullback Finset.univ key (fun p _ => hKey p)).toParking_of_disjoint_sources slack rawBound
    T.orientedParkingClip hRoom hSlack (fun p _ => hNest p)
    (fun p _ j hj => (T.orientedParkingClip_transverse p j hj).2.trans (Int.ofNat_le.mpr hBound))
    (fun p _ j => T.orientedParkingClip_positive p j)
    (fun p _ q _ => (hAvoid q (key p, (T.orientedParkingClip p).normal) (hKey p)).symm)

theorem parkingInBank_shift_of_readback
    (source : ι → PeriodicMovieClip M movie) (p : Fin T.count)
    (hSource : source (key p) = T.orientedParkingClip p) :
    (T.parkingInBank L key hKey slack rawBound hRoom hSlack hBound hNest hAvoid).shift p =
      L.sourceShift slack source (key p) := by
  change (L.pullback Finset.univ key (fun p _ => hKey p)).sourceShift slack T.orientedParkingClip p =
    L.sourceShift slack source (key p)
  unfold PreselectedTransverseLanes.sourceShift
  rw [hSource]
  rfl

/-- Existing occupied lanes are admissible as additional obstacles.
Only their actual footprints are registered with the unary processor. -/
def parkingInBank_withOccupied (source : ι → PeriodicMovieClip M movie) (occupied : Finset ι)
    (hOcc : occupied ⊆ I) (hFresh : ∀ p, key p ∉ occupied)
    (hOldNest : ∀ q ∈ occupied, (source q).footprint.IsNestedIn B)
    (hOldWidth : ∀ q ∈ occupied, ∀ j ≠ (source q).normal,
      (source q).footprint.upper j - (source q).footprint.lower j ≤ (rawBound : ℤ)) :
    FixedRunParking M movie B Finset.univ T.orientedParkingClip (J.disjSum occupied)
      (Sum.elim O (fun q => ((source q).translateFootprint (L.sourceShift slack source q)).footprint))
      gap margin := by
  let R := T.parkingInBank L key hKey slack rawBound hRoom hSlack hBound hNest hAvoid
  let localBank := L.pullback Finset.univ key (fun p _ => hKey p)
  let oldBank := L.pullback occupied (Function.Embedding.refl ι) (fun p hp => hOcc hp)
  have hPark (p : Fin T.count) :
      (R.parked p).footprint.IsNestedIn (L.box (key p, (T.orientedParkingClip p).normal)) :=
    (localBank.sourceShift_geometry slack rawBound T.orientedParkingClip hRoom
      (fun p _ => hNest p)
      (fun p _ j hj => (T.orientedParkingClip_transverse p j hj).2.trans (Int.ofNat_le.mpr hBound))
      p (Finset.mem_univ _)).1
  have hActive (q : ι) (hq : q ∈ occupied) :
      ((source q).translateFootprint (L.sourceShift slack source q)).footprint.IsNestedIn
        (L.box (q, (source q).normal)) :=
    (oldBank.sourceShift_geometry slack rawBound source hRoom hOldNest hOldWidth q hq).1
  refine
    { shift := R.shift
      shift_periodic := R.shift_periodic
      normal_fixed := R.normal_fixed
      nested := R.nested
      transverse_margin := R.transverse_margin
      clears_obstacles := ?_
      clears_sources := R.clears_sources
      separated := R.separated }
  intro p hp x hx
  cases x with
  | inl j => exact R.clears_obstacles p hp j (Finset.inl_mem_disjSum.mp hx)
  | inr q =>
    have hq := Finset.inr_mem_disjSum.mp hx
    have hDiff : (key p, (T.orientedParkingClip p).normal) ≠ (q, (source q).normal) := by
      intro h
      have hEq : key p = q := congrArg Prod.fst h
      exact hFresh p (hEq.symm ▸ hq)
    obtain ⟨j, hj | hj⟩ := L.separated
      (Finset.mem_product.mpr ⟨hKey p, Finset.mem_univ _⟩)
      (Finset.mem_product.mpr ⟨hOcc hq, Finset.mem_univ _⟩) hDiff
    · have hpj := hPark p j
      have hqj := hActive q hq j
      exact ⟨j, Or.inl (by change (R.parked p).footprint.upper j + (gap : ℤ) ≤
        ((source q).translateFootprint (L.sourceShift slack source q)).footprint.lower j; omega)⟩
    · have hpj := hPark p j
      have hqj := hActive q hq j
      exact ⟨j, Or.inr (by change
        ((source q).translateFootprint (L.sourceShift slack source q)).footprint.upper j + (gap : ℤ) ≤
        (R.parked p).footprint.lower j; omega)⟩

include hRoom hNest hAvoid in
theorem orientedParkingClip_clearsOccupied (source : ι → PeriodicMovieClip M movie) (occupied : Finset ι)
    (hOcc : occupied ⊆ I)
    (hOldNest : ∀ q ∈ occupied, (source q).footprint.IsNestedIn B)
    (hOldWidth : ∀ q ∈ occupied, ∀ j ≠ (source q).normal,
      (source q).footprint.upper j - (source q).footprint.lower j ≤ (rawBound : ℤ))
    (p : Fin T.count) {q : ι} (hq : q ∈ occupied) :
    (T.orientedParkingClip p).footprint.SeparatedBy
      ((source q).translateFootprint (L.sourceShift slack source q)).footprint (slack : ℤ) := by
  let oldBank := L.pullback occupied (Function.Embedding.refl ι) (fun p hp => hOcc hp)
  exact oldBank.avoids_occupiedEnvelope source slack rawBound hq hRoom hOldNest hOldWidth
    (T.footprint p) (hNest p) (T.orientedParkingClip_positive p)
    (hAvoid p (q, (source q).normal) (hOcc hq))

end ProjectedArray.LiteralMoviePorts
end ContinuousRectangleTilings
