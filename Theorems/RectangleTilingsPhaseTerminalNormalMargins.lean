import Theorems.RectangleTilingsPhaseTransportWindow
import Theorems.RectangleTilingsLiteralRunRecodingLayout
import Theorems.RectangleTilingsProtectedRunSource

/-! Keep the actual normal endpoint buffers along a run and its recodings. -/

set_option autoImplicit false
set_option maxHeartbeats 3400000
noncomputable section

namespace ContinuousRectangleTilings

def PeriodicMovieClip.NormalWallMargins {M : ℕ+} {movie : Fin 4}
    (C : PeriodicMovieClip M movie) (A : HalfOpenLatticeBox 4) (floor : ℕ) : Prop :=
  let stop := C.normalStart + (C.normalLength : ℤ)
  (C.normalStart = A.lower C.axis ∨ (floor : ℤ) ≤ C.normalStart - A.lower C.axis) ∧
  (stop = A.upper C.axis ∨ (floor : ℤ) ≤ A.upper C.axis - stop)

theorem PeriodicMovieClip.normalWallMargins_congr {M : ℕ+} {movie : Fin 4}
    {C D : PeriodicMovieClip M movie} (A : HalfOpenLatticeBox 4) (floor : ℕ)
    (hAxis : C.axis = D.axis) (hStart : C.normalStart = D.normalStart)
    (hLength : C.normalLength = D.normalLength) :
    C.NormalWallMargins A floor ↔ D.NormalWallMargins A floor := by
  simp only [PeriodicMovieClip.NormalWallMargins, hAxis, hStart, hLength]

theorem ProjectedArray.LiteralMoviePorts.RecodingLayout.normalWallMargins
    {M : ℕ+} {movie : Fin 4} {face : ℤ} {upper bound : ℕ} {forward : Bool}
    {U : Finset (Site 4)}
    {S : ProjectedArray.LiteralMoviePorts M movie face upper bound forward U}
    {W : EventInterval} {base : HalfOpenLatticeBox 3} {κ : Type}
    {J : Finset κ} {obstacle : κ → HalfOpenLatticeBox 3}
    {minimum central gap margin : ℕ}
    (L : ProjectedArray.LiteralMoviePorts.RecodingLayout S W base J obstacle minimum central gap margin)
    (A : HalfOpenLatticeBox 4) (floor : ℕ) (p : Fin S.count)
    (h : (S.asPeriodicMovieClip p).NormalWallMargins A floor) :
    (L.inputClip p).NormalWallMargins A floor ∧ (L.outputClip p).NormalWallMargins A floor := by
  obtain ⟨hi, ho, his, hos, hil, hol⟩ := L.normalSupport p
  exact ⟨(PeriodicMovieClip.normalWallMargins_congr A floor hi his hil).mpr h,
    (PeriodicMovieClip.normalWallMargins_congr A floor ho hos hol).mpr h⟩

theorem ProtectedRunSource.port_wallMargins
    {P : Finset (Box 4)} {A B : HalfOpenLatticeBox 4} {movie normal : Fin 4}
    {M : ℕ+} {bottom top expansion a K buffer : ℕ}
    {band : EventInterval} {forward : Bool}
    (R : ProtectedRunSource P A B movie normal M bottom top expansion a K buffer band forward)
    (hn : normal ≠ movie) {g0 bound G floor : ℕ}
    (H : DirectionalHoleAdmissible A B movie M g0 bound G (.baseRun normal hn))
    (hg : floor ≤ g0) (hb : floor ≤ buffer)
    (p : Fin R.packet.count) :
    ((R.packet.port p).lower normal = A.lower normal ∨
      (floor : ℤ) ≤ (R.packet.port p).lower normal - A.lower normal) ∧
    ((R.packet.port p).upper normal = A.upper normal ∨
      (floor : ℤ) ≤ A.upper normal - (R.packet.port p).upper normal) := by
  have hG : (floor : ℤ) ≤ g0 := Int.ofNat_le.mpr hg
  have hB : (floor : ℤ) ≤ buffer := Int.ofNat_le.mpr hb
  have hs := H.boundary_gaps normal
  have hReq : (DirectionalHoleKind.baseRun normal hn).requiredGap g0 G normal = g0 := by
    simp [DirectionalHoleKind.requiredGap, hn]
  rw [hReq] at hs
  have hNest := H.nested normal
  constructor
  · rcases (R.boundary_ports p).1 with he | hl
    · rw [he]
      exact hs.1.imp id (hG.trans)
    · right
      have hu := hNest.1
      omega
  · rcases (R.boundary_ports p).2 with he | hu
    · rw [he]
      exact hs.2.imp id (hG.trans)
    · right
      have hl := hNest.2.2
      omega

theorem exists_phaseTransportWindow_for_safe_clips
    (M : ℕ+) (pad : ℕ) (A : HalfOpenLatticeBox 4) (movie : Fin 4)
    (normal : Fin 3) (phase : ℤ)
    (hSize : 2 * ((pad : ℤ) + (M : ℤ)) <
      A.upper (movie.succAbove normal) - A.lower (movie.succAbove normal)) :
    let i := movie.succAbove normal
    ∃ lo hi : ℤ, ∃ n : ℕ, A.lower i ≤ lo ∧ hi ≤ A.upper i ∧ 0 < n ∧
      hi = lo + ((n * (M : ℕ) : ℕ) : ℤ) ∧ lo ≡ phase [ZMOD (M : ℤ)] ∧ hi ≡ phase [ZMOD (M : ℤ)] ∧
      lo - A.lower i < (pad : ℤ) + (M : ℤ) ∧ A.upper i - hi < (pad : ℤ) + (M : ℤ) ∧
      ∀ C : PeriodicMovieClip M movie, C.axis = i → C.normalStart ≡ phase [ZMOD (M : ℤ)] →
        C.NormalWallMargins A (pad + (M : ℕ)) →
        lo ≤ C.normalStart ∧ C.normalStart + (C.normalLength : ℤ) ≤ hi := by
  intro i
  obtain ⟨lo, hi, n, hLo, hHi, hN, hLen, hPL, hPU, _, _, hBoundLo, hBoundHi, fits⟩ :=
    exists_phaseTransportWindow M pad phase (A.lower i) (A.upper i) hSize
  refine ⟨lo, hi, n, hLo, hHi, hN, hLen, hPL, hPU, hBoundLo, hBoundHi, ?_⟩
  intro C hAxis hPhase hMargins
  have hD : (M : ℤ) ∣ (C.normalLength : ℤ) := Int.natCast_dvd_natCast.mpr C.normalLength_dvd
  have hStop : C.normalStart + (C.normalLength : ℤ) ≡ phase [ZMOD (M : ℤ)] := by
    simpa only [add_zero] using hPhase.add (Int.modEq_zero_iff_dvd.mpr hD)
  unfold PeriodicMovieClip.NormalWallMargins at hMargins
  rw [hAxis] at hMargins
  push_cast at hMargins
  exact fits C.normalStart (C.normalStart + (C.normalLength : ℤ)) hPhase hStop hMargins.1 hMargins.2

end ContinuousRectangleTilings