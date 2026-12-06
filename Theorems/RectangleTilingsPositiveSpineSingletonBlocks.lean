import Theorems.RectangleTilingsPositiveSpinePhaseNativeGeometry
import Theorems.RectangleTilingsSingletonParkedCollectorBlocks
import Theorems.RectangleTilingsParkedCollectorSourceGeometry

/-! Actual singleton collector blocks from a positive normal-first
spine, unchanged parked clips and the actual selected continuing boxes.
All solver-side regularity, paths and projected guards are derived from
literal original-coordinate geometry.
-/

set_option autoImplicit false
set_option maxHeartbeats 14000000
noncomputable section

namespace ContinuousRectangleTilings
open scoped Classical

theorem PositivePhaseSpine.nativeFirst_singletonParkedBlocks
    {Q : Finset (Box 3)} (movie : Fin 4) (axis : Fin 3) (A : HalfOpenLatticeBox 3)
    (lo time : ℤ) (M : ℕ+) (n height minimum oldBound oldClear C mesh fine : ℕ)
    (hC : 0 < C) (hFine : 0 < fine) (hDiv : C ∣ fine)
    (hTime : ((2 * mesh + 6 * C + 1 : ℕ) : ℤ) ≤ height)
    (hLateral : ∀ j ≠ axis, ((5 * mesh + 8 * C : ℕ) : ℤ) ≤ A.upper j - A.lower j) :
    let hi := lo + ((n * (M : ℕ) : ℕ) : ℤ)
    let eMovie := phaseMovieFirstEquiv movie axis
    let f := phaseLateralEquiv movie axis eMovie (phaseMovieFirstEquiv_spec movie axis)
    let e := phaseNativeFirstEquiv axis f
    let normalized := A.reindex e
    ∀ {ν ε τ : Type} [Fintype ν] (F : ν → HalfOpenLatticeBox 3) (physical outside : Finset (Site 3))
      (J : Finset ε) (E : ε → HalfOpenLatticeBox 3) (S : Finset τ)
      (clip : τ → PeriodicMovieClip M movie) (upper : τ → Bool),
    let native := fun p => (F p).reindex e.symm
    PositivePhaseSpine Q normalized lo hi M fine normalized.lower physical outside F →
    (∀ p ∈ J, (E p).IsNestedIn A ∧
      (∀ j ≠ axis, (C : ℤ) ≤ (E p).upper j - (E p).lower j) ∧
      (∀ j ≠ axis, ((E p).lower j = A.lower j ∨ 4 * (C : ℤ) ≤ (E p).lower j - A.lower j) ∧
        ((E p).upper j = A.upper j ∨ 4 * (C : ℤ) ≤ A.upper j - (E p).upper j)) ∧
      (∀ j ≠ axis, A.lower j < (E p).lower j ∨ (E p).upper j < A.upper j)) →
    ((J : Set ε).Pairwise fun p q => (E p).SeparatedBy (E q) (6 * (C : ℤ) + 1)) →
    (∀ p ∈ J, ∀ q, (E p).SeparatedBy (native q) (3 * (C : ℤ) + 1)) →
    (∀ p ∈ S, (clip p).footprint.IsNestedIn A ∧
      (time ≤ (clip p).start ∧ (clip p).start + ((clip p).width : ℤ) ≤ time + (height : ℤ)) ∧
      (if upper p then (clip p).start + ((clip p).width : ℤ) = time + (height : ℤ) else (clip p).start = time) ∧
      (minimum ≤ (clip p).width ∧ (clip p).width ≤ oldBound) ∧
      (∀ j ≠ (clip p).normal, (minimum : ℤ) ≤ (clip p).footprint.upper j - (clip p).footprint.lower j ∧
        (clip p).footprint.upper j - (clip p).footprint.lower j ≤ (oldBound : ℤ)) ∧
      (∀ j ≠ (clip p).normal, A.lower j + (oldClear : ℤ) ≤ (clip p).footprint.lower j ∧
        (clip p).footprint.upper j + (oldClear : ℤ) ≤ A.upper j)) →
    ((S : Set τ).Pairwise fun p q => upper p = upper q →
      (clip p).footprint.SeparatedBy (clip q).footprint
        (6 * (mesh : ℤ) + 6 * (C : ℤ) + 1 + (oldClear : ℤ) + (oldClear : ℤ))) →
    (∀ p ∈ S, ∀ q ∈ J, (clip p).footprint.SeparatedBy (E q)
      (3 * (mesh : ℤ) + 6 * (C : ℤ) + 1 + (oldClear : ℤ))) →
    (∀ p ∈ S, ∀ q, (clip p).footprint.SeparatedBy (native q)
      (3 * (mesh : ℤ) + 3 * (C : ℤ) + 1 + (oldClear : ℤ))) →
    let target := movie.succAbove axis
    let base := (projectedLatticeBox (extrudedBox movie time height A) target).reindex eMovie
    let projected := fun B => (projectedLatticeBox (extrudedBox movie time height B) target).reindex eMovie
    let packet := fun p => (projectedLatticeBox (clip p).box (clip p).axis).reindex eMovie
    let group := S.filter fun p => (clip p).axis = target ∧ (clip p).normalStart ≡ lo [ZMOD (M : ℤ)]
    ∀ k < n,
    let z := lo + ((k * (M : ℕ) : ℕ) : ℤ)
    let activeW := Finset.univ.filter fun p => (native p).lower axis ≤ z ∧ z + (M : ℤ) ≤ (native p).upper axis
    let activeE := J.filter fun p => (E p).lower axis ≤ z ∧ z + (M : ℤ) ≤ (E p).upper axis
    let activeS := group.filter fun p => (clip p).normalStart ≤ z ∧ z < (clip p).normalStart + ((clip p).normalLength : ℤ)
    ActualBoundaryGroupedGeometry minimum 1 oldBound oldClear C mesh (oldBound + 2 * oldClear)
      base activeW activeE activeS (fun p => projected (native p)) (fun p => projected (E p))
      (fun p => activeS.filter fun q => q = p) packet (fun p => parkedTerminalFrame oldClear (packet p)) upper := by
  intro hi eMovie f e normalized ν ε τ inst F physical outside J E S clip upper native
    spine hE hEPair hENative hClip hClipPair hClipE hClipNative target base projected packet group k hk z activeW activeE activeS
  have hHeight : 0 < height := by exact_mod_cast (show (0 : ℤ) < height by omega)
  have hFit : C ≤ height := by have hc := Int.ofNat_le.mpr (Nat.zero_le C); exact_mod_cast (show (C : ℤ) ≤ height by omega)
  have hZ : z ≡ lo [ZMOD (M : ℤ)] := by
    exact (Int.ModEq.refl lo).add (Int.modEq_zero_iff_dvd.mpr
      (Int.natCast_dvd_natCast.mpr (dvd_mul_left (M : ℕ) k))) |>.trans (by simp)
  have hZLo : lo ≤ z := by dsimp only [z]; omega
  have hZHi : z < hi := by
    have hp : (0 : ℤ) < M := Int.natCast_pos.mpr M.pos
    have hn := Int.ofNat_le.mpr (Nat.mul_le_mul_right (M : ℕ) (Nat.succ_le_of_lt hk))
    dsimp only [hi, z]
    push_cast at hn ⊢
    nlinarith
  obtain ⟨hReg, hConn, hNE⟩ := PositivePhaseSpine.nativeFirst_projected_nativeGeometry
    movie axis A lo hi time M height C fine hHeight hC hFit hFine hDiv
    (fun j hj => by have h := hLateral j hj; push_cast at h; omega) F physical outside spine z hZLo hZHi hZ
  have hNativeActive (p : ν) (hp : p ∈ activeW) : (native p).lower axis ≤ z ∧ z < (native p).upper axis := by
    have h := (Finset.mem_filter.mp hp).2
    have hm : (0 : ℤ) < M := Int.natCast_pos.mpr M.pos
    omega
  have hForeignActive (p : ε) (hp : p ∈ activeE) : (E p).lower axis ≤ z ∧ z < (E p).upper axis := by
    have h := (Finset.mem_filter.mp hp).2
    have hm : (0 : ℤ) < M := Int.natCast_pos.mpr M.pos
    omega
  have hSource (p : τ) (hp : p ∈ activeS) : p ∈ S ∧ (clip p).normal = axis ∧
      (clip p).footprint.lower axis ≤ z ∧ z < (clip p).footprint.upper axis := by
    obtain ⟨hpG, hActive⟩ := Finset.mem_filter.mp hp
    obtain ⟨hpS, hAxis, hPhase⟩ := Finset.mem_filter.mp hpG
    have hn : (clip p).normal = axis := Fin.succAbove_right_injective hAxis
    rw [(clip p).normalLength_cast, add_sub_cancel, PeriodicMovieClip.normalStart, hn] at hActive
    exact ⟨hpS, hn, hActive⟩
  have hTail (p : τ) (hp : p ∈ activeS) : tailLatticeBox (packet p) = phaseLateralBox (clip p).footprint axis f := by
    change tailLatticeBox ((projectedLatticeBox (clip p).box (clip p).axis).reindex eMovie) = _
    rw [PeriodicMovieClip.axis, (hSource p hp).2.1, PeriodicMovieClip.box]
    exact phaseLateralBox_eq_stationary_tail movie axis eMovie (phaseMovieFirstEquiv_spec movie axis)
      (clip p).start (clip p).width (clip p).footprint
  apply actual_singletonParkedBlockGeometry minimum oldBound oldClear C mesh base activeW activeE activeS
    (fun p => projected (native p)) (fun p => projected (E p)) packet upper
  · intro j
    have hBase : base = tailPrismBox time height (phaseLateralBox A axis f) :=
      projected_stationary_phase_movieFirst movie axis eMovie (phaseMovieFirstEquiv_spec movie axis) time height A
    change ((5 * mesh + 8 * C : ℕ) : ℤ) ≤ base.upper j.succ - base.lower j.succ
    rw [hBase]
    exact hLateral (axis.succAbove (f j)) (Fin.succAbove_ne _ _)
  · have hBase : base = tailPrismBox time height (phaseLateralBox A axis f) :=
      projected_stationary_phase_movieFirst movie axis eMovie (phaseMovieFirstEquiv_spec movie axis) time height A
    change _ ≤ base.upper 0 - base.lower 0
    rw [hBase]
    simpa only [tailPrismBox, Fin.cons_zero, add_sub_cancel_left] using hTime
  · exact hReg
  · exact hConn
  · exact hNE
  · intro p hp
    obtain ⟨hn, hw, hm, hs⟩ := hE p (Finset.mem_filter.mp hp).1
    have hg := projected_stationary_phase_geometry A (E p) movie axis time height (C : ℤ) (4 * (C : ℤ)) hn
      (Int.ofNat_le.mpr hFit) hw hm hs
    obtain ⟨hN, hWidth, hWall, hSpan⟩ := projected_stationary_phase_foreign_geometry_movieFirst A (E p)
      movie axis time height (C : ℤ) (4 * (C : ℤ)) hg
    exact ⟨hN, hSpan, hWidth, hWall⟩
  · intro p hp q hq hne
    exact ((hEPair (Finset.mem_filter.mp hp).1 (Finset.mem_filter.mp hq).1 hne).projected_stationary_phase
      (by positivity) movie axis time height z (hForeignActive p hp) (hForeignActive q hq)).reindex eMovie
  · intro p hp q hq
    exact ((hENative p (Finset.mem_filter.mp hp).1 q).projected_stationary_phase
      (by positivity) movie axis time height z (hForeignActive p hp) (hNativeActive q hq)).reindex eMovie
  · intro p hp
    have h := hClip p (hSource p hp).1
    have hg := (clip p).parkedPhaseBox_geometry A time height minimum oldBound oldClear (upper p)
      h.1 h.2.1 h.2.2.1 h.2.2.2.1 h.2.2.2.2.1 h.2.2.2.2.2
    simpa only [packet, base, target, eMovie, PeriodicMovieClip.axis, (hSource p hp).2.1] using hg
  · intro p hp q hq hne hSide
    rw [hTail p hp, hTail q hq]
    exact (hClipPair (hSource p hp).1 (hSource q hq).1 hne hSide).phaseLateral_of_common_axis
      (by positivity) z (hSource p hp).2.2 (hSource q hq).2.2 f
  · intro p hp q hq
    rw [hTail p hp, phaseLateralBox_eq_stationary_tail movie axis eMovie (phaseMovieFirstEquiv_spec movie axis)]
    exact (hClipE p (hSource p hp).1 q (Finset.mem_filter.mp hq).1).phaseLateral_of_common_axis
      (by positivity) z (hSource p hp).2.2 (hForeignActive q hq) f
  · intro p hp q hq
    rw [hTail p hp, phaseLateralBox_eq_stationary_tail movie axis eMovie (phaseMovieFirstEquiv_spec movie axis)]
    exact (hClipNative p (hSource p hp).1 q).phaseLateral_of_common_axis
      (by positivity) z (hSource p hp).2.2 (hNativeActive q hq) f

end ContinuousRectangleTilings
