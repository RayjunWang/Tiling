import Theorems.RectangleTilingsTwoEndedSingletonParkedCollector

/-! A phase plan uses terminal geometry only after its literal axis/phase
filter. It can retain the full original terminal catalogue for the charge
ledger while checking clearances only for the current phase's terminals. -/

set_option autoImplicit false
set_option maxHeartbeats 4000000
noncomputable section
namespace ContinuousRectangleTilings

theorem SingletonParkedPhasePlan.extend_terminalSet
    {ν ε τ : Type} {P : Finset (Box 4)} {M : ℕ+} {movie : Fin 4} {axis : Fin 3}
    {A : HalfOpenLatticeBox 3} {time start : ℤ} {height n : ℕ}
    {I : Finset ν} {W : ν → HalfOpenLatticeBox 3} {J : Finset ε} {E : ε → HalfOpenLatticeBox 3}
    {physical raw : Finset (Site 3)} {T S : Finset τ} {clip : τ → PeriodicMovieClip M movie} {upper : τ → Bool}
    {minimum nativeCount carrierCount oldBound oldClear C mesh : ℕ}
    (H : SingletonParkedPhasePlan P M movie axis A time height start n I W J E physical raw T clip upper
      minimum nativeCount carrierCount oldBound oldClear C mesh)
    (hGroup : T.filter (fun p => (clip p).axis = movie.succAbove axis ∧
        (clip p).normalStart ≡ start [ZMOD (M : ℤ)]) =
      S.filter (fun p => (clip p).axis = movie.succAbove axis ∧
        (clip p).normalStart ≡ start [ZMOD (M : ℤ)]))
    (hCount : J.card + S.card ≤ carrierCount) :
    SingletonParkedPhasePlan P M movie axis A time height start n I W J E physical raw S clip upper
      minimum nativeCount carrierCount oldBound oldClear C mesh := by
  refine {
    start_inside := H.start_inside
    finish_inside := H.finish_inside
    ordered := H.ordered
    native := H.native
    native_charge := H.native_charge
    physical_wrapper := H.physical_wrapper
    physical_inside := H.physical_inside
    ambient_charge := H.ambient_charge
    physical_foreign := H.physical_foreign
    foreign := H.foreign
    foreign_pair := H.foreign_pair
    middle_foreign := H.middle_foreign
    terminal_fits := ?_
    raw_subset := H.raw_subset
    shell := H.shell
    native_count := H.native_count
    carrier_count := hCount
    blocks := ?_ }
  · simpa only [hGroup] using H.terminal_fits
  · simpa only [hGroup] using H.blocks

namespace SingletonParkedCollectorPhase

variable {τ : Type} {P : Finset (Box 4)} {M : ℕ+} {movie : Fin 4} {A : HalfOpenLatticeBox 3}
  {physical raw : Finset (Site 3)} {T : Finset τ} {clip : τ → PeriodicMovieClip M movie} {upper : τ → Bool}
  {time : ℤ} {height : ℕ} {r : CollectorPhaseGroup M}
  {minimum nativeCount carrierCount oldBound oldClear C mesh : ℕ}

def extendTerminals
    (D : SingletonParkedCollectorPhase P M movie A physical raw T clip upper time height r
      minimum nativeCount carrierCount oldBound oldClear C mesh) (S : Finset τ)
    (hGroup : T.filter (fun p => (clip p).axis = movie.succAbove r.1 ∧
        (clip p).normalStart ≡ D.window.start [ZMOD (M : ℤ)]) =
      S.filter (fun p => (clip p).axis = movie.succAbove r.1 ∧
        (clip p).normalStart ≡ D.window.start [ZMOD (M : ℤ)]))
    (hCount : D.J.card + S.card ≤ carrierCount) :
    SingletonParkedCollectorPhase P M movie A physical raw S clip upper time height r
      minimum nativeCount carrierCount oldBound oldClear C mesh where
  nativeKey := D.nativeKey
  foreignKey := D.foreignKey
  pad := D.pad
  window := D.window
  I := D.I
  W := D.W
  J := D.J
  E := D.E
  geometry := D.geometry.extend_terminalSet hGroup hCount

theorem extendTerminals_nativeComplement
    (D : SingletonParkedCollectorPhase P M movie A physical raw T clip upper time height r
      minimum nativeCount carrierCount oldBound oldClear C mesh) (S : Finset τ)
    (hGroup) (hCount) : (D.extendTerminals S hGroup hCount).nativeComplement = D.nativeComplement := rfl

end SingletonParkedCollectorPhase

theorem SelectedLiteralPhaseWindow.active_terminalFilter
    {τ : Type} {M : ℕ+} {movie : Fin 4} {A : HalfOpenLatticeBox 3} {r : CollectorPhaseGroup M} {pad : ℕ}
    (window : SelectedLiteralPhaseWindow A r pad) (S : Finset τ) (clip : τ → PeriodicMovieClip M movie) :
    (S.filter (fun p => (clip p).phaseGroup = r)).filter (fun p => (clip p).axis = movie.succAbove r.1 ∧
      (clip p).normalStart ≡ window.start [ZMOD (M : ℤ)]) =
    S.filter (fun p => (clip p).axis = movie.succAbove r.1 ∧
      (clip p).normalStart ≡ window.start [ZMOD (M : ℤ)]) := by
  classical
  rw [window.terminalFilter_eq, window.terminalFilter_eq]
  simp only [Finset.filter_filter, and_self]

end ContinuousRectangleTilings
