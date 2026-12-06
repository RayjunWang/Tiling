import Theorems.RectangleTilingsActualCompactPositiveUnion
import Theorems.RectangleTilingsDirectionalFillerInterface

/-!
# Two moduli for routing and the directional terminal filler

The terminal filler retains its original modulus `M₀`. First obtain its
physical minimum `g0`, then choose routing period `g0 * M₀`. All original
tile sides still divide the routing period. Every nonzero routing-period
multiple has width at least `g0` and remains divisible by `M₀`.

Packet counts and bounded side catalogues are then fixed before asking the
terminal theorem for `G` and `L`. Private lane pitch may depend on `G`;
the individual bounded packet widths do not depend on that pitch.
-/

set_option autoImplicit false
noncomputable section

namespace ContinuousRectangleTilings

open scoped Classical

def augmentedRoutingPeriod (g0 terminal : ℕ) : ℕ := g0 * terminal

theorem augmentedRoutingPeriod_pos {g0 terminal : ℕ} (hg : 0 < g0) (ht : 0 < terminal) :
    0 < augmentedRoutingPeriod g0 terminal := Nat.mul_pos hg ht

theorem terminal_dvd_augmentedRoutingPeriod (g0 terminal : ℕ) : terminal ∣ augmentedRoutingPeriod g0 terminal :=
  ⟨g0, Nat.mul_comm _ _⟩

theorem minimum_le_augmentedRoutingPeriod {g0 terminal : ℕ} (ht : 0 < terminal) :
    g0 ≤ augmentedRoutingPeriod g0 terminal := by
  have h : 1 ≤ terminal := ht
  simpa only [Nat.mul_one] using Nat.mul_le_mul_left g0 h

theorem tile_sides_dvd_augmentedRoutingPeriod {d : ℕ} {P : Finset (Box d)} {terminal : ℕ}
    (g0 : ℕ) (h : ∀ R ∈ P, ∀ i, (R i : ℕ) ∣ terminal) :
    ∀ R ∈ P, ∀ i, (R i : ℕ) ∣ augmentedRoutingPeriod g0 terminal :=
  fun R hR i => (h R hR i).trans (terminal_dvd_augmentedRoutingPeriod g0 terminal)

theorem nonzero_augmented_multiple {g0 terminal D : ℕ} (ht : 0 < terminal)
    (hD : 0 < D) (hdvd : augmentedRoutingPeriod g0 terminal ∣ D) :
    g0 ≤ D ∧ terminal ∣ D :=
  ⟨(minimum_le_augmentedRoutingPeriod ht).trans (Nat.le_of_dvd hD hdvd),
    (terminal_dvd_augmentedRoutingPeriod g0 terminal).trans hdvd⟩

theorem positive_augmented_int_multiple {g0 terminal : ℕ} (hg : 0 < g0) (ht : 0 < terminal)
    {D : ℤ} (hD : 0 < D) (hdvd : (augmentedRoutingPeriod g0 terminal : ℤ) ∣ D) :
    (g0 : ℤ) ≤ D ∧ (terminal : ℤ) ∣ D := by
  have hp : (0 : ℤ) < augmentedRoutingPeriod g0 terminal := by
    exact_mod_cast augmentedRoutingPeriod_pos hg ht
  obtain ⟨k, hk⟩ := hdvd
  have hkpos : 0 < k := by nlinarith
  have hDge : (augmentedRoutingPeriod g0 terminal : ℤ) ≤ D := by nlinarith
  have hg' : (g0 : ℤ) ≤ augmentedRoutingPeriod g0 terminal := by
    exact_mod_cast minimum_le_augmentedRoutingPeriod (g0 := g0) ht
  have hterm : (terminal : ℤ) ∣ (augmentedRoutingPeriod g0 terminal : ℤ) := by
    exact_mod_cast terminal_dvd_augmentedRoutingPeriod g0 terminal
  exact ⟨hg'.trans hDge, hterm.trans ⟨k, hk⟩⟩

/-- This is where the augmented period enters the actual compact moves.
The terminal filler still sees its original modulus. -/
theorem ProtectedCoreRelocation.nonzero_correction_terminal_width
    {g0 terminal : ℕ} (ht : 0 < terminal)
    {B stratum : HalfOpenLatticeBox 4} {center : Site 4} {extent pitch clearance padding : ℤ}
    {cuts : Finset (Fin 4)} {slot : ℕ}
    (T : ProtectedCoreRelocation (augmentedRoutingPeriod g0 terminal) B stratum center
      extent pitch clearance padding cuts slot)
    (i : Fin 4) (hD : 0 < (T.move i).distance) :
    g0 ≤ (T.move i).distance ∧ terminal ∣ (T.move i).distance :=
  nonzero_augmented_multiple ht hD (T.move_distance_dvd i)

theorem DirectionalHoleKind.sideCondition_of_dvd {movie : Fin 4}
    (kind : DirectionalHoleKind movie) {terminal routing B0 : ℕ}
    (hmod : terminal ∣ routing) (B : HalfOpenLatticeBox 4)
    (h : kind.sideCondition routing B0 B) : kind.sideCondition terminal B0 B := by
  cases kind with
  | bounded => exact h
  | movieLong => exact h
  | baseRun axis haxis =>
    have hd : (terminal : ℤ) ∣ (routing : ℤ) := by exact_mod_cast hmod
    exact ⟨hd.trans h.1, h.2⟩

theorem DirectionalHoleAdmissible.of_dvd {movie : Fin 4} {terminal routing g0 B0 G : ℕ}
    {ambient B : HalfOpenLatticeBox 4} {kind : DirectionalHoleKind movie}
    (h : DirectionalHoleAdmissible ambient B movie routing g0 B0 G kind)
    (hmod : terminal ∣ routing) : DirectionalHoleAdmissible ambient B movie terminal g0 B0 G kind :=
  ⟨h.nested, h.minimum_width, kind.sideCondition_of_dvd hmod B h.side_condition, h.boundary_gaps⟩

def DirectionalResidualCertificate.with_terminal_modulus
    {P : Finset (Box 4)} {movie : Fin 4} {terminal routing g0 K B0 G : ℕ}
    {ambient : HalfOpenLatticeBox 4} {residual : Finset (Site 4)}
    (C : DirectionalResidualCertificate P routing movie g0 K B0 G ambient residual)
    (hmod : terminal ∣ routing) : DirectionalResidualCertificate P terminal movie g0 K B0 G ambient residual where
  holes := C.holes
  box := C.box
  kind := C.kind
  admissible h hh := (C.admissible h hh).of_dvd hmod
  separated := C.separated
  literal_residual := C.literal_residual
  charge_zero := C.charge_zero

theorem DirectionalFillerAt.of_dvd {P : Finset (Box 4)} {movie : Fin 4}
    {terminal routing g0 K B0 G L : ℕ}
    (fill : DirectionalFillerAt P terminal movie g0 K B0 G L) (hmod : terminal ∣ routing) :
    DirectionalFillerAt P routing movie g0 K B0 G L := by
  intro ambient holes box kind hlarge hadm hsep hzero
  exact fill ambient holes box kind hlarge (fun h hh => (hadm h hh).of_dvd hmod) hsep hzero

theorem DirectionalResidualCertificate.fill_with_terminal_modulus
    {P : Finset (Box 4)} {movie : Fin 4} {terminal routing g0 K B0 G L : ℕ}
    {ambient : HalfOpenLatticeBox 4} {residual : Finset (Site 4)}
    (C : DirectionalResidualCertificate P routing movie g0 K B0 G ambient residual)
    (hmod : terminal ∣ routing) (fill : DirectionalFillerAt P terminal movie g0 K B0 G L)
    (hlarge : ∀ i, (L : ℤ) ≤ ambient.upper i - ambient.lower i) : FiniteRegionTiling P residual :=
  (C.with_terminal_modulus hmod).fill fill hlarge

/-- `g0` and routing period precede every finite count and side bound;
`G,L` are selected only after those bounds are supplied. -/
theorem HasUniformDirectionalFiller.with_augmented_routing_period
    {P : Finset (Box 4)} {terminal : ℕ} {movie : Fin 4}
    (fill : HasUniformDirectionalFiller P terminal movie) (ht : 0 < terminal) :
    ∃ g0 routing : ℕ, 0 < g0 ∧ routing = augmentedRoutingPeriod g0 terminal ∧
      0 < routing ∧ terminal ∣ routing ∧ g0 ≤ routing ∧
      ∀ K B0 : ℕ, g0 ≤ B0 → ∃ G L : ℕ, g0 ≤ G ∧ 0 < L ∧
        DirectionalFillerAt P terminal movie g0 K B0 G L ∧
        DirectionalFillerAt P routing movie g0 K B0 G L := by
  obtain ⟨g0, hg0, hf⟩ := fill
  refine ⟨g0, augmentedRoutingPeriod g0 terminal, hg0, rfl,
    augmentedRoutingPeriod_pos hg0 ht, terminal_dvd_augmentedRoutingPeriod g0 terminal,
    minimum_le_augmentedRoutingPeriod ht, ?_⟩
  intro K B0 hB0
  obtain ⟨G, L, hG, hL, hfill⟩ := hf K B0 hB0
  exact ⟨G, L, hG, hL, hfill, hfill.of_dvd (terminal_dvd_augmentedRoutingPeriod g0 terminal)⟩

/-- Arbitrary predetermined finite catalogue formulas are evaluated before
the separation and ambient-size choices. The `max` supplies the required
lower bound without introducing any `G` or `L` into the width catalogue. -/
theorem HasUniformDirectionalFiller.choose_augmented_catalogue_bounds
    {P : Finset (Box 4)} {terminal : ℕ} {movie : Fin 4}
    (fill : HasUniformDirectionalFiller P terminal movie) (ht : 0 < terminal)
    (countBound widthBound : ℕ → ℕ → ℕ) :
    ∃ g0 routing : ℕ, 0 < g0 ∧ routing = augmentedRoutingPeriod g0 terminal ∧
      0 < routing ∧ terminal ∣ routing ∧ g0 ≤ routing ∧
      ∃ G L : ℕ, g0 ≤ G ∧ 0 < L ∧
        DirectionalFillerAt P terminal movie g0 (countBound g0 routing)
          (max g0 (widthBound g0 routing)) G L := by
  obtain ⟨g0, routing, hg0, hr, hpos, hmod, hmin, hf⟩ := fill.with_augmented_routing_period ht
  obtain ⟨G, L, hG, hL, hfill, _⟩ := hf (countBound g0 routing) (max g0 (widthBound g0 routing)) (le_max_left _ _)
  exact ⟨g0, routing, hg0, hr, hpos, hmod, hmin, G, L, hG, hL, hfill⟩

end ContinuousRectangleTilings
