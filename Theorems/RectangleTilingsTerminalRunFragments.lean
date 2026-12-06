import Theorems.RectangleTilingsRunFragmentGeometry

/-!
# Terminal classification of actual compact-correction fragments

Routing uses `g0*M₀`; terminal admissibility uses `M₀`. Nonempty literal
fragments keep the full run side, so their designated base side remains
`M₀`-divisible and at least `g0`. Their other widths are bounded by the
fixed number `2*a*(g0*M₀)`, chosen before separation and ambient size.
-/

set_option autoImplicit false
noncomputable section

namespace ContinuousRectangleTilings

open scoped Classical

def literalRunHoleKind (movie run : Fin 4) : DirectionalHoleKind movie :=
  if h : run = movie then .movieLong else .baseRun run h

theorem ActualCompactCorrectionChoice.terminal_fragment_widths
    {nearFactor gap g0 terminal padding extent pitch clearance componentSlot a K slots : ℕ}
    {F : RegulatedFaceFamily 4 nearFactor gap} {x : FreeBinaryShift 4} {P : Finset (Box 4)}
    {B : HalfOpenLatticeBox 4}
    (C : ActualPrivateCompactComponent F x P (augmentedRoutingPeriod g0 terminal)
      padding extent pitch clearance B componentSlot)
    (hM : ∀ R ∈ P, ∀ j : Fin 4, (R j : ℕ) ∣ augmentedRoutingPeriod g0 terminal)
    (route : ∀ i (_hD : 0 < (C.placement.move i).distance),
      CommonIntervalOwnerRouting F x P (C.placement.move i).hull (C.placement.move i).axis
        (fun E : CommonIntervalSlot F x (C.placement.move i).hull (C.placement.move i).axis => E.val))
    (r : ActualCompactCorrectionRequest C) (slot : Fin slots)
    (chosen : ActualCompactCorrectionChoice C hM route a K r slot.val)
    (hg0 : 0 < g0) (ht : 0 < terminal) (hpad : g0 ≤ padding) (ha : g0 ≤ a)
    (k : Fin chosen.packet.packet.count) (owner : Site 4) (movie : Fin 4)
    (hne : ∃ z, z ∈ (chosen.packet.packet.box k).cells ∧ z ∈ (F.boxAt x owner).cells) :
    let fragment := literalBoxIntersection (chosen.packet.packet.box k) (F.boxAt x owner)
    (∀ i, (g0 : ℤ) ≤ fragment.upper i - fragment.lower i) ∧
      (literalRunHoleKind movie (C.placement.move r.1).axis).sideCondition terminal
        (2 * (a * augmentedRoutingPeriod g0 terminal)) fragment := by
  let move := C.placement.move r.1
  have hB (i : Fin 4) : B.lower i < B.upper i := by
    have hp := C.original_minimum i
    have hg : (0 : ℤ) < g0 := by exact_mod_cast hg0
    have hh : (g0 : ℤ) ≤ padding := by exact_mod_cast hpad
    omega
  obtain ⟨d, hd, _⟩ := nearbyAssignedBoxes_site_witness F x 3 B.lower (C.move_commonSlot_mem_chart r.1 hB r.2.2.1)
  obtain ⟨e, he, _⟩ := nearbyAssignedBoxes_site_witness F x 3 B.lower (C.move_commonSlot_mem_chart r.1 hB r.2.2.2)
  have hend : (move.endpointRun r.2.1).upper move.axis - (move.endpointRun r.2.1).lower move.axis =
      (move.distance : ℤ) := by
    obtain ⟨hl, hu⟩ := compactRelocationRun_endpoints move.base move.axis move.distance r.2.1
    change (compactRelocationRun move.base move.axis move.distance r.2.1).upper move.axis -
      (compactRelocationRun move.base move.axis move.distance r.2.1).lower move.axis = _
    rw [hl, hu]
    ring
  have hDpos : 0 < move.distance := by
    obtain ⟨z, hz, _⟩ := hne
    have hz' : (chosen.packet.packet.box k).lower move.axis ≤ z move.axis ∧
        z move.axis < (chosen.packet.packet.box k).upper move.axis := hz move.axis
    have hl : (chosen.packet.packet.box k).lower move.axis = (move.endpointRun r.2.1).lower move.axis :=
      (chosen.literal k).1
    have hu : (chosen.packet.packet.box k).upper move.axis = (move.endpointRun r.2.1).upper move.axis :=
      (chosen.literal k).2
    have hp : (0 : ℤ) < move.distance := by omega
    exact_mod_cast hp
  have hperiod := C.placement.nonzero_correction_terminal_width ht r.1 hDpos
  have hlong : (g0 : ℤ) ≤ (move.endpointRun r.2.1).upper move.axis -
      (move.endpointRun r.2.1).lower move.axis := by
    rw [hend]
    exact_mod_cast hperiod.1
  obtain ⟨hmin, hbound, hrun⟩ := chosen.owner_fragment_widths ⟨d, hd⟩ ⟨e, he⟩ hg0 ha hlong k owner hne
  refine ⟨hmin, ?_⟩
  have hterminal : (terminal : ℤ) ∣
      (literalBoxIntersection (chosen.packet.packet.box k) (F.boxAt x owner)).upper move.axis -
        (literalBoxIntersection (chosen.packet.packet.box k) (F.boxAt x owner)).lower move.axis := by
    rw [hrun, hend]
    exact_mod_cast hperiod.2
  have hbound' : ∀ i ≠ move.axis,
      (literalBoxIntersection (chosen.packet.packet.box k) (F.boxAt x owner)).upper i -
        (literalBoxIntersection (chosen.packet.packet.box k) (F.boxAt x owner)).lower i ≤
          ((2 * (a * augmentedRoutingPeriod g0 terminal) : ℕ) : ℤ) := by
    intro i hi
    simpa only [Nat.cast_mul, Nat.cast_ofNat] using hbound i hi
  change (literalRunHoleKind movie move.axis).sideCondition terminal
    (2 * (a * augmentedRoutingPeriod g0 terminal))
    (literalBoxIntersection (chosen.packet.packet.box k) (F.boxAt x owner))
  by_cases hm : move.axis = movie
  · rw [literalRunHoleKind, dif_pos hm]
    simpa only [hm] using hbound'
  · rw [literalRunHoleKind, dif_neg hm]
    exact ⟨hterminal, hbound'⟩

end ContinuousRectangleTilings
