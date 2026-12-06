import Theorems.RectangleTilingsActualCanonicalAssembly

/-!
# All actual source room budgets can be chosen after the medium guard

The width and packet-count constants are fixed inputs. Once the filler
has returned its medium guard, pitch, clearance and coarse gap are chosen
by explicit finite arithmetic. The gap exceeds any prescribed lower bound.
-/

set_option autoImplicit false
noncomputable section

namespace ContinuousRectangleTilings

theorem exists_actualSourcePacketBudget
    (nearFactor terminal g0 a width collar Kcompact Krun colors G B0 lowerGap : ℕ)
    (hnear : 40 ≤ nearFactor) (hmedium : g0 ≤ G)
    (hcore : width + 2 * collar ≤ B0)
    (hrun : 2 * (a * augmentedRoutingPeriod g0 terminal) ≤ B0) :
    ∃ pitch clearance gap : ℕ, lowerGap ≤ gap ∧
      ActualSourcePacketBudget nearFactor gap terminal g0 a width collar Kcompact Krun colors pitch clearance G B0 := by
  let packetPitch := positiveFacePacketPitch (augmentedRoutingPeriod g0 terminal) a G
  let pitch := G + (width + 2 * collar + augmentedRoutingPeriod g0 terminal + a) + (Kcompact + Krun) * packetPitch
  let clearance := actualSourcePacketExtent terminal g0 a width collar + G
  let gap := lowerGap + (2 * (collar + a) + width) +
    (actualSourcePacketExtent terminal g0 a width collar + G + 2 * paletteTubeRadius colors (3 * pitch) clearance)
  have hpRoom : width + 2 * collar + augmentedRoutingPeriod g0 terminal + a ≤ pitch := by
    dsimp only [pitch]
    omega
  have hpCompact : Kcompact * packetPitch ≤ pitch := by
    dsimp only [pitch]
    rw [Nat.add_mul]
    omega
  have hpRun : Krun * packetPitch ≤ pitch := by
    dsimp only [pitch]
    rw [Nat.add_mul]
    omega
  refine ⟨pitch, clearance, gap, ?_, ?_⟩
  · dsimp only [gap]
    omega
  · refine ⟨hnear, ?_, le_rfl, ?_, ?_, ?_, ?_, hcore, hrun, hmedium, ?_⟩
    · dsimp only [gap]
      omega
    · dsimp only [gap]
      omega
    · have h : (((width + 2 * collar + augmentedRoutingPeriod g0 terminal + a : ℕ)) : ℤ) ≤ pitch := by
        exact_mod_cast hpRoom
      push_cast at h
      exact h
    · exact_mod_cast hpCompact
    · exact_mod_cast hpRun
    · dsimp only [pitch]
      omega

end ContinuousRectangleTilings
