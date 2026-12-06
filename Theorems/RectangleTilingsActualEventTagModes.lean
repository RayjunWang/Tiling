import Theorems.RectangleTilingsActualEventGuardInventory
import Theorems.RectangleTilingsLiteralCohortTags
import Theorems.RectangleTilingsOpenCornerExitExterior

/-! Assign the native ports to the literal endpoint tags in one physical band. -/

set_option autoImplicit false

noncomputable section

namespace ContinuousRectangleTilings

open LiteralCohortTags

noncomputable def regularPhysicalMovieBandInventory {ι : Type*} (I : Finset ι)
    (B : ι → HalfOpenLatticeBox 4) (movie : Fin 4) (kind : ι → DirectionalHoleKind movie)
    (band : EventInterval) : Finset ι := by
  classical
  exact (physicalMovieBandInventory I B movie band).filter (fun p => (kind p).isBaseRun = false)

theorem mem_regularPhysicalMovieBandInventory {ι : Type*} (I : Finset ι)
    (B : ι → HalfOpenLatticeBox 4) (movie : Fin 4) (kind : ι → DirectionalHoleKind movie)
    (band : EventInterval) (p : ι) :
    p ∈ regularPhysicalMovieBandInventory I B movie kind band ↔
      (p ∈ I ∧ (B p).MeetsMovieBand movie band) ∧ (kind p).isBaseRun = false := by
  classical
  rw [regularPhysicalMovieBandInventory, Finset.mem_filter, mem_physicalMovieBandInventory]

theorem regularPhysicalMovieBandInventory_card_le {ι : Type*} (I : Finset ι)
    (B : ι → HalfOpenLatticeBox 4) (movie : Fin 4) (kind : ι → DirectionalHoleKind movie)
    (band : EventInterval) :
    (regularPhysicalMovieBandInventory I B movie kind band).card ≤ I.card := by
  classical
  exact (Finset.card_filter_le _ _).trans (physicalMovieBandInventory_card_le I B movie band)

namespace LiteralCohortTags

/-- A starting port is the carrier complement and an ending port the
physical footprint. Their literal membership fixes the native mode. -/
def eventMode {ι : Type} (S : Finset ι) (level : ι → ℤ) (len : ι → ℕ)
    (start top : ℤ) (p : ι) : OpenCornerExteriorMode := by
  classical
  exact if (p, false) ∈ tags S level len start top then
    if (p, true) ∈ tags S level len start top then .startAndEnd else .startingParked
  else if (p, true) ∈ tags S level len start top then .ending else .parked

def eventOwner {ι : Type} (S : Finset ι) (level : ι → ℤ) (len : ι → ℕ)
    (start top : ℤ) (t : Slot S level len start top) : ↥S :=
  ⟨t.val.1, (mem_tags.mp t.property).1⟩

theorem eventMode_hasExit {ι : Type} (S : Finset ι) (level : ι → ℤ) (len : ι → ℕ)
    (start top : ℤ) (t : Slot S level len start top) :
    (eventMode S level len start top (eventOwner S level len start top t)).hasExit
      (axis S level len start top t) := by
  classical
  obtain ⟨⟨p, b⟩, ht⟩ := t
  cases b
  · by_cases h : (p, true) ∈ tags S level len start top <;>
      simp [eventMode, eventOwner, axis, OpenCornerExteriorMode.hasExit, ht, h]
  · by_cases h : (p, false) ∈ tags S level len start top <;>
      simp [eventMode, eventOwner, axis, OpenCornerExteriorMode.hasExit, ht, h]

theorem eventOwner_axis_injective {ι : Type} (S : Finset ι) (level : ι → ℤ) (len : ι → ℕ)
    (start top : ℤ) (t u : Slot S level len start top)
    (hOwner : eventOwner S level len start top t = eventOwner S level len start top u)
    (hAxis : axis S level len start top t = axis S level len start top u) : t = u := by
  by_contra hn
  have h : port S level len start top t = port S level len start top u :=
    congrArg (fun p : ↥S => p.val) hOwner
  exact (axis_ne_of_same_port S level len start top t u hn h) hAxis

end LiteralCohortTags

end ContinuousRectangleTilings

