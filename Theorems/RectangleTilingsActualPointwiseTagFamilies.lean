import Theorems.RectangleTilingsActualSourcePacketBudget

/-!
# Tag-indexed original tiles for the actual positive source family

Only actual selected class data, genuine private colors and explicit
scalar room inequalities are inputs. Compact inverse components, all
private placements, literal positive corrections and original run
packets are constructed, and the whole source family is merged here.
-/

set_option autoImplicit false
set_option maxHeartbeats 2400000
noncomputable section

namespace ContinuousRectangleTilings

open scoped BigOperators Classical

theorem exists_actual_pointwise_tag_family
    {P : Finset (Box 4)} (hV : VolumeGCDOne P) (hP : TwoAxisCondition P)
    (terminal g0 a A : ℕ) (hg0 : 0 < g0) (ht : 0 < terminal) (ha : g0 ≤ a)
    (haM : Nat.ModEq (augmentedRoutingPeriod g0 terminal) a 1)
    (hM : ∀ R ∈ P, ∀ j : Fin 4, (R j : ℕ) ∣ augmentedRoutingPeriod g0 terminal) :
    ∃ depth components collar Kcompact Krun : ℕ, a ≤ depth ∧ 0 < collar ∧
      ∀ {I : Type} [Fintype I] {nearFactor gap width pitch clearance colors G B0 reach margin meshBound base h0 window N : ℕ}
      (F : RegulatedFaceFamily 4 nearFactor gap) (boxes : I → Box 4)
      (hexcl : ∀ x tag phase, MarkedPlaneExclusion (MacroGridFaceMarked (F.boxAt x) (boxes tag) phase reach margin))
      (selected : ∀ tag, WholeClassSelectorFamily P (boxes tag) (augmentedRoutingPeriod g0 terminal) base h0 A window N)
      (_hvalid : ∀ tag phase rank x p, WholeClassProfileSelectionValid F margin (fun x phase => hexcl x tag phase)
        phase rank x p (selected tag phase rank x p))
      (x : FreeBinaryShift 4) (p : Site 4) (original : I → ↥P) (negative : I → Bool) (color : ℕ → ℕ)
      (_hcolorBound : ∀ k ∈ actualSourcePotentialPacketRequests (reach := reach) F boxes margin x p components, color k < colors)
      (_hcolorInj : Set.InjOn color (actualSourcePotentialPacketRequests (reach := reach) F boxes margin x p components : Set ℕ)),
      (∀ tag j, (boxes tag j : ℕ) ≤ meshBound) → meshBound ≤ F.scale →
      9 * F.scale ≤ reach → reach ≤ A * F.scale → margin ≤ F.scale →
      (∀ tag j, ((original tag).val j : ℤ) ∣ (boxes tag j : ℤ)) →
      depth ≤ h0 → depth ≤ margin → base + augmentedRoutingPeriod g0 terminal + h0 ≤ width → width ≤ 3 * F.scale →
      ActualSourcePacketBudget nearFactor gap terminal g0 a width collar Kcompact Krun colors pitch clearance G B0 →
      ∃ T : RelativeProtectedPacketFamily P (3 : Fin 4) (11 * F.scale)
          (actualSourcePacketExtent terminal g0 a width collar) pitch clearance,
        T.carrierCount ≤ (2 * (∑ tag, volume (boxes tag) * incomingRunTransferLoadBound 4 A)) *
          max (components * (1 + (8 * (actualCoarseChartBound 4 3)^2) * Kcompact)) Krun ∧
        (∀ center ∈ T.centers, ∀ i, p i + center i ∈ actualEndpointLevels F x 8 p i) ∧
        (∀ U ∈ T.packets, U.kind.IsProper ∧ U.slot < 3 * colors ∧ U.internal_margin = G ∧
          ∃ code ∈ actualSourcePotentialPacketRequests (reach := reach) F boxes margin x p components,
            U.slot = 3 * color code + 1) ∧
        (∀ U ∈ T.packets, ∀ V ∈ T.packets, U.slot = V.slot → U = V) ∧
        (T.packets.Nonempty → (F.boxAt x p).lower = p) ∧
        T.PhysicalDirectional F x p terminal g0 B0 G ∧
        ∀ H, T.positiveRegion.normalizedVector F x p H =
          taggedActualSourceTarget (reach := reach) F boxes selected margin hM negative x p H := by
  obtain ⟨depth, components, collar, Kcompact, hdepth, hcollar, genCompact⟩ :=
    exists_actual_compact_request_family hV hP terminal g0 a hg0 ht ha haM hM
  obtain ⟨Krun, genRun⟩ := exists_actual_original_run_request_family hP terminal g0 a A hg0 ht ha haM hM
  refine ⟨depth, components, collar, Kcompact, Krun, hdepth, hcollar, ?_⟩
  intro I _ nf gap width pitch clearance colors G B0 reach margin meshBound base h0 window N
    F boxes hexcl selected hvalid x p original negative color hcolorBound hcolorInj hmesh hscale hreach hreachUpper
    hmarginScale hAR hpad hmargin hwidth hcoreWidth budget
  have hmeshScale (tag : I) (j : Fin 4) : (boxes tag j : ℕ) ≤ F.scale := (hmesh tag j).trans hscale
  have hrunReach : 7 * F.scale ≤ reach := by omega
  have hrunCore : base + augmentedRoutingPeriod g0 terminal + h0 ≤ 3 * F.scale := hwidth.trans hcoreWidth
  have hg0core : g0 ≤ h0 := ha.trans (hdepth.trans hpad)
  have hg0margin : g0 ≤ margin := ha.trans (hdepth.trans hmargin)
  have hextent : a * augmentedRoutingPeriod g0 terminal ≤ actualSourcePacketExtent terminal g0 a width collar := le_max_right _ _
  apply exists_actual_joint_source_family F boxes margin selected x p hM negative hmeshScale hreachUpper color hcolorInj
    (by have h := budget.near; omega) budget.extent_clear budget.family_budget
  intro j
  cases j with
  | inl j =>
    let innerColor := fun k => color (taggedRunRequestCode (Fintype.equivFin I j.1) k)
    have hinnerBound := actualSourceInnerColor_bound F boxes margin x p color hcolorBound j.1
    have hinnerInj := actualSourceInnerColor_injective F boxes margin x p color hcolorInj j.1
    let r : ChosenCompactRequestIndex (reach := reach) F margin (selected j.1) x := ⟨p, j.2⟩
    obtain ⟨T, hcount, hreal, hmeta, hslot, hphysical, hcurrent⟩ :=
      genCompact F (boxes j.1) (fun x phase => hexcl x j.1 phase) (selected j.1) (hvalid j.1)
        x r (original j.1) (negative j.1) innerColor hinnerBound hinnerInj (hmesh j.1) hscale hreach hmarginScale (hAR j.1)
        hpad hmargin hwidth (by have h := budget.near; omega) budget.inverse budget.extent_clear budget.family_budget
        budget.room budget.compact_pitch budget.core_bound budget.run_bound budget.medium budget.medium_clear budget.cut budget.lane_gap
    refine ⟨T, hcount.trans (le_max_left _ _), hreal, ?_, hslot, hphysical, ?_⟩
    · intro U hU
      obtain ⟨hproper, hbound, hguard, decoration, hd⟩ := hmeta U hU
      exact ⟨hproper, hbound, hguard, decoration, hd⟩
    · exact hcurrent
  | inr j =>
    let innerColor := fun k => color (taggedRunRequestCode (Fintype.equivFin I j.1) k)
    have hinnerBound := actualSourceInnerColor_bound F boxes margin x p color hcolorBound j.1
    let r : ChosenOriginalRunRequestIndex (reach := reach) F margin (selected j.1) x := ⟨p, j.2⟩
    obtain ⟨T, hcount, hreal, hmeta, hslot, hphysical, hcurrent⟩ :=
      genRun F (boxes j.1) (fun x phase => hexcl x j.1 phase) (selected j.1) (hvalid j.1) x r (negative j.1)
        innerColor hinnerBound (hmesh j.1) hscale hrunReach hmarginScale hrunCore hg0core hg0margin
        (by have h := budget.near; omega) hextent budget.run_small budget.run_room budget.run_pitch budget.run_bound
        budget.medium budget.medium_clear budget.run_cut budget.lane_gap
    refine ⟨T, hcount.trans (le_max_right _ _), hreal, ?_, hslot, hphysical, ?_⟩
    · intro U hU
      obtain ⟨hproper, hbound, hguard, hd⟩ := hmeta U hU
      exact ⟨hproper, hbound, hguard, Sum.inr (Sum.inl ()), hd⟩
    · exact hcurrent

end ContinuousRectangleTilings
