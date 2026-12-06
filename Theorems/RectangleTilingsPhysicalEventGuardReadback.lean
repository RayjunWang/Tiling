import Theorems.RectangleTilingsEventPhysicalPlacementBounds
import Theorems.RectangleTilingsNativeEventCarrierReadback

/-! The guarded native covers retain their exact original scheduled footprints. -/
set_option autoImplicit false
set_option maxHeartbeats 4800000
noncomputable section

namespace ContinuousRectangleTilings

/-- The original periodic carrier is contained in the actual guard
chosen in either orientation from its physical raw rectangle. -/
theorem openCornerCarrier_nested_in_paddedGuard
    (F G : HalfOpenLatticeBox 3) (s : Fin 3 → Bool) (f L : Fin 3 → ℕ)
    (hL : ∀ j, f j ≤ L j)
    (hLo : ∀ j, openCornerAmbientLo (openCornerAnchor F s) s G j ≤ 0)
    (hHi : ∀ j, (openCornerReach f L j : ℤ) ≤ openCornerAmbientHi (openCornerAnchor F s) s G j) :
    (openCornerArenas (openCornerAnchor F s) s f L).carrier.IsNestedIn G := by
  have hbox : openCornerBox (openCornerAnchor F s) s
      (openCornerAmbientLo (openCornerAnchor F s) s G)
      (openCornerAmbientHi (openCornerAnchor F s) s G) = G := by
    apply HalfOpenLatticeBox.ext <;> funext j <;> cases h : s j <;>
      simp [openCornerBox, openCornerAmbientLo, openCornerAmbientHi, h]
  rw [← hbox]
  exact openCornerCarrier_nested_nativeNode (openCornerAnchor F s) s f L _ _ hL hLo hHi

namespace LiteralCohortTags

/-- No nominal stationary mask is needed. The rounded native guards
avoid every already selected stationary envelope using the original
separation minus their actual measured enlargement. -/
theorem actualBandGuards_avoid_stationary {ι σ : Type} [Fintype σ]
    (S : Finset ι) (B : HalfOpenLatticeBox 3)
    (raw guard : ↥S → HalfOpenLatticeBox 3) (stationaryBoxes : σ → HalfOpenLatticeBox 3)
    (stationaryActual : σ → Finset (Site 3)) (anchor : ι → Site 3)
    (side : ι → Fin 3 → Bool) (f L : ι → Fin 3 → ℕ)
    (growth : ℤ) (hGrow : ∀ v j, (raw v).lower j - (guard v).lower j ≤ growth ∧
      (guard v).upper j - (raw v).upper j ≤ growth)
    (hStation : ∀ p, stationaryActual p ⊆ (stationaryBoxes p).finsetCells)
    (hStationIn : ∀ p, (stationaryBoxes p).IsNestedIn B)
    (hBetween : ∀ v p, (raw v).SeparatedBy (stationaryBoxes p) (growth + 1))
    (hGuard : ∀ v, (guard v).IsNestedIn B)
    (hGuardPair : Pairwise fun v w => (guard v).SeparatedBy (guard w) 1)
    (hCarrier : ∀ v, (openCornerArenas (anchor v.val) (side v.val) (f v.val) (L v.val)).carrier.IsNestedIn (guard v)) :
    let stationary := Finset.univ.biUnion stationaryActual
    let carrier (p : ι) := (openCornerArenas (anchor p) (side p) (f p) (L p)).carrier.finsetCells
    (∀ v p, (guard v).SeparatedBy (stationaryBoxes p) 1) ∧
    (S : Set ι).PairwiseDisjoint carrier ∧ (∀ p ∈ S, carrier p ⊆ B.finsetCells) ∧
    stationary ⊆ B.finsetCells ∧ (∀ p ∈ S, Disjoint (carrier p) stationary) := by
  classical
  intro stationary carrier
  have hs (v : ↥S) (p : σ) : (guard v).SeparatedBy (stationaryBoxes p) 1 := by
    obtain ⟨j, h | h⟩ := hBetween v p
    · have hg := (hGrow v j).2
      exact ⟨j, Or.inl (by omega)⟩
    · have hg := (hGrow v j).1
      exact ⟨j, Or.inr (by omega)⟩
  have hCarrierIn (p : ι) (hp : p ∈ S) : carrier p ⊆ (guard ⟨p, hp⟩).finsetCells :=
    (hCarrier ⟨p, hp⟩).finsetCells_subset
  refine ⟨hs, ?_, ?_, ?_, ?_⟩
  · intro p hp q hq hne
    exact ((hGuardPair (show (⟨p, hp⟩ : ↥S) ≠ ⟨q, hq⟩ from fun e => hne (congrArg Subtype.val e))).disjoint_finsetCells
      (by norm_num)).mono (hCarrierIn p hp) (hCarrierIn q hq)
  · intro p hp
    exact (hCarrierIn p hp).trans (hGuard ⟨p, hp⟩).finsetCells_subset
  · exact Finset.biUnion_subset.mpr fun p _ => (hStation p).trans (hStationIn p).finsetCells_subset
  · intro p hp
    apply Finset.disjoint_left.mpr
    intro x hx hsx
    obtain ⟨q, _, hq⟩ := Finset.mem_biUnion.mp hsx
    exact Finset.disjoint_left.mp ((hs ⟨p, hp⟩ q).disjoint_finsetCells (by norm_num))
      (hCarrierIn p hp hx) (hStation q hq)

end LiteralCohortTags

end ContinuousRectangleTilings

