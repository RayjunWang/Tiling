import Theorems.RectangleTilingsOrdinaryBirthAtlas
import Theorems.RectangleTilingsCausalOrdinaryArrayState

/-! The actual stationary boxes and their positive complements persist
on a finer chart, and the cap and ordinary holding stock share one atlas. -/
set_option autoImplicit false
set_option maxHeartbeats 4700000
noncomputable section

namespace ContinuousRectangleTilings

theorem IsCoarseAtlasCut.weakenGrid {B : HalfOpenLatticeBox 3} {phase targetPhase : Site 3}
    {mesh targetMesh fat targetFat : ℕ} {j : Fin 3} {x : ℤ}
    (h : IsCoarseAtlasCut B phase mesh fat j x)
    (hMesh : targetMesh ∣ mesh) (hFat : targetFat ≤ fat)
    (hPhase : phase j ≡ targetPhase j [ZMOD (targetMesh : ℤ)]) :
    IsCoarseAtlasCut B targetPhase targetMesh targetFat j x := by
  rcases h with hLeft | hRight | ⟨hAt, hL, hU⟩
  · exact Or.inl hLeft
  · exact Or.inr (Or.inl hRight)
  · have hf := Int.ofNat_le.mpr hFat
    exact Or.inr (Or.inr ⟨(hAt.of_dvd (Int.natCast_dvd_natCast.mpr hMesh)).trans hPhase, by omega, by omega⟩)

namespace LiteralCohortTags.OrdinaryStationaryAtlas

def weakenGrid {σ : Type} {Q : Finset (Box 3)} {B : HalfOpenLatticeBox 3}
    {phase targetPhase : Site 3} {mesh targetMesh fat targetFat width : ℕ}
    {actual : σ → Finset (Site 3)} {long : σ → Fin 3}
    (X : OrdinaryStationaryAtlas Q B phase mesh fat width actual long)
    (hMesh : targetMesh ∣ mesh) (hFat : targetFat ≤ fat)
    (hPhase : ∀ j, phase j ≡ targetPhase j [ZMOD (targetMesh : ℤ)]) :
    OrdinaryStationaryAtlas Q B targetPhase targetMesh targetFat width actual long :=
  { X with
    cuts := fun p j => ⟨(X.cuts p j).1.weakenGrid hMesh hFat (hPhase j),
      (X.cuts p j).2.weakenGrid hMesh hFat (hPhase j)⟩ }

def refineMesh {σ : Type} {Q : Finset (Box 3)} {B : HalfOpenLatticeBox 3}
    {phase : Site 3} {mesh fine fat width : ℕ} {actual : σ → Finset (Site 3)} {long : σ → Fin 3}
    (X : OrdinaryStationaryAtlas Q B phase mesh fat width actual long)
    (hMesh : fine ∣ mesh) :
    OrdinaryStationaryAtlas Q B phase fine fat width actual long :=
  X.weakenGrid hMesh le_rfl (fun j => Int.ModEq.refl (phase j))

end LiteralCohortTags.OrdinaryStationaryAtlas

namespace ProjectedArray.CausalOrdinaryArrayState

open LiteralCohortTags
open scoped Classical

variable {P : Finset (Box 4)} {movie : Fin 4} {scale : ℕ} {M : ℕ+} {events : ℕ}
  {room : MovieEndpointTag M events → HalfOpenLatticeBox 3} {reverse : Bool}
  {mesh gap slotsPerBirth arraysPerSlot : ℕ} {cap held : ArrayBoundary P movie scale} {k : ℕ}
  (S : CausalOrdinaryArrayState room reverse mesh gap slotsPerBirth arraysPerSlot cap k held)
  {κ : Type} [Fintype κ] {B : HalfOpenLatticeBox 3} {phase : Site 3} {atlasMesh fat capWidth ordinaryWidth : ℕ}
  {capActual : κ → Finset (Site 3)} {capLong : κ → Fin 3}
  {ordinaryLong : S.catalogue.Slot → Fin 3}
  (X : OrdinaryStationaryAtlas (deleteAxisPalette P movie) B phase atlasMesh fat capWidth capActual capLong)
  (Y : OrdinaryStationaryAtlas (deleteAxisPalette P movie) B phase atlasMesh fat ordinaryWidth
    (fun p : S.catalogue.Slot => (S.ordinary.restrictKeys (S.catalogue.template p).carriers).footprintSupport)
    ordinaryLong)

theorem append_cap_atlas
    (hCap : Finset.univ.biUnion capActual = cap.footprintSupport)
    (hOrdinary : Finset.univ.biUnion (fun p : S.catalogue.Slot =>
      (S.ordinary.restrictKeys (S.catalogue.template p).carriers).footprintSupport) = S.ordinary.footprintSupport)
    (hCross : ∀ p q, (X.box p).SeparatedBy (Y.box q) 1) :
    let ordinaryActual := fun p : S.catalogue.Slot =>
      (S.ordinary.restrictKeys (S.catalogue.template p).carriers).footprintSupport
    ∃ Z : OrdinaryStationaryAtlas (deleteAxisPalette P movie) B phase atlasMesh fat (max capWidth ordinaryWidth)
      (Sum.elim capActual ordinaryActual) (Sum.elim capLong ordinaryLong),
      (∀ p, Z.box (.inl p) = X.box p) ∧ (∀ q, Z.box (.inr q) = Y.box q) ∧
      Finset.univ.biUnion (Sum.elim capActual ordinaryActual) = held.footprintSupport := by
  intro ordinaryActual
  let Z := (X.weakenWidth (le_max_left _ _)).append (Y.weakenWidth (le_max_right _ _)) hCross
  refine ⟨Z, fun _ => rfl, fun _ => rfl, ?_⟩
  rw [OrdinaryStationaryAtlas.appendedMask, hCap, hOrdinary, S.support_read]

theorem append_cap_atlas_of_owner
    (hCap : Finset.univ.biUnion capActual = cap.footprintSupport)
    (hOrdinary : Finset.univ.biUnion (fun p : S.catalogue.Slot =>
      (S.ordinary.restrictKeys (S.catalogue.template p).carriers).footprintSupport) = S.ordinary.footprintSupport)
    (hRead : Y.box = S.catalogue.room)
    (capOwner : κ → MovieEndpointTag M events)
    (hCapOwner : ∀ p, (capOwner p).1 = none)
    (hCapRoom : ∀ p, (X.box p).IsNestedIn (room (capOwner p)))
    (hApart : Pairwise fun p q => (room p).SeparatedBy (room q) 1) :
    let ordinaryActual := fun p : S.catalogue.Slot =>
      (S.ordinary.restrictKeys (S.catalogue.template p).carriers).footprintSupport
    ∃ Z : OrdinaryStationaryAtlas (deleteAxisPalette P movie) B phase atlasMesh fat (max capWidth ordinaryWidth)
      (Sum.elim capActual ordinaryActual) (Sum.elim capLong ordinaryLong),
      (∀ p, Z.box (.inl p) = X.box p) ∧ (∀ q, Z.box (.inr q) = Y.box q) ∧
      Finset.univ.biUnion (Sum.elim capActual ordinaryActual) = held.footprintSupport := by
  apply S.append_cap_atlas X Y hCap hOrdinary
  intro p q
  obtain ⟨origin, hOrigin, _⟩ := S.ordinaryOrigin q
  have hDifferent : capOwner p ≠ S.catalogue.owner q := by
    intro h
    have he := congrArg Prod.fst h
    rw [hCapOwner p, hOrigin] at he
    cases he
  have hCapNest := hCapRoom p
  have hOrdinaryNest := S.catalogue.nested q
  have hCapSep := (hApart hDifferent).mono_endpoints (fun j => ⟨(hCapNest j).1, (hCapNest j).2.2⟩)
  rw [hRead]
  exact (hCapSep.symm.mono_endpoints (fun j => ⟨(hOrdinaryNest j).1, (hOrdinaryNest j).2.2⟩)).symm

theorem append_cap_atlas_away_from_compartments
    (hCap : Finset.univ.biUnion capActual = cap.footprintSupport)
    (hOrdinary : Finset.univ.biUnion (fun p : S.catalogue.Slot =>
      (S.ordinary.restrictKeys (S.catalogue.template p).carriers).footprintSupport) = S.ordinary.footprintSupport)
    (hRead : Y.box = S.catalogue.room)
    (capTag : MovieEndpointTag M events) (hCapTag : capTag.1 = none)
    (hApart : ∀ p tag, tag ≠ capTag → (room tag).SeparatedBy (X.box p) 1) :
    let ordinaryActual := fun p : S.catalogue.Slot =>
      (S.ordinary.restrictKeys (S.catalogue.template p).carriers).footprintSupport
    ∃ Z : OrdinaryStationaryAtlas (deleteAxisPalette P movie) B phase atlasMesh fat (max capWidth ordinaryWidth)
      (Sum.elim capActual ordinaryActual) (Sum.elim capLong ordinaryLong),
      (∀ p, Z.box (.inl p) = X.box p) ∧ (∀ q, Z.box (.inr q) = Y.box q) ∧
      Finset.univ.biUnion (Sum.elim capActual ordinaryActual) = held.footprintSupport := by
  apply S.append_cap_atlas X Y hCap hOrdinary
  intro p q
  obtain ⟨origin, hOrigin, _⟩ := S.ordinaryOrigin q
  have hDifferent : S.catalogue.owner q ≠ capTag := by
    intro h
    have he := congrArg Prod.fst h
    rw [hOrigin, hCapTag] at he
    cases he
  have hNest := S.catalogue.nested q
  rw [hRead]
  exact ((hApart p _ hDifferent).mono_endpoints (fun j => ⟨(hNest j).1, (hNest j).2.2⟩)).symm

omit [Fintype κ] in
theorem cap_atlas_cross_of_bounded_expansion
    (hRead : Y.box = S.catalogue.room)
    (capOwner : κ → MovieEndpointTag M events) (hOwner : ∀ p, (capOwner p).1 = none)
    (padding : ℤ)
    (hCapGrow : ∀ p j, (room (capOwner p)).lower j - (X.box p).lower j ≤ padding ∧
      (X.box p).upper j - (room (capOwner p)).upper j ≤ padding)
    (hApart : Pairwise fun p q => (room p).SeparatedBy (room q) (1 + padding)) :
    ∀ p q, (X.box p).SeparatedBy (Y.box q) 1 := by
  intro p q
  obtain ⟨origin, hOrigin, _⟩ := S.ordinaryOrigin q
  have hDifferent : capOwner p ≠ S.catalogue.owner q := by
    intro h
    have he := congrArg Prod.fst h
    rw [hOwner p, hOrigin] at he
    cases he
  have hOrdinaryNest := S.catalogue.nested q
  have hZero (j : Fin 3) :
      (room (S.catalogue.owner q)).lower j - (Y.box q).lower j ≤ (0 : ℤ) ∧
      (Y.box q).upper j - (room (S.catalogue.owner q)).upper j ≤ 0 := by
    rw [hRead]
    exact ⟨sub_nonpos.mpr (hOrdinaryNest j).1, sub_nonpos.mpr (hOrdinaryNest j).2.2⟩
  apply HalfOpenLatticeBox.SeparatedBy.of_bounded_expansions _ (hCapGrow p) hZero
  simpa only [add_zero] using hApart hDifferent

end ProjectedArray.CausalOrdinaryArrayState
end ContinuousRectangleTilings
