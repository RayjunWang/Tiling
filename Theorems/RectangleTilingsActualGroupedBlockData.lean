import Theorems.RectangleTilingsGroupedTargetBlockSolver
import Theorems.RectangleTilingsPhaseGroupedActiveSources
import Theorems.RectangleTilingsPhaseAxisRotation

/-! Canonical target-block catalogues from actual finite geometric keys.
All indices and the designated carrier mask are constructed here. Every
old packet is enumerated from its original member filter, unchanged. -/

set_option autoImplicit false
set_option maxHeartbeats 6500000
noncomputable section

namespace ContinuousRectangleTilings

open ProjectedRodExterior
open scoped Classical

structure ActualBoundaryGroupedGeometry {ν ε σ τ : Type}
    (minimum oldCount oldBound oldClear C mesh frameBound : ℕ)
    (B : HalfOpenLatticeBox 3) (N : Finset ν) (E : Finset ε) (G : Finset σ)
    (W : ν → HalfOpenLatticeBox 3) (foreign : ε → HalfOpenLatticeBox 3)
    (members : σ → Finset τ) (old : τ → HalfOpenLatticeBox 3)
    (frame : σ → HalfOpenLatticeBox 2) (upper : σ → Bool) : Prop where
  lateral : ∀ j : Fin 2, ((5 * mesh + 8 * C : ℕ) : ℤ) ≤ B.upper j.succ - B.lower j.succ
  movie : ((2 * mesh + 6 * C + 1 : ℕ) : ℤ) ≤ B.upper 0 - B.lower 0
  regular : ∀ v ∈ N, HasRegularEndpoints B C (W v)
  connected : RegionPathConnected LatticeUnitAdjacent
    (B.cells \ ((N.biUnion fun v => (W v).finsetCells) : Set (Site 3)))
  nonempty : (B.finsetCells \ N.biUnion (fun v => (W v).finsetCells)).Nonempty
  foreign_nested : ∀ r ∈ E, (foreign r).IsNestedIn B
  foreign_inner : ∀ r ∈ E, ∀ j, (C : ℤ) ≤ (foreign r).upper j - (foreign r).lower j
  foreign_nonspanning : ∀ r ∈ E, NonspanningTwo B (foreign r)
  foreign_lower : ∀ r ∈ E, ∀ j,
    (foreign r).lower j = B.lower j ∨ 4 * (C : ℤ) ≤ (foreign r).lower j - B.lower j
  foreign_upper : ∀ r ∈ E, ∀ j,
    (foreign r).upper j = B.upper j ∨ 4 * (C : ℤ) ≤ B.upper j - (foreign r).upper j
  foreign_pair : (E : Set ε).Pairwise fun r s =>
    (foreign r).SeparatedBy (foreign s) (6 * (C : ℤ) + 1)
  foreign_avoid : ∀ r ∈ E, ∀ v ∈ N, (foreign r).SeparatedBy (W v) (3 * (C : ℤ) + 1)
  frame_nested : ∀ r ∈ G, (frame r).IsNestedIn (tailLatticeBox B)
  frame_width : ∀ r ∈ G, ∀ j, (frame r).upper j - (frame r).lower j ≤ (frameBound : ℤ)
  frame_pair : (G : Set σ).Pairwise fun r s => upper r = upper s →
    (frame r).SeparatedBy (frame s) (6 * (mesh : ℤ) + 6 * (C : ℤ) + 1)
  frame_foreign : ∀ s ∈ G, ∀ r ∈ E,
    (frame s).SeparatedBy (tailLatticeBox (foreign r)) (3 * (mesh : ℤ) + 6 * (C : ℤ) + 1)
  frame_network : ∀ s ∈ G, ∀ v ∈ N,
    (frame s).SeparatedBy (tailLatticeBox (W v)) (3 * (mesh : ℤ) + 3 * (C : ℤ) + 1)
  old_count : ∀ r ∈ G, (members r).card ≤ oldCount
  old_nested : ∀ r ∈ G, ∀ p ∈ members r, (old p).IsNestedIn B
  old_face : ∀ r ∈ G, ∀ p ∈ members r,
    if upper r then (old p).upper 0 = B.upper 0 else (old p).lower 0 = B.lower 0
  old_width : ∀ r ∈ G, ∀ p ∈ members r, ∀ k,
    (minimum : ℤ) ≤ (old p).upper k - (old p).lower k ∧
      (old p).upper k - (old p).lower k ≤ (oldBound : ℤ)
  old_lateral : ∀ r ∈ G, ∀ p ∈ members r, ∀ k,
    (oldClear : ℤ) ≤ (old p).lower k.succ - (frame r).lower k ∧
      (oldClear : ℤ) ≤ (frame r).upper k - (old p).upper k.succ
  old_pair : ∀ r ∈ G, ((members r : Finset τ) : Set τ).Pairwise fun p q =>
    (old p).SeparatedBy (old q) (oldClear : ℤ)

private theorem enumerated_biUnion {α β : Type} (I : Finset α) (f : α → Finset β) :
    (Finset.univ.biUnion fun j : Fin I.card => f (I.equivFin.symm j)) = I.biUnion f := by
  classical
  ext x
  simp only [Finset.mem_biUnion, Finset.mem_univ, true_and]
  constructor
  · rintro ⟨j, hj⟩
    exact ⟨_, (I.equivFin.symm j).property, hj⟩
  · rintro ⟨p, hp, hx⟩
    exact ⟨I.equivFin ⟨p, hp⟩, by simpa only [Equiv.symm_apply_apply] using hx⟩

theorem ActualBoundaryGroupedGeometry.toBlockData {ν ε σ τ : Type}
    {minimum nativeCount carrierCount oldCount oldBound oldClear C mesh frameBound : ℕ}
    {B : HalfOpenLatticeBox 3} {N : Finset ν} {E : Finset ε} {G : Finset σ}
    {W : ν → HalfOpenLatticeBox 3} {foreign : ε → HalfOpenLatticeBox 3}
    {members : σ → Finset τ} {old : τ → HalfOpenLatticeBox 3}
    {frame : σ → HalfOpenLatticeBox 2} {upper : σ → Bool}
    (H : ActualBoundaryGroupedGeometry minimum oldCount oldBound oldClear C mesh frameBound
      B N E G W foreign members old frame upper)
    (hNative : N.card ≤ nativeCount) (hCarrier : E.card + G.card ≤ carrierCount) :
    Nonempty (BoundaryGroupedBlockData minimum nativeCount carrierCount oldCount oldBound oldClear
      C mesh frameBound B
      ((N.biUnion fun p => (W p).finsetCells) ∪ E.biUnion (fun p => (foreign p).finsetCells))
      (G.biUnion fun g => (members g).biUnion fun p => (old p).finsetCells)) := by
  classical
  let ξ := ↥E ⊕ ↥G
  let e : Fin (Fintype.card ξ) ≃ ξ := (Fintype.equivFin ξ).symm
  let encode (g : ↥G) := e.symm (Sum.inr g)
  let mask := (Finset.univ : Finset ↥G).image encode
  have encode_inj : Function.Injective encode := fun _ _ h => Sum.inr_injective (e.symm.injective h)
  have hasGroup (r : ↥mask) : ∃ g : ↥G, encode g = r.val := by
    obtain ⟨g, _, hg⟩ := Finset.mem_image.mp r.property
    exact ⟨g, hg⟩
  choose group hGroup using hasGroup
  have group_inj : Function.Injective group := by
    intro r s h
    apply Subtype.ext
    exact (hGroup r).symm.trans ((congrArg encode h).trans (hGroup s))
  have group_surj : Function.Surjective group := by
    intro g
    let r : ↥mask := ⟨encode g, Finset.mem_image_of_mem encode (Finset.mem_univ g)⟩
    exact ⟨r, encode_inj (hGroup r)⟩
  have eGroup (r : ↥mask) : e r.val = Sum.inr (group r) := by
    rw [← hGroup r]
    exact e.apply_symm_apply _
  let box (r : Fin (Fintype.card ξ)) := Sum.elim (fun p : ↥E => foreign p.val) (fun _ : ↥G => B) (e r)
  have outside (r : Fin (Fintype.card ξ)) (hr : r ∈ Finset.univ \ mask) :
      ∃ p : ↥E, e r = Sum.inl p := by
    cases he : e r with
    | inl p => exact ⟨p, rfl⟩
    | inr g =>
      have he' : encode g = r := by dsimp [encode]; rw [← he, e.symm_apply_apply]
      exact ((Finset.mem_sdiff.mp hr).2 (Finset.mem_image.mpr ⟨g, Finset.mem_univ _, he'⟩)).elim
  have outside_mem (p : ↥E) : e.symm (Sum.inl p) ∈ Finset.univ \ mask := by
    refine Finset.mem_sdiff.mpr ⟨Finset.mem_univ _, ?_⟩
    intro h
    obtain ⟨g, _, he⟩ := Finset.mem_image.mp h
    have hFalse := e.symm.injective he
    cases hFalse
  have outside_literal : (Finset.univ \ mask).biUnion (fun r => (box r).finsetCells) =
      E.biUnion (fun p => (foreign p).finsetCells) := by
    ext u
    constructor
    · intro hu
      obtain ⟨r, hr, hu⟩ := Finset.mem_biUnion.mp hu
      obtain ⟨p, he⟩ := outside r hr
      exact Finset.mem_biUnion.mpr ⟨p, p.property, by simpa only [box, he, Sum.elim_inl] using hu⟩
    · intro hu
      obtain ⟨p, hp, hu⟩ := Finset.mem_biUnion.mp hu
      exact Finset.mem_biUnion.mpr ⟨e.symm (Sum.inl ⟨p, hp⟩), outside_mem ⟨p, hp⟩,
        by simpa only [box, e.apply_symm_apply, Sum.elim_inl] using hu⟩
  let num (r : ↥mask) := (members (group r).val).card
  let index (r : ↥mask) : Fin (num r) ≃ ↥(members (group r).val) := (members (group r).val).equivFin.symm
  let packets (r : ↥mask) (j : Fin (num r)) := old (index r j).val
  have ports_literal : (Finset.univ.biUnion fun r : ↥mask =>
      Finset.univ.biUnion fun j : Fin (num r) => (packets r j).finsetCells) =
      G.biUnion (fun g => (members g).biUnion fun p => (old p).finsetCells) := by
    have local_eq (r : ↥mask) : (Finset.univ.biUnion fun j : Fin (num r) => (packets r j).finsetCells) =
        (members (group r).val).biUnion fun p => (old p).finsetCells := by
      ext u
      have h := Iff.of_eq (congrArg (fun U : Finset (Site 3) => u ∈ U)
        (enumerated_biUnion (members (group r).val) (fun p => (old p).finsetCells)))
      simpa only [num, packets, index, Finset.mem_biUnion, Finset.mem_univ, true_and] using h
    simp_rw [local_eq]
    ext u
    simp only [Finset.mem_biUnion, Finset.mem_univ, true_and]
    constructor
    · rintro ⟨r, p, hp, hu⟩
      exact ⟨group r, (group r).property, p, hp, hu⟩
    · rintro ⟨g, hg, p, hp, hu⟩
      obtain ⟨r, hr⟩ := group_surj ⟨g, hg⟩
      exact ⟨r, p, by simpa only [hr] using hp, hu⟩
  have native_literal : (Finset.univ.biUnion fun v : Fin N.card =>
      (W (N.equivFin.symm v).val).finsetCells) = N.biUnion (fun p => (W p).finsetCells) := by
    ext u
    have h := Iff.of_eq (congrArg (fun U : Finset (Site 3) => u ∈ U)
      (enumerated_biUnion N (fun p => (W p).finsetCells)))
    simpa only [Finset.mem_biUnion, Finset.mem_univ, true_and] using h
  refine ⟨{
    nativeN := N.card
    carrierN := Fintype.card ξ
    W := fun v => W (N.equivFin.symm v).val
    J := mask
    foreign := box
    F := fun r => frame (group r).val
    upper := fun r => upper (group r).val
    oldN := num
    old := packets
    native_count := hNative
    carrier_count := by simpa only [ξ, Fintype.card_sum, Fintype.card_coe] using hCarrier
    lateral := H.lateral
    movie := H.movie
    regular := fun v => H.regular _ (N.equivFin.symm v).property
    connected := by rw [native_literal]; exact H.connected
    nonempty := by rw [native_literal]; exact H.nonempty
    foreign_nested := ?_
    foreign_inner := ?_
    foreign_nonspanning := ?_
    foreign_lower := ?_
    foreign_upper := ?_
    foreign_pair := ?_
    foreign_avoid := ?_
    frame_nested := fun r => H.frame_nested _ (group r).property
    frame_width := fun r => H.frame_width _ (group r).property
    frame_pair := fun r s hne => H.frame_pair (group r).property (group s).property
      (fun h => hne (group_inj (Subtype.ext h)))
    frame_foreign := ?_
    frame_network := fun r v => H.frame_network _ (group r).property _ (N.equivFin.symm v).property
    old_count := fun r => H.old_count _ (group r).property
    old_nested := fun r j => H.old_nested _ (group r).property _ (index r j).property
    old_face := fun r j => H.old_face _ (group r).property _ (index r j).property
    old_width := fun r j => H.old_width _ (group r).property _ (index r j).property
    old_lateral := fun r j => H.old_lateral _ (group r).property _ (index r j).property
    old_pair := fun r j k hne => H.old_pair _ (group r).property (index r j).property (index r k).property
      (fun h => hne ((index r).injective (Subtype.ext h)))
    stationary_literal := by rw [native_literal, outside_literal]
    ports_literal := ports_literal.symm
  }⟩
  · intro r hr
    obtain ⟨p, he⟩ := outside r hr
    simpa only [box, he, Sum.elim_inl] using H.foreign_nested _ p.property
  · intro r hr
    obtain ⟨p, he⟩ := outside r hr
    simpa only [box, he, Sum.elim_inl] using H.foreign_inner _ p.property
  · intro r hr
    obtain ⟨p, he⟩ := outside r hr
    simpa only [box, he, Sum.elim_inl] using H.foreign_nonspanning _ p.property
  · intro r hr
    obtain ⟨p, he⟩ := outside r hr
    simpa only [box, he, Sum.elim_inl] using H.foreign_lower _ p.property
  · intro r hr
    obtain ⟨p, he⟩ := outside r hr
    simpa only [box, he, Sum.elim_inl] using H.foreign_upper _ p.property
  · intro r hr s hs hne
    obtain ⟨p, heP⟩ := outside r hr
    obtain ⟨q, heQ⟩ := outside s hs
    have hpq : p.val ≠ q.val := fun h => hne (e.injective (heP.trans ((congrArg Sum.inl (Subtype.ext h)).trans heQ.symm)))
    simpa only [box, heP, heQ, Sum.elim_inl] using H.foreign_pair p.property q.property hpq
  · intro r hr v
    obtain ⟨p, he⟩ := outside r hr
    simpa only [box, he, Sum.elim_inl] using H.foreign_avoid _ p.property _ (N.equivFin.symm v).property
  · intro r s hs
    obtain ⟨p, he⟩ := outside s hs
    simpa only [box, he, Sum.elim_inl] using H.frame_foreign _ (group r).property _ p.property

theorem blockData_of_activePhaseSource {ν ε σ τ : Type}
    {minimum nativeCount carrierCount oldCount oldBound oldClear C mesh frameBound : ℕ}
    {M : ℕ+} {movie : Fin 4}
    (B : HalfOpenLatticeBox 3) (N : Finset ν) (E : Finset ε) (I : Finset τ)
    (W : ν → HalfOpenLatticeBox 3) (foreign : ε → HalfOpenLatticeBox 3)
    (key : τ → σ) (clip : τ → PeriodicMovieClip M movie)
    (phase : CollectorPhaseGroup M) (z : ℤ) (e : Fin 3 ≃ Fin 3)
    (frame : σ → HalfOpenLatticeBox 2) (upper : σ → Bool)
    (hCommon : ∀ p ∈ I, ∀ q ∈ I, key p = key q →
      (clip p).normal = (clip q).normal ∧ (clip p).normalStart = (clip q).normalStart ∧
      (clip p).normalLength = (clip q).normalLength) :
    let active := I.filter fun p => (clip p).phaseGroup = phase ∧
      (clip p).normalStart ≤ z ∧ z < (clip p).normalStart + ((clip p).normalLength : ℤ)
    let groups := active.image key
    let members := fun s => I.filter fun p => key p = s
    let packet := fun p => (projectedLatticeBox (clip p).box (clip p).axis).reindex e
    N.card ≤ nativeCount → E.card + groups.card ≤ carrierCount →
    ActualBoundaryGroupedGeometry minimum oldCount oldBound oldClear C mesh frameBound
      (B.reindex e) N E groups (fun p => (W p).reindex e) (fun p => (foreign p).reindex e)
      members packet frame upper →
    Nonempty (BoundaryGroupedBlockData minimum nativeCount carrierCount oldCount oldBound oldClear
      C mesh frameBound (B.reindex e)
      (reindexRegion e ((N.biUnion fun p => (W p).finsetCells) ∪ E.biUnion (fun p => (foreign p).finsetCells)))
      (reindexRegion e (active.biUnion fun p => (clip p).crossSection))) := by
  intro active groups members packet hNative hCarrier H
  have hGroups := activePhaseSource_groups I key clip phase z hCommon
  change groups.biUnion members = active ∧ _ at hGroups
  have hPorts : (groups.biUnion fun g => (members g).biUnion fun p => (packet p).finsetCells) =
      reindexRegion e (active.biUnion fun p => (clip p).crossSection) := by
    rw [← Finset.biUnion_biUnion, hGroups.1, reindexRegion_biUnion]
    apply Finset.biUnion_congr rfl
    intro p _
    exact HalfOpenLatticeBox.reindex_finsetCells _ _
  have hStationary : ((N.biUnion fun p => ((W p).reindex e).finsetCells) ∪
      E.biUnion (fun p => ((foreign p).reindex e).finsetCells)) =
      reindexRegion e ((N.biUnion fun p => (W p).finsetCells) ∪ E.biUnion (fun p => (foreign p).finsetCells)) := by
    rw [reindexRegion_union, reindexRegion_biUnion, reindexRegion_biUnion]
    congr 1
    · apply Finset.biUnion_congr rfl
      intro p _
      exact HalfOpenLatticeBox.reindex_finsetCells _ _
    · apply Finset.biUnion_congr rfl
      intro p _
      exact HalfOpenLatticeBox.reindex_finsetCells _ _
  have hData := H.toBlockData hNative hCarrier
  rw [hStationary, hPorts] at hData
  exact hData

theorem activePhaseSource_actualMask {τ : Type} {M : ℕ+} {movie : Fin 4}
    (I : Finset τ) (clip : τ → PeriodicMovieClip M movie)
    (axis : Fin 3) (phase : Fin (M : ℕ)) (start z : ℤ)
    (hStart : start ≡ (phase.val : ℤ) [ZMOD (M : ℤ)]) :
    (I.filter fun p => (clip p).phaseGroup = (axis, phase) ∧
      (clip p).normalStart ≤ z ∧ z < (clip p).normalStart + ((clip p).normalLength : ℤ)) =
    ((I.filter fun p => (clip p).axis = movie.succAbove axis ∧
      (clip p).normalStart ≡ start [ZMOD (M : ℤ)]).filter fun p =>
      (clip p).normalStart ≤ z ∧ z < (clip p).normalStart + ((clip p).normalLength : ℤ)) := by
  classical
  ext p
  simp only [Finset.mem_filter, (clip p).phaseGroup_eq_iff]
  constructor
  · rintro ⟨hp, ⟨hAxis, hPhase⟩, hWindow⟩
    exact ⟨⟨hp, hAxis, hPhase.trans hStart.symm⟩, hWindow⟩
  · rintro ⟨⟨hp, hAxis, hPhase⟩, hWindow⟩
    exact ⟨hp, ⟨hAxis, hPhase.trans hStart⟩, hWindow⟩

theorem blockData_of_actualPhaseMask {ν ε σ τ : Type}
    {minimum nativeCount carrierCount oldCount oldBound oldClear C mesh frameBound : ℕ}
    {M : ℕ+} {movie : Fin 4}
    (B : HalfOpenLatticeBox 3) (N : Finset ν) (E : Finset ε) (I : Finset τ)
    (W : ν → HalfOpenLatticeBox 3) (foreign : ε → HalfOpenLatticeBox 3)
    (key : τ → σ) (clip : τ → PeriodicMovieClip M movie)
    (axis : Fin 3) (phase : Fin (M : ℕ)) (start z : ℤ) (e : Fin 3 ≃ Fin 3)
    (frame : σ → HalfOpenLatticeBox 2) (upper : σ → Bool)
    (hStart : start ≡ (phase.val : ℤ) [ZMOD (M : ℤ)])
    (hCommon : ∀ p ∈ I, ∀ q ∈ I, key p = key q →
      (clip p).normal = (clip q).normal ∧ (clip p).normalStart = (clip q).normalStart ∧
      (clip p).normalLength = (clip q).normalLength) :
    let active := (I.filter fun p => (clip p).axis = movie.succAbove axis ∧
      (clip p).normalStart ≡ start [ZMOD (M : ℤ)]).filter fun p =>
      (clip p).normalStart ≤ z ∧ z < (clip p).normalStart + ((clip p).normalLength : ℤ)
    let groups := active.image key
    let members := fun s => I.filter fun p => key p = s
    let packet := fun p => (projectedLatticeBox (clip p).box (clip p).axis).reindex e
    N.card ≤ nativeCount → E.card + groups.card ≤ carrierCount →
    ActualBoundaryGroupedGeometry minimum oldCount oldBound oldClear C mesh frameBound
      (B.reindex e) N E groups (fun p => (W p).reindex e) (fun p => (foreign p).reindex e)
      members packet frame upper →
    Nonempty (BoundaryGroupedBlockData minimum nativeCount carrierCount oldCount oldBound oldClear
      C mesh frameBound (B.reindex e)
      (reindexRegion e ((N.biUnion fun p => (W p).finsetCells) ∪ E.biUnion (fun p => (foreign p).finsetCells)))
      (reindexRegion e (active.biUnion fun p => (clip p).crossSection))) := by
  intro active groups members packet hNative hCarrier H
  have hMask := activePhaseSource_actualMask I clip axis phase start z hStart
  have hBuild := blockData_of_activePhaseSource (minimum := minimum) (nativeCount := nativeCount)
    (carrierCount := carrierCount) (oldCount := oldCount) (oldBound := oldBound) (oldClear := oldClear)
    (C := C) (mesh := mesh) (frameBound := frameBound) B N E I W foreign key clip (axis, phase) z e frame upper hCommon
  dsimp only at hBuild
  rw [hMask] at hBuild
  exact hBuild hNative hCarrier H

/-- This version groups only the actual active terminals. Different
whole normal intervals may share one frame; no common-span premise is
needed by the target solver. Guards between distinct frame keys remain
the explicit geometric requirements of `ActualBoundaryGroupedGeometry`. -/
theorem blockData_of_keyedTerminals {ν ε σ τ : Type}
    {minimum nativeCount carrierCount oldCount oldBound oldClear C mesh frameBound : ℕ}
    {M : ℕ+} {movie : Fin 4}
    (B : HalfOpenLatticeBox 3) (N : Finset ν) (E : Finset ε) (active : Finset τ)
    (W : ν → HalfOpenLatticeBox 3) (foreign : ε → HalfOpenLatticeBox 3)
    (key : τ → σ) (clip : τ → PeriodicMovieClip M movie) (e : Fin 3 ≃ Fin 3)
    (frame : σ → HalfOpenLatticeBox 2) (upper : σ → Bool) :
    let groups := active.image key
    let members := fun s => active.filter fun p => key p = s
    let packet := fun p => (projectedLatticeBox (clip p).box (clip p).axis).reindex e
    N.card ≤ nativeCount → E.card + groups.card ≤ carrierCount →
    ActualBoundaryGroupedGeometry minimum oldCount oldBound oldClear C mesh frameBound
      (B.reindex e) N E groups (fun p => (W p).reindex e) (fun p => (foreign p).reindex e)
      members packet frame upper →
    Nonempty (BoundaryGroupedBlockData minimum nativeCount carrierCount oldCount oldBound oldClear
      C mesh frameBound (B.reindex e)
      (reindexRegion e ((N.biUnion fun p => (W p).finsetCells) ∪ E.biUnion (fun p => (foreign p).finsetCells)))
      (reindexRegion e (active.biUnion fun p => (clip p).crossSection))) := by
  intro groups members packet hNative hCarrier H
  have hCover : groups.biUnion members = active := by
    ext p
    constructor
    · intro hp
      obtain ⟨g, _, hp⟩ := Finset.mem_biUnion.mp hp
      exact (Finset.mem_filter.mp hp).1
    · intro hp
      exact Finset.mem_biUnion.mpr ⟨key p, Finset.mem_image_of_mem key hp,
        Finset.mem_filter.mpr ⟨hp, rfl⟩⟩
  have hPorts : (groups.biUnion fun g => (members g).biUnion fun p => (packet p).finsetCells) =
      reindexRegion e (active.biUnion fun p => (clip p).crossSection) := by
    rw [← Finset.biUnion_biUnion, hCover, reindexRegion_biUnion]
    apply Finset.biUnion_congr rfl
    intro p _
    exact HalfOpenLatticeBox.reindex_finsetCells _ _
  have hStationary : ((N.biUnion fun p => ((W p).reindex e).finsetCells) ∪
      E.biUnion (fun p => ((foreign p).reindex e).finsetCells)) =
      reindexRegion e ((N.biUnion fun p => (W p).finsetCells) ∪ E.biUnion (fun p => (foreign p).finsetCells)) := by
    rw [reindexRegion_union, reindexRegion_biUnion, reindexRegion_biUnion]
    congr 1
    · apply Finset.biUnion_congr rfl
      intro p _
      exact HalfOpenLatticeBox.reindex_finsetCells _ _
    · apply Finset.biUnion_congr rfl
      intro p _
      exact HalfOpenLatticeBox.reindex_finsetCells _ _
  have hData := H.toBlockData hNative hCarrier
  rw [hStationary, hPorts] at hData
  exact hData

end ContinuousRectangleTilings
