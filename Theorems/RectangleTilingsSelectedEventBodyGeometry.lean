import Theorems.RectangleTilingsSelectedEventOwnerGeometry
import Theorems.RectangleTilingsActualEventRawCoreClearance
import Theorems.RectangleTilingsSelectedStartingCohortGuards

/-! Exact event arena geometry from actual selected receiver ownership and placed late routes. -/
set_option autoImplicit false
set_option maxHeartbeats 6800000
noncomputable section

namespace ContinuousRectangleTilings.LiteralCohortTags

private theorem slot_biUnion_of_subtype {ι : Type} (I : Finset ι) (region : ι → Finset (Site 3)) :
    (Finset.univ.biUnion fun t : ↥I => region t.val) = I.biUnion region := by
  classical
  ext x
  simp only [Finset.mem_biUnion, Finset.mem_univ, true_and]
  exact ⟨fun ⟨t, ht⟩ => ⟨t.val, t.property, ht⟩, fun ⟨t, ht, hx⟩ => ⟨⟨t, ht⟩, hx⟩⟩

/-- The caller supplies the physical pieces selected by the native and
regular placement lemmas. Their exact disjoint assembly and omission ledger
are derived together in the form used by the positive compiler. -/
theorem selectedEventBody_geometry {ι : Type} [DecidableEq ι]
    (S : Finset ι) (level : ι → ℤ) (len : ι → ℕ) (start : ℤ) (height : ℕ)
    (B : HalfOpenLatticeBox 3) (anchor : ι → Site 3) (side : ι → Fin 3 → Bool) (f L : ι → Fin 3 → ℕ)
    (R : ↥S → HalfOpenLatticeBox 3) (omitted : ↥S → Finset (Site 3)) (stationary : Finset (Site 3))
    (guard clear : ℤ) :
    let top := start + (height : ℤ)
    let own := eventOwner S level len start top
    let D := ↥(startingCollarSlots S level len start top)
    let T := Cut S level len start top
    let A (p : ι) := openCornerArenas (anchor p) (side p) (f p) (L p)
    let F (p : ι) := (A p).footprint.finsetCells
    let carrier (p : ι) := (A p).carrier.finsetCells
    let mode := eventMode S level len start top
    let terminal (v : ↥S) := (mode v.val).nativeTerminals (anchor v.val) (side v.val) (f v.val) (L v.val)
    let slots (v : ↥S) := ↥(nativeNodeSlots S level len start top v)
    ∀ (C : D → StartingColumnCollar) (path : Slot S level len start top → Finset (Site 3))
      (late : T → Finset (Site 3)),
    let direct (d : D) := (C d).directBase
    let raw := slotRawInput S level len start top F carrier
    let trimmed := slotTrimmedInput S level len start top F carrier C
    let input (z : T) := (groups S level len start top z).biUnion trimmed
    let core (z : T) := (Finset.univ.biUnion fun t : CohortNative z => path t.val) ∪ late z
    let arena (z : T) := input z ∪ core z
    let parked := (parkedBandPorts S start height level len).biUnion F ∪ stationary
    let occupied (d : D) := (C d).original.footprint.finsetCells ∪ direct d ∪ (C d).remainingG
    (∀ p ∈ S, ∀ j, f p j ≤ L p j) →
    (∀ d : D, C d = ⟨anchor (own d.val).val, side (own d.val).val, f (own d.val).val, L (own d.val).val,
      (C d).collarWidth, (C d).extensionWidth⟩) →
    (∀ d : D, (C d).footprintWidth 1 + (C d).collarWidth 0 ≤ (C d).carrierWidth 1) →
    (∀ d : D, (C d).footprintWidth 2 + (C d).collarWidth 1 ≤ (C d).carrierWidth 2) →
    (∀ v, mode v.val ≠ .startingParked → omitted v = terminal v ∪ (nativeNodeSlots S level len start top v).biUnion path) →
    (∀ d : D, omitted (own d.val) = occupied d ∪ path d.val) →
    (∀ v, mode v.val ≠ .startingParked →
      (∀ t : slots v, path t.val ⊆ (R v).finsetCells ∧ Disjoint (terminal v) (path t.val)) ∧
      (Pairwise fun t u : slots v => Disjoint (path t.val) (path u.val)) ∧ terminal v ⊆ (R v).finsetCells) →
    (∀ d : D, omitted (own d.val) ⊆ (R (own d.val)).finsetCells ∧ Disjoint (occupied d) (path d.val)) →
    (∀ v, (R v).IsNestedIn B) →
    (Pairwise fun v w => (R v).SeparatedBy (R w) 1) →
    (∀ v, Disjoint (R v).finsetCells stationary) →
    (∀ z, late z ⊆ B.finsetCells \ stationary) →
    (∀ z v, Disjoint (late z) (R v).finsetCells) →
    (Pairwise fun z w => Disjoint (late z) (late w)) →
    (∀ d : D, ∀ Q : HalfOpenLatticeBox 3, Q.finsetCells ⊆ direct d →
      (∀ j, Q.lower j < Q.upper j) →
      (if (C d).reflected 0 then Q.upper 0 + clear ≤ (C d).original.footprint.lower 0
        else (C d).original.footprint.upper 0 + clear ≤ Q.lower 0) →
      (Q.guardNeighborhood guard).finsetCells ∩ B.finsetCells ⊆ (R (own d.val)).finsetCells ∧
      Disjoint ((C d).remainingG ∪ path d.val) (Q.guardNeighborhood guard).finsetCells) →
    (∀ d, (C d).original.gTerminal = raw d.val) ∧
    (∀ z : T, Disjoint (input z) (core z)) ∧
    (∀ x : T ⊕ D, Sum.elim arena direct x ⊆ B.finsetCells \ parked) ∧
    (Pairwise fun x y : T ⊕ D => Disjoint (Sum.elim arena direct x) (Sum.elim arena direct y)) ∧
    Finset.univ.biUnion omitted =
      ((S.biUnion fun p => (mode p).nativeTerminals (anchor p) (side p) (f p) (L p)) ∪ Finset.univ.biUnion path) ∪
        Finset.univ.biUnion (fun d => (C d).directCore) ∧
    (∀ v, omitted v ⊆ (R v).finsetCells) ∧
    (∀ t, Disjoint (trimmed t) (path t)) ∧
    (Pairwise fun t u => Disjoint (trimmed t ∪ path t) (trimmed u ∪ path u)) ∧
    (∀ t, trimmed t ∪ path t ⊆ (R (own t)).finsetCells) ∧
    (∀ z, Disjoint ((groups S level len start top z).biUnion raw) (core z)) ∧
    ∀ d (Q : HalfOpenLatticeBox 3), Q.finsetCells ⊆ direct d →
      (∀ j, Q.lower j < Q.upper j) →
      (if (C d).reflected 0 then Q.upper 0 + clear ≤ (C d).original.footprint.lower 0
        else (C d).original.footprint.upper 0 + clear ≤ Q.lower 0) →
      (∀ z, Disjoint (arena z) (Q.guardNeighborhood guard).finsetCells) ∧
        (∀ e ≠ d, Disjoint (direct e) (Q.guardNeighborhood guard).finsetCells) := by
  classical
  intro top own D T A F carrier mode terminal slots C path late direct raw trimmed input core arena parked occupied
    hSize hC hY hZ hOrd hStarting hOrdFit hStartFit hR hSep hRStat hLate hLateOwner hLatePair hGuardLocal
  have hShape (d : D) : (C d).original = A (own d.val).val := by
    exact congrArg StartingColumnCollar.original (hC d)
  have hRead (d : D) : (C d).original.gTerminal = raw d.val := by
    have h := startingSlot_originalG_eq_slotRawInput S level len start top anchor side f L
      (fun t => (C t).collarWidth) (fun t => (C t).extensionWidth) hSize d
    change (A (own d.val).val).gTerminal = raw d.val at h
    simpa only [hShape d] using h
  obtain ⟨hOmitFit, hTerminal, hPaths, hPathsLocal, hDirect⟩ :=
    selectedReceiverNativeGeometry S level len start top anchor side f L R omitted path C
      hOrd hStarting hShape hY hZ hOrdFit hStartFit
  obtain ⟨hSlot, _, hPark, hLocal, hInj, hDirectSlot, hSlotPark, hDirectPark, hInPath, hParkEq⟩ :=
    actualEventNativePieces_geometry S level len start height anchor side f L R hSize C path
      hRead (fun d => congrArg (fun A : OpenCornerArenas => A.footprint.finsetCells) (hShape d))
      hY hZ hTerminal hPaths hPathsLocal hDirect
  let parkedAt (v : ↥S) := if v.val ∈ parkedBandPorts S start height level len then F v.val else ∅
  have hParked : Finset.univ.biUnion parkedAt ∪ stationary = parked :=
    congrArg (fun U => U ∪ stationary) hParkEq
  obtain ⟨hApart, hInside, hPair⟩ :=
    actualEventArena_geometry S level len start top B R trimmed path late direct (fun d => own d.val) parkedAt stationary
      hSep hR hSlot (fun d => (hDirect d).1) hPark hRStat hLocal hInj hDirectSlot hSlotPark hDirectPark hInPath
      hLate hLateOwner hLatePair
  have hCore (z : T) : core z = (groups S level len start top z).biUnion path ∪ late z := by
    unfold core
    exact congrArg (fun U => U ∪ late z) (slot_biUnion_of_subtype (groups S level len start top z) path)
  have hArena (z : T) : arena z = input z ∪ ((groups S level len start top z).biUnion path ∪ late z) :=
    congrArg (input z ∪ ·) (hCore z)
  refine ⟨hRead, ?_, ?_, ?_, nativeOwnerOmitted_cover S level len start top anchor side f L omitted path C
    hOrd hStarting hShape hY hZ, hOmitFit, hInPath, ?_, hSlot, ?_, ?_⟩
  · intro z
    rw [hCore]
    exact hApart z
  · rintro (z | d)
    · rw [Sum.elim_inl, hArena z]
      simpa only [Sum.elim_inl, hParked] using hInside (.inl z)
    · simpa only [Sum.elim_inr, hParked] using hInside (.inr d)
  · have hEq (x : T ⊕ D) :
        Sum.elim arena direct x =
          Sum.elim (fun z => input z ∪ ((groups S level len start top z).biUnion path ∪ late z)) direct x := by
      cases x with
      | inl z => exact hArena z
      | inr d => rfl
    intro a b hab
    rw [hEq a, hEq b]
    exact hPair hab
  · intro t u hne
    by_cases he : own t = own u
    · exact hLocal t u hne he
    · exact ((hSep he).disjoint_finsetCells (by norm_num)).mono (hSlot t) (hSlot u)
  · exact actualEvent_rawCore_disjoint S level len start top anchor side f L R path late hSize
      hTerminal hPaths hSep hLateOwner
  · exact startingGuard_avoids_actualCohortArenas S level len start top B R guard clear F carrier C path late
      (fun v => (hR v).finsetCells_subset) (fun _ _ h => (hSep h).disjoint_finsetCells (by norm_num)) hSlot
      (fun d => (hDirect d).1) hLateOwner (fun z => (hLate z).trans Finset.sdiff_subset) hGuardLocal

end ContinuousRectangleTilings.LiteralCohortTags

