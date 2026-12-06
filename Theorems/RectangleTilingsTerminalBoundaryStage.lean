import Theorems.RectangleTilingsBottomEmission
import Theorems.RectangleTilingsParticleStageChain
import Theorems.RectangleTilingsTerminalCapFromPorts

/-!
# The terminal cap as a positive boundary stage

The cap consumes the actual macro-square input, preserves the original
top-hole set, and finishes with an empty boundary.
-/

set_option autoImplicit false
noncomputable section

namespace ContinuousRectangleTilings

open ParticleBoundaryStages SparseDetours TypedParticle

/-- The terminal input consists of genuine occupied anchors and
retains the actual height prescribed on each macro square. -/
theorem terminalCap_input_boundary_of_carriers {ι : Type}
    (ports : Finset ι) (B Q : HalfOpenLatticeBox 2) (F C : ι → HalfOpenLatticeBox 2)
    (depth : ι → ℕ) (a height : ℕ) (start : ℤ)
    (ha : 0 < a) (hHeight : 0 < height)
    (hDepth : ∀ p ∈ ports, depth p < height)
    (hQ : ∀ i, ∃ n : ℕ, 0 < n ∧ Q.upper i - Q.lower i = ((a * n : ℕ) : ℤ))
    (hC : ∀ p ∈ ports, ∀ i, ∃ n : ℕ, 0 < n ∧ (C p).upper i - (C p).lower i = ((a * n : ℕ) : ℤ))
    (hFootSub : ∀ p ∈ ports, (F p).finsetCells ⊆ (C p).finsetCells)
    (hWholeFoot : ∀ p ∈ ports, ∀ k : RegularBoxCellIndex (C p) a,
      ∀ v ∈ (regularBoxCell (C p) a k).finsetCells, v ∈ (F p).finsetCells →
        (regularBoxCell (C p) a k).finsetCells ⊆ (F p).finsetCells)
    (hDisj : (ports : Set ι).PairwiseDisjoint (fun p => (C p).finsetCells))
    (hPatch : ∀ p ∈ ports, Disjoint Q.finsetCells (C p).finsetCells)
    (hQSub : Q.finsetCells ⊆ B.finsetCells)
    (hCarSub : ∀ p ∈ ports, (C p).finsetCells ⊆ B.finsetCells) :
    let input := terminalTopIncoming start height Q.finsetCells ports (fun p => (C p).finsetCells) (fun p => (F p).finsetCells) depth
    ∃ S : Boundary a, S.Fits B.finsetCells height ∧ S.prefix start = input ∧
      ∀ x ∈ S.anchors, 0 < S.height x ∧
        (((square a x).finsetCells ⊆ Q.finsetCells ∧ S.height x = height) ∨
          ∃ p ∈ ports, (square a x).finsetCells ⊆ (C p).finsetCells ∧
            (((square a x).finsetCells ⊆ (F p).finsetCells ∧ S.height x = height - depth p) ∨
              (Disjoint (square a x).finsetCells (F p).finsetCells ∧ S.height x = height))) := by
  classical
  obtain ⟨κ, I, piece, kind, hWidth, hHeight', hType, hDisj', _, hCover, _⟩ :=
    terminalCap_input_macroInventory_of_carriers ports Q F C depth a height start ha hHeight
      hDepth hQ hC hFootSub hWholeFoot hDisj hPatch
  have hSq (k : ↥I) : square a (piece k.val).lower = piece k.val := by
    apply HalfOpenLatticeBox.ext
    · rfl
    · funext i
      have h := hWidth k.val k.property i
      change (piece k.val).lower i + (a : ℤ) = (piece k.val).upper i
      omega
  let pos : ↥I ↪ Site 2 := ⟨fun k => (piece k.val).lower, by
    intro j k he
    change (piece j.val).lower = (piece k.val).lower at he
    by_contra hn
    have hd := hDisj' j.property k.property (fun h => hn (Subtype.ext h))
    have atLower (i : ↥I) : (piece i.val).lower ∈ (piece i.val).finsetCells := by
      rw [← hSq i]
      apply ((square a (piece i.val).lower).mem_finsetCells_iff _).mpr
      intro r
      have hp : (0 : ℤ) < (a : ℤ) := by exact_mod_cast ha
      exact ⟨le_rfl, by change (piece i.val).lower r < (piece i.val).lower r + (a : ℤ); omega⟩
    exact Finset.disjoint_left.mp hd (atLower j) (he.symm ▸ atLower k)⟩
  let J : Finset ↥I := Finset.univ
  have hJD : (J : Set ↥I).PairwiseDisjoint (fun k => (square a (pos k)).finsetCells) := by
    intro j _ k _ hne
    change Disjoint (square a (piece j.val).lower).finsetCells (square a (piece k.val).lower).finsetCells
    rw [hSq j, hSq k]
    exact hDisj' j.property k.property (fun h => hne (Subtype.ext h))
  let S := Boundary.ofIndexed a J pos (fun k => kind k.val) hJD
  refine ⟨S, ?_, ?_, ?_⟩
  · apply Boundary.ofIndexed_fits
    intro k _
    refine ⟨(hHeight' k.val k.property).2, ?_⟩
    change (square a (piece k.val).lower).finsetCells ⊆ B.finsetCells
    rw [hSq k]
    rcases hType k.val k.property with ⟨h, _⟩ | ⟨p, hp, h, _⟩
    · exact h.trans hQSub
    · exact h.trans (hCarSub p hp)
  · rw [← hCover]
    ext u
    constructor
    · intro hu
      obtain ⟨x, hx, hu⟩ := Finset.mem_biUnion.mp hu
      change x ∈ J.map pos at hx
      obtain ⟨k, _, rfl⟩ := Finset.mem_map.mp hx
      have he : S.height (pos k) = kind k.val := Boundary.ofIndexed_height _ _ _ _ _ _
      change u ∈ tailPrismCells start (S.height (pos k)) (square a (piece k.val).lower).finsetCells at hu
      rw [he, hSq k] at hu
      exact Finset.mem_biUnion.mpr ⟨k.val, k.property, hu⟩
    · intro hu
      obtain ⟨k, hk, hu⟩ := Finset.mem_biUnion.mp hu
      let j : ↥I := ⟨k, hk⟩
      have hj : pos j ∈ S.anchors := Finset.mem_map.mpr ⟨j, Finset.mem_univ _, rfl⟩
      have he : S.height (pos j) = kind j.val := Boundary.ofIndexed_height _ _ _ _ _ _
      refine Finset.mem_biUnion.mpr ⟨pos j, hj, ?_⟩
      change u ∈ tailPrismCells start (S.height (pos j)) (square a (piece j.val).lower).finsetCells
      rwa [he, hSq j]
  · intro x hx
    change x ∈ J.map pos at hx
    obtain ⟨k, _, rfl⟩ := Finset.mem_map.mp hx
    simp only [S, Boundary.ofIndexed_height]
    have he : square a (pos k) = piece k.val := hSq k
    rw [he]
    exact ⟨(hHeight' k.val k.property).1, hType k.val k.property⟩

/-- The terminal input consists of genuine occupied anchors and
retains the actual height prescribed on each macro square. -/
theorem terminalCap_input_boundary {ι : Type}
    (ports : Finset ι) (B Q : HalfOpenLatticeBox 2) (F : ι → HalfOpenLatticeBox 2)
    (depth : ι → ℕ) (a M height : ℕ) (start : ℤ)
    (ha : 0 < a) (hM : 0 < M) (hHeight : 0 < height)
    (hDepth : ∀ p ∈ ports, depth p < height)
    (hQ : ∀ i, ∃ n : ℕ, 0 < n ∧ Q.upper i - Q.lower i = ((a * n : ℕ) : ℤ))
    (hF : ∀ p ∈ ports, ∀ i, ∃ n : ℕ, n ≤ M ∧ (F p).upper i - (F p).lower i = ((a * n : ℕ) : ℤ))
    (hDisj : (ports : Set ι).PairwiseDisjoint (fun p => (terminalTopCarrier a M (F p)).finsetCells))
    (hPatch : ∀ p ∈ ports, Disjoint Q.finsetCells (terminalTopCarrier a M (F p)).finsetCells)
    (hQSub : Q.finsetCells ⊆ B.finsetCells)
    (hCarSub : ∀ p ∈ ports, (terminalTopCarrier a M (F p)).finsetCells ⊆ B.finsetCells) :
    let C := fun p => (terminalTopCarrier a M (F p)).finsetCells
    let input := terminalTopIncoming start height Q.finsetCells ports C (fun p => (F p).finsetCells) depth
    ∃ S : Boundary a, S.Fits B.finsetCells height ∧ S.prefix start = input ∧
      ∀ x ∈ S.anchors, 0 < S.height x ∧
        (((square a x).finsetCells ⊆ Q.finsetCells ∧ S.height x = height) ∨
          ∃ p ∈ ports, (square a x).finsetCells ⊆ C p ∧
            (((square a x).finsetCells ⊆ (F p).finsetCells ∧ S.height x = height - depth p) ∨
              (Disjoint (square a x).finsetCells (F p).finsetCells ∧ S.height x = height))) := by
  apply terminalCap_input_boundary_of_carriers ports B Q F (fun p => terminalTopCarrier a M (F p))
    depth a height start ha hHeight hDepth hQ _ _ _ hDisj hPatch hQSub hCarSub
  · exact fun p _ i => ⟨3 * M, by omega, terminalTopCarrier_macroWidth (F p) a M i⟩
  · intro p hp
    have hBounds (i : Fin 2) : 0 ≤ (F p).upper i - (F p).lower i ∧
        (F p).upper i - (F p).lower i ≤ ((a * M : ℕ) : ℤ) := by
      obtain ⟨n, hn, he⟩ := hF p hp i
      rw [he]
      exact ⟨Int.natCast_nonneg _, by exact_mod_cast Nat.mul_le_mul_left a hn⟩
    exact (terminalTopCarrier_spec a M (F p) hBounds).1.finsetCells_subset
  · exact fun p hp => terminalTopCarrier_macroGrid_whole (F p) a M ha hM (hF p hp)

/-- With the literal cap interval fixed, an exact macro-square input
and the cap filling give a positive boundary stage ending empty. -/
theorem terminalBoundaryStage_of_terminalCap {P : Finset (Box 3)} {a height : ℕ}
    (B : HalfOpenLatticeBox 2) (start : ℤ) (S : Boundary a) (input holes : Finset (Site 3))
    (hFits : S.Fits B.finsetCells height) (hPrefix : S.prefix start = input)
    (hHoles : holes ⊆ tailPrismCells start height B.finsetCells) (hSep : Disjoint input holes)
    (hTile : FiniteRegionTiling P (tailPrismCells start height B.finsetCells \ (input ∪ holes))) :
    PositiveBoundaryStage P B.finsetCells S (Boundary.empty a) holes start height := by
  refine ⟨hFits, by simp [Boundary.Fits, Boundary.empty], hHoles, ?_, ?_, ?_⟩
  · simp [Boundary.empty_tail]
  · simpa only [Boundary.empty_tail, Finset.union_empty, hPrefix] using hSep.symm
  · simpa only [stageRegion, Boundary.empty_tail, Finset.union_empty, hPrefix,
      Finset.union_comm holes input] using hTile

set_option maxHeartbeats 900000 in
/-- The terminal procedure from physical top ports produces a boundary
stage at the exact terminal interval. Its input represents the cap charge
after removal of the literal top holes. -/
theorem TwoAxisCondition.exists_terminalBoundaryStage_from_physical_ports_three
    {P : Finset (Box 3)} (hP : TwoAxisCondition P) (M : ℕ+)
    (hM : ∀ R ∈ P, ∀ i, (R i : ℕ) ∣ (M : ℕ)) :
    ∃ cutoff : ℕ, 0 < cutoff ∧
      ∀ {ι : Type} (ports : Finset ι) (B : HalfOpenLatticeBox 2)
        (F : ι → HalfOpenLatticeBox 2) (depth : ι → ℕ) (a mesh padding maxDepth : ℕ),
        cutoff ≤ a → cutoff ≤ mesh → cutoff ≤ padding → (M : ℕ) ∣ mesh →
        Nat.ModEq (M : ℕ) a 1 →
        (∀ i, ((2 * terminalCapPatchMargin M mesh + a * M : ℕ) : ℤ) ≤ B.upper i - B.lower i) →
        (∀ p ∈ ports, ∀ i, ∃ n : ℕ, n ≤ (M : ℕ) ∧
          (F p).upper i - (F p).lower i = ((a * n : ℕ) : ℤ)) →
        (∀ p ∈ ports, ∀ i,
          B.lower i + (terminalCapPatchMargin M mesh : ℤ) + 2 * ((a * M : ℕ) : ℤ) +
              (padding : ℤ) + (mesh : ℤ) ≤ (F p).lower i ∧
          (F p).upper i + (padding : ℤ) + 2 * (mesh : ℤ) +
              2 * ((a * M : ℕ) : ℤ) ≤ B.upper i) →
        (∀ p ∈ ports, ∀ q ∈ ports, p ≠ q →
          sourceWindowsClear (3 * ((a * M : ℕ) : ℤ) + 2 * ((padding : ℤ) + (mesh : ℤ))) (F p) (F q)) →
        (∀ p ∈ ports, depth p ≤ maxDepth) →
        ∀ (start : ℤ) (total : ℕ), start ≡ 0 [ZMOD (M : ℕ)] → cutoff + maxDepth + M ≤ total →
          ∃ (t : ℕ) (Q : HalfOpenLatticeBox 2) (S : Boundary a),
            cutoff + maxDepth ≤ t ∧ t < cutoff + maxDepth + M ∧ t ≤ total ∧ (M : ℕ) ∣ total - t ∧
            let capStart := start + ((total - t : ℕ) : ℤ)
            let C := fun p => (terminalTopCarrier a M (F p)).finsetCells
            let holes := terminalTopHoles start total ports (fun p => (F p).finsetCells) depth
            let input := terminalTopIncoming capStart t Q.finsetCells ports C (fun p => (F p).finsetCells) depth
            capStart ≡ 0 [ZMOD (M : ℕ)] ∧ Q.IsNestedIn B ∧ S.prefix capStart = input ∧
            (∀ x ∈ S.anchors, 0 < S.height x ∧
              (((square a x).finsetCells ⊆ Q.finsetCells ∧ S.height x = t) ∨
                ∃ p ∈ ports, (square a x).finsetCells ⊆ C p ∧
                  (((square a x).finsetCells ⊆ (F p).finsetCells ∧ S.height x = t - depth p) ∨
                    (Disjoint (square a x).finsetCells (F p).finsetCells ∧ S.height x = t)))) ∧
            PositiveBoundaryStage P B.finsetCells S (Boundary.empty a) holes capStart t ∧
            Ideal.Quotient.mk (rectangleChargeIdeal P) (inventoryPolynomial M (S.inventory M)) =
              finiteRegionCharge P (tailPrismCells start total B.finsetCells) - finiteRegionCharge P holes := by
  obtain ⟨cutoff, hc, hCap⟩ := hP.exists_terminalCap_from_physical_ports_three M M.pos hM
  refine ⟨cutoff, hc, ?_⟩
  intro ι ports B F depth a mesh padding maxDepth ha hMesh hPad hMeshDiv hPhase hB hF hPhysical
    hSep hDepth start total hStart hTotal
  have hFB (p : ι) (hp : p ∈ ports) (i : Fin 2) :
      0 ≤ (F p).upper i - (F p).lower i ∧ (F p).upper i - (F p).lower i ≤ ((a * M : ℕ) : ℤ) := by
    obtain ⟨n, hn, he⟩ := hF p hp i
    rw [he]
    exact ⟨Int.natCast_nonneg _, by exact_mod_cast Nat.mul_le_mul_left a hn⟩
  obtain ⟨t, Q, htMin, htMax, htTotal, htDiv, hQNest, hMacro, hDisj, hPatch, hSep', hTile, hCharge⟩ :=
    hCap ports B F depth a mesh padding maxDepth ha hMesh hPad hMeshDiv
      (Int.natCast_modEq_iff.mpr hPhase) hB hFB hPhysical hSep hDepth start total hTotal
  let C (p : ι) := terminalTopCarrier a M (F p)
  let capStart := start + ((total - t : ℕ) : ℤ)
  let holes := terminalTopHoles start total ports (fun p => (F p).finsetCells) depth
  let input := terminalTopIncoming capStart t Q.finsetCells ports
    (fun p => (C p).finsetCells) (fun p => (F p).finsetCells) depth
  have htPos : 0 < t := by omega
  have hd (p : ι) (hp : p ∈ ports) : depth p < t := by have := hDepth p hp; omega
  have hCar (p : ι) (hp : p ∈ ports) : (C p).IsNestedIn B := by
    intro i
    obtain ⟨hLow, hHigh⟩ := hPhysical p hp i
    have hside := hFB p hp i
    have hmar : (0 : ℤ) ≤ (terminalCapPatchMargin M mesh : ℤ) := Int.natCast_nonneg _
    change B.lower i ≤ (F p).lower i - ((a * M : ℕ) : ℤ) ∧
      (F p).lower i - ((a * M : ℕ) : ℤ) ≤ (F p).lower i + 2 * ((a * M : ℕ) : ℤ) ∧
      (F p).lower i + 2 * ((a * M : ℕ) : ℤ) ≤ B.upper i
    exact ⟨by omega, by omega, by omega⟩
  obtain ⟨S, hFit, hPrefix, hTypes⟩ :=
    terminalCap_input_boundary ports B Q F depth a M t capStart (hc.trans_le ha) M.pos htPos hd
      (fun i => let ⟨n, hn, _, he⟩ := hMacro i; ⟨n, hn, he⟩) hF hDisj hPatch
      hQNest.finsetCells_subset (fun p hp => (hCar p hp).finsetCells_subset)
  have hHoles : holes ⊆ tailPrismCells capStart t B.finsetCells := by
    have he := terminalTopHoles_rebase ports (fun p => (F p).finsetCells) depth start t total htTotal
      (fun p hp => (hd p hp).le)
    change terminalTopHoles capStart t ports (fun p => (F p).finsetCells) depth = holes at he
    rw [← he]
    intro u hu
    obtain ⟨p, hp, hu⟩ := Finset.mem_biUnion.mp hu
    obtain ⟨hl, hh, hf⟩ := (mem_tailPrismCells _ _ _ u).mp hu
    have hcast : ((t - depth p : ℕ) : ℤ) = (t : ℤ) - depth p := Nat.cast_sub (hd p hp).le
    have hsub := (terminalTopCarrier_spec a M (F p) (hFB p hp)).1.finsetCells_subset
    exact (mem_tailPrismCells _ _ _ u).mpr
      ⟨by omega, by omega, (hCar p hp).finsetCells_subset (hsub hf)⟩
  have hCapPhase : capStart ≡ 0 [ZMOD (M : ℕ)] := by
    have hs : ((M : ℕ) : ℤ) ∣ ((total - t : ℕ) : ℤ) := by exact_mod_cast htDiv
    simpa only [capStart, add_zero] using hStart.add (Int.modEq_zero_iff_dvd.mpr hs)
  have hInventory : Ideal.Quotient.mk (rectangleChargeIdeal P) (inventoryPolynomial M (S.inventory M)) =
      finiteRegionCharge P (S.prefix capStart) :=
    bottomPortBoundary_inventory_charge hP M hM S.anchors (square a) S.height capStart hPhase hCapPhase S rfl
  refine ⟨t, Q, S, htMin, htMax, htTotal, htDiv, hCapPhase, hQNest, hPrefix, hTypes,
    terminalBoundaryStage_of_terminalCap B capStart S input holes hFit hPrefix hHoles hSep' hTile, ?_⟩
  rw [hInventory, hPrefix]
  exact hCharge

end ContinuousRectangleTilings

