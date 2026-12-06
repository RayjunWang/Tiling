import Theorems.RectangleTilingsAmbientDenseMotion

/-!
# Waiting dense carriers

When one particle takes a sparse detour, the remaining dense carrier
can be treated as a single obstacle. Its unoccupied grid cells fill
independently over the entire periodic height.
-/

set_option autoImplicit false
noncomputable section

namespace ContinuousRectangleTilings.TypedParticle

/-- Every nonempty remaining set of cells has a positive-axis extreme. -/
theorem exists_extreme_regularCell {d grid : ℕ} (B : HalfOpenLatticeBox d) (axis : Fin d)
    (occupied : Finset (RegularBoxCellIndex B grid)) (hn : occupied.Nonempty) :
    ∃ k ∈ occupied, ∀ l ∈ occupied, (l axis).val ≤ (k axis).val := by
  classical
  let projected := occupied.image (fun l => (l axis).val)
  have hp : projected.Nonempty := hn.image _
  obtain ⟨k, hk, he⟩ := Finset.mem_image.mp (Finset.max'_mem projected hp)
  exact ⟨k, hk, fun l hl => he ▸ Finset.le_max' projected _ (Finset.mem_image_of_mem _ hl)⟩

/-- While its occupied cells are reserved, the dense carrier fills over
the waiting interval by whole grid cells. -/
theorem exists_denseIdle_threshold {P : Finset (Box 3)} (hP : TwoAxisCondition P)
    (M : ℕ) (hM : ∀ R ∈ P, (R 0 : ℕ) ∣ M) :
    ∃ C : ℕ, 0 < C ∧ ∀ (B : HalfOpenLatticeBox 2) (grid : ℕ)
      (occ : Finset (RegularBoxCellIndex B grid)) (start : ℤ) (H : ℕ),
      C ≤ grid → (∀ i, (grid : ℤ) ≤ B.upper i - B.lower i) → M ∣ H →
      FiniteRegionTiling P (tailPrismCells start H
        (B.finsetCells \ occ.biUnion fun k => (regularBoxCell B grid k).finsetCells)) := by
  obtain ⟨C, hC, hfill⟩ := hP.exists_tailBoxTiling_threshold_three
  refine ⟨C, hC, fun B grid occ start H hg hB hH => ?_⟩
  have hg0 : 0 < grid := hC.trans_le hg
  apply FiniteRegionTiling.tailPrism Finset.Subset.rfl start H (fun R hR => (hM R hR).trans hH)
  change FiniteRegionTiling (tailPalette P)
    (B.finsetCells \ occ.biUnion (fun k => (regularBoxEnclosure B grid (fun i => (k i).val)
      (fun i => (k i).val + 1)).finsetCells))
  apply finiteRegionTiling_regularBackground B grid hg0 hB occ
    (fun k i => (k i).val) (fun k i => (k i).val + 1)
  · exact fun k _ i => (k i).isLt.le
  · exact fun k _ i => (k i).isLt
  · intro l _
    exact hfill _ (fun i => (Int.ofNat_le.mpr hg).trans (regularBoxCell_width B grid hg0 l i).1)

/-- A stationary carrier may be filled internally after the positive
ambient motion has treated it as a single obstacle. -/
theorem finiteRegionTiling_fill_waiting_carrier {d : ℕ} {P : Finset (Box d)}
    (whole carrier kept motionReserves : Finset (Site d))
    (hcarrier : carrier ⊆ whole) (hkept : kept ⊆ carrier) (hdis : Disjoint carrier motionReserves)
    (houtside : FiniteRegionTiling P (whole \ (carrier ∪ motionReserves)))
    (hinside : FiniteRegionTiling P (carrier \ kept)) :
    FiniteRegionTiling P (whole \ (kept ∪ motionReserves)) := by
  have hd : Disjoint (whole \ (carrier ∪ motionReserves)) (carrier \ kept) := by
    apply Finset.disjoint_left.mpr
    intro u hu hv
    exact (Finset.mem_sdiff.mp hu).2 (Finset.mem_union_left _ (Finset.mem_sdiff.mp hv).1)
  have he : (whole \ (carrier ∪ motionReserves)) ∪ (carrier \ kept) =
      whole \ (kept ∪ motionReserves) := by
    ext u
    simp only [Finset.mem_union, Finset.mem_sdiff]
    constructor
    · rintro (⟨hu, hno⟩ | ⟨hc, hk⟩)
      · exact ⟨hu, fun h => hno (h.imp (fun hk => hkept hk) id)⟩
      · exact ⟨hcarrier hc, fun h => h.elim hk (Finset.disjoint_left.mp hdis hc)⟩
    · rintro ⟨hu, hn⟩
      by_cases hc : u ∈ carrier
      · exact Or.inr ⟨hc, fun hk => hn (Or.inl hk)⟩
      · exact Or.inl ⟨hu, fun h => h.elim hc (fun hm => hn (Or.inr hm))⟩
  rw [← he]
  exact houtside.union hinside hd

/-- A sparse motion that avoided the whole dense carrier can be used
while the other particles wait in their exact occupied grid cells. -/
theorem sparseMotion_fill_denseCarrier {P : Finset (Box 3)}
    (base carrier kept foreign oldFootprint newFootprint : Finset (Site 2)) (start : ℤ) (H front back : ℕ)
    (hcarrier : carrier ⊆ base) (hkept : kept ⊆ carrier)
    (hdForeign : Disjoint carrier foreign) (hdFrom : Disjoint carrier oldFootprint)
    (hdTo : Disjoint carrier newFootprint)
    (hmove : FiniteRegionTiling P (SparseDetourStages.region base (carrier ∪ foreign) oldFootprint newFootprint
      start H front back))
    (hidle : FiniteRegionTiling P (tailPrismCells start H (carrier \ kept))) :
    FiniteRegionTiling P (SparseDetourStages.region base (kept ∪ foreign) oldFootprint newFootprint
      start H front back) := by
  let A := tailPrismCells start H base
  let B := tailPrismCells start H carrier
  let C := tailPrismCells start H kept
  let R := tailPrismCells start H foreign ∪
    (tailPrismCells start front oldFootprint ∪
      tailPrismCells (start + (H : ℤ) - (back : ℤ)) back newFootprint)
  have hsub {S T : Finset (Site 2)} (hST : S ⊆ T) :
      tailPrismCells start H S ⊆ tailPrismCells start H T := by
    intro u hu
    obtain ⟨hl, hh, hu'⟩ := (mem_tailPrismCells _ _ _ u).mp hu
    exact (mem_tailPrismCells _ _ _ u).mpr ⟨hl, hh, hST hu'⟩
  have hdis : Disjoint B R := by
    apply Finset.disjoint_left.mpr
    intro u hu hv
    have h := ((mem_tailPrismCells _ _ _ u).mp hu).2.2
    rcases Finset.mem_union.mp hv with hv | hv
    · exact Finset.disjoint_left.mp hdForeign h ((mem_tailPrismCells _ _ _ u).mp hv).2.2
    · rcases Finset.mem_union.mp hv with hv | hv
      · exact Finset.disjoint_left.mp hdFrom h ((mem_tailPrismCells _ _ _ u).mp hv).2.2
      · exact Finset.disjoint_left.mp hdTo h ((mem_tailPrismCells _ _ _ u).mp hv).2.2
  have hsdiff : B \ C = tailPrismCells start H (carrier \ kept) := by
    ext u
    simp only [B, C, Finset.mem_sdiff, mem_tailPrismCells]
    tauto
  have he (F : Finset (Site 2)) :
      (A \ (tailPrismCells start H F ∪ R)) =
      SparseDetourStages.region base (F ∪ foreign) oldFootprint newFootprint start H front back := by
    ext u
    simp only [A, R, SparseDetourStages.region, mem_tailPrismCells, Finset.mem_sdiff, Finset.mem_union]
    tauto
  rw [← he kept]
  apply finiteRegionTiling_fill_waiting_carrier A B C R (hsub hcarrier) (hsub hkept) hdis
  · rw [he carrier]
    exact hmove
  · rwa [hsdiff]

end ContinuousRectangleTilings.TypedParticle
