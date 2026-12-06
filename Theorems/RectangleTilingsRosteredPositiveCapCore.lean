import Theorems.RectangleTilingsRosteredCapCoreOutlets
import Theorems.RectangleTilingsProtectedStreamWidths
import Theorems.RectangleTilingsLiteralProtectedTopPorts

/-! Positive early-width cap outlets with a later-selected spatial gap.
The catalogue keeps the actual core and collar keys. -/

set_option autoImplicit false
set_option maxHeartbeats 9000000
noncomputable section

namespace ContinuousRectangleTilings

open ProjectedArray
open scoped Classical

def PrimitiveCapOutletEmitter (P : Finset (Box 4)) (M : ℕ+) (C : ℕ) : Prop :=
  ∀ (B : HalfOpenLatticeBox 3) (normal : Fin 3) (movie : Fin 4)
    (start : ℤ) (height : ℕ) (gap : Fin 3 → ℤ),
    B.lower normal ≤ B.upper normal → (M : ℤ) ∣ B.upper normal - B.lower normal →
    2 * C + (M : ℕ) ≤ height →
    (∀ j ≠ normal, (C : ℤ) ≤ gap j ∧ (M : ℤ) ∣ gap j ∧
      gap j + 2 * (C : ℤ) + (M : ℤ) ≤ B.upper j - B.lower j) →
    ∃ Q : HalfOpenLatticeBox 4,
      let support := movie.succAbove normal
      let full := extrudedRegion movie start height B.finsetCells
      Q.lower support = B.lower normal ∧ Q.upper support = B.upper normal ∧
      Q.upper movie = start + (height : ℤ) ∧
      (∀ j ≠ normal, Q.lower (movie.succAbove j) - B.lower j = gap j) ∧
      (∀ j ≠ support, (C : ℤ) ≤ Q.upper j - Q.lower j ∧ Q.upper j - Q.lower j < (C : ℤ) + (M : ℤ)) ∧
      Q.finsetCells ⊆ full ∧ FiniteRegionTiling P (full \ Q.finsetCells)

theorem TwoAxisCondition.exists_primitiveCapOutletEmitter_four_allWidths {P : Finset (Box 4)}
    (hP : TwoAxisCondition P) (M : ℕ+) (hM : ∀ R ∈ P, ∀ j, (R j : ℕ) ∣ (M : ℕ)) :
    ∃ minimum, 0 < minimum ∧ ∀ C ≥ minimum, PrimitiveCapOutletEmitter P M C := by
  obtain ⟨minimum, hMinimum, emit⟩ := hP.exists_primitiveExportAtWindow_four_allWidths M hM
  refine ⟨minimum, hMinimum, ?_⟩
  intro C hMinimum' B normal movie start height gap hOrd hPeriod hHeight hGap
  obtain ⟨Q, hL, hU, hT, hCut, hWidth, hSub, hTile, _⟩ :=
    emit C hMinimum' B normal movie start height gap hOrd hPeriod hHeight hGap
  exact ⟨Q, hL, hU, hT, hCut, hWidth, hSub, hTile⟩

theorem TwoAxisCondition.exists_primitiveCapOutletEmitter_four {P : Finset (Box 4)}
    (hP : TwoAxisCondition P) (M : ℕ+) (hM : ∀ R ∈ P, ∀ j, (R j : ℕ) ∣ (M : ℕ)) (floor : ℕ) :
    ∃ C, 0 < C ∧ floor ≤ C ∧ PrimitiveCapOutletEmitter P M C := by
  obtain ⟨C, hC, hf, emit⟩ := hP.exists_primitiveExportAtWindow_four_withFloor M hM floor
  refine ⟨C, hC, hf, ?_⟩
  intro B normal movie start height gap hOrd hPeriod hHeight hGap
  obtain ⟨Q, hL, hU, hT, hCut, hWidth, hSub, hTile, _⟩ := emit B normal movie start height gap hOrd hPeriod hHeight hGap
  exact ⟨Q, hL, hU, hT, hCut, hWidth, hSub, hTile⟩

private theorem sumOutlet_union {α β γ : Type} [Fintype α] [Fintype β] [DecidableEq γ]
    (f : α → Finset γ) (g : β → Finset γ) :
    (Finset.univ : Finset (α ⊕ β)).biUnion (Sum.elim f g) =
      Finset.univ.biUnion f ∪ Finset.univ.biUnion g := by
  ext x
  simp only [Finset.mem_biUnion, Finset.mem_univ, true_and, Finset.mem_union]
  constructor
  · rintro ⟨p, hp⟩
    cases p with
    | inl p => exact Or.inl ⟨p, hp⟩
    | inr p => exact Or.inr ⟨p, hp⟩
  · rintro (⟨p, hp⟩ | ⟨p, hp⟩)
    · exact ⟨Sum.inl p, hp⟩
    · exact ⟨Sum.inr p, hp⟩

/-- Compile the wide auxiliary core together with the actual previously
emitted collar family. The tileable result is exactly their joint domain
minus the literal indexed outlets. -/
theorem AuxiliaryBasePrimitiveCover.exists_rosteredCapCoreWithCollars
    {P : Finset (Box 4)} {M : ℕ+} {C minimum bound : ℕ} {V : Finset (Site 3)}
    (H : AuxiliaryBasePrimitiveCover M minimum bound V)
    (emit : PrimitiveCapOutletEmitter P M C) (hC : 0 < C)
    (movie : Fin 4) (start : ℤ) (height late budget : ℕ)
    {ι : Type} [Fintype ι] (F : Finset (Site 4))
    (R : ι → HalfOpenLatticeBox 4) (normal : ι → Fin 3)
    (hHeight : 2 * C + (M : ℕ) ≤ height) (hCount : Fintype.card ι + bound ≤ budget)
    (hWide : ∀ p j, j ≠ H.normal p →
      (((2 * max C late + 2 * C + (M : ℕ)) +
        endpointAvoidanceWidth budget M (late + C + (M : ℕ)) : ℕ) : ℤ) ≤
          (H.box p).upper j - (H.box p).lower j)
    (hPeriod : ∀ p, (M : ℤ) ∣ (R p).upper (movie.succAbove (normal p)) - (R p).lower (movie.succAbove (normal p)))
    (hPos : ∀ p, (R p).lower (movie.succAbove (normal p)) < (R p).upper (movie.succAbove (normal p)))
    (hWidth : ∀ p j, j ≠ movie.succAbove (normal p) →
      (C : ℤ) ≤ (R p).upper j - (R p).lower j ∧ (R p).upper j - (R p).lower j < (C : ℤ) + (M : ℤ))
    (hTime : ∀ p, (R p).upper movie = start + (height : ℤ))
    (hSep : Pairwise fun p q => (projectedLatticeBox (R p) movie).SeparatedBy
      (projectedLatticeBox (R q) movie) (late : ℤ))
    (hSub : Finset.univ.biUnion (fun p => (R p).finsetCells) ⊆ F)
    (hTile : FiniteRegionTiling P (F \ Finset.univ.biUnion (fun p => (R p).finsetCells)))
    (hDis : Disjoint (extrudedRegion movie start height V) F) :
    ∃ Q : Fin H.count → HalfOpenLatticeBox 4,
    ∃ source : Finset (Site 4),
    ∃ T : LiteralMoviePorts M movie (start + (height : ℤ)) (C + (M : ℕ)) budget true source,
      let key := Fin H.count ⊕ ι
      let raw : key → HalfOpenLatticeBox 4 := Sum.elim Q R
      let axis : key → Fin 3 := Sum.elim H.normal normal
      source = Finset.univ.biUnion (fun p : key => (raw p).finsetCells) ∧
      (∀ p, let j := H.normal p
        (Q p).lower (movie.succAbove j) = (H.box p).lower j ∧
        (Q p).upper (movie.succAbove j) = (H.box p).upper j) ∧
      (∀ p, (Q p).finsetCells ⊆ extrudedRegion movie start height (H.box p).finsetCells) ∧
      (∀ p j, j ≠ H.normal p →
        (H.box p).lower j + (late : ℤ) ≤ (Q p).lower (movie.succAbove j) ∧
        (Q p).upper (movie.succAbove j) + (late : ℤ) ≤ (H.box p).upper j) ∧
      (∀ p j, j ≠ T.normal p → (C : ℤ) ≤ (T.box p).upper j - (T.box p).lower j) ∧
      Pairwise (fun p q => (T.footprint p).SeparatedBy (T.footprint q) (late : ℤ)) ∧
      (∃ e : Fin T.count ≃ key, ∀ p, T.box p = raw (e p) ∧ T.normal p = movie.succAbove (axis (e p))) ∧
      source ⊆ extrudedRegion movie start height V ∪ F ∧
      FiniteRegionTiling P ((extrudedRegion movie start height V ∪ F) \ source) := by
  let footprints (p : ι) := projectedLatticeBox (R p) movie
  obtain ⟨offset, hOffsets, hRead⟩ := H.exists_rosteredOutletWindows (ι := ι)
    Finset.univ footprints normal C late budget M.pos (by simpa using hCount)
    (fun p _ j hj => by
      have hh := (hWidth p (movie.succAbove j) (fun he => hj (Fin.succAbove_right_injective he))).2
      change (R p).upper (movie.succAbove j) - (R p).lower (movie.succAbove j) ≤ _
      push_cast
      omega) hWide
  have hEmit (p : Fin H.count) := emit (H.box p) (H.normal p) movie start height (offset p)
    (H.geometry p).supportPositive.le (H.geometry p).supportPeriod hHeight (hOffsets p)
  choose Q hQ using hEmit
  let projected (p : Fin H.count) := projectedLatticeBox (Q p) movie
  have hProjected (p : Fin H.count) (j : Fin 3) (hj : j ≠ H.normal p) :
      (projected p).lower j = (H.box p).lower j + offset p j ∧
      (projected p).upper j - (projected p).lower j ≤ ((C + (M : ℕ) : ℕ) : ℤ) := by
    have hLo := (hQ p).2.2.2.1 j hj
    have hUp := ((hQ p).2.2.2.2.1 (movie.succAbove j) (fun he => hj (Fin.succAbove_right_injective he))).2
    change (projected p).lower j - (H.box p).lower j = offset p j at hLo
    change (projected p).upper j - (projected p).lower j < (C : ℤ) + (M : ℤ) at hUp
    push_cast
    exact ⟨by omega, hUp.le⟩
  obtain ⟨hWalls, hCoreSep, hAcross⟩ := hRead projected hProjected
  let key := Fin H.count ⊕ ι
  let raw : key → HalfOpenLatticeBox 4 := Sum.elim Q R
  let axis : key → Fin 3 := Sum.elim H.normal normal
  have hAllSep : Pairwise fun p q : key => (projectedLatticeBox (raw p) movie).SeparatedBy
      (projectedLatticeBox (raw q) movie) (late : ℤ) := by
    intro p q hpq
    cases p with
    | inl p =>
      cases q with
      | inl q => exact hCoreSep (fun h => hpq (congrArg Sum.inl h))
      | inr q => exact hAcross p q (Finset.mem_univ q)
    | inr p =>
      cases q with
      | inl q =>
        have h : (projected q).SeparatedBy (footprints p) (late : ℤ) := hAcross q p (Finset.mem_univ p)
        obtain ⟨j, hJ⟩ := h
        exact ⟨j, hJ.symm⟩
      | inr q => exact hSep (fun h => hpq (congrArg Sum.inr h))
  have hAllPos (p : key) : (raw p).lower (movie.succAbove (axis p)) < (raw p).upper (movie.succAbove (axis p)) := by
    cases p with
    | inl p =>
      simpa only [raw, axis, Sum.elim_inl, (hQ p).1, (hQ p).2.1] using (H.geometry p).supportPositive
    | inr p => exact hPos p
  have hAllPeriod (p : key) :
      (M : ℤ) ∣ (raw p).upper (movie.succAbove (axis p)) - (raw p).lower (movie.succAbove (axis p)) := by
    cases p with
    | inl p =>
      simpa only [raw, axis, Sum.elim_inl, (hQ p).1, (hQ p).2.1] using (H.geometry p).supportPeriod
    | inr p => exact hPeriod p
  have hAllWidth (p : key) (j : Fin 4) (hj : j ≠ movie.succAbove (axis p)) :
      (C : ℤ) ≤ (raw p).upper j - (raw p).lower j ∧ (raw p).upper j - (raw p).lower j < (C : ℤ) + (M : ℤ) := by
    cases p with
    | inl p => exact (hQ p).2.2.2.2.1 j hj
    | inr p => exact hWidth p j hj
  have hAllTime (p : key) : (raw p).upper movie = start + (height : ℤ) := by
    cases p with
    | inl p => exact (hQ p).2.2.1
    | inr p => exact hTime p
  have hKeys : Fintype.card key ≤ budget := by
    rw [Fintype.card_sum, Fintype.card_fin, Nat.add_comm]
    exact (Nat.add_le_add_left H.count_le _).trans hCount
  obtain ⟨T, hWidths, hPairs, e, he⟩ := exists_literalTopPorts_of_protectedBoxes M movie
    (start + (height : ℤ)) C budget hC raw (fun p => movie.succAbove (axis p)) (late : ℤ)
    (Int.natCast_nonneg _) hKeys (fun p => Fin.succAbove_ne _ _) hAllPos hAllPeriod hAllWidth hAllTime hAllSep
  let coreFull (p : Fin H.count) := extrudedRegion movie start height (H.box p).finsetCells
  let coreSrc (p : Fin H.count) := (Q p).finsetCells
  have hCoreFull : Finset.univ.biUnion coreFull = extrudedRegion movie start height V := by
    change Finset.univ.biUnion (fun p => extrudedRegion movie start height (H.box p).finsetCells) = _
    rw [← extrudedRegion_biUnion, H.cover]
  obtain ⟨hCoreSub, _, hCoreTile, _⟩ := networkPrefix_disjointExportUnion Finset.univ coreFull coreSrc
    (fun _ _ _ _ hn => extrudedRegion_disjoint _ _ _ (H.disjoint hn))
    (fun p _ => (hQ p).2.2.2.2.2.1) (fun p _ => (hQ p).2.2.2.2.2.2)
  rw [hCoreFull] at hCoreSub hCoreTile
  have hSourceUnion : Finset.univ.biUnion (fun p => (raw p).finsetCells) =
      Finset.univ.biUnion coreSrc ∪ Finset.univ.biUnion (fun p => (R p).finsetCells) := by
    rw [← sumOutlet_union]
    exact Finset.biUnion_congr rfl (fun p _ => by cases p <;> rfl)
  refine ⟨Q, Finset.univ.biUnion (fun p => (raw p).finsetCells), T, rfl,
    (fun p => ⟨(hQ p).1, (hQ p).2.1⟩),
    (fun p => (hQ p).2.2.2.2.2.1), hWalls, hWidths, hPairs, ⟨e, he⟩, ?_, ?_⟩
  · rw [hSourceUnion]
    exact Finset.union_subset_union hCoreSub hSub
  · rw [hSourceUnion]
    have hExact :
        ((extrudedRegion movie start height V ∪ F) \ (Finset.univ.biUnion coreSrc ∪
          Finset.univ.biUnion (fun p => (R p).finsetCells))) =
        (extrudedRegion movie start height V \ Finset.univ.biUnion coreSrc) ∪
          (F \ Finset.univ.biUnion (fun p => (R p).finsetCells)) := by
      ext x
      have hCross₁ : x ∈ extrudedRegion movie start height V →
          x ∈ Finset.univ.biUnion (fun p => (R p).finsetCells) → False :=
        fun hx hy => Finset.disjoint_left.mp hDis hx (hSub hy)
      have hCross₂ : x ∈ Finset.univ.biUnion coreSrc → x ∈ F → False :=
        fun hx hy => Finset.disjoint_left.mp hDis (hCoreSub hx) hy
      simp only [Finset.mem_union, Finset.mem_sdiff]
      tauto
    rw [hExact]
    exact hCoreTile.union hTile (hDis.mono Finset.sdiff_subset Finset.sdiff_subset)

end ContinuousRectangleTilings
