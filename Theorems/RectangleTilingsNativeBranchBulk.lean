import Theorems.RectangleTilingsNativeBranchGeometry
import Theorems.RectangleTilingsExteriorReceiverWindow
import Theorems.RectangleTilingsMarkedChartHoleFamilies

/-! Close the late auxiliary bulk around actual native branch packets and the array slots. -/
set_option autoImplicit false
set_option maxHeartbeats 3200000
noncomputable section

namespace ContinuousRectangleTilings

/-- Each early native branch delivers its actual packet to a designated
regular chart cell. Array holes occupy separate designated cells. The
late fill uses the combined exact hole inventory in these same cells. -/
theorem TwoAxisCondition.exists_positiveNativeBranchBulk_three
    {H : Finset (Box 3)} (hH : TwoAxisCondition H) :
    ∃ D : ℕ, 0 < D ∧ ∀ (M : ℕ+) (_hM : ∀ R ∈ H, ∀ j, (R j : ℕ) ∣ (M : ℕ)),
      D ≤ (M : ℕ) → ∃ minimum : ℕ, 0 < minimum ∧
      ∀ a K N arrayCount arrayBound : ℕ, minimum ≤ a → ∃ fat clearance : ℕ,
      0 < fat ∧ 0 < clearance ∧ ∀ gap : ℕ, clearance ≤ gap →
      ∀ {region : Finset (Site 3)} (A : ExteriorFatChart fat region)
        {κ τ : Type} [Fintype κ] [Fintype τ]
        (R : κ → HalfOpenLatticeBox 3) (X : ∀ i, ExteriorReceiver H M a K gap (R i))
        (mark : κ ⊕ τ → Fin A.count) (oldCount : τ → ℕ)
        (old : ∀ t, Fin (oldCount t) → HalfOpenLatticeBox 3),
      Function.Injective mark → A.count ≤ N →
      (∀ i, Disjoint region (R i).finsetCells) → (∀ i j, (R i).lower j < (R i).upper j) →
      (∀ i, let B := A.cell (mark (.inl i))
        B.lower (X i).axis ≤ (X i).receivingBox.lower (X i).axis ∧
          (X i).receivingBox.upper (X i).axis ≤ B.upper (X i).axis) →
      (∀ i, let B := A.cell (mark (.inl i))
        ∀ j ≠ (X i).axis, B.lower j ≤ (X i).frame.frame.box.lower j ∧
          (X i).frame.frame.box.upper j ≤ B.upper j) →
      (∀ i, let B := A.cell (mark (.inl i))
        ∀ j ≠ (X i).axis, (R i).lower j ≤ B.lower j ∧ B.upper j ≤ (R i).upper j) →
      (∀ i, let B := A.cell (mark (.inl i))
        if (X i).reflected then B.upper (X i).axis = (R i).lower (X i).axis
        else B.lower (X i).axis = (R i).upper (X i).axis) →
      (∀ t, oldCount t ≤ arrayCount) →
      (∀ t p, (old t p).IsNestedIn (A.cell (mark (.inr t)))) →
      (∀ t p j, (minimum : ℤ) ≤ (old t p).upper j - (old t p).lower j ∧
        (old t p).upper j - (old t p).lower j ≤ (arrayBound : ℤ)) →
      (∀ t p, A.HoleClear clearance (mark (.inr t)) (old t p)) →
      (∀ t, Pairwise fun p q => (old t p).SeparatedBy (old t q) (clearance : ℤ)) →
      let arrays := Finset.univ.biUnion fun t => Finset.univ.biUnion fun p => (old t p).finsetCells
      let packets := Finset.univ.biUnion fun i => (X i).output
      (∀ i, (X i).output ⊆ region \ arrays) ∧
      (Pairwise fun i j => Disjoint (X i).output (X j).output) ∧
      (finiteRegionCharge H ((region \ arrays) \ packets) = 0 →
        FiniteRegionTiling H ((region \ arrays) \ packets)) := by
  classical
  obtain ⟨D, hD, fill⟩ := hH.exists_positiveMarkedFaceHoleFamilies_three
  refine ⟨D, hD, fun M hM hDM => ?_⟩
  obtain ⟨minimum, hMin, fill⟩ := fill M hM hDM
  refine ⟨minimum, hMin, fun a K N arrayCount arrayBound hMinA => ?_⟩
  let maxCount := max K arrayCount
  let maxBound := max (2 * (a * M)) arrayBound
  obtain ⟨fat, clearance, hFat, hClear, fill⟩ := fill N maxCount maxBound
  refine ⟨fat, clearance, hFat, hClear, ?_⟩
  intro gap hGap region A κ τ _ _ R X mark count old hMark hN hOmit hPos hNormal hFrame hCover hFace
    hOldCount hOldNest hOldW hOldClear hOldSep arrays packets
  have ha : 0 < a := hMin.trans_le hMinA
  choose fragments hLiteral hNested hWidth hClearance hSeparate using
    fun i => (X i).exists_windowFragments ha A (Int.natCast_pos.mpr hFat) (mark (.inl i))
      (hOmit i) (hPos i) (hNormal i) (hFrame i) (hCover i) (hFace i) hGap
  let n : κ ⊕ τ → ℕ := Sum.elim (fun i => (X i).packet.count) count
  let hole : ∀ t : κ ⊕ τ, Fin (n t) → HalfOpenLatticeBox 3 := fun t => Sum.casesOn t fragments old
  have hCount (t : κ ⊕ τ) : n t ≤ maxCount := by
    cases t with
    | inl i => exact (X i).packet.count_le.trans (le_max_left _ _)
    | inr i => exact (hOldCount i).trans (le_max_right _ _)
  have hNest (t : κ ⊕ τ) (p : Fin (n t)) : (hole t p).IsNestedIn (A.cell (mark t)) := by
    cases t with
    | inl i => exact hNested i p
    | inr i => exact hOldNest i p
  have hW (t : κ ⊕ τ) (p : Fin (n t)) (j : Fin 3) :
      (minimum : ℤ) ≤ (hole t p).upper j - (hole t p).lower j ∧
        (hole t p).upper j - (hole t p).lower j ≤ (maxBound : ℤ) := by
    cases t with
    | inl i =>
      have h := hWidth i p j
      exact ⟨(Int.ofNat_le.mpr hMinA).trans h.1,
        h.2.trans (by exact_mod_cast (le_max_left (2 * (a * (M : ℕ))) arrayBound))⟩
    | inr i =>
      have h := hOldW i p j
      exact ⟨h.1, h.2.trans (Int.ofNat_le.mpr (le_max_right _ _))⟩
  have hHC (t : κ ⊕ τ) (p : Fin (n t)) : A.HoleClear clearance (mark t) (hole t p) := by
    cases t with
    | inl i => exact hClearance i p
    | inr i => exact hOldClear i p
  have hSep (t : κ ⊕ τ) : Pairwise fun p q => (hole t p).SeparatedBy (hole t q) (clearance : ℤ) := by
    cases t with
    | inl i => exact hSeparate i
    | inr i => exact hOldSep i
  have hExact : (Finset.univ.biUnion fun t => Finset.univ.biUnion fun p => (hole t p).finsetCells) =
      arrays ∪ packets := by
    ext x
    simp only [arrays, packets, Finset.mem_biUnion, Finset.mem_univ, true_and, Finset.mem_union]
    constructor
    · rintro ⟨(i | t), p, hp⟩
      · exact Or.inr ⟨i, (hLiteral i) ▸ Finset.mem_biUnion.mpr ⟨p, Finset.mem_univ _, hp⟩⟩
      · exact Or.inl ⟨t, p, hp⟩
    · rintro (⟨t, p, hp⟩ | ⟨i, hi⟩)
      · exact ⟨.inr t, p, hp⟩
      · obtain ⟨p, _, hp⟩ := Finset.mem_biUnion.mp ((hLiteral i).symm ▸ hi)
        exact ⟨.inl i, p, hp⟩
  have hOut (i : κ) : (X i).output ⊆ (A.cell (mark (.inl i))).finsetCells := by
    intro x hx
    obtain ⟨p, _, hp⟩ := Finset.mem_biUnion.mp ((hLiteral i).symm ▸ hx)
    exact (hNested i p).finsetCells_subset hp
  have outside {t u : κ ⊕ τ} (hne : t ≠ u) :
      Disjoint (A.cell (mark t)).finsetCells (A.cell (mark u)).finsetCells :=
    Finset.disjoint_left.mpr fun x hx hy => Set.disjoint_left.mp (A.disjoint (hMark.ne hne))
      (((A.cell (mark t)).mem_finsetCells_iff x).mp hx) (((A.cell (mark u)).mem_finsetCells_iff x).mp hy)
  constructor
  · intro i x hx
    apply Finset.mem_sdiff.mpr
    refine ⟨A.cell_subset _ (hOut i hx), ?_⟩
    intro h
    obtain ⟨t, _, h⟩ := Finset.mem_biUnion.mp h
    obtain ⟨p, _, h⟩ := Finset.mem_biUnion.mp h
    exact Finset.disjoint_left.mp (outside (Sum.inl_ne_inr : (Sum.inl i : κ ⊕ τ) ≠ Sum.inr t))
      (hOut i hx) ((hOldNest t p).finsetCells_subset h)
  constructor
  · intro i j hij
    exact (outside (fun h => hij (Sum.inl.inj h))).mono (hOut i) (hOut j)
  · intro hZero
    have hSub : (region \ arrays) \ packets = region \ (arrays ∪ packets) := by
      ext x
      simp only [Finset.mem_sdiff, Finset.mem_union]
      exact ⟨fun ⟨⟨hx, ha⟩, hp⟩ => ⟨hx, fun h => h.elim ha hp⟩,
        fun ⟨hx, h⟩ => ⟨⟨hx, fun ha => h (Or.inl ha)⟩, fun hp => h (Or.inr hp)⟩⟩
    rw [hSub, ← hExact] at hZero ⊢
    exact fill A mark n hole hMark hN hCount hNest hW hHC hSep hZero

end ContinuousRectangleTilings
