import Theorems.RectangleTilingsLiteralNativeBranchAssembly

/-! Positive auxiliary closure of a heterogeneous native/regular cohort. -/
set_option autoImplicit false
set_option maxHeartbeats 4100000
set_option maxRecDepth 12000
noncomputable section

namespace ContinuousRectangleTilings

/-- Construct the positive auxiliary upper tiling from literal branch
charts, actual receiving cells and array holes. The early clearance
and packet count are chosen before the regular chart size. The same
theorem can be used inside the common compressed cut atlas. -/
theorem TwoAxisCondition.exists_positiveHeterogeneousNativeCap_three
    {H : Finset (Box 3)} (hH : TwoAxisCondition H) :
    ∃ D : ℕ, 0 < D ∧ ∀ (M : ℕ+) (_hM : ∀ R ∈ H, ∀ j, (R j : ℕ) ∣ (M : ℕ)),
      D ≤ (M : ℕ) → ∃ minimum : ℕ, 0 < minimum ∧
      ∀ a : ℕ, minimum ≤ a → Nat.ModEq (M : ℕ) a 1 →
      ∃ K nativeFat nativeClear : ℕ, 0 < nativeFat ∧ 0 < nativeClear ∧
      ∀ N arrayCount arrayBound : ℕ, ∃ regularFat regularClear : ℕ,
        0 < regularFat ∧ 0 < regularClear ∧
      ∀ gap depth : ℕ, nativeClear ≤ gap → regularClear ≤ gap → a * M + gap ≤ depth →
      ∀ {region : Finset (Site 3)} (A : ExteriorFatChart regularFat region)
        {κ τ : Type} [Fintype κ] [Fintype τ]
        (input path : κ → Finset (Site 3)) (C : ∀ i, ExteriorFatChart nativeFat (path i))
        (first last : ∀ i, Fin (C i).count)
        (_F : ∀ i, CohortInputBoxChart nativeFat (input i) ((C i).cell (first i)))
        (R S : κ → HalfOpenLatticeBox 3) (axis : κ → Fin 3) (side : κ → Bool)
        (mark : κ ⊕ τ → Fin A.count) (oldCount : τ → ℕ)
        (old : ∀ t, Fin (oldCount t) → HalfOpenLatticeBox 3),
      Function.Injective mark → A.count ≤ N →
      (∀ i, (C i).count ≤ 7) → (∀ i, Disjoint (input i) (path i)) →
      (Pairwise fun i j => Disjoint (input i ∪ path i) (input j ∪ path j)) →
      (∀ i, input i ∪ path i ⊆ (R i).finsetCells) →
      (∀ i, Disjoint region (R i).finsetCells) → (∀ i j, (R i).lower j < (R i).upper j) →
      (∀ i, ((C i).cell (last i)).IsNestedIn (R i) ∧ (S i).IsNestedIn ((C i).cell (last i))) →
      (∀ i, if side i then (S i).lower (axis i) = (R i).lower (axis i)
        else (S i).upper (axis i) = (R i).upper (axis i)) →
      (∀ i, ((a * M + gap : ℕ) : ℤ) ≤ (S i).upper (axis i) - (S i).lower (axis i)) →
      (∀ i j, j ≠ axis i → 2 * ((a * M + gap : ℕ) : ℤ) + 2 * (gap : ℤ) +
        ((K * (a * M + M + gap) : ℕ) : ℤ) ≤ (S i).upper j - (S i).lower j) →
      (∀ i, let B := A.cell (mark (.inl i))
        B.lower (axis i) ≤ ((R i).farLayerBox (axis i) (side i) depth).lower (axis i) ∧
          ((R i).farLayerBox (axis i) (side i) depth).upper (axis i) ≤ B.upper (axis i)) →
      (∀ i, let B := A.cell (mark (.inl i))
        ∀ j ≠ axis i, B.lower j ≤ (S i).lower j ∧ (S i).upper j ≤ B.upper j) →
      (∀ i, let B := A.cell (mark (.inl i))
        ∀ j ≠ axis i, (R i).lower j ≤ B.lower j ∧ B.upper j ≤ (R i).upper j) →
      (∀ i, let B := A.cell (mark (.inl i))
        if side i then B.upper (axis i) = (R i).lower (axis i)
        else B.lower (axis i) = (R i).upper (axis i)) →
      (∀ t, oldCount t ≤ arrayCount) →
      (∀ t p, (old t p).IsNestedIn (A.cell (mark (.inr t)))) →
      (∀ t p j, (minimum : ℤ) ≤ (old t p).upper j - (old t p).lower j ∧
        (old t p).upper j - (old t p).lower j ≤ (arrayBound : ℤ)) →
      (∀ t p, A.HoleClear regularClear (mark (.inr t)) (old t p)) →
      (∀ t, Pairwise fun p q => (old t p).SeparatedBy (old t q) (regularClear : ℤ)) →
      let arrays := Finset.univ.biUnion fun t => Finset.univ.biUnion fun p => (old t p).finsetCells
      let active := (region \ arrays) ∪ Finset.univ.biUnion (fun i => input i ∪ path i)
      finiteRegionCharge H active = 0 → FiniteRegionTiling H active := by
  classical
  obtain ⟨D₀, hD₀, outlet⟩ := hH.exists_positiveNativeBranchOutlet_three
  obtain ⟨D₁, _, bulk⟩ := hH.exists_positiveNativeBranchBulk_three
  refine ⟨max D₀ D₁, hD₀.trans_le (le_max_left _ _), fun M hM hD => ?_⟩
  obtain ⟨min₀, hMin₀, outlet⟩ := outlet M hM ((le_max_left _ _).trans hD)
  obtain ⟨min₁, _, bulk⟩ := bulk M hM ((le_max_right _ _).trans hD)
  refine ⟨max min₀ min₁, hMin₀.trans_le (le_max_left _ _), fun a hMin hMod => ?_⟩
  obtain ⟨K, nativeFat, nativeClear, hFat, hClear, outlet⟩ := outlet a ((le_max_left _ _).trans hMin) hMod
  refine ⟨K, nativeFat, nativeClear, hFat, hClear, fun N arrayCount arrayBound => ?_⟩
  obtain ⟨regularFat, regularClear, hFat', hClear', bulk⟩ :=
    bulk a K N arrayCount arrayBound ((le_max_right _ _).trans hMin)
  refine ⟨regularFat, regularClear, hFat', hClear', ?_⟩
  intro gap depth hGap hGap' hDepth region A κ τ _ _ input path C first last F R S axis side
    mark oldCount old hMark hN hCount hDis hPair hFit hOmit hPos hNest hFace hD hW
    hNormal hTangent hCover hShared hArrayCount hArrayNest hArraySize hArrayClear hArraySep arrays active hZero
  choose X hSource hAxis hSide hHeight hFrame hLocal hCharge using fun i =>
    outlet gap depth hGap hDepth (C i) (first i) (last i) (F i) (R i) (S i) (axis i) (side i)
      (hCount i) (hDis i) (hFit i) (hNest i).1 (hNest i).2 (hFace i) (hD i) (hW i)
  have hNormal' (i : κ) : let B := A.cell (mark (.inl i))
      B.lower (X i).axis ≤ (X i).receivingBox.lower (X i).axis ∧
        (X i).receivingBox.upper (X i).axis ≤ B.upper (X i).axis := by
    simpa only [ExteriorReceiver.receivingBox, hAxis i, hSide i, hHeight i] using hNormal i
  have hTangent' (i : κ) : let B := A.cell (mark (.inl i))
      ∀ j ≠ (X i).axis, B.lower j ≤ (X i).frame.frame.box.lower j ∧
        (X i).frame.frame.box.upper j ≤ B.upper j := by
    dsimp only
    intro j hj
    have h := hTangent i j (by simpa only [hAxis i] using hj)
    have h' := hFrame i j (by simpa only [hAxis i] using hj)
    exact ⟨h.1.trans h'.1, h'.2.trans h.2⟩
  obtain ⟨hPacket, hPacketPair, hBulk⟩ := bulk gap hGap' A R X mark oldCount old hMark hN hOmit hPos
    hNormal' hTangent' (fun i => by simpa only [hAxis i] using hCover i)
    (fun i => by simpa only [hAxis i, hSide i] using hShared i)
    hArrayCount hArrayNest
    (fun t p j => ⟨(Int.ofNat_le.mpr (le_max_right min₀ min₁)).trans (hArraySize t p j).1,
      (hArraySize t p j).2⟩) hArrayClear hArraySep
  have hOutside (i : κ) : Disjoint (input i ∪ path i) region :=
    ((hOmit i).mono_right (hFit i)).symm
  exact FiniteRegionTiling.join_nativeBranchPackets (H := H) (κ := κ) region arrays
    (fun i => input i ∪ path i) (fun i => (X i).output) hPair hOutside hPacket hPacketPair hLocal hZero hBulk

end ContinuousRectangleTilings
