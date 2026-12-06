import Theorems.RectangleTilingsAutomaticCohortCapCuts
import Theorems.RectangleTilingsRegularInnerLeadChart
import Theorems.RectangleTilingsNativePhysicalHoleClearance
import Theorems.RectangleTilingsLocalCohortOutlet

/-! The auxiliary cap on a literal cohort of incoming leads and array rooms. -/
set_option autoImplicit false
set_option maxHeartbeats 700000
set_option maxRecDepth 16000
noncomputable section

namespace ContinuousRectangleTilings

/-- Build the late connected chart from an actual regular network and
its incoming cores. The chosen receiver is the lead itself, and the
array cell is the actual core of its assigned room. The endpoint atlas
and the upper primitive bound are both constructed in this theorem. -/
theorem exists_uniformAuxiliaryCover_of_regularLeadCohort
    (M c d : ℕ+) (width : ℕ) (hc : width ≤ c) (hd : width ≤ d) (hcd : Nat.Coprime c d) :
    ∃ D : ℕ, 0 < D ∧ ∀ (period : ℕ+)
      (_hPeriod : ∀ R ∈ auxiliaryBarPalette M c d, ∀ j, (R j : ℕ) ∣ (period : ℕ))
      (_hM : (M : ℕ) ∣ (period : ℕ)), D ≤ (period : ℕ) →
      ∃ minimum : ℕ, 0 < minimum ∧
      ∀ a : ℕ, minimum ≤ a → Nat.ModEq (period : ℕ) a 1 →
      ∃ K nativeFat nativeClear : ℕ, 0 < nativeFat ∧ 0 < nativeClear ∧
      ∀ N arrayCount arrayBound nativeCount arrayGroups : ℕ, ∃ regularFat regularClear : ℕ,
        0 < regularFat ∧ 0 < regularClear ∧
      ∀ gap depth : ℕ, nativeClear ≤ gap → regularClear ≤ gap → a * period + gap ≤ depth →
      ∃ bound : ℕ,
      ∀ {κ τ V E : Type} [Fintype κ] [Fintype τ] [Fintype V] [Fintype E] {g : ℤ}
        (L : ProtectedNetworkLayout V E g) (root : V)
        (outer lead : κ → HalfOpenLatticeBox 3) (axis : κ → Fin 3)
        (side : κ → Bool) (into : κ → V) (arrayRoom : τ → V)
        (input path : κ → Finset (Site 3)) (C : ∀ i, ExteriorFatChart nativeFat (path i))
        (first last : ∀ i, Fin (C i).count)
        (_F : ∀ i, CohortInputBoxChart nativeFat (input i) ((C i).cell (first i)))
        (R S : κ → HalfOpenLatticeBox 3) (oldCount : τ → ℕ)
        (old : ∀ t, Fin (oldCount t) → HalfOpenLatticeBox 3),
      let region := L.innerNetwork ∪ Finset.univ.biUnion fun i => (lead i).finsetCells
      let arrays := Finset.univ.biUnion fun t => Finset.univ.biUnion fun p => (old t p).finsetCells
      let active := (region \ arrays) ∪ Finset.univ.biUnion (fun i => input i ∪ path i)
      (regularFat : ℤ) ≤ g → (∀ v, Relation.ReflTransGen L.roomAdjacent root v) →
      (∀ i, StraightCorridorShell (outer i) (lead i) (axis i) g) →
      (∀ i, CorridorRoomProfile (outer i) (lead i) (L.room (into i)) (L.roomCore (into i)) (axis i) (side i)) →
      (∀ i, annularArmIndex (axis i) (side i) ∈ L.arms (into i)) →
      (∀ i, Disjoint L.innerNetwork (lead i).finsetCells) →
      (Pairwise fun i j => Disjoint (lead i).finsetCells (lead j).finsetCells) →
      Function.Injective arrayRoom → 7 * Fintype.card V + Fintype.card E + Fintype.card κ ≤ N →
      Fintype.card κ ≤ nativeCount → Fintype.card τ ≤ arrayGroups →
      (∀ i, (C i).count ≤ 7) → (∀ i, Disjoint (input i) (path i)) →
      (Pairwise fun i j => Disjoint (input i ∪ path i) (input j ∪ path j)) →
      (∀ i, input i ∪ path i ⊆ (R i).finsetCells) →
      (∀ i, Disjoint region (R i).finsetCells) → (∀ i j, (R i).lower j < (R i).upper j) →
      (∀ i, ((C i).cell (last i)).IsNestedIn (R i) ∧ (S i).IsNestedIn ((C i).cell (last i))) →
      (∀ i, if side i then (S i).lower (axis i) = (R i).lower (axis i)
        else (S i).upper (axis i) = (R i).upper (axis i)) →
      (∀ i, ((a * period + gap : ℕ) : ℤ) ≤ (S i).upper (axis i) - (S i).lower (axis i)) →
      (∀ i j, j ≠ axis i → 2 * ((a * period + gap : ℕ) : ℤ) + 2 * (gap : ℤ) +
        ((K * (a * period + period + gap) : ℕ) : ℤ) ≤ (S i).upper j - (S i).lower j) →
      (∀ i, (depth : ℤ) ≤ (lead i).upper (axis i) - (lead i).lower (axis i)) →
      (∀ i j, j ≠ axis i → (lead i).lower j ≤ (S i).lower j ∧ (S i).upper j ≤ (lead i).upper j) →
      (∀ i j, j ≠ axis i → (R i).lower j ≤ (lead i).lower j ∧ (lead i).upper j ≤ (R i).upper j) →
      (∀ i, if side i then (lead i).upper (axis i) = (R i).lower (axis i)
        else (lead i).lower (axis i) = (R i).upper (axis i)) →
      (∀ t, oldCount t ≤ arrayCount) →
      (∀ t p j, (minimum : ℤ) ≤ (old t p).upper j - (old t p).lower j ∧
        (old t p).upper j - (old t p).lower j ≤ (arrayBound : ℤ)) →
      (∀ t p j, (regularClear : ℤ) ≤ (old t p).lower j - (L.roomCore (arrayRoom t)).lower j ∧
        (regularClear : ℤ) ≤ (L.roomCore (arrayRoom t)).upper j - (old t p).upper j) →
      (∀ t, Pairwise fun p q => (old t p).SeparatedBy (old t q) (regularClear : ℤ)) →
      finiteRegionCharge (auxiliaryBarPalette M c d) active = 0 →
      Nonempty (AuxiliaryBasePrimitiveCover M width bound active) := by
  classical
  obtain ⟨D, hD, solve⟩ := exists_uniformAuxiliaryCover_of_heterogeneousNativeCap M c d width hc hd hcd
  refine ⟨D, hD, fun period hp hm hdp => ?_⟩
  obtain ⟨minimum, hMin, solve⟩ := solve period hp hm hdp
  refine ⟨minimum, hMin, fun a ha hMod => ?_⟩
  obtain ⟨K, nativeFat, nativeClear, hNFat, hNClear, solve⟩ := solve a ha hMod
  refine ⟨K, nativeFat, nativeClear, hNFat, hNClear, fun N arrayCount arrayBound nativeCount arrayGroups => ?_⟩
  obtain ⟨regularFat, regularClear, hRFat, hRClear, solve⟩ := solve N arrayCount arrayBound
  refine ⟨regularFat, regularClear, hRFat, hRClear, ?_⟩
  intro gap depth hGN hGR hDepth
  let cutCount := 2 * (N + 11 * nativeCount + arrayGroups * arrayCount)
  obtain ⟨bound, solve⟩ := solve gap depth hGN hGR hDepth cutCount
  refine ⟨bound, ?_⟩
  intro κ τ V E _ _ _ _ g L root outer lead axis side into arrayRoom input path C first last F R S oldCount old
    region arrays active hFat hConn hShell hProfile hArm hOutside hPair hRoom hCount hNative hGroups
    hC hDis hBPair hFit hOmit hPos hNest hFace hSD hSW hLD hLT hRC hShared hOld hSize hRoomGap hSep hZero
  have hg := (Int.natCast_pos.mpr hRFat).trans_le hFat
  obtain ⟨A, hAN, hCell, hLead⟩ := L.exists_innerLeadChart hg root hConn outer lead axis side into
    hShell hProfile hArm hOutside hPair
  let B := A.weakenFat hFat
  let box : κ ⊕ τ → HalfOpenLatticeBox 3 := Sum.elim lead (L.roomCore ∘ arrayRoom)
  have hBox : ∀ t, ∃ p, B.cell p = box t := by
    rintro (i | t)
    · exact hLead i
    · exact hCell (L.roomCoreSlot (arrayRoom t))
  choose mark hMark using hBox
  have hRoomIn (t : τ) : (L.roomCore (arrayRoom t)).finsetCells ⊆ L.innerNetwork := by
    rw [L.innerNetwork_eq_biUnion]
    exact fun x hx => Finset.mem_biUnion.mpr ⟨L.roomCoreSlot (arrayRoom t), Finset.mem_univ _, hx⟩
  have hBoxes : Pairwise fun i j => Disjoint (box i).finsetCells (box j).finsetCells := by
    rintro (i | i) (j | j) hn
    · exact hPair (fun h => hn (congrArg Sum.inl h))
    · exact (hOutside i).symm.mono_right (hRoomIn j)
    · exact (hOutside j).mono_left (hRoomIn i)
    · let u := L.roomCoreSlot (arrayRoom i)
      let v := L.roomCoreSlot (arrayRoom j)
      have hne : u ≠ v := by
        intro he
        have hFirst : (Sum.inl (arrayRoom i) : V ⊕ E) = Sum.inl (arrayRoom j) :=
          congrArg (fun s : L.InnerSlot => s.1) he
        exact hn (congrArg Sum.inr (hRoom (Sum.inl.inj hFirst)))
      change Disjoint (L.innerBox u).finsetCells (L.innerBox v).finsetCells
      exact @ProtectedNetworkLayout.innerBox_pairwiseDisjoint V E g L hg u v hne
  have hMarkIn := B.mark_injective_of_disjoint_cells (Int.natCast_pos.mpr hRFat) box mark hMark hBoxes
  have hBN : B.count ≤ N := hAN.trans hCount
  obtain ⟨levels, hLevels, hBCuts, hCCuts, hFCuts, hRSCuts, hOCuts⟩ :=
    exists_heterogeneousCapCuts B C first F R S oldCount old N arrayCount hBN hC hOld
  have hBound j : (levels j).card ≤ cutCount :=
    (hLevels j).trans (Nat.mul_le_mul_left _ (Nat.add_le_add
      (Nat.add_le_add_left (Nat.mul_le_mul_left _ hNative) N) (Nat.mul_le_mul_right _ hGroups)))
  refine solve B input path C first last F R S axis side mark oldCount old hMarkIn hBN hC hDis hBPair
    hFit hOmit hPos hNest hFace hSD hSW ?_ ?_ ?_ ?_ hOld ?_ hSize ?_ hSep
    levels hBound hBCuts hCCuts hFCuts hRSCuts hOCuts hZero
  · intro i
    simpa only [hMark (.inl i)] using hLD i
  · intro i
    simpa only [hMark (.inl i)] using hLT i
  · intro i
    simpa only [hMark (.inl i)] using hRC i
  · intro i
    simpa only [hMark (.inl i)] using hShared i
  · intro t p
    rw [hMark (.inr t)]
    change (old t p).IsNestedIn (L.roomCore (arrayRoom t))
    intro j
    have h := hRoomGap t p j
    have hw := (hSize t p j).1
    have hp : (0 : ℤ) ≤ minimum := by positivity
    have hq : (0 : ℤ) ≤ regularClear := by positivity
    exact ⟨by omega, by omega, by omega⟩
  · intro t p j
    rw [hMark (.inr t)]
    exact ⟨Or.inr (hRoomGap t p j).1, Or.inr (hRoomGap t p j).2⟩

end ContinuousRectangleTilings
