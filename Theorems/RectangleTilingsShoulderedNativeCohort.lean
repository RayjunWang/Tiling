import Theorems.RectangleTilingsWallProtectedHeterogeneousCap
import Theorems.RectangleTilingsShoulderProtectedStretch

/-! Solve one ordinary native cohort with a genuinely late shoulder about each exact array atom. -/
set_option autoImplicit false
set_option maxHeartbeats 21000000
set_option maxRecDepth 20000
noncomputable section

namespace ContinuousRectangleTilings

open EarlyWallReserve ProjectedArray
theorem exists_wallProtectedAuxiliaryCover_of_shoulderedNativeCohort_four {P : Finset (Box 4)} (movie : Fin 4)
    (M c d : ℕ+) (width : ℕ) (hWide : 0 < width) (hc : width ≤ c) (hd : width ≤ d)
    (hcd : Nat.Coprime c d) (hTilePeriod : ∀ R ∈ P, ∀ j, (R j : ℕ) ∣ (M : ℕ)) :
    ∃ D : ℕ, 0 < D ∧ ∀ (period : ℕ+)
      (_hPeriod : ∀ R ∈ auxiliaryBarPalette M c d, ∀ j, (R j : ℕ) ∣ (period : ℕ))
      (_hM : (M : ℕ) ∣ (period : ℕ)), D ≤ (period : ℕ) →
      ∀ reserve : ℕ, (period : ℤ) ∣ (reserve : ℤ) →
      ∃ minimum : ℕ, 0 < minimum ∧
      ∀ a : ℕ, minimum ≤ a → Nat.ModEq (period : ℕ) a 1 →
      ∃ K nativeFat nativeClear : ℕ, 0 < nativeFat ∧ 0 < nativeClear ∧
      ∀ N arrayCount nativeCount : ℕ, ∃ regularFat regularClear : ℕ,
        0 < regularFat ∧ 0 < regularClear ∧
      ∀ gap depth : ℕ, nativeClear ≤ gap → regularClear ≤ gap → a * period + gap ≤ depth →
      ∃ bound : ℕ,
      ∀ W : ℕ, (period : ℕ) ≤ W → (period : ℕ) ∣ W →
      ∀ (A : HalfOpenLatticeBox 3) {region : Finset (Site 3)}
        (G : ExteriorFatChart ((regularFat : ℤ) + 2 * (reserve : ℤ)) region)
        {κ : Type} [Fintype κ]
        (input path : κ → Finset (Site 3))
        (C : ∀ i, ExteriorFatChart ((nativeFat : ℤ) + 2 * (reserve : ℤ)) (path i))
        (first last : ∀ i, Fin (C i).count)
        (F : ∀ i, CohortInputBoxChart ((nativeFat : ℤ) + 2 * (reserve : ℤ)) (input i) ((C i).cell (first i)))
        (R S : κ → HalfOpenLatticeBox 3) (axis : κ → Fin 3) (side : κ → Bool)
        (mark : κ ⊕ Unit → Fin G.count)
        (front oldGap : ℕ)
        (X : PhysicalCohortArrayPattern P M movie (Finset.univ.biUnion input)
          (G.cell (mark (.inr ()))) a oldGap front arrayCount),
      (∀ j, A.lower j + 2 * (reserve : ℤ) < A.upper j) →
      Function.Injective mark → G.count ≤ N → Fintype.card κ ≤ nativeCount →
      (∀ i, (C i).count ≤ 7) → (∀ i, Disjoint (input i) (path i)) →
      (Pairwise fun i j => Disjoint (input i ∪ path i) (input j ∪ path j)) →
      (∀ i, input i ∪ path i ⊆ (R i).finsetCells) →
      (∀ i, Disjoint region (R i).finsetCells) → (∀ i j, (R i).lower j < (R i).upper j) →
      (∀ i, ((C i).cell (last i)).IsNestedIn (R i) ∧ (S i).IsNestedIn ((C i).cell (last i))) →
      (∀ i, if side i then (S i).lower (axis i) = (R i).lower (axis i)
        else (S i).upper (axis i) = (R i).upper (axis i)) →
      (∀ i, ((a * period + gap : ℕ) : ℤ) + 2 * (reserve : ℤ) ≤ (S i).upper (axis i) - (S i).lower (axis i)) →
      (∀ i j, j ≠ axis i → 2 * ((a * period + gap : ℕ) : ℤ) + 2 * (gap : ℤ) +
        ((K * (a * period + period + gap) : ℕ) : ℤ) + 2 * (reserve : ℤ) ≤ (S i).upper j - (S i).lower j) →
      (∀ i, let B := G.cell (mark (.inl i))
        (depth : ℤ) + 2 * (reserve : ℤ) ≤ B.upper (axis i) - B.lower (axis i)) →
      (∀ i, let B := G.cell (mark (.inl i))
        ∀ j ≠ axis i, B.lower j ≤ (S i).lower j ∧ (S i).upper j ≤ B.upper j) →
      (∀ i, let B := G.cell (mark (.inl i))
        ∀ j ≠ axis i, (R i).lower j ≤ B.lower j ∧ B.upper j ≤ (R i).upper j) →
      (∀ i, let B := G.cell (mark (.inl i))
        if side i then B.upper (axis i) = (R i).lower (axis i)
        else B.lower (axis i) = (R i).upper (axis i)) →
      (∀ v, EligibleBox A (G.cell v) reserve) →
      (∀ i v, EligibleBox A ((C i).cell v) reserve) →
      (∀ i v, EligibleBox A ((F i).box v) reserve) →
      (∀ i, EligibleBox A (R i) reserve ∧ EligibleBox A (S i) reserve) →
      let out := G.cell (mark (.inr ()))
      let branch := Finset.univ.biUnion (fun i => input i ∪ path i)
      let paddingGap := max oldGap (regularClear + 2 * reserve + 2 * (period : ℕ) + 1)
      let span := 2 * (a * (period : ℕ) + gap) + 2 * gap + K * (a * (period : ℕ) + period + gap)
      let floor := nativeFat + regularFat + depth + span + 10 * reserve + 3
      let keep := max floor (footprintPackingWidth (M : ℕ) a paddingGap arrayCount)
      let count := 2 * (N + 11 * nativeCount) + 2
      (∀ j, (capRoomTemplateWidth (period : ℕ) keep count (2 * arrayCount * (W - (period : ℕ))) : ℤ)
        ≤ out.upper j - out.lower j) →
      region ∪ branch ⊆ A.finsetCells →
      (∀ Y : PhysicalCohortArrayPattern P M movie (Finset.univ.biUnion input)
          out a paddingGap front arrayCount,
        finiteRegionCharge (auxiliaryBarPalette M c d) ((region \ Y.region) ∪ branch) = 0) →
      ∃ Y : PhysicalCohortArrayPattern P M movie (Finset.univ.biUnion input)
        out a paddingGap front arrayCount,
      let atom (p : Fin Y.count) := arrayFootprint movie (Y.array p) a
      let collars (p : Fin Y.count) := paletteHalo (atom p) W
      let holes := Finset.univ.biUnion fun p => (collars p).finsetCells
      ∃ H : AuxiliaryBasePrimitiveCover M width bound ((region \ holes) ∪ branch),
        (∀ p, (collars p).IsNestedIn out) ∧
        (Pairwise fun p q => Disjoint (collars p).finsetCells (collars q).finsetCells) ∧
        (∀ p, (H.box p).NormalWallMargins A (H.normal p) reserve ∧
          (H.box p).NormalContactWidth A (H.normal p) reserve) := by
  classical
  obtain ⟨D, hD, solve⟩ := exists_wallProtectedAuxiliaryCover_of_heterogeneousNativeCap M c d width hWide hc hd hcd
  refine ⟨D, hD, fun period hp hm hD' reserve hDiv => ?_⟩
  obtain ⟨minimum, hMin, solve⟩ := solve period hp hm hD' reserve hDiv
  refine ⟨minimum, hMin, fun a ha hMod => ?_⟩
  obtain ⟨K, nativeFat, nativeClear, hNFat, hNClear, solve⟩ := solve a ha hMod
  refine ⟨K, nativeFat, nativeClear, hNFat, hNClear, fun N arrayCount nativeCount => ?_⟩
  let arrayBound := a * (M : ℕ) + 2 * (period : ℕ)
  obtain ⟨regularFat, regularClear, hRFat, hRClear, solve⟩ := solve N arrayCount arrayBound nativeCount 1
  refine ⟨regularFat, regularClear, hRFat, hRClear, fun gap depth hGN hGR hDepth => ?_⟩
  obtain ⟨bound, solve⟩ := solve gap depth hGN hGR hDepth
  refine ⟨bound, ?_⟩
  intro W hW hWP A region G κ _ input path C first last F R S axis side mark front oldGap X
    hRoom hMark hN hNK hC hDis hPair hFit hOmit hPos hNest hFace hSDep hSPan hGDep hTangent hCover hShared
    hGCut hCCut hFCut hRSCut out branch paddingGap span floor keep count hRoomWide hActive hZero
  let native := nativeFat + 2 * reserve
  let regular := regularFat + 2 * reserve
  have hNative : (0 : ℤ) < (nativeFat : ℤ) + 2 * (reserve : ℤ) := by positivity
  have hRegular : (0 : ℤ) < (regularFat : ℤ) + 2 * (reserve : ℤ) := by positivity
  have hMinA : 0 < a := hMin.trans_le ha
  obtain ⟨L, hL, hG, hC', hF, hRS, _⟩ :=
    exists_heterogeneousCapCuts G C first F R S (fun _ : Unit => 0) (fun _ p => Fin.elim0 p)
      N 0 hN hC (fun _ => le_rfl)
  let levels (j : Fin 3) := insert (A.lower j) (insert (A.upper j) (L j))
  have hLevels (j : Fin 3) : (levels j).card ≤ count := by
    dsimp only [levels, count]
    have h := hL j
    rw [Nat.mul_zero, Nat.add_zero] at h
    exact (Finset.card_insert_le _ _).trans ((Nat.add_le_add_right (Finset.card_insert_le _ _) _).trans
      (by have hK := Nat.mul_le_mul_left 11 hNK; omega))
  have hLevel (j : Fin 3) : L j ⊆ levels j :=
    fun _ h => Finset.mem_insert_of_mem (Finset.mem_insert_of_mem h)
  have hB0 : UsesCuts levels A := fun j => ⟨Finset.mem_insert_self _ _,
    Finset.mem_insert_of_mem (Finset.mem_insert_self _ _)⟩
  have hChangeLevel {B : HalfOpenLatticeBox 3} (hB : UsesCuts L B) : UsesCuts levels B :=
    fun j => ⟨hLevel j (hB j).1, hLevel j (hB j).2⟩
  have hG0 (p : Fin G.count) := hChangeLevel (hG p)
  have hC0 (i : κ) (p : Fin (C i).count) := hChangeLevel (hC' i p)
  have hF0 (i : κ) (p : Fin (F i).count) := hChangeLevel (hF i p)
  have hR0 (i : κ) := hChangeLevel (hRS i).1
  have hS0 (i : κ) := hChangeLevel (hRS i).2
  have hSmallDefault : regularClear + 2 * reserve + 2 * (period : ℕ) + 1 ≤ paddingGap := le_max_right _ _
  have hDefault : (regularClear : ℤ) + 2 * (reserve : ℤ) + 2 * (period : ℤ) + 1 ≤ (paddingGap : ℤ) := by
    exact_mod_cast hSmallDefault
  have hGap : 2 * (period : ℕ) < paddingGap := by omega
  have hModM := hMod.of_dvd hm
  obtain ⟨lo, hi, E, f, Z, _, hMono, hPhase, hRecover, hEdge, hSelected, hShoulder⟩ :=
    X.exists_shoulderTemplate hTilePeriod hModM hMinA out levels count floor paddingGap W period
      hLevels hGap hW hWP hRoomWide
  let small (B : HalfOpenLatticeBox 3) := compressCutBox E B
  let compact := small (⟨lo, hi⟩ : HalfOpenLatticeBox 3)
  have hNewS {B : HalfOpenLatticeBox 3} (hB : UsesCuts levels B) :
      UsesCuts (fun j => insert (lo j) (insert (hi j) (levels j))) B :=
    fun j => ⟨Finset.mem_insert_of_mem (Finset.mem_insert_of_mem (hB j).1),
      Finset.mem_insert_of_mem (Finset.mem_insert_of_mem (hB j).2)⟩
  have hReadBox (B : HalfOpenLatticeBox 3) (hB : UsesCuts levels B) :
      stretchedLatticeBox f (small B) = B := by
    apply HalfOpenLatticeBox.ext <;> funext j
    · exact hRecover j _ (hB j).1
    · exact hRecover j _ (hB j).2
  have hOutRoom : (stretchedLatticeBox f compact).IsNestedIn out := by
    intro j
    change out.lower j ≤ f j (compact.lower j) ∧
      f j (compact.lower j) ≤ f j (compact.upper j) ∧ f j (compact.upper j) ≤ out.upper j
    rw [(hEdge j).1, (hEdge j).2]
    exact ⟨(hSelected j).1, (hSelected j).2.1.le, (hSelected j).2.2⟩
  have hPhaseM (j : Fin 3) (x : ℤ) : f j x ≡ x [ZMOD (M : ℤ)] :=
    (hPhase j x).of_dvd (Int.natCast_dvd_natCast.mpr hm)
  obtain ⟨Y, hYN, hYA⟩ := Z.exists_stretchedLiteralAtoms hModM f hMono hPhaseM hOutRoom
    (fun p j => (hShoulder p j).1)
  let atom (p : Fin Y.count) := arrayFootprint movie (Y.array p) a
  let collar (p : Fin Y.count) := paletteHalo (atom p) W
  let little (p : Fin Y.count) := arrayFootprint movie (Z.array (Fin.cast hYN p)) a
  let hole (p : Fin Y.count) := paletteHalo (little p) (period : ℕ)
  have hHole (p : Fin Y.count) : stretchedLatticeBox f (hole p) = collar p := by
    change stretchedLatticeBox f (hole p) = paletteHalo (atom p) W
    rw [show atom p = stretchedLatticeBox f (little p) from hYA p]
    change stretchedLatticeBox f (paletteHalo (little p) (period : ℕ)) =
      paletteHalo (stretchedLatticeBox f (little p)) W
    apply HalfOpenLatticeBox.ext <;> funext j
    · exact (hShoulder (Fin.cast hYN p) j).2.1
    · exact (hShoulder (Fin.cast hYN p) j).2.2
  have hLittle (p : Fin Y.count) (j : Fin 3) : (little p).lower j < (little p).upper j := by
    apply sub_pos.mp
    dsimp only [little]
    rw [arrayFootprint_width]
    exact Int.natCast_pos.mpr (Nat.mul_pos hMinA (deleteAxisBox movie (Z.array (Fin.cast hYN p)).tile.val j).pos)
  have hSmallSep (p q : Fin Y.count) (hne : p ≠ q) :
      (hole p).SeparatedBy (hole q) ((regularClear : ℤ) + 2 * (reserve : ℤ)) := by
    have ht : Fin.cast hYN p ≠ Fin.cast hYN q := fun he => hne (Fin.cast_injective _ he)
    obtain ⟨j, h | h⟩ := Z.separated (Fin.cast hYN p) (Fin.cast hYN q) ht
    · change (little p).upper j + (paddingGap : ℤ) ≤ (little q).lower j at h
      refine ⟨j, Or.inl ?_⟩
      change (little p).upper j + (period : ℤ) + ((regularClear : ℤ) + 2 * (reserve : ℤ)) ≤
        (little q).lower j - (period : ℤ)
      omega
    · change (little q).upper j + (paddingGap : ℤ) ≤ (little p).lower j at h
      refine ⟨j, Or.inr ?_⟩
      change (little q).upper j + (period : ℤ) + ((regularClear : ℤ) + 2 * (reserve : ℤ)) ≤
        (little p).lower j - (period : ℤ)
      omega
  have hSmallPair : Pairwise fun p q => Disjoint (hole p).finsetCells (hole q).finsetCells :=
    fun _ _ h => (hSmallSep _ _ h).disjoint_finsetCells (by positivity)
  have hBigPair : Pairwise fun p q => Disjoint (collar p).finsetCells (collar q).finsetCells := by
    intro p q hne
    rw [← hHole p, ← hHole q, ← stretchRegion_box f hMono, ← stretchRegion_box f hMono]
    exact wireGridLiftCells_disjoint f hMono (hSmallPair hne)
  have hSmallMargin (p : Fin Y.count) (j : Fin 3) :
      (regularClear : ℤ) + 2 * (reserve : ℤ) ≤ (hole p).lower j - compact.lower j ∧
      (regularClear : ℤ) + 2 * (reserve : ℤ) ≤ compact.upper j - (hole p).upper j := by
    have hz := Z.clearance (Fin.cast hYN p) j
    change compact.lower j + (paddingGap : ℤ) ≤ (little p).lower j ∧
      (little p).upper j + (paddingGap : ℤ) ≤ compact.upper j at hz
    change (regularClear : ℤ) + 2 * (reserve : ℤ) ≤
      (little p).lower j - (period : ℤ) - compact.lower j ∧
      (regularClear : ℤ) + 2 * (reserve : ℤ) ≤ compact.upper j - ((little p).upper j + (period : ℤ))
    have := Int.natCast_nonneg (period : ℕ)
    exact ⟨by omega, by omega⟩
  have hSmallNest : compact.IsNestedIn (small out) := by
    exact compressCutBox_nested E
      (fun j => ⟨Finset.mem_insert_self _ _, Finset.mem_insert_of_mem (Finset.mem_insert_self _ _)⟩)
      (hNewS (hG0 _)) (fun j => ⟨(hSelected j).1, (hSelected j).2.1.le, (hSelected j).2.2⟩)
  have hHoleO (p : Fin Y.count) (j : Fin 3) : (hole p).lower j < (hole p).upper j := by
    have hp := hLittle p j
    have hn := Int.natCast_nonneg (period : ℕ)
    change (little p).lower j - (period : ℤ) < (little p).upper j + (period : ℤ)
    omega
  have hHoleN (p : Fin Y.count) : (hole p).IsNestedIn compact := by
    intro j
    have hp := hSmallMargin p j
    have hn := hHoleO p j
    have hr := Int.natCast_nonneg reserve
    have hg := Int.natCast_nonneg regularClear
    exact ⟨by omega, hn.le, by omega⟩
  have hBigNest (p : Fin Y.count) : (collar p).IsNestedIn out := by
    rw [← hHole]
    exact fun j => ⟨(hOutRoom j).1.trans ((hMono j).monotone (hHoleN p j).1),
      (hMono j).monotone (hHoleN p j).2.1,
      ((hMono j).monotone (hHoleN p j).2.2).trans (hOutRoom j).2.2⟩
  have hBigHoleEq : stretchRegion f (Finset.univ.biUnion fun p => (hole p).finsetCells) =
      Finset.univ.biUnion (fun p => (collar p).finsetCells) := by
    rw [stretchRegion_biUnion]
    exact Finset.biUnion_congr rfl fun p _ => by rw [stretchRegion_box f hMono, hHole]
  let base := Finset.univ.biUnion fun v => (small (G.cell v)).finsetCells
  let inp (i : κ) := Finset.univ.biUnion fun v => (small ((F i).box v)).finsetCells
  let run (i : κ) := Finset.univ.biUnion fun v => (small ((C i).cell v)).finsetCells
  have hFloor (x : ℕ) (hx : x ≤ floor) : (x : ℤ) ≤ keep := Int.ofNat_le.mpr (hx.trans (le_max_left _ _))
  have hNKeep : (nativeFat : ℤ) + 2 * (reserve : ℤ) ≤ keep := by
    have h := hFloor native (by dsimp only [native, floor]; omega)
    simpa only [native, Nat.cast_add, Nat.cast_mul, Nat.cast_ofNat] using h
  have hRKeep : (regularFat : ℤ) + 2 * (reserve : ℤ) ≤ keep := by
    have h := hFloor regular (by dsimp only [regular, floor]; omega)
    simpa only [regular, Nat.cast_add, Nat.cast_mul, Nat.cast_ofNat] using h
  let G' : ExteriorFatChart ((regularFat : ℤ) + 2 * (reserve : ℤ)) base :=
    G.compressCuts E hRegular hRKeep (fun v => hNewS (hG0 v))
  let C' (i : κ) : ExteriorFatChart ((nativeFat : ℤ) + 2 * (reserve : ℤ)) (run i) :=
    (C i).compressCuts E hNative hNKeep (fun v => hNewS (hC0 i v))
  let F' (i : κ) : CohortInputBoxChart ((nativeFat : ℤ) + 2 * (reserve : ℤ)) (inp i) ((C' i).cell (first i)) :=
    (F i).compressCuts E hNative hNKeep (fun v => hNewS (hF0 i v)) (hNewS (hC0 i (first i)))
  have hRead {I : Type} [Fintype I] (B : I → HalfOpenLatticeBox 3) (hB : ∀ i, UsesCuts levels (B i)) :
      stretchRegion f (Finset.univ.biUnion fun i => (small (B i)).finsetCells) =
        Finset.univ.biUnion fun i => (B i).finsetCells := by
    rw [stretchRegion_biUnion]
    exact Finset.biUnion_congr rfl fun i _ => by rw [stretchRegion_box f hMono, hReadBox _ (hB i)]
  have hBase : stretchRegion f base = region := (hRead G.cell hG0).trans G.cover
  have hInp (i : κ) : stretchRegion f (inp i) = input i := (hRead (F i).box (hF0 i)).trans (F i).union_eq
  have hRun (i : κ) : stretchRegion f (run i) = path i := (hRead (C i).cell (hC0 i)).trans (C i).cover
  have hBranch (i : κ) : stretchRegion f (inp i ∪ run i) = input i ∪ path i := by rw [stretchRegion_union, hInp, hRun]
  have hR (i : κ) : stretchRegion f (small (R i)).finsetCells = (R i).finsetCells := by
    rw [stretchRegion_box f hMono, hReadBox _ (hR0 i)]
  have hNewDis (i : κ) : Disjoint (inp i) (run i) := by
    apply (stretchRegion_disjoint_iff f hMono _ _).mp
    rw [hInp, hRun]
    exact hDis i
  have hNewPair : Pairwise fun i j => Disjoint (inp i ∪ run i) (inp j ∪ run j) := by
    intro i j hn
    apply (stretchRegion_disjoint_iff f hMono _ _).mp
    rw [hBranch, hBranch]
    exact hPair hn
  have hNewFit (i : κ) : inp i ∪ run i ⊆ (small (R i)).finsetCells := by
    apply (stretchRegion_subset_iff f hMono _ _).mp
    rw [hBranch, hR]
    exact hFit i
  have hNewOmit (i : κ) : Disjoint base (small (R i)).finsetCells := by
    apply (stretchRegion_disjoint_iff f hMono _ _).mp
    rw [hBase, hR]
    exact hOmit i
  have hKeepRoom : (2 * (reserve : ℤ) + 1) ≤ keep := by
    have h := hFloor (2 * reserve + 1) (by dsimp only [floor]; omega)
    exact_mod_cast h
  have hDistance (j : Fin 3) (x y : ℤ) (hx : x ∈ levels j) (hy : y ∈ levels j) (w : ℤ)
      (hn : 0 ≤ w) (hkeep : w ≤ keep) (h : w ≤ y - x) :
      w ≤ (E j).compressed y - (E j).compressed x := by
    apply (le_min hkeep h).trans
    exact ((E j).distances x (Finset.mem_insert_of_mem (Finset.mem_insert_of_mem hx))
      y (Finset.mem_insert_of_mem (Finset.mem_insert_of_mem hy)) (by omega)).1
  have hSmallRoom (j : Fin 3) : (small A).lower j + 2 * (reserve : ℤ) < (small A).upper j := by
    have h := hDistance j _ _ (hB0 j).1 (hB0 j).2 (2 * (reserve : ℤ) + 1) (by positivity) hKeepRoom (by have := hRoom j; omega)
    change (small A).lower j + 2 * (reserve : ℤ) < (small A).upper j
    change 2 * (reserve : ℤ) + 1 ≤ (small A).upper j - (small A).lower j at h
    omega
  have hSmallEligible (B : HalfOpenLatticeBox 3) (hB : UsesCuts levels B) (hE : EligibleBox A B reserve) :
      EligibleBox (small A) (small B) reserve := by
    intro j
    have smallCut (x : ℤ) (hx : x ∈ levels j) (hCut : EligibleCut (A.lower j) (A.upper j) reserve x) :
        EligibleCut ((small A).lower j) ((small A).upper j) reserve ((E j).compressed x) := by
      rcases hCut with h | h | ⟨hl, hu⟩
      · exact Or.inl (congrArg (E j).compressed h)
      · exact Or.inr (Or.inl (congrArg (E j).compressed h))
      · have hK : (reserve : ℤ) + 1 ≤ keep := by
          have hn := Int.natCast_nonneg reserve
          omega
        have hl' := hDistance j _ _ (hB0 j).1 hx ((reserve : ℤ) + 1) (by positivity) hK (by omega)
        have hu' := hDistance j _ _ hx (hB0 j).2 ((reserve : ℤ) + 1) (by positivity) hK (by omega)
        apply Or.inr
        apply Or.inr
        change (E j).compressed (A.lower j) + (reserve : ℤ) < (E j).compressed x ∧
          (E j).compressed x < (E j).compressed (A.upper j) - (reserve : ℤ)
        exact ⟨by omega, by omega⟩
    exact ⟨smallCut _ (hB j).1 (hE j).1, smallCut _ (hB j).2 (hE j).2⟩
  have hWidth (B : HalfOpenLatticeBox 3) (hB : UsesCuts levels B) (j : Fin 3) (w : ℤ)
      (hn : 0 ≤ w) (hK : w ≤ keep) (hW : w ≤ B.upper j - B.lower j) :
      w ≤ (small B).upper j - (small B).lower j := hDistance j _ _ (hB j).1 (hB j).2 w hn hK hW
  have hCompLe (j : Fin 3) {x y : ℤ} (hx : x ∈ levels j) (hy : y ∈ levels j) (hle : x ≤ y) :
      (E j).compressed x ≤ (E j).compressed y :=
    ((E j).compressed_le_iff (Finset.mem_insert_of_mem (Finset.mem_insert_of_mem hx))
      (Finset.mem_insert_of_mem (Finset.mem_insert_of_mem hy))).mpr hle
  have hArrayMargin (p : Fin Y.count) (j : Fin 3) :
      (regularClear : ℤ) + 2 * (reserve : ℤ) ≤ (hole p).lower j - (small out).lower j ∧
      (regularClear : ℤ) + 2 * (reserve : ℤ) ≤ (small out).upper j - (hole p).upper j := by
    obtain ⟨hL, _, hU⟩ := hSmallNest j
    have h := hSmallMargin p j
    exact ⟨by omega, by omega⟩
  have hRoomIn (j : Fin 3) : (small A).lower j ≤ (small out).lower j ∧ (small out).upper j ≤ (small A).upper j := by
    have hOutPos (k : Fin 3) : out.lower k < out.upper k := sub_pos.mp (hRegular.trans_le (G.width (mark (.inr ())) k))
    have horig := HalfOpenLatticeBox.endpoint_bounds_of_finset_subset hOutPos
      ((G.cell_subset (mark (.inr ()))).trans (Finset.subset_union_left.trans hActive)) j
    exact ⟨hCompLe j (hB0 j).1 (hG0 _ j).1 horig.1, hCompLe j (hG0 _ j).2 (hB0 j).2 horig.2⟩
  have hOldInset (p : Fin Y.count) (j : Fin 3) :
      ((small A).lower j + (reserve : ℤ) < (hole p).lower j ∧ (hole p).lower j < (small A).upper j - (reserve : ℤ)) ∧
      ((small A).lower j + (reserve : ℤ) < (hole p).upper j ∧ (hole p).upper j < (small A).upper j - (reserve : ℤ)) := by
    have h := hArrayMargin p j
    have hA := hRoomIn j
    have hp := hHoleO p j
    have hr := Int.natCast_nonneg reserve
    have hg := Int.natCast_pos.mpr hRClear
    exact ⟨⟨by omega, by omega⟩, ⟨by omega, by omega⟩⟩
  have hSize (p : Fin Y.count) (j : Fin 3) :
      (minimum : ℤ) ≤ (hole p).upper j - (hole p).lower j ∧
        (hole p).upper j - (hole p).lower j ≤ (arrayBound : ℤ) := by
    let tile := (Z.array (Fin.cast hYN p)).tile
    let n := (tile.val (movie.succAbove j) : ℕ)
    have hn : 1 ≤ n := (tile.val (movie.succAbove j)).pos
    have hm' : n ≤ (M : ℕ) := Nat.le_of_dvd M.pos (hTilePeriod _ tile.property _)
    have hi := Int.ofNat_le.mpr ((ha.trans (Nat.le_mul_of_pos_right a hn)).trans (Nat.le_add_right (a * n) (2 * period)))
    have hB := Int.ofNat_le.mpr (Nat.add_le_add_right (Nat.mul_le_mul_left a hm') (2 * period))
    have eq := arrayFootprint_width movie (Z.array (Fin.cast hYN p)) a j
    change (little p).upper j - (little p).lower j = ((a * n : ℕ) : ℤ) at eq
    have hw : (hole p).upper j - (hole p).lower j = ((a * n + 2 * period : ℕ) : ℤ) := by
      change (little p).upper j + (period : ℤ) - ((little p).lower j - (period : ℤ)) = _
      push_cast
      omega
    rw [hw]
    exact ⟨hi, hB⟩
  let holes := Finset.univ.biUnion fun p => (hole p).finsetCells
  let actualHoles := Finset.univ.biUnion fun p => (collar p).finsetCells
  let smallActive := (base \ holes) ∪ Finset.univ.biUnion fun i => inp i ∪ run i
  let active := (region \ actualHoles) ∪ branch
  have hActiveEq : stretchRegion f smallActive = active := by
    change stretchRegion f ((base \ holes) ∪ Finset.univ.biUnion (fun i => inp i ∪ run i)) = _
    rw [stretchRegion_union, stretchRegion_sdiff f hMono, hBase, hBigHoleEq, stretchRegion_biUnion]
    exact congrArg (fun U => (region \ actualHoles) ∪ U)
      (Finset.biUnion_congr rfl fun i _ => hBranch i)
  have hActualSubset : active ⊆ A.finsetCells := (Finset.union_subset_union Finset.sdiff_subset Finset.Subset.rfl).trans hActive
  have hSmallSubset : smallActive ⊆ (small A).finsetCells := by
    apply (stretchRegion_subset_iff f hMono _ _).mp
    rw [hActiveEq, stretchRegion_box f hMono, hReadBox A hB0]
    exact hActualSubset
  have hAux := auxiliaryBarPalette_twoAxisCondition M c d hcd
  have hActualZero : finiteRegionCharge (auxiliaryBarPalette M c d) active = 0 := by
    have hDisRegion : Disjoint region branch := by
      apply Finset.disjoint_left.mpr
      intro x hx hy
      obtain ⟨i, _, hy⟩ := Finset.mem_biUnion.mp hy
      exact Finset.disjoint_left.mp (hOmit i) hx (hFit i hy)
    have hOrd (p : Fin Y.count) (j : Fin 3) : (atom p).lower j ≤ (atom p).upper j := by
      rw [show atom p = stretchedLatticeBox f (little p) from hYA p]
      exact (hMono j).monotone (hLittle p j).le
    have hCharge := finiteRegionCharge_sdiff_paletteHalos_eq_three hAux period hp Finset.univ region atom W hWP
      (fun p _ => hOrd p) (fun p _ => (hBigNest p).finsetCells_subset.trans (G.cell_subset _))
      (fun _ _ _ _ hn => hBigPair hn)
    change finiteRegionCharge (auxiliaryBarPalette M c d) ((region \ actualHoles) ∪ branch) = 0
    rw [finiteRegionCharge_union _ _ _ (hDisRegion.mono_left Finset.sdiff_subset), hCharge,
      ← finiteRegionCharge_union _ _ _ (hDisRegion.mono_left Finset.sdiff_subset)]
    exact hZero Y
  have hSmallZero : finiteRegionCharge (auxiliaryBarPalette M c d) smallActive = 0 := by
    rw [← hAux.finiteRegionCharge_stretchRegion_exact_three period hp f hMono hPhase, hActiveEq, hActualZero]
  have hDepthKeep : ((depth + 2 * reserve : ℕ) : ℤ) ≤ keep :=
    hFloor _ (by dsimp only [floor]; omega)
  have hSDepthKeep : ((a * period + gap + 2 * reserve : ℕ) : ℤ) ≤ keep :=
    (Int.ofNat_le.mpr (Nat.add_le_add_right hDepth _)).trans hDepthKeep
  have hSpanKeep : ((span + 2 * reserve : ℕ) : ℤ) ≤ keep :=
    hFloor _ (by dsimp only [floor]; omega)
  let solverActive := (base \ (Finset.univ : Finset Unit).biUnion
    (fun _ => Finset.univ.biUnion (fun p => (hole p).finsetCells))) ∪
      Finset.univ.biUnion (fun i => inp i ∪ run i)
  have hDomain : solverActive = smallActive := by simp only [solverActive, Finset.univ_unique, Finset.singleton_biUnion]; rfl
  have hSolverSub : solverActive ⊆ (small A).finsetCells := hDomain.symm ▸ hSmallSubset
  have hSolverZero : finiteRegionCharge (auxiliaryBarPalette M c d) solverActive = 0 := hDomain.symm ▸ hSmallZero
  have hSolverRead : stretchRegion f solverActive = active := hDomain.symm ▸ hActiveEq
  obtain ⟨K0, hKWall⟩ := solve (small A) G' inp run C' first last F' (small ∘ R) (small ∘ S)
    axis side mark (fun _ => Y.count) (fun _ => hole) hSmallRoom hMark hN hNK (by simp) hC hNewDis hNewPair
    hNewFit hNewOmit
    (by
      intro i j
      have h := hWidth _ (hR0 i) j 1 (by decide) (hFloor 1 (by dsimp only [floor]; omega)) (by have := hPos i j; omega)
      change (small (R i)).lower j < (small (R i)).upper j
      omega)
    (by
      intro i
      exact ⟨compressCutBox_nested E (hNewS (hC0 i (last i))) (hNewS (hR0 i)) (hNest i).1,
        compressCutBox_nested E (hNewS (hS0 i)) (hNewS (hC0 i (last i))) (hNest i).2⟩)
    (by
      intro i
      have h := hFace i
      cases hi : side i <;> simp only [hi, Bool.false_eq_true, if_false, if_true] at h ⊢
      all_goals exact congrArg (E (axis i)).compressed h)
    (by
      intro i
      have hk : ((a * period + gap : ℕ) : ℤ) + 2 * (reserve : ℤ) ≤ keep := by exact_mod_cast hSDepthKeep
      exact hWidth _ (hS0 i) _ _ (by positivity) hk (hSDep i))
    (by
      intro i j hj
      have hk : (span : ℤ) + 2 * (reserve : ℤ) ≤ keep := by exact_mod_cast hSpanKeep
      have h := hWidth (S i) (hS0 i) j ((span : ℤ) + 2 * (reserve : ℤ)) (by positivity) hk
      simpa only [span, Nat.cast_add, Nat.cast_mul, Nat.cast_ofNat] using h (by
        simpa only [span, Nat.cast_add, Nat.cast_mul, Nat.cast_ofNat] using hSPan i j hj))
    (by
      intro i
      have hk : (depth : ℤ) + 2 * (reserve : ℤ) ≤ keep := by exact_mod_cast hDepthKeep
      exact hWidth _ (hG0 _) _ _ (by positivity) hk (hGDep i))
    (by
      intro i B j hj
      exact ⟨hCompLe j (hG0 _ j).1 (hS0 _ j).1 (hTangent i j hj).1, hCompLe j (hS0 _ j).2 (hG0 _ j).2 (hTangent i j hj).2⟩)
    (by
      intro i B j hj
      exact ⟨hCompLe j (hR0 _ j).1 (hG0 _ j).1 (hCover i j hj).1, hCompLe j (hG0 _ j).2 (hR0 _ j).2 (hCover i j hj).2⟩)
    (by
      intro i
      have h := hShared i
      cases hi : side i <;> simp only [hi, Bool.false_eq_true, if_false, if_true] at h ⊢
      all_goals exact congrArg (E (axis i)).compressed h)
    (fun _ => Y.count_le) (fun _ => hSize)
    (fun _ => hArrayMargin) (fun _ _ _ => hSmallSep _ _) (fun v => hSmallEligible _ (hG0 v) (hGCut v))
    (fun i v => hSmallEligible _ (hC0 i v) (hCCut i v)) (fun i v => hSmallEligible _ (hF0 i v) (hFCut i v))
    (fun i => ⟨hSmallEligible _ (hR0 i) (hRSCut i).1, hSmallEligible _ (hS0 i) (hRSCut i).2⟩)
    (fun _ => hOldInset) hSolverSub hSolverZero
  obtain ⟨result, hResult⟩ := K0.exists_stretch_preservingNormalProtection hWide (small A) hSolverSub
      f hMono hPhaseM hKWall
  rw [hReadBox A hB0] at hResult
  exact ⟨Y, result.castRegion hSolverRead, hBigNest, hBigPair, hResult⟩

end ContinuousRectangleTilings
