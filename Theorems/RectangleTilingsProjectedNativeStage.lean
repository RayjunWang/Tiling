import Theorems.RectangleTilingsProjectedSpineScales
import Theorems.RectangleTilingsMixedProducerCollarPhases
import Theorems.RectangleTilingsLiteralPhaseNativeCapReadback
import Theorems.RectangleTilingsLiteralProducerCatalogue

/-! Read the selected native enclosures and their literal packet faces. -/

set_option autoImplicit false
set_option maxHeartbeats 9200000
noncomputable section

namespace ContinuousRectangleTilings

open TerminalEscapes SparseDetours

structure ProjectedNativeStage {κ : Type} (P : Finset (Box 3)) (M fine : ℕ+)
    (a packetCount packetGap collarHeight shortWidth rim : ℕ)
    (A : HalfOpenLatticeBox 3) (B : HalfOpenLatticeBox 2)
    (raw : κ → HalfOpenLatticeBox 3) (lo hi phase : ℤ) (grid : Site 3) (reach : ℤ) where
  E : κ → HalfOpenLatticeBox 3
  window : κ → HalfOpenLatticeBox 2
  outlet : ∀ i, ExteriorReceiver P M a packetCount packetGap (E i)
  nests : ∀ i, (raw i).IsNestedIn (E i) ∧ (E i).IsNestedIn A
  extent : ∀ i j, (raw i).lower j - (E i).lower j ≤ reach ∧ (E i).upper j - (raw i).upper j ≤ reach
  capped :
    ∀ i,
      (((E i).upper 0 ≤ A.lower 0 ∨ lo ≤ (E i).lower 0) ∨
        (E i).lower 0 ≤ A.lower 0 ∧ lo ≤ (E i).upper 0) ∧
      (((E i).upper 0 ≤ hi ∨ A.upper 0 ≤ (E i).lower 0) ∨
        (E i).lower 0 ≤ hi ∧ A.upper 0 ≤ (E i).upper 0)
  phases : ∀ i, max lo ((E i).lower 0) ≤ min hi ((E i).upper 0) ∧
    max lo ((E i).lower 0) ≡ phase [ZMOD (M : ℤ)] ∧ min hi ((E i).upper 0) ≡ phase [ZMOD (M : ℤ)]
  lateral : ∀ i (j : Fin 2),
    ((3 * (fine : ℕ) : ℕ) : ℤ) ≤ (E i).upper j.succ - (E i).lower j.succ ∧
    (((E i).lower j.succ = A.lower j.succ ∨ (rim : ℤ) ≤ (E i).lower j.succ - A.lower j.succ) ∧
      ((E i).upper j.succ = A.upper j.succ ∨ (rim : ℤ) ≤ A.upper j.succ - (E i).upper j.succ)) ∧
    (E i).lower j.succ ∈ wallTrimmedGridCuts (A.lower j.succ) (A.upper j.succ) (grid j.succ) fine ∧
    (E i).upper j.succ ∈ wallTrimmedGridCuts (A.lower j.succ) (A.upper j.succ) (grid j.succ) fine
  nonspanning : ∀ i, TwoNonspanningCoordinates (tailLatticeBox A) (tailLatticeBox (E i))
  frame : ∀ i, (window i).IsNestedIn B ∧ (window i).IsNestedIn (tailLatticeBox (E i)) ∧
    (∀ j, (window i).upper j - (window i).lower j = (shortWidth : ℤ)) ∧
    ∀ j : Fin 2, (window i).lower j ≤ (outlet i).frame.frame.box.lower j.succ ∧
      (outlet i).frame.frame.box.upper j.succ ≤ (window i).upper j
  receiver : ∀ i, (outlet i).axis = 0 ∧ (outlet i).height = collarHeight
  normalCollar : ∀ i,
    lo ≤ (outlet i).sourceCollarStart collarHeight ∧ (outlet i).sourceCollarStart collarHeight + (collarHeight : ℤ) ≤ hi ∧
    (outlet i).sourceCollarStart collarHeight ≡ phase [ZMOD (M : ℤ)] ∧
    (outlet i).sourceCollarStart collarHeight + (collarHeight : ℤ) ≡ phase [ZMOD (M : ℤ)]
  tile : ∀ i, FiniteRegionTiling P (((E i).finsetCells \ (raw i).finsetCells) ∪ (outlet i).output)

theorem TwoAxisCondition.exists_projectedNativeStages_three {P : Finset (Box 3)}
    (hP : TwoAxisCondition P) :
    ∃ D : ℕ, 0 < D ∧
    ∀ (M : ℕ+) (_hM : ∀ T ∈ P, ∀ j, (T j : ℕ) ∣ (M : ℕ)), D ≤ (M : ℕ) →
    ∃ minimum : ℕ, 0 < minimum ∧
    ∀ a : ℕ, minimum ≤ a → Nat.ModEq (M : ℕ) a 1 →
    ∀ physicalBound : ℕ, ∃ nativeK nativeFat nativeClear : ℕ, 0 < nativeFat ∧ 0 < nativeClear ∧
    ∀ (fine : ℕ+) (capK capFat gap rodBound capDepth N K rim collarHeight : ℕ),
      nativeClear ≤ gap → a * (M : ℕ) + gap ≤ collarHeight → (M : ℕ) ∣ collarHeight →
      2 * (fine : ℕ) ≤ rim →
    let scale := projectedSpineEarlyScales M fine a nativeK capK nativeFat capFat gap physicalBound rodBound capDepth N K
    let side := 2 * (a * (M : ℕ) + gap) + 2 * gap + nativeK * (a * (M : ℕ) + (M : ℕ) + gap)
    ∃ guard width height : ℤ, 0 < guard ∧ 0 < width ∧ 0 < height ∧
    ∀ {κ ι : Type} [Fintype κ] (A : HalfOpenLatticeBox 3) (B : HalfOpenLatticeBox 2)
      (raw : κ → HalfOpenLatticeBox 3) (J : Finset ι)
      (foreign : ι → HalfOpenLatticeBox 3) (normal : ι → Fin 3) (own : κ → ι)
      (lo hi phase : ℤ) (grid : Site 3),
    Fintype.card κ ≤ N → J.card ≤ K →
    (∀ j, width ≤ A.upper j - A.lower j) →
    (∀ i, (raw i).IsNestedIn A) →
    (∀ i j, (minimum : ℤ) ≤ (raw i).upper j - (raw i).lower j ∧
      (raw i).upper j - (raw i).lower j ≤ (physicalBound : ℤ)) →
    (∀ i j, ((raw i).lower j = A.lower j ∨ guard ≤ (raw i).lower j - A.lower j) ∧
      ((raw i).upper j = A.upper j ∨ guard ≤ A.upper j - (raw i).upper j)) →
    (∀ r ∈ J, ∀ j, j ≠ normal r → (foreign r).upper j - (foreign r).lower j ≤ (rodBound : ℤ)) →
    (∀ i r, r ∈ J → r ≠ own i → (raw i).SeparatedBy (foreign r) guard) →
    (Pairwise fun i j => (raw i).SeparatedBy (raw j) guard) →
    A.lower 0 ≤ lo → hi ≤ A.upper 0 → lo ≡ phase [ZMOD (M : ℤ)] → hi ≡ phase [ZMOD (M : ℤ)] →
    lo - A.lower 0 ≤ (capDepth : ℤ) → A.upper 0 - hi ≤ (capDepth : ℤ) → height ≤ hi - lo →
    (∀ j, B.lower j - A.lower j.succ ≤ ((2 * (fine : ℕ) : ℕ) : ℤ) ∧
      A.upper j.succ - B.upper j ≤ ((2 * (fine : ℕ) : ℕ) : ℤ)) →
    Nonempty (ProjectedNativeStage P M fine a nativeK gap collarHeight side rim A B raw lo hi phase grid scale.nativeReach) := by
  obtain ⟨D, hD, init⟩ := hP.exists_realizedNativePhaseOutlets_three
  refine ⟨D, hD, fun M hM hD => ?_⟩
  obtain ⟨minimum, hMinimum, init⟩ := init M hM hD
  refine ⟨minimum, hMinimum, fun a ha haM physicalBound => ?_⟩
  obtain ⟨nativeK, nativeFat, nativeClear, hFat, hClear, select⟩ := init a ha haM physicalBound
  refine ⟨nativeK, nativeFat, nativeClear, hFat, hClear, ?_⟩
  intro fine capK capFat gap rodBound capDepth N K rim collarHeight hGap hOut hOutPeriod hRim S side
  let s := S.firstMesh
  let width1 := wholeFingerWidth physicalBound s capDepth
  let exp : ℤ := 3 * (wholeFingerExpansion s capDepth : ℤ) +
    RodTerminalEscapes.radius N K s width1 s (3 * (s : ℕ) + 1) s
  have hExp : S.nativeReach = exp + ((S.nativePad + (fine : ℕ) : ℕ) : ℤ) := rfl
  obtain ⟨g, w, h, hg, hw, hh, geom⟩ :=
    exists_rawNativeCollectorGeometry s M S.firstPeriod physicalBound capDepth N K s (dvd_refl _)
  let guard := max g (S.nativeReach + (rim : ℤ))
  let width := max w (max ((physicalBound : ℤ) + 2 * exp + 1)
    ((physicalBound : ℤ) + 2 * S.nativeReach + 1))
  let height := max h ((width1 : ℤ) + 2 * (collarHeight : ℤ))
  refine ⟨guard, width, height, hg.trans_le (le_max_left _ _), hw.trans_le (le_max_left _ _),
    hh.trans_le (le_max_left _ _), ?_⟩
  intro κ ι _ A B raw J foreign normal own lo hi phase grid hN hK hWidth hRaw hRawWidth hWall hRod hForeign hPair
    hLo hHi hLoPh hHiPh hCapL hCapR hHeight hB
  have hG : g ≤ guard := le_max_left _ _
  have hW (i : κ) (j : Fin 3) : (raw i).lower j < (raw i).upper j := by
    have hp : (0 : ℤ) < minimum := Int.natCast_pos.mpr hMinimum
    have he := (hRawWidth i j).1
    omega
  obtain ⟨room, _, _, q, y, level, spineY, G, S₁, hY, _, _, _, _, _⟩ :=
    geom A raw J foreign normal own hN hK (fun j => (le_max_left _ _).trans (hWidth j))
      hRaw hW (fun i j => (hRawWidth i j).2)
      (fun i j => (hWall i j).1.imp_right (hG.trans ·))
      (fun i j => (hWall i j).2.imp_right (hG.trans ·))
      (fun r hr j hj => (hRod r hr j hj).trans (Int.ofNat_le.mpr S.firstRods))
      (fun i r hr hn => (hForeign i r hr hn).weaken_gap hG)
      (fun i j hij => (hPair hij).weaken_gap hG)
      lo hi phase hLo hHi hLoPh hHiPh hCapL hCapR ((le_max_left _ _).trans hHeight)
  let ref := fun i => inwardProducerOrientation hi ((room i).upper 0) collarHeight
  have hTilt : nativeClear ≤ (s : ℕ) := hGap.trans S.firstGap
  obtain ⟨E, window, X, hNest, hEnd, hGrow, hWide, hGrid, hFrame, hTile⟩ :=
    select gap collarHeight (2 * (fine : ℕ)) hGap hOut s S.firstFat hTilt S.firstDepth G S₁
      (by omega) le_rfl hY hRawWidth B grid fine S.nativePad rim ref fine.pos S.nativePadFine hRim
      S.nativePadFrame S.nativePadFat hB S.nativePadClearance
      (fun j _ => by
        have hw := (le_max_left ((physicalBound : ℤ) + 2 * exp + 1) _).trans
          ((le_max_right w _).trans (hWidth j))
        exact lt_of_lt_of_le (lt_add_one _) hw)
      (fun i j _ => by
        rw [← hExp]
        exact ⟨(hWall i j).1.imp_right ((le_max_right _ _).trans ·),
          (hWall i j).2.imp_right ((le_max_right _ _).trans ·)⟩)
  have hSize (i : κ) (j : Fin 2) :
      ((3 * (fine : ℕ) : ℕ) : ℤ) ≤ (E i).upper j.succ - (E i).lower j.succ := by
    have hh := hWide i j
    change ((side + 2 * (2 * (fine : ℕ)) : ℕ) : ℤ) ≤ _ at hh
    push_cast at hh ⊢
    have hs : (0 : ℤ) ≤ side := Int.natCast_nonneg _
    have hf : (0 : ℤ) ≤ (fine : ℤ) := Int.natCast_nonneg _
    omega
  have hNarrow (i : κ) (j : Fin 2) :
      (E i).upper j.succ - (E i).lower j.succ < A.upper j.succ - A.lower j.succ := by
    have he := hGrow i j.succ
    have hw := (le_max_right ((physicalBound : ℤ) + 2 * exp + 1) _).trans
      ((le_max_right w _).trans (hWidth j.succ))
    have hh := (hRawWidth i j.succ).2
    rw [← hExp] at he
    omega
  have hIn (i : κ) : TwoNonspanningCoordinates (tailLatticeBox A) (tailLatticeBox (E i)) := by
    refine ⟨0, 1, by decide, ?_, ?_⟩
    · have ht := hNarrow i 0
      change A.lower ((0 : Fin 2).succ) < (E i).lower ((0 : Fin 2).succ) ∨
        (E i).upper ((0 : Fin 2).succ) < A.upper ((0 : Fin 2).succ)
      omega
    · have ht := hNarrow i 1
      change A.lower ((1 : Fin 2).succ) < (E i).lower ((1 : Fin 2).succ) ∨
        (E i).upper ((1 : Fin 2).succ) < A.upper ((1 : Fin 2).succ)
      omega
  exact ⟨⟨E, window, X, hNest, hGrow,
    G.fullNative_capShape E hEnd,
    (fun i => by
      rw [(hEnd i).1, (hEnd i).2]
      exact ⟨by have hh := G.innerDepth i; omega, G.innerLower i, G.innerUpper i⟩),
    (fun i j => ⟨hSize i j, ⟨(hGrid i j).1, (hGrid i j).2.1⟩, (hGrid i j).2.2⟩),
    hIn, hFrame, (fun i => ⟨(hTile i).1, (hTile i).2.2.1⟩),
    (fun i => G.fullNative_outputCollar_readback collarHeight hOutPeriod
      ((le_max_right _ _).trans hHeight) i (E i) (hEnd i) (X i) (hTile i).2.1),
    (fun i => (hTile i).2.2.2)⟩⟩

end ContinuousRectangleTilings

