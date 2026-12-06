import Theorems.RectangleTilingsNativeCornerReceiverSelection
import Theorems.RectangleTilingsCompiledWideNativeReceiver

/-! Select all native receiver packets on the actual common endpoint grid. -/
set_option autoImplicit false
set_option maxHeartbeats 3300000
noncomputable section

namespace ContinuousRectangleTilings

/-- Assemble the regular receiving packets pointwise on the literal
common endpoint grid. The early local construction is applied only
after the true receiving cell and overlap have been established. -/
theorem exists_nativeProjectedReceiverPackets
    {Q : Finset (Box 3)} {M a K gap height : ℕ}
    {κ ι ε : Type} [Fintype κ]
    (I : Finset ι) (T : Finset ε) (B : HalfOpenLatticeBox 3)
    (node : ι → HalfOpenLatticeBox 3) (outer tubeCore : ε → HalfOpenLatticeBox 3)
    (tubeAxis : ε → Fin 3) (tubeWidth : ε → ℤ) (levels : Fin 3 → Finset ℤ)
    (fat required : ℤ) (nativeNode : κ → ι) (side : κ → Bool)
    (window : κ → HalfOpenLatticeBox 3) (core : κ → Finset (Site 3))
    (hIndex : ∀ i, nativeNode i ∈ I)
    (hB : ∀ j, B.lower j ∈ levels j ∧ B.upper j ∈ levels j)
    (hNodes : ∀ p ∈ I, ∀ j, (node p).lower j ∈ levels j ∧ (node p).upper j ∈ levels j)
    (hCores : ∀ e ∈ T, ∀ j, (tubeCore e).lower j ∈ levels j ∧ (tubeCore e).upper j ∈ levels j)
    (hGap : ∀ j x y, x ∈ levels j → y ∈ levels j → x < y → fat ≤ y - x)
    (hNest : ∀ p ∈ I, (node p).IsNestedIn B) (hPos : ∀ p ∈ I, ∀ j, (node p).lower j < (node p).upper j)
    (hApart : (I : Set ι).Pairwise fun p q => (node p).SeparatedBy (node q) 1)
    (hShell : ∀ e ∈ T, StraightCorridorShell (outer e) (tubeCore e) (tubeAxis e) (tubeWidth e))
    (hWidth : ∀ e ∈ T, 0 < tubeWidth e)
    (hOuter : ∀ e ∈ T, ∀ p ∈ I, Disjoint (outer e).cells (node p).cells)
    (hDepth : (height : ℤ) ≤ fat) (hRequired : required < fat) :
    let R (i : κ) := node (nativeNode i)
    let background := B.finsetCells \ (I.biUnion (fun p => (node p).finsetCells) ∪ T.biUnion fun e => (tubeCore e).finsetCells)
    (∀ i, if side i then B.lower 2 < (R i).lower 2 else (R i).upper 2 < B.upper 2) →
    (∀ i e, e ∈ T → enclosureFaceInnerCornerSite (R i) 2 (side i) ∉
      StraightCorridorShell.endSites (outer e) (tubeCore e) (tubeAxis e)) →
    (∀ i j, j ≠ (2 : Fin 3) → (window i).lower j = (R i).lower j ∧ required < (window i).upper j - (window i).lower j) →
    (∀ i (receiver : HalfOpenLatticeBox 3), (∀ j ≠ (2 : Fin 3),
      required < min ((window i).upper j) (receiver.upper j) - max ((window i).lower j) (receiver.lower j)) →
      ∃ X : ExteriorReceiver Q M a K gap (R i), X.axis = 2 ∧ X.reflected = side i ∧ X.height = height ∧
        (∀ j ≠ (2 : Fin 3), receiver.lower j ≤ X.frame.frame.box.lower j ∧ X.frame.frame.box.upper j ≤ receiver.upper j) ∧
        FiniteRegionTiling Q (((R i).finsetCells \ core i) ∪ X.output)) →
    ∃ (receiver : κ → HalfOpenLatticeBox 3) (X : ∀ i, ExteriorReceiver Q M a K gap (R i)),
      (∀ i, (receiver i).IsGridCell levels ∧ (receiver i).lower ∈ background) ∧
      (∀ i, FiniteRegionTiling Q (((R i).finsetCells \ core i) ∪ (X i).output)) ∧
      (∀ i, (receiver i).lower (X i).axis ≤ (X i).receivingBox.lower (X i).axis ∧
        (X i).receivingBox.upper (X i).axis ≤ (receiver i).upper (X i).axis) ∧
      (∀ i j, j ≠ (X i).axis → (receiver i).lower j ≤ (X i).frame.frame.box.lower j ∧
        (X i).frame.frame.box.upper j ≤ (receiver i).upper j) ∧
      (∀ i j, j ≠ (X i).axis → (R i).lower j ≤ (receiver i).lower j ∧ (receiver i).upper j ≤ (R i).upper j) ∧
      ∀ i, if (X i).reflected then (receiver i).upper (X i).axis = (R i).lower (X i).axis
        else (receiver i).lower (X i).axis = (R i).upper (X i).axis := by
  classical
  intro R background hFar hMouth hFree hSolve
  choose receiver hGrid hLive hShared hNormal hCover hOverlap using fun i =>
    exists_nativeExteriorCornerReceiver I T B (window i) node outer tubeCore tubeAxis tubeWidth
      (nativeNode i) (hIndex i) 2 (side i) levels fat required height hB hNodes hCores hGap
      (hNest _ (hIndex i)) (hPos _ (hIndex i)) (hFar i) (fun p hp hp' => hApart (hIndex i) hp hp'.symm)
      hShell hWidth (fun e he => hOuter e he _ (hIndex i)) (hMouth i) hDepth hRequired (hFree i)
  choose X hAxis hSide hHeight hFrame hPositive using fun i => hSolve i (receiver i) (hOverlap i)
  refine ⟨receiver, X, fun i => ⟨hGrid i, hLive i⟩, hPositive, ?_, ?_, ?_, ?_⟩
  · intro i
    simpa only [ExteriorReceiver.receivingBox, hAxis i, hSide i, hHeight i] using hNormal i
  · intro i j hj
    exact hFrame i j (by simpa only [hAxis i] using hj)
  · intro i j hj
    have h := hCover i j (by simpa only [hAxis i] using hj)
    exact ⟨h.1.le, h.2⟩
  · intro i
    simpa only [hAxis i, hSide i] using hShared i

end ContinuousRectangleTilings
