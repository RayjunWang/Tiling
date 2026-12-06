import Theorems.RectangleTilingsNativeProjectedReceiverPackets
import Theorems.RectangleTilingsWidenReceiverCount
import Theorems.RectangleTilingsStationaryAnnularOutlet

/-! Common receiving cells for native movers and raw stationary collars. -/
set_option autoImplicit false
set_option maxHeartbeats 4100000
noncomputable section

namespace ContinuousRectangleTilings

/-- One local exact positive receiver with a literal free near corner.
The axis and the required overlap can differ between local patches. -/
structure ProjectedReceiverSite (Q : Finset (Box 3)) (M a K gap height : ℕ)
    (R : HalfOpenLatticeBox 3) (omitted : Finset (Site 3)) where
  axis : Fin 3
  side : Bool
  corner : HalfOpenLatticeBox 3
  required : ℤ
  corner_width : ∀ j ≠ axis, corner.lower j = R.lower j ∧ required < corner.upper j - corner.lower j
  fill : ∀ receiver : HalfOpenLatticeBox 3,
    (∀ j ≠ axis,
      required < min (corner.upper j) (receiver.upper j) - max (corner.lower j) (receiver.lower j)) →
    ∃ X : ExteriorReceiver Q M a K gap R,
      X.axis = axis ∧ X.reflected = side ∧ X.height = height ∧
      (∀ j ≠ axis, receiver.lower j ≤ X.frame.frame.box.lower j ∧ X.frame.frame.box.upper j ≤ receiver.upper j) ∧
      FiniteRegionTiling Q ((R.finsetCells \ omitted) ∪ X.output)

namespace ProjectedReceiverSite

variable {Q : Finset (Box 3)} {M a K K' gap height : ℕ}
  {R : HalfOpenLatticeBox 3} {omitted : Finset (Site 3)}

/-- The literal local geometry does not change when its numerical packet
bound is widened to join other local branches. -/
def widenCount (S : ProjectedReceiverSite Q M a K gap height R omitted) (h : K ≤ K') :
    ProjectedReceiverSite Q M a K' gap height R omitted where
  axis := S.axis
  side := S.side
  corner := S.corner
  required := S.required
  corner_width := S.corner_width
  fill := by
    intro receiver hOverlap
    obtain ⟨X, hAxis, hSide, hHeight, hFrame, hPositive⟩ := S.fill receiver hOverlap
    exact ⟨X.widenCount h, hAxis, hSide, hHeight, hFrame, hPositive⟩

end ProjectedReceiverSite

/-- Choose real receiver cells simultaneously for arbitrary local outlet
axes. A raw stationary rod may use a completely different free face from
the neighbouring native F/G branch. There is no shared-corner assumption. -/
theorem exists_projectedReceiverPackets_from_sites
    {Q : Finset (Box 3)} {M a K gap height : ℕ}
    {κ ι ε : Type} [Fintype κ]
    (I : Finset ι) (T : Finset ε) (B : HalfOpenLatticeBox 3)
    (node : ι → HalfOpenLatticeBox 3) (outer tubeCore : ε → HalfOpenLatticeBox 3)
    (tubeAxis : ε → Fin 3) (tubeWidth : ε → ℤ) (levels : Fin 3 → Finset ℤ)
    (fat : ℤ) (nativeNode : κ → ι) (omitted : κ → Finset (Site 3))
    (S : ∀ i, ProjectedReceiverSite Q M a K gap height (node (nativeNode i)) (omitted i))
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
    (hDepth : (height : ℤ) ≤ fat) (hRequired : ∀ i, (S i).required < fat) :
    let R (i : κ) := node (nativeNode i)
    let background := B.finsetCells \ (I.biUnion (fun p => (node p).finsetCells) ∪
      T.biUnion fun e => (tubeCore e).finsetCells)
    (∀ i, if (S i).side then B.lower (S i).axis < (R i).lower (S i).axis
      else (R i).upper (S i).axis < B.upper (S i).axis) →
    (∀ i e, e ∈ T → enclosureFaceInnerCornerSite (R i) (S i).axis (S i).side ∉
      StraightCorridorShell.endSites (outer e) (tubeCore e) (tubeAxis e)) →
    ∃ (receiver : κ → HalfOpenLatticeBox 3) (X : ∀ i, ExteriorReceiver Q M a K gap (R i)),
      (∀ i, (receiver i).IsGridCell levels ∧ (receiver i).lower ∈ background) ∧
      (∀ i, FiniteRegionTiling Q (((R i).finsetCells \ omitted i) ∪ (X i).output)) ∧
      (∀ i, (receiver i).lower (X i).axis ≤ (X i).receivingBox.lower (X i).axis ∧
        (X i).receivingBox.upper (X i).axis ≤ (receiver i).upper (X i).axis) ∧
      (∀ i j, j ≠ (X i).axis → (receiver i).lower j ≤ (X i).frame.frame.box.lower j ∧
        (X i).frame.frame.box.upper j ≤ (receiver i).upper j) ∧
      (∀ i j, j ≠ (X i).axis → (R i).lower j ≤ (receiver i).lower j ∧ (receiver i).upper j ≤ (R i).upper j) ∧
      ∀ i, if (X i).reflected then (receiver i).upper (X i).axis = (R i).lower (X i).axis
        else (receiver i).lower (X i).axis = (R i).upper (X i).axis := by
  classical
  intro R background hFar hMouth
  choose receiver hGrid hLive hShared hNormal hCover hOverlap using fun i =>
    exists_nativeExteriorCornerReceiver I T B (S i).corner node outer tubeCore tubeAxis tubeWidth
      (nativeNode i) (hIndex i) (S i).axis (S i).side levels fat (S i).required height hB hNodes hCores hGap
      (hNest _ (hIndex i)) (hPos _ (hIndex i)) (hFar i) (fun p hp hn => hApart (hIndex i) hp hn.symm)
      hShell hWidth (fun e he => hOuter e he _ (hIndex i)) (hMouth i) hDepth (hRequired i) (S i).corner_width
  choose X hAxis hSide hHeight hFrame hPositive using fun i => (S i).fill (receiver i) (hOverlap i)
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
