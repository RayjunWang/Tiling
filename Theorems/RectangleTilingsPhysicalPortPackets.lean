import Theorems.RectangleTilingsConstructedContactFamily
import Theorems.RectangleTilingsTerminalDensePackets
import Theorems.RectangleTilingsSideContactStage

/-! Read off the local transfer packets from literal physical port boundaries. -/

set_option autoImplicit false
noncomputable section

namespace ContinuousRectangleTilings

open TypedParticle ParticleBoundaryStages SparseDetours OrientedCarrierTransfer RealizedParticleReplacement

/-- The local controller takes an offset-indexed packet. Retain the
height at each actual anchor of a whole carrier. -/
def fullPhysicalPortPacket (origin : Site 2) (a : ℕ) (sizes : Box 2)
    (height : Site 2 → ℕ) : Packet sizes where
  origin := origin
  occupied := Finset.univ
  height o := height (macroCellAnchor origin a o)

theorem fullPhysicalPortPacket_agrees (origin : Site 2) (a : ℕ) (ha : 0 < a)
    (sizes : Box 2) (height : Site 2 → ℕ) (S : Boundary a)
    (hA : S.anchors = (Boundary.macro origin a ha sizes 0).anchors)
    (hHeight : ∀ p ∈ S.anchors, S.height p = height p) :
    ((fullPhysicalPortPacket origin a sizes height).boundary a ha).Agrees S := by
  let packet := fullPhysicalPortPacket origin a sizes height
  let B := packet.boundary a ha
  have hAnchors : B.anchors = (Boundary.macro origin a ha sizes 0).anchors :=
    (macroSubset_univ_agrees_macro origin a ha sizes 0).1
  refine ⟨hAnchors.trans hA.symm, ?_⟩
  intro u hu
  have hUS : u ∈ S.anchors := (hAnchors.trans hA.symm) ▸ hu
  change u ∈ Finset.univ.map (macroAnchorEmbedding origin a ha sizes) at hu
  obtain ⟨o, _, rfl⟩ := Finset.mem_map.mp hu
  have hB : B.height (macroAnchorEmbedding origin a ha sizes o) = height (macroCellAnchor origin a o) := by
    change (Boundary.macroSubset origin a ha sizes Finset.univ packet.height).height
      (macroAnchorEmbedding origin a ha sizes o) = packet.height o
    exact Boundary.ofIndexed_height _ _ _ _ _ _
  exact hB.trans (hHeight _ hUS).symm

theorem fullPhysicalPortPacket_agrees_bottom (origin : Site 2) (a : ℕ) (ha : 0 < a)
    (sizes : Box 2) (height : ℕ) :
    ((fullPhysicalPortPacket origin a sizes (fun _ => height)).boundary a ha).Agrees
      (Boundary.macro origin a ha sizes height) :=
  fullPhysicalPortPacket_agrees origin a ha sizes _ _ rfl (fun _ _ => rfl)

theorem fullPhysicalPortPacket_agrees_side (origin : Site 2) (a : ℕ) (ha : 0 < a)
    (sizes : Box 2) (F : Finset (Site 2)) (front depth : ℕ) :
    ((fullPhysicalPortPacket origin a sizes
      (fun p => if (square a p).finsetCells ⊆ F then front + depth else front)).boundary a ha).Agrees
      (sidePortCarrierBoundary origin a ha sizes F front depth) :=
  fullPhysicalPortPacket_agrees origin a ha sizes _ _ rfl (fun _ _ => rfl)

theorem fullPhysicalPortPacket_eq_terminal (origin : Site 2) (a : ℕ) (ha : 0 < a)
    (sizes : Box 2) (F : Finset (Site 2)) (height depth : ℕ) :
    (fullPhysicalPortPacket origin a sizes
      (fun p => terminalMacroType F height depth (square a p))).boundary a ha =
    terminalDensePacket origin a ha sizes F height depth := rfl

end ContinuousRectangleTilings
