import Theorems.RectangleTilingsOneChargePathRouting
import Theorems.RectangleTilingsNetworkAnnularShell
import Theorems.RectangleTilingsAttachExteriorCharts

/-! Choose the actual face frames for a full-height chart. A lateral
inset of one frame depth protects every old terminal, without any
additional space depending on the number of cells. -/

set_option autoImplicit false
set_option maxHeartbeats 5400000
noncomputable section

namespace ContinuousRectangleTilings.ExteriorFatChart

variable {region : Finset (Site 3)} {mesh : ℤ} (A : ExteriorFatChart mesh region)

def faceGraph (hm : 0 < mesh) : SimpleGraph (Fin A.count) where
  Adj u v := FatRectangularFaceAdjacent mesh (A.cell u) (A.cell v)
  symm := fun _ _ h => fatRectangularFaceAdjacent_symm mesh h
  loopless := ⟨fun v h => by
    obtain ⟨j, hFace, _⟩ := h
    have hn := A.width v j
    rcases hFace with hl | hr <;> omega⟩

theorem faceGraph_preconnected (hm : 0 < mesh) : (A.faceGraph hm).Preconnected := by
  intro u v
  have hu : (A.faceGraph hm).Reachable A.root u :=
    (SimpleGraph.reachable_iff_reflTransGen _ _).mpr (A.connected u)
  have hv : (A.faceGraph hm).Reachable A.root v :=
    (SimpleGraph.reachable_iff_reflTransGen _ _).mpr (A.connected v)
  exact hu.symm.trans hv

theorem exists_fullHeightParking_frames (hm : 0 < mesh) (movie : Fin 3) (lo hi : ℤ)
    (hCommon : ∀ v, (A.cell v).lower movie = lo ∧ (A.cell v).upper movie = hi)
    (depth : ℕ) (hDepth : (depth : ℤ) ≤ mesh) :
    ∃ frame : ∀ u v, u < v → (A.faceGraph hm).Adj u v → OrientedFatFaceFrame A.cell depth u v,
      (∀ u v hu ha, (frame u v hu ha).frame.axis ≠ movie) ∧
      (∀ u v hu ha j, j ≠ (frame u v hu ha).frame.axis →
        mesh - 2 * (depth : ℤ) ≤
          (frame u v hu ha).frame.box.upper j - (frame u v hu ha).frame.box.lower j) ∧
      ∀ u v hu ha w (H : HalfOpenLatticeBox 3),
        H.IsNestedIn (A.cell w) →
        (∀ j ≠ movie, (A.cell w).lower j + (depth : ℤ) ≤ H.lower j ∧
          H.upper j + (depth : ℤ) ≤ (A.cell w).upper j) →
        Disjoint (frame u v hu ha).frame.box.finsetCells H.finsetCells := by
  classical
  have make (u v : Fin A.count) (ha : (A.faceGraph hm).Adj u v) :=
    exists_orientedFatFaceFrame_of_contact A.cell depth mesh ha
      (fun j => ⟨hDepth.trans (A.width u j), hDepth.trans (A.width v j)⟩)
  let frame (u v : Fin A.count) (_ : u < v) (ha : (A.faceGraph hm).Adj u v) :=
    Classical.choose (make u v ha)
  have hNormal (u v hu ha) : (frame u v hu ha).frame.axis ≠ movie := by
    intro he
    let W := (frame u v hu ha).frame
    have hb := W.lowerFace.trans W.upperFace.symm
    change W.axis = movie at he
    rw [he, (hCommon W.lowerCell).2, (hCommon W.upperCell).1] at hb
    have h := A.width W.lowerCell movie
    rw [(hCommon W.lowerCell).1, (hCommon W.lowerCell).2] at h
    omega
  refine ⟨frame, hNormal, fun u v _ ha j hj => Classical.choose_spec (make u v ha) j hj, ?_⟩
  intro u v hu ha w H hH hInset
  let W := (frame u v hu ha).frame
  have hAx : W.axis ≠ movie := hNormal u v hu ha
  apply Finset.disjoint_left.mpr
  intro p hp hOld
  have hCell := (W.box.mem_finsetCells_iff p).mp hp
  have hOldCell := ((A.cell w).mem_finsetCells_iff p).mp (hH.finsetCells_subset hOld)
  have hOwner : W.owner p = w := by
    by_contra hn
    exact Set.disjoint_left.mp (A.disjoint hn) (W.owner_mem hCell) hOldCell
  have hMargin := hInset W.axis hAx
  have hP := (H.mem_finsetCells_iff p).mp hOld W.axis
  by_cases hSide : p W.axis < W.level
  · have hHere := W.owner_normal_lower hCell hSide
    rw [hOwner] at hHere
    omega
  · have hHere := W.owner_normal_upper hCell hSide
    rw [hOwner] at hHere
    omega

end ContinuousRectangleTilings.ExteriorFatChart
