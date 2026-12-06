import Theorems.RectangleTilingsWallPhaseAtlas

/-! The exterior chart requires separation of actual endpoints. -/
set_option autoImplicit false

namespace ContinuousRectangleTilings.ProjectedRodExterior

def EndpointGaps {ι : Type} (I : Finset ι) (B : HalfOpenLatticeBox 3)
    (box : ι → HalfOpenLatticeBox 3) (fat : ℕ) : Prop :=
  ∀ j x y, x ∈ endpointLevels I B box j → y ∈ endpointLevels I B box j →
    x < y → (fat : ℤ) ≤ y - x

theorem EndpointGaps.weaken {ι : Type} {I : Finset ι} {B : HalfOpenLatticeBox 3}
    {box : ι → HalfOpenLatticeBox 3} {fat width : ℕ}
    (h : EndpointGaps I B box fat) (hWidth : width ≤ fat) :
    EndpointGaps I B box width :=
  fun j x y hx hy hxy => (Int.ofNat_le.mpr hWidth).trans (h j x y hx hy hxy)

theorem EndpointGaps.of_allowed {ι : Type} (I : Finset ι) (B : HalfOpenLatticeBox 3)
    (box : ι → HalfOpenLatticeBox 3) (fat : ℕ) (allowed : Fin 3 → ℤ → Prop)
    (hWall : ∀ j, allowed j (B.lower j) ∧ allowed j (B.upper j))
    (hBox : ∀ p ∈ I, ∀ j, allowed j ((box p).lower j) ∧ allowed j ((box p).upper j))
    (hGap : ∀ j x y, allowed j x → allowed j y → x < y → (fat : ℤ) ≤ y - x) :
    EndpointGaps I B box fat := by
  classical
  have hAt (j : Fin 3) (z : ℤ) (hz : z ∈ endpointLevels I B box j) : allowed j z := by
    simp only [endpointLevels, Finset.mem_insert, Finset.mem_union, Finset.mem_image] at hz
    rcases hz with rfl | rfl | ⟨p, hp, rfl⟩ | ⟨p, hp, rfl⟩
    · exact (hWall j).1
    · exact (hWall j).2
    · exact (hBox p hp j).1
    · exact (hBox p hp j).2
  exact fun j x y hx hy hxy => hGap j x y (hAt j x hx) (hAt j y hy) hxy

theorem EndpointGaps.of_coarse {ι : Type} (I : Finset ι) (B : HalfOpenLatticeBox 3)
    (box : ι → HalfOpenLatticeBox 3) (phase : Site 3) (period fat : ℕ)
    (hFat : fat ≤ period) (hW : ∀ j, (fat : ℤ) ≤ B.upper j - B.lower j)
    (hBox : ∀ p ∈ I, ∀ j, IsCoarseAtlasCut B phase period fat j ((box p).lower j) ∧
      IsCoarseAtlasCut B phase period fat j ((box p).upper j)) :
    EndpointGaps I B box fat :=
  EndpointGaps.of_allowed I B box fat (IsCoarseAtlasCut B phase period fat)
    (fun _ => ⟨Or.inl rfl, Or.inr (Or.inl rfl)⟩) hBox fun j =>
      coarseAtlasCut_gap B phase period fat j hFat (hW j)

theorem _root_.ContinuousRectangleTilings.WallPhaseAtlas.endpoint_gaps
    {ι : Type} {B : HalfOpenLatticeBox 3} {grid : Site 3} {mesh period fat reach : ℕ}
    (A : WallPhaseAtlas B grid mesh period fat reach) (I : Finset ι) (box : ι → HalfOpenLatticeBox 3)
    (hFat : fat ≤ mesh)
    (hBox : ∀ p ∈ I, ∀ j, A.Cut j ((box p).lower j) ∧ A.Cut j ((box p).upper j)) :
    EndpointGaps I B box fat :=
  EndpointGaps.of_allowed I B box fat A.Cut
    (fun _ => ⟨Or.inl (Or.inl rfl), Or.inl (Or.inr (Or.inl rfl))⟩) hBox (A.cut_gap hFat)

end ContinuousRectangleTilings.ProjectedRodExterior
