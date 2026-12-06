import Theorems.RectangleTilingsAtlasEndpointGaps

/-! Keep the ordinary coarse grid and admit compatible physical wall insets. -/
set_option autoImplicit false
noncomputable section

namespace ContinuousRectangleTilings

structure CommonAtlasCuts (B : HalfOpenLatticeBox 3) (phase : Site 3) (mesh fat : ℕ) where
  allowed : Fin 3 → ℤ → Prop
  regular : ∀ j x, IsCoarseAtlasCut B phase mesh fat j x → allowed j x
  gap : ∀ j x y, allowed j x → allowed j y → x < y → (fat : ℤ) ≤ y - x

namespace CommonAtlasCuts

def regularGrid (B : HalfOpenLatticeBox 3) (phase : Site 3) (mesh fat : ℕ)
    (hFat : fat ≤ mesh) (hWidth : ∀ j, (fat : ℤ) ≤ B.upper j - B.lower j) :
    CommonAtlasCuts B phase mesh fat :=
  ⟨IsCoarseAtlasCut B phase mesh fat,
    fun _ _ h => h, fun j => coarseAtlasCut_gap B phase mesh fat j hFat (hWidth j)⟩

def withWallPhases {B : HalfOpenLatticeBox 3} {phase : Site 3} {period mesh fat reach : ℕ}
    (A : WallPhaseAtlas B phase mesh period fat reach) (hFat : fat ≤ mesh) :
    CommonAtlasCuts B phase mesh fat :=
  ⟨A.Cut, fun _ _ => Or.inl, A.cut_gap hFat⟩

theorem endpoint_gaps {ι : Type} {B : HalfOpenLatticeBox 3} {phase : Site 3} {mesh fat : ℕ}
    (A : CommonAtlasCuts B phase mesh fat) (I : Finset ι) (box : ι → HalfOpenLatticeBox 3)
    (hBox : ∀ p ∈ I, ∀ j, A.allowed j ((box p).lower j) ∧ A.allowed j ((box p).upper j)) :
    ProjectedRodExterior.EndpointGaps I B box fat :=
  ProjectedRodExterior.EndpointGaps.of_allowed I B box fat A.allowed
    (fun j => ⟨A.regular j _ (Or.inl rfl), A.regular j _ (Or.inr (Or.inl rfl))⟩)
    hBox A.gap

end CommonAtlasCuts

/-- A choice of common gapped cuts certifies all stationary boxes. All
native rooms and regular leads may continue using their old coarse cuts. -/
def StationaryAtlasCuts {ι : Type} (B : HalfOpenLatticeBox 3) (phase : Site 3) (mesh fat : ℕ)
    (stationary : ι → HalfOpenLatticeBox 3) : Prop :=
  ∃ A : CommonAtlasCuts B phase mesh fat, ∀ p j,
    A.allowed j ((stationary p).lower j) ∧ A.allowed j ((stationary p).upper j)

theorem StationaryAtlasCuts.of_regular {ι : Type} {B : HalfOpenLatticeBox 3} {phase : Site 3} {mesh fat : ℕ}
    {stationary : ι → HalfOpenLatticeBox 3}
    (hFat : fat ≤ mesh) (hWidth : ∀ j, (fat : ℤ) ≤ B.upper j - B.lower j)
    (h : ∀ p j, IsCoarseAtlasCut B phase mesh fat j ((stationary p).lower j) ∧
      IsCoarseAtlasCut B phase mesh fat j ((stationary p).upper j)) :
    StationaryAtlasCuts B phase mesh fat stationary :=
  ⟨CommonAtlasCuts.regularGrid B phase mesh fat hFat hWidth, h⟩

theorem StationaryAtlasCuts.of_wall_phases {ι : Type} {B : HalfOpenLatticeBox 3} {phase : Site 3}
    {mesh period fat reach : ℕ} {stationary : ι → HalfOpenLatticeBox 3}
    (A : WallPhaseAtlas B phase mesh period fat reach) (hFat : fat ≤ mesh)
    (h : ∀ p j, A.Cut j ((stationary p).lower j) ∧ A.Cut j ((stationary p).upper j)) :
    StationaryAtlasCuts B phase mesh fat stationary :=
  ⟨CommonAtlasCuts.withWallPhases A hFat, h⟩

end ContinuousRectangleTilings
