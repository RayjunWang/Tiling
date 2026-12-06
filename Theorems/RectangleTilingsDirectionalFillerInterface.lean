import Theorems.RectangleTilingsTaggedCatalogueCurrent
import Theorems.RectangleTilingsPuncturedBackground

/-!
# Exact directional four-dimensional filler and global assembly interface

This is the restricted statement in the archived directional-filler note.
The designated run class is retained even when its normal interval is
bounded. The local minimum precedes hole count and bounded side catalogue;
separation and ambient threshold may depend on those finite bounds.
-/

set_option autoImplicit false
noncomputable section

namespace ContinuousRectangleTilings

open scoped Topology Classical

inductive DirectionalHoleKind (movie : Fin 4) where
  | bounded
  | movieLong
  | baseRun (axis : Fin 4) (transverse : axis ≠ movie)

def DirectionalHoleKind.requiredGap {movie : Fin 4} (kind : DirectionalHoleKind movie)
    (g0 G : ℕ) (axis : Fin 4) : ℕ :=
  if axis = movie then g0 else
    match kind with
    | .bounded => G
    | .movieLong => G
    | .baseRun normal _ => if axis = normal then g0 else G

def DirectionalHoleKind.sideCondition {movie : Fin 4} (kind : DirectionalHoleKind movie)
    (M B0 : ℕ) (B : HalfOpenLatticeBox 4) : Prop :=
  match kind with
  | .bounded => ∀ i, B.upper i - B.lower i ≤ (B0 : ℤ)
  | .movieLong => ∀ i ≠ movie, B.upper i - B.lower i ≤ (B0 : ℤ)
  | .baseRun normal _ =>
      ((M : ℤ) ∣ B.upper normal - B.lower normal) ∧
        ∀ i ≠ normal, B.upper i - B.lower i ≤ (B0 : ℤ)

structure DirectionalHoleAdmissible (ambient B : HalfOpenLatticeBox 4)
    (movie : Fin 4) (M g0 B0 G : ℕ) (kind : DirectionalHoleKind movie) : Prop where
  nested : B.IsNestedIn ambient
  minimum_width : ∀ i, (g0 : ℤ) ≤ B.upper i - B.lower i
  side_condition : kind.sideCondition M B0 B
  boundary_gaps : ∀ i,
    (B.lower i = ambient.lower i ∨ (kind.requiredGap g0 G i : ℤ) ≤ B.lower i - ambient.lower i) ∧
    (B.upper i = ambient.upper i ∨ (kind.requiredGap g0 G i : ℤ) ≤ ambient.upper i - B.upper i)

/-- The local conclusion is positive tiling of the original literal
punctured box. Hole indices are a subset of `Fin K`, retaining multiplicity. -/
def DirectionalFillerAt (P : Finset (Box 4)) (M : ℕ) (movie : Fin 4)
    (g0 K B0 G L : ℕ) : Prop :=
  ∀ (ambient : HalfOpenLatticeBox 4) (holes : Finset (Fin K))
    (box : Fin K → HalfOpenLatticeBox 4) (kind : Fin K → DirectionalHoleKind movie),
    (∀ i, (L : ℤ) ≤ ambient.upper i - ambient.lower i) →
    (∀ h ∈ holes, DirectionalHoleAdmissible ambient (box h) movie M g0 B0 G (kind h)) →
    ((holes : Set (Fin K)).Pairwise (fun h k => (box h).SeparatedBy (box k) (G : ℤ))) →
    finiteRegionCharge P (ambient.finsetCells \ holes.biUnion (fun h => (box h).finsetCells)) = 0 →
    FiniteRegionTiling P (ambient.finsetCells \ holes.biUnion (fun h => (box h).finsetCells))

/-- The quantifier order fixes the physical minimum before packet count
and bounded widths. Only separation and ambient size depend on them. -/
def HasUniformDirectionalFiller (P : Finset (Box 4)) (M : ℕ) (movie : Fin 4) : Prop :=
  ∃ g0 : ℕ, 0 < g0 ∧ ∀ K B0 : ℕ, g0 ≤ B0 →
    ∃ G L : ℕ, g0 ≤ G ∧ 0 < L ∧ DirectionalFillerAt P M movie g0 K B0 G L

/-- Geometry and exact zero charge of a particular literal residual,
before applying any local filling theorem. -/
structure DirectionalResidualCertificate (P : Finset (Box 4)) (M : ℕ) (movie : Fin 4)
    (g0 K B0 G : ℕ) (ambient : HalfOpenLatticeBox 4) (residual : Finset (Site 4)) where
  holes : Finset (Fin K)
  box : Fin K → HalfOpenLatticeBox 4
  kind : Fin K → DirectionalHoleKind movie
  admissible : ∀ h ∈ holes, DirectionalHoleAdmissible ambient (box h) movie M g0 B0 G (kind h)
  separated : (holes : Set (Fin K)).Pairwise (fun h k => (box h).SeparatedBy (box k) (G : ℤ))
  literal_residual : residual = ambient.finsetCells \ holes.biUnion (fun h => (box h).finsetCells)
  charge_zero : finiteRegionCharge P residual = 0

theorem DirectionalResidualCertificate.fill {P : Finset (Box 4)} {M g0 K B0 G L : ℕ}
    {movie : Fin 4} {ambient : HalfOpenLatticeBox 4} {residual : Finset (Site 4)}
    (certificate : DirectionalResidualCertificate P M movie g0 K B0 G ambient residual)
    (filler : DirectionalFillerAt P M movie g0 K B0 G L)
    (hlarge : ∀ i, (L : ℤ) ≤ ambient.upper i - ambient.lower i) :
    FiniteRegionTiling P residual := by
  have hz := certificate.charge_zero
  rw [certificate.literal_residual] at hz ⊢
  exact filler ambient certificate.holes certificate.box certificate.kind hlarge
    certificate.admissible certificate.separated hz

/-- Once the actual positive overlay supplies these literal directional
residual certificates, the sole remaining local hypothesis is exactly the
archived directional filler. Continuity follows from the prescribed field;
individual local filling choices need not be assumed continuous. -/
theorem RegulatedFaceFamily.hasContinuousTiling_of_directionalResidualCertificates
    {nearFactor gap M g0 K B0 G L : ℕ} {P : Finset (Box 4)} {movie : Fin 4}
    (F : RegulatedFaceFamily 4 nearFactor gap)
    (prescribed : FreeBinaryShift 4 → Site 4 → Option (AnchoredBox P))
    (hprescribed : ∀ x u A, prescribed x u = some A →
      u ∈ A.cells ∧ ∀ v ∈ A.cells, prescribed x v = some A)
    (hlocal : ∀ x u, ∀ᶠ y in 𝓝 x, prescribed y u = prescribed x u)
    (hshift : ∀ g x u, prescribed (shiftFree g x) (g + u) =
      (prescribed x u).map (AnchoredBox.translate g))
    (certificates : ∀ x u, DirectionalResidualCertificate P M movie g0 K B0 G
      ((F.boxAt x u).translate (-(F.boxAt x u).lower)) (F.residualCells prescribed x u))
    (filler : DirectionalFillerAt P M movie g0 K B0 G L) (hsize : L ≤ gap) :
    HasContinuousTiling P := by
  apply F.hasContinuousTiling_of_box_fillings prescribed hprescribed hlocal hshift
  intro x u _
  apply (certificates x u).fill filler
  intro i
  have hw := (F.boxAt_width x u i).1
  have hl : (L : ℤ) ≤ gap := by exact_mod_cast hsize
  change (L : ℤ) ≤ (-(F.boxAt x u).lower i + (F.boxAt x u).upper i) -
    (-(F.boxAt x u).lower i + (F.boxAt x u).lower i)
  omega

end ContinuousRectangleTilings
