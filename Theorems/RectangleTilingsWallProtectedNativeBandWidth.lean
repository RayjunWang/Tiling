import Theorems.RectangleTilingsWallProtectedNativeBandSources
import Theorems.RectangleTilingsFixedWindowAuxiliaryBandFamily
import Theorems.RectangleTilingsWallProtectedAuxiliaryBandFamily
import Theorems.RectangleTilingsPhaseTerminalNormalMargins

/-! The actual native ports retain protected normal endpoints and their original primitive phase. -/

set_option autoImplicit false
set_option maxHeartbeats 5200000
noncomputable section

namespace ContinuousRectangleTilings

open ProjectedArray

theorem exists_wallProtectedNativeBandSources_of_fixedRetiler_four {P : Finset (Box 4)}
    (M : ℕ+) (C : ℕ) (hC : 0 < C) (retile : PrimitiveWindowRetiler P M C) (guard : ℤ) (hGuard : 0 ≤ guard) :
    ∃ transverse : ℕ, 0 < transverse ∧
    let time := 2 * C + (M : ℕ)
    ∀ {κ : Type} [Fintype κ] (A : HalfOpenLatticeBox 3) (U : κ → Finset (Site 3)) (bound : κ → ℕ)
      (cover : ∀ z, AuxiliaryBasePrimitiveCover M transverse (bound z) (U z))
      (movie : Fin 4) (start : κ → ℤ) (height : κ → ℕ) (buffer : ℕ),
    0 < buffer → (∀ j, 4 * (buffer : ℤ) + (M : ℤ) ≤ A.upper j - A.lower j) →
    (∀ z p, ((cover z).box p).NormalWallMargins A ((cover z).normal p) buffer ∧
      ((cover z).box p).NormalContactWidth A ((cover z).normal p) buffer) →
    (∀ z, U z ⊆ A.finsetCells) → (∀ z, time ≤ height z) → Pairwise (fun z u => Disjoint (U z) (U u)) →
    ∃ (region : κ → Finset (Site 4))
      (S : ∀ z, LiteralMoviePorts M movie (start z + (height z : ℤ)) (C + M) (2 * bound z) true (region z))
      (origin : ∀ z, Fin (S z).count → Fin (cover z).count),
      (∀ z, let full := extrudedRegion movie (start z) (height z) (U z)
        region z ⊆ full ∧ FiniteRegionTiling P (full \ region z) ∧
        finiteRegionCharge P (region z) = finiteRegionCharge P full) ∧
      (∀ z p, let X := (S z).asPeriodicMovieClip p
        let i := (cover z).normal (origin z p)
        X.normal = i ∧ ((cover z).box (origin z p)).lower i ≤ X.normalStart ∧
        X.normalStart + ((X.normalLength : ℕ) : ℤ) ≤ ((cover z).box (origin z p)).upper i ∧
        X.normalStart ≡ ((cover z).box (origin z p)).lower i [ZMOD (M : ℤ)] ∧
        X.NormalWallMargins (extrudedBox movie (start z) (height z) A) buffer ∧
        ((buffer : ℤ) ≤ X.normalStart - A.lower i ∨
          (buffer : ℤ) ≤ A.upper i - (X.normalStart + (X.normalLength : ℤ))) ∧
        ((S z).footprint p).NormalContactWidth A X.normal buffer) ∧
      (∀ z p, ∀ j ≠ (S z).clipNormal p,
        guard ≤ ((S z).footprint p).lower j - A.lower j ∧
        guard ≤ A.upper j - ((S z).footprint p).upper j) ∧
      (∀ z p j, j ≠ (S z).normal p → (C : ℤ) ≤ ((S z).box p).upper j - ((S z).box p).lower j) ∧
      Pairwise (fun p q : Σ z, Fin (S z).count =>
        ((S p.1).footprint p.2).SeparatedBy ((S q.1).footprint q.2) guard) := by
  classical
  obtain ⟨transverse, hTransverse, build⟩ :=
    exists_wallProtectedAuxiliaryBandFamily_of_fixedRetiler_four M C hC retile guard hGuard
  refine ⟨transverse, hTransverse, ?_⟩
  intro time κ _ A U bound cover movie start height buffer hBuffer hRoom hWall hAmbient hTime hPair
  choose D origin hOrigin hMargins hFar hContact using fun z =>
    (cover z).exists_wallSplit_with_contactWidth A M.pos hTransverse hBuffer
      (hAmbient z) hRoom (fun p => (hWall z p).1) (fun p => (hWall z p).2)
  obtain ⟨box, hLocal, hSep⟩ := build A U (fun z => 2 * bound z) D movie start height hAmbient hTime hPair
  let region (z : κ) := (Finset.univ : Finset (Fin (D z).count)).biUnion (fun p => (box z p).finsetCells)
  have hAt (z : κ) (p : Fin (D z).count) := (hLocal z).1 p
  let S (z : κ) : LiteralMoviePorts M movie (start z + (height z : ℤ)) (C + M) (2 * bound z) true (region z) :=
    { count := (D z).count
      count_le := (D z).count_le
      box := box z
      normal := fun p => movie.succAbove ((D z).normal p)
      normal_ne := fun p => Fin.succAbove_ne movie ((D z).normal p)
      normal_pos := fun p => by
        rw [(hAt z p).1, (hAt z p).2.1]
        exact ((D z).geometry p).supportPositive
      periodic := fun p => by
        rw [(hAt z p).1, (hAt z p).2.1]
        exact ((D z).geometry p).supportPeriod
      transverse := fun p j hj => by
        obtain ⟨hl, hu⟩ := (hAt z p).2.2.2.1 j hj
        exact ⟨(Int.natCast_pos.mpr hC).trans_le hl, by push_cast; exact hu.le⟩
      on_face := fun p => (hAt z p).2.2.1
      disjoint := (hLocal z).2.1
      cover := rfl }
  have hAxis (z : κ) (p : Fin (S z).count) : (S z).clipNormal p = (D z).normal p :=
    Fin.succAbove_right_injective ((S z).clipNormal_eq p)
  refine ⟨region, S, origin, fun z => (hLocal z).2.2, ?_, ?_, ?_, hSep⟩
  · intro z p X i
    have hn : X.normal = (D z).normal p := hAxis z p
    have hAxis' : X.axis = movie.succAbove ((D z).normal p) := congrArg movie.succAbove hn
    have hLo : X.normalStart = ((D z).box p).lower ((D z).normal p) := by
      change (box z p).lower (movie.succAbove ((S z).clipNormal p)) = _
      rw [hAxis z p]
      exact (hAt z p).1
    have hHi : X.normalStart + (X.normalLength : ℤ) = ((D z).box p).upper ((D z).normal p) := by
      rw [X.normalLength_cast, PeriodicMovieClip.normalStart, add_sub_cancel, hn]
      exact (hAt z p).2.1
    obtain ⟨hi, hNest, hPhase⟩ := hOrigin z p
    have he : (D z).normal p = i := hi
    refine ⟨hn.trans he, ?_, ?_, ?_, ?_, ?_, ?_⟩
    · rw [hLo, ← he]
      exact (hNest ((D z).normal p)).1
    · rw [hHi, ← he]
      exact (hNest ((D z).normal p)).2.2
    · rw [hLo, ← he]
      exact hPhase
    · unfold PeriodicMovieClip.NormalWallMargins
      dsimp only
      rw [hHi, hLo, hAxis', extrudedBox_transverse_lower, extrudedBox_transverse_upper]
      exact hMargins z p
    · rw [hHi, hLo, ← he]
      exact hFar z p
    · unfold HalfOpenLatticeBox.NormalContactWidth
      have hLower : ((S z).footprint p).lower X.normal = ((D z).box p).lower ((D z).normal p) := hLo
      have hUpper : ((S z).footprint p).upper X.normal = ((D z).box p).upper ((D z).normal p) := by
        rw [X.normalLength_cast, PeriodicMovieClip.normalStart, add_sub_cancel] at hHi
        exact hHi
      rw [hLower, hUpper, hn]
      exact hContact z p
  · intro z p j hj
    exact (hAt z p).2.2.2.2 j (by rwa [← hAxis z p])

  · intro z p j hj
    exact ((hAt z p).2.2.2.1 j hj).1

end ContinuousRectangleTilings
