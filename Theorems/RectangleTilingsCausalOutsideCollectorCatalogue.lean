import Theorems.RectangleTilingsCausalOutsideBankCertificate
import Theorems.RectangleTilingsCollectorObstacleReadback

/-! Read the collector's true geometry from the fixed lane envelopes and
the original normal intervals of the completed outside batches. -/

set_option autoImplicit false
set_option maxHeartbeats 6500000
noncomputable section

namespace ContinuousRectangleTilings

open scoped Classical

/-- These facts are determined at emission, before transverse parking. -/
structure CollectorOriginalGeometry {M : ℕ+} {movie : Fin 4}
    (A : HalfOpenLatticeBox 3) (clip : PeriodicMovieClip M movie)
    (cutoff minimum pad rawBound oldBound guard : ℕ) : Prop where
  normal_positive : clip.footprint.lower clip.normal < clip.footprint.upper clip.normal
  short_widths : ∀ j ≠ clip.normal,
    ((max cutoff minimum : ℕ) : ℤ) ≤ clip.footprint.upper j - clip.footprint.lower j ∧
      clip.footprint.upper j - clip.footprint.lower j ≤ ((min rawBound oldBound : ℕ) : ℤ)
  normal_walls :
    (clip.footprint.lower clip.normal = A.lower clip.normal ∨
      ((max cutoff (pad + (M : ℕ)) : ℕ) : ℤ) ≤ clip.footprint.lower clip.normal - A.lower clip.normal) ∧
    (clip.footprint.upper clip.normal = A.upper clip.normal ∨
      ((max cutoff (pad + (M : ℕ)) : ℕ) : ℤ) ≤ A.upper clip.normal - clip.footprint.upper clip.normal)
  far : (guard : ℤ) ≤ clip.footprint.lower clip.normal - A.lower clip.normal ∨
    (guard : ℤ) ≤ A.upper clip.normal - clip.footprint.upper clip.normal

theorem CollectorOriginalGeometry.of_transverse_translate
    {M : ℕ+} {movie : Fin 4} {A : HalfOpenLatticeBox 3} {clip parked : PeriodicMovieClip M movie}
    {cutoff minimum pad rawBound oldBound guard : ℕ}
    (G : CollectorOriginalGeometry A clip cutoff minimum pad rawBound oldBound guard)
    (shift : Site 3) (hFixed : shift clip.normal = 0)
    (hNormal : parked.normal = clip.normal)
    (hShape : parked.footprint = (clip.translateFootprint shift).footprint) :
    CollectorOriginalGeometry A parked cutoff minimum pad rawBound oldBound guard := by
  have hL : parked.footprint.lower parked.normal = clip.footprint.lower clip.normal := by
    rw [hNormal, hShape]
    change shift clip.normal + clip.footprint.lower clip.normal = _
    rw [hFixed, zero_add]
  have hU : parked.footprint.upper parked.normal = clip.footprint.upper clip.normal := by
    rw [hNormal, hShape]
    change shift clip.normal + clip.footprint.upper clip.normal = _
    rw [hFixed, zero_add]
  refine ⟨by simpa only [hL, hU] using G.normal_positive, ?_, ?_, ?_⟩
  · intro j hj
    have hWidth : parked.footprint.upper j - parked.footprint.lower j =
        clip.footprint.upper j - clip.footprint.lower j := by
      rw [hShape]
      change shift j + clip.footprint.upper j - (shift j + clip.footprint.lower j) = _
      omega
    rw [hWidth]
    exact G.short_widths j (hNormal ▸ hj)
  · rw [hL, hU, hNormal]
    exact G.normal_walls
  · rw [hL, hU, hNormal]
    exact G.far

/-- Moving a clip to its selected lane leaves every normal contact width unchanged. -/
theorem PeriodicMovieClip.normal_contact_of_transverse_translate
    {M : ℕ+} {movie : Fin 4} {A : HalfOpenLatticeBox 3} {clip parked : PeriodicMovieClip M movie}
    (bound : ℤ) (shift : Site 3) (hFixed : shift clip.normal = 0)
    (hNormal : parked.normal = clip.normal)
    (hShape : parked.footprint = (clip.translateFootprint shift).footprint)
    (hDepth : clip.footprint.lower clip.normal = A.lower clip.normal ∨
        clip.footprint.upper clip.normal = A.upper clip.normal →
      bound ≤ clip.footprint.upper clip.normal - clip.footprint.lower clip.normal) :
    parked.footprint.lower parked.normal = A.lower parked.normal ∨
        parked.footprint.upper parked.normal = A.upper parked.normal →
      bound ≤ parked.footprint.upper parked.normal - parked.footprint.lower parked.normal := by
  rw [hShape, hNormal]
  change (shift clip.normal + clip.footprint.lower clip.normal = A.lower clip.normal ∨
      shift clip.normal + clip.footprint.upper clip.normal = A.upper clip.normal) →
    bound ≤ shift clip.normal + clip.footprint.upper clip.normal - (shift clip.normal + clip.footprint.lower clip.normal)
  simpa only [hFixed, zero_add] using hDepth

namespace PreselectedTransverseLanes

variable {ι κ : Type} {mesh : ℕ+} {phase : Site 3} {A : HalfOpenLatticeBox 3}
    {I : Finset ι} {J : Finset κ} {O : κ → HalfOpenLatticeBox 3} {side gap margin : ℕ}
    (L : PreselectedTransverseLanes mesh phase A I J O side gap margin)

theorem source_boxes_separated {x y : ι × Fin 3} (hx : x.1 ∈ I) (hy : y.1 ∈ I)
    (hxy : x ≠ y) {B C : HalfOpenLatticeBox 3}
    (hB : B.IsNestedIn (L.box x)) (hC : C.IsNestedIn (L.box y)) :
    B.SeparatedBy C (gap : ℤ) := by
  apply (((L.separated (Finset.mem_product.mpr ⟨hx, Finset.mem_univ _⟩)
    (Finset.mem_product.mpr ⟨hy, Finset.mem_univ _⟩) hxy).mono_endpoints
      (fun j => ⟨(hB j).1, (hB j).2.2⟩)).symm.mono_endpoints
      (fun j => ⟨(hC j).1, (hC j).2.2⟩)).symm

theorem collector_spatialCatalogue_of_nested
    {α : Type} {M : ℕ+} {movie : Fin 4}
    (E : Finset α) (key : α ↪ ι) (parked : α → PeriodicMovieClip M movie)
    (cutoff minimum pad rawBound oldBound guard : ℕ)
    (hGap : guard ≤ gap) (hMargin : guard ≤ margin)
    (hKey : ∀ p ∈ E, key p ∈ I)
    (hParked : ∀ p ∈ E, (parked p).footprint.IsNestedIn (L.box (key p, (parked p).normal)))
    (hSource : ∀ p ∈ E, CollectorOriginalGeometry A (parked p) cutoff minimum pad rawBound oldBound guard) :
    CollectorSpatialCatalogue M movie A E parked J O cutoff minimum pad rawBound oldBound guard := by
  refine ⟨?_, fun p hp => (hSource p hp).normal_positive, fun p hp => (hSource p hp).short_widths,
    ?_, fun p hp => (hSource p hp).normal_walls, fun p hp => (hSource p hp).far, ?_, ?_⟩
  · intro p hp j
    have hB := hParked p hp j
    have hA := L.nested (key p, (parked p).normal) (hKey p hp) j
    exact ⟨hA.1.trans hB.1, hB.2.1, hB.2.2.trans hA.2.2⟩
  · intro p hp j hj
    have h := L.transverse_margin (key p, (parked p).normal) (hKey p hp) j hj
    have hn := hParked p hp j
    have hm := Int.ofNat_le.mpr hMargin
    omega
  · intro p hp q hq hne
    exact (L.source_boxes_separated (hKey p hp) (hKey q hq)
      (fun h => hne (key.injective (congrArg Prod.fst h))) (hParked p hp) (hParked q hq)).lower_gap
      (Int.ofNat_le.mpr hGap)
  · intro p hp q hq
    exact ((L.clears_obstacles (key p, (parked p).normal) (hKey p hp) q hq).mono_endpoints
      (fun j => ⟨(hParked p hp j).1, (hParked p hp j).2.2⟩)).lower_gap (Int.ofNat_le.mpr hGap)

end PreselectedTransverseLanes

namespace ProjectedArray.OutsideCellBatch

variable {M : ℕ+} {movie : Fin 4} {start finish : ℤ}
    {C : LiteralMovieChronology start finish M} {A : HalfOpenLatticeBox 3}
    {τ κ : Type} {mesh : ℕ+} {phase : Site 3}
    {I : Finset τ} {J : Finset κ} {O : κ → HalfOpenLatticeBox 3}
    {side gap margin ports : ℕ} {P : Finset (Box 4)}
    {L : PreselectedTransverseLanes mesh phase A I J O side gap margin}
    {address : Fin C.count × Fin ports ↪ τ}
    {D : ∀ k : Fin C.count, OutsideCellBatch C movie A.finsetCells k}
    (F : ∀ k : Fin C.count, FixedBankCertificate (P := P) L address (D k))

include F in
theorem FixedBankCertificate.collector_spatialCatalogue
    (cutoff minimum pad rawBound oldBound guard : ℕ) (hGap : guard ≤ gap) (hMargin : guard ≤ margin)
    (hOriginal : ∀ p : Key D, CollectorOriginalGeometry A (originalAt D p).outgoing
      cutoff minimum pad rawBound oldBound guard) :
    CollectorSpatialCatalogue M movie A Finset.univ (fun p : Key D => (parkedAt D p).outgoing)
      J O cutoff minimum pad rawBound oldBound guard := by
  apply L.collector_spatialCatalogue_of_nested Finset.univ (FixedBankCertificate.familyKey F) _
    cutoff minimum pad rawBound oldBound guard hGap hMargin
  · intro p _
    exact (F p.1).key_mem p.2
  · intro p _
    exact (F p.1).parked_in_bank p.2
  · intro p _
    obtain ⟨shift, hFixed, hNormal, hShape⟩ := (F p.1).parked_shape p.2
    exact (hOriginal p).of_transverse_translate shift hFixed hNormal hShape

include F in
theorem FixedBankCertificate.collector_normal_contact (bound : ℤ)
    (hOriginal : ∀ p : Key D, let c := (originalAt D p).outgoing
      c.footprint.lower c.normal = A.lower c.normal ∨ c.footprint.upper c.normal = A.upper c.normal →
      bound ≤ c.footprint.upper c.normal - c.footprint.lower c.normal)
    (p : Key D) : let c := (parkedAt D p).outgoing
    c.footprint.lower c.normal = A.lower c.normal ∨ c.footprint.upper c.normal = A.upper c.normal →
    bound ≤ c.footprint.upper c.normal - c.footprint.lower c.normal := by
  obtain ⟨shift, hFixed, hNormal, hShape⟩ := (F p.1).parked_shape p.2
  exact PeriodicMovieClip.normal_contact_of_transverse_translate bound shift hFixed hNormal hShape (hOriginal p)

end ProjectedArray.OutsideCellBatch

end ContinuousRectangleTilings
