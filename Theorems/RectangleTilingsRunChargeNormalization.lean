import Theorems.RectangleTilingsActualSelectedRequestLocality

/-!
# Exact charge normalization of literal run transfers

A physical translation changes the normal interval start and the
transverse projected coefficient together. The complete face-owner
transfer therefore has a literal relative-coordinate formula, retaining
both owners and the original normal interval length.
-/

set_option autoImplicit false
noncomputable section

namespace ContinuousRectangleTilings

open scoped Classical

theorem chargeShift_mk {d : ℕ} (P : Finset (Box d)) (g : Site d) (f : LaurentRing d) :
    chargeShift P g (Ideal.Quotient.mk (rectangleChargeIdeal P) f) =
      Ideal.Quotient.mk (rectangleChargeIdeal P) (latticeMonomial g * f) := by
  rw [map_mul]
  rfl

theorem site_normal_transverse_split (i : Fin 4) (g : Site 4) :
    g = Pi.single i (g i) + insertZeroSite i (Fin.removeNth i g) := by
  have hg : Fin.insertNth (α := fun _ : Fin 4 => ℤ) i (g i) (Fin.removeNth i g) = g :=
    Fin.insertNth_eq_iff.mpr ⟨rfl, rfl⟩
  rw [insertNth_site_split] at hg
  exact hg.symm

theorem projectedExtrusionChargeMap_chargeShift (P : Finset (Box 4)) (i : Fin 4)
    (start : ℤ) (L : ℕ) (hL : ∀ R ∈ P, (R i : ℕ) ∣ L)
    (g : Site 4) (c : RectangleChargeRing (deleteAxisPalette P i)) :
    chargeShift P g (projectedExtrusionChargeMap P i start L hL c) =
      projectedExtrusionChargeMap P i (start + g i) L hL
        (chargeShift (deleteAxisPalette P i) (Fin.removeNth i g) c) := by
  refine Quotient.inductionOn' c ?_
  intro f
  change chargeShift P g (projectedExtrusionChargeMap P i start L hL
      (Ideal.Quotient.mk (rectangleChargeIdeal (deleteAxisPalette P i)) f)) =
    projectedExtrusionChargeMap P i (start + g i) L hL
      (chargeShift (deleteAxisPalette P i) (Fin.removeNth i g)
        (Ideal.Quotient.mk (rectangleChargeIdeal (deleteAxisPalette P i)) f))
  have hm : chargeShift (deleteAxisPalette P i) (Fin.removeNth i g)
      (Ideal.Quotient.mk (rectangleChargeIdeal (deleteAxisPalette P i)) f) =
      Ideal.Quotient.mk (rectangleChargeIdeal (deleteAxisPalette P i))
        (latticeMonomial (Fin.removeNth i g) * f) := chargeShift_mk _ _ _
  rw [hm, projectedExtrusionChargeMap_mk, projectedExtrusionChargeMap_mk]
  simp only [map_mul, insertedLaurentCharge_monomial]
  have hg : Ideal.Quotient.mk (rectangleChargeIdeal P) (latticeMonomial g) =
      (((chargeCoordinate P i) ^ (g i) : (RectangleChargeRing P)ˣ) : RectangleChargeRing P) *
        Ideal.Quotient.mk (rectangleChargeIdeal P) (latticeMonomial (insertZeroSite i (Fin.removeNth i g))) := by
    calc
      _ = faceChargeMonomial P (Pi.single i (g i) + insertZeroSite i (Fin.removeNth i g)) :=
        congrArg (faceChargeMonomial P) (site_normal_transverse_split i g)
      _ = _ := by rw [faceChargeMonomial_add, faceChargeMonomial_axis]; rfl
  change Ideal.Quotient.mk (rectangleChargeIdeal P) (latticeMonomial g) *
    (intervalFactorCharge (chargeCoordinate P i) start L * insertedLaurentCharge P i f) = _
  rw [hg]
  simp only [intervalFactorCharge, zpow_add, Units.val_mul]
  ring

theorem projectedRunChargeMap_chargeShift (P : Finset (Box 4)) (i : Fin 4) (M : ℕ)
    (hM : ∀ R ∈ P, (R i : ℕ) ∣ M) (start : ℤ) (L : ℕ) (hML : M ∣ L)
    (g : Site 4) (c : RectangleChargeRing (deleteAxisPalette P i)) :
    chargeShift P g (projectedRunChargeMap P i M hM start L hML c) =
      projectedRunChargeMap P i M hM (start + g i) L hML
        (chargeShift (deleteAxisPalette P i) (Fin.removeNth i g) c) :=
  projectedExtrusionChargeMap_chargeShift P i start L _ g c

theorem faceOwnerCharge_chargeShift_translate {P : Finset (Box 4)}
    (D E H : HalfOpenLatticeBox 4) (g : Site 4) (c : RectangleChargeRing P) :
    chargeShift P g (faceOwnerCharge D E H c) =
      faceOwnerCharge (D.translate g) (E.translate g) (H.translate g) (chargeShift P g c) := by
  have hinj (A B : HalfOpenLatticeBox 4) : A.translate g = B.translate g ↔ A = B :=
    (HalfOpenLatticeBox.translate_injective g).eq_iff
  simp only [faceOwnerCharge, hinj, map_add]
  split_ifs <;> simp only [map_neg, map_zero]

theorem normalize_literal_run_transfer (P : Finset (Box 4)) (i : Fin 4) (M : ℕ)
    (hM : ∀ R ∈ P, (R i : ℕ) ∣ M) (start : ℤ) (L : ℕ) (hML : M ∣ L)
    (D E H : HalfOpenLatticeBox 4) (p : Site 4) (c : RectangleChargeRing (deleteAxisPalette P i)) :
    chargeShift P (-p) (faceOwnerCharge D E (H.translate p) (projectedRunChargeMap P i M hM start L hML c)) =
      faceOwnerCharge (D.translate (-p)) (E.translate (-p)) H
        (projectedRunChargeMap P i M hM (start - p i) L hML
          (chargeShift (deleteAxisPalette P i) (Fin.removeNth i (-p)) c)) := by
  rw [faceOwnerCharge_chargeShift_translate, projectedRunChargeMap_chargeShift,
    HalfOpenLatticeBox.translate_neg_cancel]
  rfl

theorem normalize_run_transfer_from_relative_source (P : Finset (Box 4)) (i : Fin 4) (M : ℕ)
    (hM : ∀ R ∈ P, (R i : ℕ) ∣ M) (relativeStart : ℤ) (L : ℕ) (hML : M ∣ L)
    (D E H : HalfOpenLatticeBox 4) (p sourceOffset : Site 4)
    (c : RectangleChargeRing (deleteAxisPalette P i)) :
    chargeShift P (-p) (faceOwnerCharge (D.translate p) (E.translate p) (H.translate p)
      (projectedRunChargeMap P i M hM ((p + sourceOffset) i + relativeStart) L hML
        (chargeShift (deleteAxisPalette P i) (Fin.removeNth i (p + sourceOffset)) c))) =
      faceOwnerCharge D E H
        (projectedRunChargeMap P i M hM (sourceOffset i + relativeStart) L hML
          (chargeShift (deleteAxisPalette P i) (Fin.removeNth i sourceOffset) c)) := by
  rw [normalize_literal_run_transfer]
  simp only [HalfOpenLatticeBox.translate_neg_cancel]
  have hstart : (p + sourceOffset) i + relativeStart - p i = sourceOffset i + relativeStart := by
    simp only [Pi.add_apply]
    omega
  have hsite : Fin.removeNth i (-p) + Fin.removeNth i (p + sourceOffset) = Fin.removeNth i sourceOffset := by
    funext j
    change -p (i.succAbove j) + (p (i.succAbove j) + sourceOffset (i.succAbove j)) = sourceOffset (i.succAbove j)
    omega
  rw [hstart, chargeShift_add, hsite]

end ContinuousRectangleTilings
