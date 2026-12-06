import Theorems.RectangleTilingsProjectedChargeLift
import Mathlib.Algebra.MonoidAlgebra.Lift

/-!
# Exact projected charge at literal slice heights

The normal exponent remains an integer Laurent exponent. Only the
transverse coefficients are reduced modulo the projected tile ideal.
-/

set_option autoImplicit false
noncomputable section

namespace ContinuousRectangleTilings

open scoped BigOperators

private def projectedSliceMonomialHom (P : Finset (Box 4)) (i : Fin 4) :
    Multiplicative (Site 4) →* AddMonoidAlgebra (RectangleChargeRing (deleteAxisPalette P i)) ℤ where
  toFun u := AddMonoidAlgebra.single (u.toAdd i)
    (Ideal.Quotient.mk (rectangleChargeIdeal (deleteAxisPalette P i))
      (latticeMonomial (Fin.removeNth i u.toAdd)))
  map_one' := by
    change AddMonoidAlgebra.single (0 : ℤ) (Ideal.Quotient.mk
      (rectangleChargeIdeal (deleteAxisPalette P i)) (latticeMonomial (0 : Site 3))) = 1
    have h : latticeMonomial (0 : Site 3) = 1 := map_one (AddMonoidAlgebra.of ℤ (Site 3))
    rw [h, map_one]
    rfl
  map_mul' u v := by
    rw [AddMonoidAlgebra.single_mul_single]
    change AddMonoidAlgebra.single (u.toAdd i + v.toAdd i)
      (Ideal.Quotient.mk (rectangleChargeIdeal (deleteAxisPalette P i))
        (latticeMonomial (Fin.removeNth i u.toAdd + Fin.removeNth i v.toAdd))) = _
    rw [latticeMonomial_add, map_mul]

/-- Keep the normal Laurent variable while reducing the transverse
monomials in the projected charge quotient. -/
def projectedSliceLaurentHom (P : Finset (Box 4)) (i : Fin 4) :
    LaurentRing 4 →+* AddMonoidAlgebra (RectangleChargeRing (deleteAxisPalette P i)) ℤ :=
  AddMonoidAlgebra.liftNCRingHom (Int.castRingHom _) (projectedSliceMonomialHom P i)
    (fun _ _ => Commute.intCast_left)

@[simp] theorem projectedSliceLaurentHom_monomial (P : Finset (Box 4)) (i : Fin 4) (u : Site 4) :
    projectedSliceLaurentHom P i (latticeMonomial u) =
      AddMonoidAlgebra.single (u i) (Ideal.Quotient.mk
        (rectangleChargeIdeal (deleteAxisPalette P i)) (latticeMonomial (Fin.removeNth i u))) := by
  unfold projectedSliceLaurentHom latticeMonomial
  rw [AddMonoidAlgebra.of_apply, AddMonoidAlgebra.liftNCRingHom_single, map_one, one_mul]
  rfl

private theorem projectedSliceLaurentHom_transverse (P : Finset (Box 4)) (i : Fin 4) (j : Fin 3) :
    projectedSliceLaurentHom P i (coordinateMonomial (i.succAbove j) : LaurentRing 4) =
      AddMonoidAlgebra.singleZeroRingHom
        (chargeCoordinate (deleteAxisPalette P i) j : RectangleChargeRing (deleteAxisPalette P i)) := by
  change projectedSliceLaurentHom P i (latticeMonomial (Pi.single (i.succAbove j) 1)) = _
  rw [← insertZeroSite_single, projectedSliceLaurentHom_monomial, insertZeroSite_apply_normal]
  have he : Fin.removeNth i (insertZeroSite i (Pi.single j 1)) = Pi.single j 1 := by
    funext k
    exact insertZeroSite_apply_transverse i (Pi.single j 1) k
  rw [he]
  rfl

private theorem projectedSliceLaurentHom_tile (P : Finset (Box 4)) (i : Fin 4)
    (R : Box 4) (hR : R ∈ P) :
    projectedSliceLaurentHom P i (rectangleLaurentPolynomial (fun k => (R k : ℕ))) = 0 := by
  have hR' : deleteAxisBox i R ∈ deleteAxisPalette P i := Finset.mem_image.mpr ⟨R, hR, rfl⟩
  have hz := rectangleCharge_eq_zero_of_mem hR'
  rw [rectangleLaurentPolynomial, map_prod, Fin.prod_univ_succAbove _ i]
  have htr :
      (∏ j : Fin 3, projectedSliceLaurentHom P i
        (geometricFactor (coordinateMonomial (i.succAbove j) : LaurentRing 4) (R (i.succAbove j) : ℕ))) =
      AddMonoidAlgebra.singleZeroRingHom
        (rectangleCharge (deleteAxisPalette P i) (fun j => (deleteAxisBox i R j : ℕ))) := by
    rw [rectangleCharge_eq_prod, map_prod]
    apply Finset.prod_congr rfl
    intro j _
    rw [map_geometricFactor, map_geometricFactor, projectedSliceLaurentHom_transverse]
    rfl
  rw [htr, hz, map_zero, mul_zero]

/-- The four-dimensional charge quotient maps to the Laurent ring in the
literal normal exponent with coefficients in the projected charge quotient. -/
def projectedSliceChargeHom (P : Finset (Box 4)) (i : Fin 4) :
    RectangleChargeRing P →+* AddMonoidAlgebra (RectangleChargeRing (deleteAxisPalette P i)) ℤ :=
  Ideal.Quotient.lift (rectangleChargeIdeal P) (projectedSliceLaurentHom P i) (by
    intro f hf
    have hle : rectangleChargeIdeal P ≤ RingHom.ker (projectedSliceLaurentHom P i) := by
      apply Ideal.span_le.mpr
      rintro _ ⟨R, hR, rfl⟩
      exact RingHom.mem_ker.mpr (projectedSliceLaurentHom_tile P i R hR)
    exact RingHom.mem_ker.mp (hle hf))

@[simp] theorem projectedSliceChargeHom_mk (P : Finset (Box 4)) (i : Fin 4) (f : LaurentRing 4) :
    projectedSliceChargeHom P i (Ideal.Quotient.mk (rectangleChargeIdeal P) f) =
      projectedSliceLaurentHom P i f :=
  Ideal.Quotient.lift_mk _ _ _

/-- The projected charge coefficient at an exact integer height. -/
def projectedSliceChargeMap (P : Finset (Box 4)) (i : Fin 4) (z : ℤ) :
    RectangleChargeRing P →+ RectangleChargeRing (deleteAxisPalette P i) where
  toFun f := projectedSliceChargeHom P i f z
  map_zero' := by rw [map_zero]; rfl
  map_add' f g := by rw [map_add]; rfl

/-- The literal cross-section, projected to the other three coordinates. -/
def projectedRegionSlice (i : Fin 4) (z : ℤ) (U : Finset (Site 4)) : Finset (Site 3) :=
  (U.filter (fun u => u i = z)).image (Fin.removeNth i)

@[simp] theorem mem_projectedRegionSlice (i : Fin 4) (z : ℤ) (U : Finset (Site 4)) (v : Site 3) :
    v ∈ projectedRegionSlice i z U ↔
      Fin.insertNth (α := fun _ : Fin 4 => ℤ) i z v ∈ U := by
  constructor
  · intro h
    obtain ⟨u, hu, hv⟩ := Finset.mem_image.mp h
    obtain ⟨hu, hz⟩ := Finset.mem_filter.mp hu
    have he : Fin.insertNth (α := fun _ : Fin 4 => ℤ) i z v = u :=
      Fin.insertNth_eq_iff.mpr ⟨hz.symm, hv.symm⟩
    exact he.symm ▸ hu
  · intro h
    apply Finset.mem_image.mpr
    refine ⟨_, Finset.mem_filter.mpr ⟨h, ?_⟩, ?_⟩
    · exact Fin.insertNth_apply_same (α := fun _ : Fin 4 => ℤ) _ _ _
    · exact Fin.removeNth_insertNth _ _ _

/-- Group the whole-region charge by exact normal exponent. Its coefficient
at a height equals the projected charge of the literal slice there. -/
theorem projectedSliceChargeMap_finiteRegion (P : Finset (Box 4)) (i : Fin 4) (z : ℤ)
    (U : Finset (Site 4)) :
    projectedSliceChargeMap P i z (finiteRegionCharge P U) =
      finiteRegionCharge (deleteAxisPalette P i) (projectedRegionSlice i z U) := by
  classical
  unfold finiteRegionCharge projectedRegionSlice
  rw [map_sum, Finset.sum_image]
  · simp only [projectedSliceChargeMap, AddMonoidHom.coe_mk, ZeroHom.coe_mk,
      projectedSliceChargeHom_mk, projectedSliceLaurentHom_monomial, AddMonoidAlgebra.single_apply]
    rw [Finset.sum_filter]
  · intro u hu v hv he
    have hu' := (Finset.mem_filter.mp hu).2
    have hv' := (Finset.mem_filter.mp hv).2
    have hU : Fin.insertNth (α := fun _ : Fin 4 => ℤ) i z (Fin.removeNth i u) = u :=
      Fin.insertNth_eq_iff.mpr ⟨hu'.symm, rfl⟩
    have hV : Fin.insertNth (α := fun _ : Fin 4 => ℤ) i z (Fin.removeNth i v) = v :=
      Fin.insertNth_eq_iff.mpr ⟨hv'.symm, rfl⟩
    rw [← hU, ← hV, he]

/-- Whole-region neutrality implies projected neutrality at every exact
height. It requires no geometric hypothesis on the region. -/
theorem finiteRegionCharge_projectedSlice_eq_zero (P : Finset (Box 4)) (i : Fin 4) (z : ℤ)
    (U : Finset (Site 4)) (hU : finiteRegionCharge P U = 0) :
    finiteRegionCharge (deleteAxisPalette P i) (projectedRegionSlice i z U) = 0 := by
  rw [← projectedSliceChargeMap_finiteRegion, hU, map_zero]

section Footprints

variable {ι : Type*}

@[simp] theorem projectedRegionSlice_sdiff (i : Fin 4) (z : ℤ) (U V : Finset (Site 4)) :
    projectedRegionSlice i z (U \ V) = projectedRegionSlice i z U \ projectedRegionSlice i z V := by
  ext v
  simp only [mem_projectedRegionSlice, Finset.mem_sdiff]

@[simp] theorem mem_projectedRegionSlice_extrudedRegion (i : Fin 4) (a z : ℤ) (L : ℕ)
    (F : Finset (Site 3)) (v : Site 3) :
    v ∈ projectedRegionSlice i z (extrudedRegion i a L F) ↔
      (a ≤ z ∧ z < a + (L : ℤ)) ∧ v ∈ F := by
  rw [mem_projectedRegionSlice]
  constructor
  · intro h
    obtain ⟨⟨t, u⟩, hp, he⟩ := Finset.mem_image.mp h
    have hu := (Finset.mem_product.mp hp).2
    change Fin.insertNth (α := fun _ : Fin 4 => ℤ) i (a + (t.val : ℤ)) u =
      Fin.insertNth (α := fun _ : Fin 4 => ℤ) i z v at he
    obtain ⟨ht, rfl⟩ := Fin.insertNth_inj.mp he
    have ht' : (t.val : ℤ) < (L : ℤ) := by exact_mod_cast t.isLt
    exact ⟨⟨by omega, by omega⟩, hu⟩
  · rintro ⟨⟨hlo, hhi⟩, hv⟩
    let n := (z - a).toNat
    have hn : (n : ℤ) = z - a := Int.toNat_of_nonneg (by omega)
    have hnL : n < L := by omega
    refine Finset.mem_image.mpr ⟨(⟨n, hnL⟩, v),
      Finset.mem_product.mpr ⟨Finset.mem_univ _, hv⟩, ?_⟩
    change Fin.insertNth (α := fun _ : Fin 4 => ℤ) i (a + (n : ℤ)) v =
      Fin.insertNth (α := fun _ : Fin 4 => ℤ) i z v
    rw [show a + (n : ℤ) = z by omega]

/-- Actual transverse footprints of the ports that are present at height
`z`. The height test uses the given half-open normal intervals. -/
def activeProjectedPorts (ports : Finset ι) (start : ι → ℤ) (len : ι → ℕ) (z : ℤ) : Finset ι :=
  ports.filter fun r => start r ≤ z ∧ z < start r + (len r : ℤ)

theorem projectedRegionSlice_extrudedRegion_biUnion (i : Fin 4) (z : ℤ)
    (ports : Finset ι) (start : ι → ℤ) (len : ι → ℕ) (base : ι → Finset (Site 3)) :
    projectedRegionSlice i z (ports.biUnion (fun r => extrudedRegion i (start r) (len r) (base r))) =
      (activeProjectedPorts ports start len z).biUnion base := by
  ext v
  simp only [mem_projectedRegionSlice, Finset.mem_biUnion, activeProjectedPorts, Finset.mem_filter]
  constructor
  · rintro ⟨r, hr, hv⟩
    have h := (mem_projectedRegionSlice_extrudedRegion i (start r) z (len r) (base r) v).mp
      ((mem_projectedRegionSlice i z _ v).mpr hv)
    exact ⟨r, ⟨hr, h.1⟩, h.2⟩
  · rintro ⟨r, ⟨hr, hz⟩, hv⟩
    exact ⟨r, hr, (mem_projectedRegionSlice i z _ v).mp
      ((mem_projectedRegionSlice_extrudedRegion i (start r) z (len r) (base r) v).mpr ⟨hz, hv⟩)⟩

/-- In a neutral residual box, the active footprints of the disjoint
ports have exactly the base charge at each literal interior height. -/
theorem projectedPorts_charge_balance (P : Finset (Box 4)) (i : Fin 4) (a z : ℤ) (L : ℕ)
    (F : Finset (Site 3)) (ports : Finset ι) (start : ι → ℤ) (len : ι → ℕ)
    (base : ι → Finset (Site 3))
    (hdisj : (ports : Set ι).PairwiseDisjoint (fun r => extrudedRegion i (start r) (len r) (base r)))
    (hsub : ports.biUnion (fun r => extrudedRegion i (start r) (len r) (base r)) ⊆
      extrudedRegion i a L F)
    (hzero : finiteRegionCharge P (extrudedRegion i a L F \
      ports.biUnion (fun r => extrudedRegion i (start r) (len r) (base r))) = 0)
    (hz : a ≤ z ∧ z < a + (L : ℤ)) :
    (∑ r ∈ activeProjectedPorts ports start len z, finiteRegionCharge (deleteAxisPalette P i) (base r)) =
      finiteRegionCharge (deleteAxisPalette P i) F := by
  classical
  let live := activeProjectedPorts ports start len z
  let U := extrudedRegion i a L F
  let V := ports.biUnion (fun r => extrudedRegion i (start r) (len r) (base r))
  have hU : projectedRegionSlice i z U = F := by
    ext v
    exact (mem_projectedRegionSlice_extrudedRegion i a z L F v).trans (and_iff_right hz)
  have hV : projectedRegionSlice i z V = live.biUnion base :=
    projectedRegionSlice_extrudedRegion_biUnion i z ports start len base
  have hlive (r : ι) (hr : r ∈ live) :
      r ∈ ports ∧ (start r ≤ z ∧ z < start r + (len r : ℤ)) := Finset.mem_filter.mp hr
  have hsliceDisj : (live : Set ι).PairwiseDisjoint base := by
    intro r hr s hs hrs
    apply Finset.disjoint_left.mpr
    intro v hvR hvS
    have h (t : ι) (ht : t ∈ live) (hv : v ∈ base t) :
        Fin.insertNth (α := fun _ : Fin 4 => ℤ) i z v ∈
          extrudedRegion i (start t) (len t) (base t) :=
      (mem_projectedRegionSlice i z _ v).mp
        ((mem_projectedRegionSlice_extrudedRegion i (start t) z (len t) (base t) v).mpr
          ⟨(hlive t ht).2, hv⟩)
    exact Finset.disjoint_left.mp (hdisj (hlive r hr).1 (hlive s hs).1 hrs) (h r hr hvR) (h s hs hvS)
  have hsliceSub : live.biUnion base ⊆ F := by
    rw [← hU, ← hV]
    intro v hv
    exact (mem_projectedRegionSlice i z U v).mpr (hsub ((mem_projectedRegionSlice i z V v).mp hv))
  have h := finiteRegionCharge_projectedSlice_eq_zero P i z (U \ V) hzero
  rw [projectedRegionSlice_sdiff, hU, hV, finiteRegionCharge_sdiff_of_subset _ _ _ hsliceSub,
    sub_eq_zero] at h
  change (∑ r ∈ live, finiteRegionCharge (deleteAxisPalette P i) (base r)) =
    finiteRegionCharge (deleteAxisPalette P i) F
  rw [h, finiteRegionCharge, Finset.sum_biUnion hsliceDisj]
  rfl

/-- At an interior endpoint, total projected ending charge equals total
projected starting charge. Zero-length ports appear in neither sum. -/
theorem projectedPorts_event_charge_balance (P : Finset (Box 4)) (i : Fin 4) (a z : ℤ) (L : ℕ)
    (F : Finset (Site 3)) (ports : Finset ι) (start : ι → ℤ) (len : ι → ℕ)
    (base : ι → Finset (Site 3))
    (hdisj : (ports : Set ι).PairwiseDisjoint (fun r => extrudedRegion i (start r) (len r) (base r)))
    (hsub : ports.biUnion (fun r => extrudedRegion i (start r) (len r) (base r)) ⊆
      extrudedRegion i a L F)
    (hzero : finiteRegionCharge P (extrudedRegion i a L F \
      ports.biUnion (fun r => extrudedRegion i (start r) (len r) (base r))) = 0)
    (hz : a < z ∧ z < a + (L : ℤ)) :
    (∑ r ∈ ports.filter (fun r => start r + (len r : ℤ) = z ∧ 0 < len r),
      finiteRegionCharge (deleteAxisPalette P i) (base r)) =
    (∑ r ∈ ports.filter (fun r => start r = z ∧ 0 < len r),
      finiteRegionCharge (deleteAxisPalette P i) (base r)) := by
  classical
  let before := activeProjectedPorts ports start len (z - 1)
  let after := activeProjectedPorts ports start len z
  let common := before ∩ after
  let f (r : ι) := finiteRegionCharge (deleteAxisPalette P i) (base r)
  have hb : (∑ r ∈ before, f r) = finiteRegionCharge (deleteAxisPalette P i) F :=
    projectedPorts_charge_balance P i a (z - 1) L F ports start len base hdisj hsub hzero
      ⟨by omega, by omega⟩
  have ha : (∑ r ∈ after, f r) = finiteRegionCharge (deleteAxisPalette P i) F :=
    projectedPorts_charge_balance P i a z L F ports start len base hdisj hsub hzero
      ⟨hz.1.le, hz.2⟩
  have hcutB : before \ common =
      ports.filter (fun r => start r + (len r : ℤ) = z ∧ 0 < len r) := by
    ext r
    simp only [before, after, common, activeProjectedPorts, Finset.mem_filter,
      Finset.mem_inter, Finset.mem_sdiff]
    by_cases hr : r ∈ ports
    · simp only [hr, true_and]
      omega
    · simp [hr]
  have hcutA : after \ common =
      ports.filter (fun r => start r = z ∧ 0 < len r) := by
    ext r
    simp only [before, after, common, activeProjectedPorts, Finset.mem_filter,
      Finset.mem_inter, Finset.mem_sdiff]
    by_cases hr : r ∈ ports
    · simp only [hr, true_and]
      omega
    · simp [hr]
  rw [← hcutB, ← hcutA]
  change (∑ r ∈ before \ common, f r) = ∑ r ∈ after \ common, f r
  apply add_right_cancel (b := ∑ r ∈ common, f r)
  rw [Finset.sum_sdiff Finset.inter_subset_left, Finset.sum_sdiff Finset.inter_subset_right, hb, ha]

end Footprints

end ContinuousRectangleTilings
