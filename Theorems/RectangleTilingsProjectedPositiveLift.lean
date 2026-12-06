import Theorems.RectangleTilingsProjectedChargeLift
import Theorems.RectangleTilingsDirectionalGeometry

/-!
# Positive tiling and packet lifting through a literal interval

An original preimage is selected once per projected tile type. Extruded
carriers tile by copies of that same original, and extrusion preserves
disjointness and all finite covers exactly.
-/

set_option autoImplicit false
noncomputable section

namespace ContinuousRectangleTilings

open scoped BigOperators

theorem exists_originalOfProjected (P : Finset (Box 4)) (i : Fin 4)
    (R : ↥(deleteAxisPalette P i)) : ∃ S : ↥P, deleteAxisBox i S.val = R.val := by
  obtain ⟨S, hS, hproj⟩ := Finset.mem_image.mp R.property
  exact ⟨⟨S, hS⟩, hproj⟩

/-- The original preimage depends only on the projected type. -/
def originalOfProjected (P : Finset (Box 4)) (i : Fin 4) (R : ↥(deleteAxisPalette P i)) : ↥P :=
  (exists_originalOfProjected P i R).choose

theorem originalOfProjected_projection (P : Finset (Box 4)) (i : Fin 4)
    (R : ↥(deleteAxisPalette P i)) : deleteAxisBox i (originalOfProjected P i R).val = R.val :=
  (exists_originalOfProjected P i R).choose_spec

def extrudedBox (i : Fin 4) (a : ℤ) (L : ℕ) (B : HalfOpenLatticeBox 3) : HalfOpenLatticeBox 4 :=
  ⟨Fin.insertNth (α := fun _ : Fin 4 => ℤ) i a B.lower,
    Fin.insertNth (α := fun _ : Fin 4 => ℤ) i (a + (L : ℤ)) B.upper⟩

@[simp] theorem extrudedBox_normal_lower (i : Fin 4) (a : ℤ) (L : ℕ) (B : HalfOpenLatticeBox 3) :
    (extrudedBox i a L B).lower i = a := by simp [extrudedBox]

@[simp] theorem extrudedBox_normal_upper (i : Fin 4) (a : ℤ) (L : ℕ) (B : HalfOpenLatticeBox 3) :
    (extrudedBox i a L B).upper i = a + (L : ℤ) := by simp [extrudedBox]

@[simp] theorem extrudedBox_transverse_lower (i : Fin 4) (a : ℤ) (L : ℕ)
    (B : HalfOpenLatticeBox 3) (j : Fin 3) :
    (extrudedBox i a L B).lower (i.succAbove j) = B.lower j := by simp [extrudedBox]

@[simp] theorem extrudedBox_transverse_upper (i : Fin 4) (a : ℤ) (L : ℕ)
    (B : HalfOpenLatticeBox 3) (j : Fin 3) :
    (extrudedBox i a L B).upper (i.succAbove j) = B.upper j := by simp [extrudedBox]

theorem mem_extrudedRegion (i : Fin 4) (a : ℤ) (L : ℕ) (F : Finset (Site 3)) (u : Site 4) :
    u ∈ extrudedRegion i a L F ↔ a ≤ u i ∧ u i < a + (L : ℤ) ∧ Fin.removeNth i u ∈ F := by
  classical
  constructor
  · intro hu
    obtain ⟨p, hp, rfl⟩ := Finset.mem_image.mp hu
    have hbase : p.2 ∈ F := (Finset.mem_product.mp hp).2
    have ht0 : (0 : ℤ) ≤ p.1.val := Int.natCast_nonneg _
    have htL : (p.1.val : ℤ) < L := by exact_mod_cast p.1.isLt
    simpa only [extrusionPoint, Fin.insertNth_apply_same, Fin.removeNth_insertNth] using
      (And.intro (show a ≤ a + (p.1.val : ℤ) by omega)
        (And.intro (show a + (p.1.val : ℤ) < a + (L : ℤ) by omega) hbase))
  · rintro ⟨hlo, hhi, hu⟩
    let t : Fin L := ⟨(u i - a).toNat, by
      have hcast : (((u i - a).toNat : ℕ) : ℤ) < L := by
        rw [Int.toNat_of_nonneg (by omega)]
        omega
      exact_mod_cast hcast⟩
    have heq : extrusionPoint i a (t, Fin.removeNth i u) = u := by
      change Fin.insertNth (α := fun _ : Fin 4 => ℤ) i (a + ((u i - a).toNat : ℤ))
        (Fin.removeNth i u) = u
      rw [Int.toNat_of_nonneg (by omega), add_sub_cancel, Fin.insertNth_self_removeNth]
    exact Finset.mem_image.mpr ⟨(t, Fin.removeNth i u),
      Finset.mem_product.mpr ⟨Finset.mem_univ _, hu⟩, heq⟩

/-- Literal extrusion of a rectangle is exactly its inserted-coordinate box. -/
theorem extrudedRegion_box (i : Fin 4) (a : ℤ) (L : ℕ) (B : HalfOpenLatticeBox 3) :
    extrudedRegion i a L B.finsetCells = (extrudedBox i a L B).finsetCells := by
  ext u
  rw [mem_extrudedRegion, HalfOpenLatticeBox.mem_finsetCells_iff,
    HalfOpenLatticeBox.mem_finsetCells_iff]
  constructor
  · rintro ⟨hlo, hhi, hB⟩
    change ∀ k, (extrudedBox i a L B).lower k ≤ u k ∧ u k < (extrudedBox i a L B).upper k
    apply (Fin.forall_iff_succAbove (P := fun k =>
      (extrudedBox i a L B).lower k ≤ u k ∧ u k < (extrudedBox i a L B).upper k) i).mpr
    refine ⟨by simpa only [extrudedBox_normal_lower, extrudedBox_normal_upper] using And.intro hlo hhi, ?_⟩
    intro j
    simpa only [extrudedBox_transverse_lower, extrudedBox_transverse_upper] using hB j
  · intro hu
    refine ⟨?_, ?_, ?_⟩
    · simpa only [extrudedBox_normal_lower] using (hu i).1
    · simpa only [extrudedBox_normal_upper] using (hu i).2
    · intro j
      simpa only [extrudedBox_transverse_lower, extrudedBox_transverse_upper] using hu (i.succAbove j)

theorem extrudedBox_ordered (i : Fin 4) (a : ℤ) (L : ℕ) (B : HalfOpenLatticeBox 3)
    (hB : ∀ j, B.lower j ≤ B.upper j) :
    ∀ k, (extrudedBox i a L B).lower k ≤ (extrudedBox i a L B).upper k := by
  apply (Fin.forall_iff_succAbove (P := fun k =>
    (extrudedBox i a L B).lower k ≤ (extrudedBox i a L B).upper k) i).mpr
  constructor
  · simp only [extrudedBox_normal_lower, extrudedBox_normal_upper]
    exact le_add_of_nonneg_right (Int.natCast_nonneg L)
  · intro j
    simpa only [extrudedBox_transverse_lower, extrudedBox_transverse_upper] using hB j

/-- A projected rectangular grid carrier lifts to a grid tiling by one
selected original type, with its literal normal endpoints retained. -/
theorem exists_extrudedCarrierGridTiling (P : Finset (Box 4)) (i : Fin 4) (a : ℤ) (L : ℕ)
    (hL : ∀ S ∈ P, (S i : ℕ) ∣ L) (R : ↥(deleteAxisPalette P i))
    (B : HalfOpenLatticeBox 3) (hB : ∀ j, B.lower j ≤ B.upper j)
    (hdiv : ∀ j, (R.val j : ℤ) ∣ B.upper j - B.lower j) :
    ∃ T : Finset (AnchoredBox P), (∀ C ∈ T, C.tile = originalOfProjected P i R) ∧
      (T : Set (AnchoredBox P)).PairwiseDisjoint AnchoredBox.finsetCells ∧
      T.biUnion AnchoredBox.finsetCells = (extrudedBox i a L B).finsetCells := by
  apply exists_multipleGridTiling (extrudedBox i a L B) (originalOfProjected P i R)
    (extrudedBox_ordered i a L B hB)
  apply (Fin.forall_iff_succAbove (P := fun k =>
    ((originalOfProjected P i R).val k : ℤ) ∣
      (extrudedBox i a L B).upper k - (extrudedBox i a L B).lower k) i).mpr
  constructor
  · simp only [extrudedBox_normal_lower, extrudedBox_normal_upper, add_sub_cancel_left]
    exact_mod_cast hL (originalOfProjected P i R).val (originalOfProjected P i R).property
  · intro j
    rw [extrudedBox_transverse_lower, extrudedBox_transverse_upper]
    have hR := congrFun (originalOfProjected_projection P i R) j
    change (originalOfProjected P i R).val (i.succAbove j) = R.val j at hR
    rw [hR]
    exact hdiv j

theorem projectedCarrierExtrusion_positive (P : Finset (Box 4)) (i : Fin 4) (a : ℤ) (L : ℕ)
    (hL : ∀ S ∈ P, (S i : ℕ) ∣ L) (R : ↥(deleteAxisPalette P i))
    (B : HalfOpenLatticeBox 3) (hB : ∀ j, B.lower j ≤ B.upper j)
    (hdiv : ∀ j, (R.val j : ℤ) ∣ B.upper j - B.lower j) :
    FiniteRegionTiling P (extrudedRegion i a L B.finsetCells) := by
  obtain ⟨T, _, hdisj, hcover⟩ := exists_extrudedCarrierGridTiling P i a L hL R B hB hdiv
  exact ⟨T, hdisj, hcover.trans (extrudedRegion_box i a L B).symm⟩

theorem AnchoredBox.latticeBounds_finsetCells {d : ℕ} {P : Finset (Box d)} (B : AnchoredBox P) :
    B.latticeBounds.finsetCells = B.finsetCells := by
  ext u
  rw [HalfOpenLatticeBox.mem_finsetCells_iff, B.latticeBounds_cells, B.mem_finsetCells_iff]

theorem projectedTileExtrusion_positive (P : Finset (Box 4)) (i : Fin 4) (a : ℤ) (L : ℕ)
    (hL : ∀ S ∈ P, (S i : ℕ) ∣ L) (B : AnchoredBox (deleteAxisPalette P i)) :
    FiniteRegionTiling P (extrudedRegion i a L B.finsetCells) := by
  rw [← B.latticeBounds_finsetCells]
  apply projectedCarrierExtrusion_positive P i a L hL B.tile B.latticeBounds
  · intro j
    change B.anchor j ≤ B.anchor j + ((B.tile.val j : ℕ) : ℤ)
    exact le_add_of_nonneg_right (Int.natCast_nonneg _)
  · intro j
    change (B.tile.val j : ℤ) ∣ B.anchor j + ((B.tile.val j : ℕ) : ℤ) - B.anchor j
    rw [add_sub_cancel_left]

theorem extrudedRegion_disjoint (i : Fin 4) (a : ℤ) (L : ℕ) {F G : Finset (Site 3)}
    (hFG : Disjoint F G) : Disjoint (extrudedRegion i a L F) (extrudedRegion i a L G) := by
  apply Finset.disjoint_left.mpr
  intro u huF huG
  exact Finset.disjoint_left.mp hFG ((mem_extrudedRegion i a L F u).mp huF).2.2
    ((mem_extrudedRegion i a L G u).mp huG).2.2

theorem extrudedRegion_biUnion {ι : Type*} (i : Fin 4) (a : ℤ) (L : ℕ)
    (T : Finset ι) (F : ι → Finset (Site 3)) :
    extrudedRegion i a L (T.biUnion F) = T.biUnion (fun t => extrudedRegion i a L (F t)) := by
  classical
  ext u
  simp only [mem_extrudedRegion, Finset.mem_biUnion]
  aesop

/-- A positive finite projected tiling lifts to a positive finite original
tiling, preserving its exact disjoint union through the same normal interval. -/
theorem FiniteRegionTiling.extruded {P : Finset (Box 4)} (i : Fin 4) (a : ℤ) (L : ℕ)
    (hL : ∀ S ∈ P, (S i : ℕ) ∣ L) {F : Finset (Site 3)}
    (hF : FiniteRegionTiling (deleteAxisPalette P i) F) :
    FiniteRegionTiling P (extrudedRegion i a L F) := by
  obtain ⟨T, hdisj, hcover⟩ := hF
  rw [← hcover, extrudedRegion_biUnion]
  apply FiniteRegionTiling.biUnion
  · intro B hB C hC hBC
    exact extrudedRegion_disjoint i a L (hdisj hB hC hBC)
  · intro B _
    exact projectedTileExtrusion_positive P i a L hL B

theorem projectedCarrierPacketExtrusion_positive {P : Finset (Box 4)} {ι : Type*}
    (i : Fin 4) (a : ℤ) (L : ℕ) (hL : ∀ S ∈ P, (S i : ℕ) ∣ L)
    (T : Finset ι) (B : ι → HalfOpenLatticeBox 3) (R : ι → ↥(deleteAxisPalette P i))
    (hdisj : (T : Set ι).PairwiseDisjoint (fun t => (B t).finsetCells))
    (hB : ∀ t ∈ T, ∀ j, (B t).lower j ≤ (B t).upper j)
    (hdiv : ∀ t ∈ T, ∀ j, ((R t).val j : ℤ) ∣ (B t).upper j - (B t).lower j) :
    FiniteRegionTiling P (extrudedRegion i a L (T.biUnion (fun t => (B t).finsetCells))) := by
  rw [extrudedRegion_biUnion]
  apply FiniteRegionTiling.biUnion
  · intro t ht s hs hts
    exact extrudedRegion_disjoint i a L (hdisj ht hs hts)
  · intro t ht
    exact projectedCarrierExtrusion_positive P i a L hL (R t) (B t) (hB t ht) (hdiv t ht)

theorem extrudedRegion_filter_deleteAxis (i : Fin 4) (a : ℤ) (L : ℕ)
    (F : Finset (Site 3)) (p : Site 3 → Prop) [DecidablePred p] :
    (extrudedRegion i a L F).filter (fun u => p (Fin.removeNth i u)) =
      extrudedRegion i a L (F.filter p) := by
  classical
  ext u
  rw [Finset.mem_filter, mem_extrudedRegion i a L F u,
    mem_extrudedRegion i a L (F.filter p) u, Finset.mem_filter]
  aesop

/-- The two literal transverse face halves are preserved separately. -/
theorem projectedExtrusionChargeMap_faceHalf (P : Finset (Box 4))
    (i : Fin 4) (a : ℤ) (L : ℕ) (hL : ∀ S ∈ P, (S i : ℕ) ∣ L)
    (F : Finset (Site 3)) (j : Fin 3) (positive : Bool) :
    projectedExtrusionChargeMap P i a L hL
        (finiteRegionCharge (deleteAxisPalette P i)
          (F.filter (fun u => if positive then 0 ≤ u j else u j < 0))) =
      finiteRegionCharge P ((extrudedRegion i a L F).filter
        (fun u => if positive then 0 ≤ u (i.succAbove j) else u (i.succAbove j) < 0)) := by
  have hf := extrudedRegion_filter_deleteAxis i a L F
    (fun u => if positive then 0 ≤ u j else u j < 0)
  change (extrudedRegion i a L F).filter
      (fun u => if positive then 0 ≤ u (i.succAbove j) else u (i.succAbove j) < 0) =
    extrudedRegion i a L (F.filter (fun u => if positive then 0 ≤ u j else u j < 0)) at hf
  rw [hf]
  exact projectedExtrusionChargeMap_finiteRegion P i a L hL _

/-- A positive projected packet with opposite face charges lifts to a positive
original packet with the corresponding two extruded face charges. -/
theorem FiniteRegionTiling.extruded_facePacket {P : Finset (Box 4)}
    (i : Fin 4) (a : ℤ) (L : ℕ) (hL : ∀ S ∈ P, (S i : ℕ) ∣ L)
    {F : Finset (Site 3)} (hF : FiniteRegionTiling (deleteAxisPalette P i) F)
    (j : Fin 3) (c : RectangleChargeRing (deleteAxisPalette P i))
    (hneg : finiteRegionCharge (deleteAxisPalette P i) (F.filter (fun u => u j < 0)) = c)
    (hpos : finiteRegionCharge (deleteAxisPalette P i) (F.filter (fun u => 0 ≤ u j)) = -c) :
    FiniteRegionTiling P (extrudedRegion i a L F) ∧
      finiteRegionCharge P ((extrudedRegion i a L F).filter (fun u => u (i.succAbove j) < 0)) =
        projectedExtrusionChargeMap P i a L hL c ∧
      finiteRegionCharge P ((extrudedRegion i a L F).filter (fun u => 0 ≤ u (i.succAbove j))) =
        -projectedExtrusionChargeMap P i a L hL c := by
  refine ⟨hF.extruded i a L hL, ?_, ?_⟩
  · have h := projectedExtrusionChargeMap_faceHalf P i a L hL F j false
    simpa only [Bool.false_eq_true, if_false, hneg] using h.symm
  · have h := projectedExtrusionChargeMap_faceHalf P i a L hL F j true
    simpa only [if_true, hpos, map_neg] using h.symm

end ContinuousRectangleTilings
