import Definitions.Def_ContinuousRectangleTilings20261201
import Mathlib.Data.Fin.Tuple.Basic
import Mathlib.Topology.Constructions

set_option autoImplicit false

namespace ContinuousRectangleTilings

/-- The first coordinate block of an integer lattice site. -/
def leftSite {r k : ℕ} (z : Site (r + k)) : Site r :=
  fun i => z (i.castAdd k)

/-- The last coordinate block of an integer lattice site. -/
def rightSite {r k : ℕ} (z : Site (r + k)) : Site k :=
  fun i => z (i.natAdd r)

/-- Embed a lattice site into the coordinate layer with last coordinates zero. -/
def layerSite {r k : ℕ} (u : Site r) : Site (r + k) :=
  Fin.append u 0

@[simp] theorem leftSite_layerSite {r k : ℕ} (u : Site r) :
    leftSite (layerSite (k := k) u) = u := by
  funext i
  exact Fin.append_left _ _ _

@[simp] theorem rightSite_layerSite {r k : ℕ} (u : Site r) :
    rightSite (layerSite (k := k) u) = 0 := by
  funext i
  exact Fin.append_right _ _ _

@[simp] theorem leftSite_sub {r k : ℕ} (u v : Site (r + k)) :
    leftSite (u - v) = leftSite u - leftSite (k := k) v := rfl

@[simp] theorem rightSite_sub {r k : ℕ} (u v : Site (r + k)) :
    rightSite (u - v) = rightSite u - rightSite (r := r) v := rfl

theorem site_eq_zero_of_blocks_eq_zero {r k : ℕ} {z : Site (r + k)}
    (hl : leftSite z = 0) (hr : rightSite z = 0) : z = 0 := by
  funext i
  refine Fin.addCases (fun j => ?_) (fun j => ?_) i
  · exact congrFun hl j
  · exact congrFun hr j

theorem free_binary_has_support {r : ℕ} (hr : 0 < r) (x : FreeBinaryShift r) :
    ∃ u : Site r, x.val u = true := by
  by_contra! h
  have hx (u : Site r) : x.val u = false := by
    cases hxu : x.val u
    · rfl
    · exact (h u hxu).elim
  let one : Site r := fun _ => 1
  have hfix : shift one x.val = x.val := by
    funext u
    change x.val (u - one) = x.val u
    rw [hx, hx]
  have hz := congrFun (x.property one hfix) ⟨0, hr⟩
  exact Int.one_ne_zero hz

/-- Extend a binary configuration by false off the zero coordinate layer. -/
noncomputable def layerExtension {r k : ℕ} (x : Site r → Bool) (z : Site (r + k)) : Bool :=
  if rightSite z = 0 then x (leftSite z) else false

@[simp] theorem layerExtension_layerSite {r k : ℕ} (x : Site r → Bool) (u : Site r) :
    layerExtension x (layerSite (k := k) u) = x u := by
  simp [layerExtension]

theorem isFree_layerExtension {r k : ℕ} (hr : 0 < r) (x : FreeBinaryShift r) :
    IsFree (layerExtension (k := k) x.val) := by
  intro g hg
  obtain ⟨u, hu⟩ := free_binary_has_support hr x
  have he := congrFun hg (layerSite (k := k) u)
  change layerExtension x.val (layerSite u - g) = layerExtension x.val (layerSite u) at he
  have hright : rightSite g = 0 := by
    by_contra hn
    simp [layerExtension, hn, hu] at he
  have hleft : leftSite g = 0 := by
    apply x.property
    funext v
    have hv := congrFun hg (layerSite (k := k) v)
    change layerExtension x.val (layerSite v - g) = layerExtension x.val (layerSite v) at hv
    simpa [shift, layerExtension, hright] using hv
  exact site_eq_zero_of_blocks_eq_zero hleft hright

/-- The layer extension of a free configuration is free in the larger lattice. -/
noncomputable def layerFree {r k : ℕ} (hr : 0 < r) (x : FreeBinaryShift r) :
    FreeBinaryShift (r + k) :=
  ⟨layerExtension x.val, isFree_layerExtension hr x⟩

theorem continuous_layerFree {r k : ℕ} (hr : 0 < r) :
    Continuous (layerFree (k := k) hr) := by
  apply Continuous.subtype_mk
  apply continuous_pi
  intro z
  by_cases hz : rightSite z = 0
  · simpa [layerFree, layerExtension, hz] using
      (continuous_apply (leftSite z)).comp
        (continuous_subtype_val : Continuous (Subtype.val : FreeBinaryShift r → Site r → Bool))
  · simpa [layerFree, layerExtension, hz] using
      (continuous_const : Continuous (fun _ : FreeBinaryShift r => false))

theorem layerFree_equivariant {r k : ℕ} (hr : 0 < r)
    (g : Site r) (x : FreeBinaryShift r) :
    layerFree (k := k) hr (shiftFree g x) = shiftFree (layerSite g) (layerFree hr x) := by
  apply Subtype.ext
  funext z
  change layerExtension (shift g x.val) z = layerExtension x.val (z - layerSite g)
  simp [layerExtension, shift]

/-- Add unit sides on the last coordinate block. -/
def padBox {r k : ℕ} (R : Box r) : Box (r + k) :=
  Fin.append R 1

/-- Delete the last coordinate block of a box. -/
def dropBox {r k : ℕ} (R : Box (r + k)) : Box r :=
  fun i => R (i.castAdd k)

@[simp] theorem dropBox_padBox {r k : ℕ} (R : Box r) :
    dropBox (padBox (k := k) R) = R := by
  funext i
  exact Fin.append_left _ _ _

def padBoxEmbedding (r k : ℕ) : Box r ↪ Box (r + k) where
  toFun := padBox
  inj' := by
    intro A B h
    have e := congrArg (dropBox (r := r) (k := k)) h
    simpa using e

def padPalette {r : ℕ} (P : Finset (Box r)) (k : ℕ) : Finset (Box (r + k)) :=
  P.map (padBoxEmbedding r k)

theorem paddedBox_right {r k : ℕ} {P : Finset (Box r)} {R : Box (r + k)}
    (hR : R ∈ padPalette P k) (i : Fin k) : R (i.natAdd r) = 1 := by
  obtain ⟨A, _, rfl⟩ := Finset.mem_map.mp hR
  exact Fin.append_right _ _ _

/-- Drop the unit-side coordinates of a label in a padded palette. -/
def restrictLabel {r k : ℕ} {P : Finset (Box r)} (l : TileLabel (padPalette P k)) :
    TileLabel P where
  tile := ⟨dropBox l.tile.val, by
    obtain ⟨A, hA, h⟩ := Finset.mem_map.mp l.tile.property
    change padBox A = l.tile.val at h
    rw [← h, dropBox_padBox]
    exact hA⟩
  offset := fun i => l.offset (i.castAdd k)

private def liftOffset {r k : ℕ} (R : Box (r + k)) (v : Offset (dropBox R)) :
    Offset R :=
  Fin.addCases v (fun i => ⟨0, (R (i.natAdd r)).pos⟩)

@[simp] private theorem liftOffset_left {r k : ℕ} (R : Box (r + k))
    (v : Offset (dropBox R)) (i : Fin r) :
    liftOffset R v (i.castAdd k) = v i :=
  Fin.addCases_left i

@[simp] private theorem liftOffset_right {r k : ℕ} (R : Box (r + k))
    (v : Offset (dropBox R)) (i : Fin k) :
    (liftOffset R v (i.natAdd r)).val = 0 := by
  simp [liftOffset]

private theorem paddedOffset_right_zero {r k : ℕ} {P : Finset (Box r)}
    (l : TileLabel (padPalette P k)) (i : Fin k) :
    (l.offset (i.natAdd r)).val = 0 := by
  have h : (l.offset (i.natAdd r)).val < 1 := by
    calc
      (l.offset (i.natAdd r)).val < (l.tile.val (i.natAdd r) : ℕ) :=
        (l.offset (i.natAdd r)).isLt
      _ = 1 := congrArg (fun n : ℕ+ => (n : ℕ)) (paddedBox_right l.tile.property i)
  omega

private theorem restrictLabel_liftOffset {r k : ℕ} {P : Finset (Box r)}
    (l : TileLabel (padPalette P k)) (v : Offset (restrictLabel l).tile.val) :
    restrictLabel (⟨l.tile, liftOffset _ v⟩ : TileLabel (padPalette P k)) =
      ⟨(restrictLabel l).tile, v⟩ := by
  have hv : (fun i : Fin r => liftOffset l.tile.val v (i.castAdd k)) = v := by
    funext i
    exact liftOffset_left _ _ _
  change TileLabel.mk (restrictLabel l).tile _ = _
  rw [hv]

private theorem layerSite_offset {r k : ℕ} {P : Finset (Box r)}
    (l : TileLabel (padPalette P k)) (u : Site r)
    (v : Offset (restrictLabel l).tile.val) :
    (layerSite (k := k) u) - offsetVector l.offset + offsetVector (liftOffset _ v) =
      layerSite (u - offsetVector (restrictLabel l).offset + offsetVector v) := by
  funext i
  refine Fin.addCases (fun j => ?_) (fun j => ?_) i
  · simp [layerSite, offsetVector, restrictLabel]
  · simp [layerSite, offsetVector, paddedOffset_right_zero l j]

/-- Restrict a tiling by padded boxes to the zero coordinate layer. -/
def restrictTiling {r k : ℕ} {P : Finset (Box r)}
    (x : TilingSpace (padPalette P k)) : TilingSpace P := by
  refine ⟨fun u => restrictLabel (x.val (layerSite u)), ?_⟩
  intro u v
  let l := x.val (layerSite u)
  change restrictLabel (x.val (layerSite (u - offsetVector (restrictLabel l).offset +
    offsetVector v))) = ⟨(restrictLabel l).tile, v⟩
  rw [← layerSite_offset l u v]
  have h := x.property (layerSite u) (liftOffset l.tile.val v)
  change x.val (layerSite u - offsetVector l.offset + offsetVector (liftOffset _ v)) =
    ⟨l.tile, liftOffset _ v⟩ at h
  rw [h]
  exact restrictLabel_liftOffset l v

theorem continuous_restrictTiling {r k : ℕ} {P : Finset (Box r)} :
    Continuous (restrictTiling (r := r) (k := k) (P := P)) := by
  apply Continuous.subtype_mk
  apply continuous_pi
  intro u
  have hlabel : Continuous (restrictLabel (r := r) (k := k) (P := P)) :=
    continuous_of_discreteTopology
  have hval : Continuous
      (Subtype.val : TilingSpace (padPalette P k) → Site (r + k) → TileLabel (padPalette P k)) :=
    continuous_subtype_val
  exact hlabel.comp ((continuous_apply (layerSite (k := k) u)).comp hval)

theorem restrictTiling_equivariant {r k : ℕ} {P : Finset (Box r)}
    (g : Site r) (x : TilingSpace (padPalette P k)) :
    restrictTiling (shiftTiling (layerSite g) x) = shiftTiling g (restrictTiling x) := by
  apply Subtype.ext
  funext u
  change restrictLabel (x.val (layerSite u - layerSite g)) =
    restrictLabel (x.val (layerSite (u - g)))
  have h : layerSite (k := k) u - layerSite g = layerSite (u - g) := by
    funext i
    refine Fin.addCases (fun j => ?_) (fun j => ?_) i <;> simp [layerSite]
  rw [h]

/-- Restriction to a coordinate layer, as in the classification manuscript. -/
theorem hasContinuousTiling_of_padPalette {r k : ℕ} (hr : 0 < r) {P : Finset (Box r)}
    (h : HasContinuousTiling (padPalette P k)) : HasContinuousTiling P := by
  obtain ⟨f, hcontinuous, hequiv⟩ := h
  refine ⟨fun x => restrictTiling (f (layerFree hr x)),
    continuous_restrictTiling.comp (hcontinuous.comp (continuous_layerFree hr)), ?_⟩
  intro g x
  change restrictTiling (f (layerFree hr (shiftFree g x))) =
    shiftTiling g (restrictTiling (f (layerFree hr x)))
  rw [layerFree_equivariant, hequiv, restrictTiling_equivariant]

end ContinuousRectangleTilings
