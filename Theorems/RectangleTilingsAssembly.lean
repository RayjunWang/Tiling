import Theorems.RectangleTilingsAxisBands
import Theorems.RectangleTilingsCoarsePartition

/-!
# Assembly of prescribed and locally filled tiles

Choose a finite tiling from the region in coordinates relative to its chart.
Using the same choice for equal normalized regions makes the resulting
assignment equivariant.
-/

set_option autoImplicit false
open scoped Topology

namespace ContinuousRectangleTilings

variable {d : ℕ} {P : Finset (Box d)}

namespace AnchoredBox

def translate (g : Site d) (A : AnchoredBox P) : AnchoredBox P :=
  ⟨A.tile, g + A.anchor⟩

theorem mem_translate_iff (A : AnchoredBox P) (g u : Site d) :
    g + u ∈ (A.translate g).cells ↔ u ∈ A.cells := by
  simp only [mem_cells_iff, translate, add_assoc, add_right_inj]

theorem translate_add (A : AnchoredBox P) (g a : Site d) :
    (A.translate a).translate g = A.translate (g + a) := by
  cases A
  simp [translate, add_assoc]

private theorem offsetVector_injective (R : Box d) :
    Function.Injective (@offsetVector d R) := by
  intro a b h
  funext i
  apply Fin.ext
  exact Int.ofNat_inj.mp (congrFun h i)

noncomputable def label (A : AnchoredBox P) (u : Site d) (hu : u ∈ A.cells) : TileLabel P :=
  ⟨A.tile, ((A.mem_cells_iff u).mp hu).choose⟩

theorem anchor_add_label_offset (A : AnchoredBox P) (u : Site d) (hu : u ∈ A.cells) :
    A.anchor + offsetVector (A.label u hu).offset = u :=
  ((A.mem_cells_iff u).mp hu).choose_spec

theorem label_of_anchor_add_offset (A : AnchoredBox P) (o : Offset A.tile.val)
    (u : Site d) (h : u ∈ A.cells) (ho : A.anchor + offsetVector o = u) :
    A.label u h = ⟨A.tile, o⟩ := by
  have h' := (A.anchor_add_label_offset u h).trans ho.symm
  exact congrArg (TileLabel.mk A.tile)
    ((offsetVector_injective A.tile.val) (add_left_cancel h'))

theorem label_translate (A : AnchoredBox P) (g u : Site d) (hu : u ∈ A.cells)
    (h : g + u ∈ (A.translate g).cells) : (A.translate g).label (g + u) h = A.label u hu := by
  let o := (A.label u hu).offset
  have h0 : A.anchor + offsetVector o = u := A.anchor_add_label_offset u hu
  have h1 : (A.translate g).anchor + offsetVector o = g + u := by
    change g + A.anchor + offsetVector o = g + u
    rw [add_assoc, h0]
  exact (A.translate g).label_of_anchor_add_offset o (g + u) h h1

end AnchoredBox

open scoped BigOperators

/-- Translating a finite region multiplies its charge by its translation
monomial. -/
theorem finiteRegionCharge_translate_image (U : Finset (Site d)) (g : Site d) :
    finiteRegionCharge P (U.image (fun u => g + u)) =
      Ideal.Quotient.mk (rectangleChargeIdeal P) (latticeMonomial g) * finiteRegionCharge P U := by
  classical
  unfold finiteRegionCharge
  rw [Finset.sum_image (fun x _ y _ he => add_left_cancel he), Finset.mul_sum]
  simp only [latticeMonomial_add, map_mul]

/-- A coherent locally constant assignment of anchored boxes to sites gives
the required continuous equivariant type-and-offset tiling. -/
theorem hasContinuousTiling_of_anchored_assignment
    (A : FreeBinaryShift d → Site d → AnchoredBox P)
    (hcontains : ∀ x u, u ∈ (A x u).cells)
    (hagrees : ∀ x u v, v ∈ (A x u).cells → A x v = A x u)
    (hlocal : ∀ x u, ∀ᶠ y in 𝓝 x, A y u = A x u)
    (hshift : ∀ g x u, A (shiftFree g x) (g + u) = (A x u).translate g) :
    HasContinuousTiling P := by
  let label (x : FreeBinaryShift d) (u : Site d) := (A x u).label u (hcontains x u)
  have hlegal (x : FreeBinaryShift d) : IsTiling (label x) := by
    intro u o
    change label x (u - offsetVector (label x u).offset + offsetVector o) =
      ⟨(A x u).tile, o⟩
    have ha : u - offsetVector (label x u).offset = (A x u).anchor := by
      have he := (A x u).anchor_add_label_offset u (hcontains x u)
      change (A x u).anchor + offsetVector (label x u).offset = u at he
      exact (eq_sub_iff_add_eq.mpr he).symm
    rw [ha]
    let v := (A x u).anchor + offsetVector o
    have hv : v ∈ (A x u).cells := ⟨o, rfl⟩
    have hAv := hagrees x u v hv
    change (A x v).label v (hcontains x v) = ⟨(A x u).tile, o⟩
    have he (C : AnchoredBox P) (hC : v ∈ C.cells) (heq : C = A x u) :
        C.label v hC = ⟨(A x u).tile, o⟩ := by
      subst C
      exact (A x u).label_of_anchor_add_offset o v hv rfl
    exact he (A x v) (hcontains x v) hAv
  let f (x : FreeBinaryShift d) : TilingSpace P := ⟨label x, hlegal x⟩
  refine ⟨f, ?_, ?_⟩
  · apply Continuous.subtype_mk
    apply continuous_pi
    intro u
    apply continuous_iff_continuousAt.mpr
    intro x
    apply (continuousAt_const (y := label x u)).congr
    filter_upwards [hlocal x u] with y hy
    have he (C : AnchoredBox P) (hC : u ∈ C.cells) (heq : C = A x u) :
        C.label u hC = label x u := by
      subst C
      rfl
    exact (he (A y u) (hcontains y u) hy).symm
  · intro g x
    apply Subtype.ext
    funext w
    let u := w - g
    have hw : g + u = w := by dsimp [u]; abel
    change label (shiftFree g x) w = label x u
    rw [← hw]
    change (A (shiftFree g x) (g + u)).label (g + u) (hcontains _ _) =
      (A x u).label u (hcontains _ _)
    have he (C : AnchoredBox P) (hC : g + u ∈ C.cells) (heq : C = (A x u).translate g) :
        C.label (g + u) hC = (A x u).label u (hcontains x u) := by
      subst C
      exact (A x u).label_translate g u (hcontains x u) hC
    exact he _ _ (hshift g x u)

namespace FiniteRegionTiling

private theorem exists_covering_tile {U : Finset (Site d)}
    (h : FiniteRegionTiling P U) {u : Site d} (hu : u ∈ U) :
    ∃ A ∈ h.choose, u ∈ A.finsetCells := by
  rw [← h.choose_spec.2] at hu
  exact Finset.mem_biUnion.mp hu

/-- The selected tile depends on the finite region and the relative site. -/
noncomputable def regionTile (U : Finset (Site d)) (u : Site d) : Option (AnchoredBox P) := by
  classical
  exact if h : FiniteRegionTiling P U ∧ u ∈ U then
    some (exists_covering_tile h.1 h.2).choose
  else none

theorem regionTile_spec {U : Finset (Site d)} (h : FiniteRegionTiling P U)
    {u : Site d} (hu : u ∈ U) :
    ∃ A ∈ h.choose, u ∈ A.finsetCells ∧ regionTile (P := P) U u = some A := by
  let ⟨hA, huA⟩ := (exists_covering_tile h hu).choose_spec
  refine ⟨(exists_covering_tile h hu).choose, hA, huA, ?_⟩
  classical
  simp only [regionTile, dif_pos (show FiniteRegionTiling P U ∧ u ∈ U from ⟨h, hu⟩)]

private theorem covering_tile_subset {U : Finset (Site d)} (h : FiniteRegionTiling P U)
    {A : AnchoredBox P} (hA : A ∈ h.choose) : A.finsetCells ⊆ U := by
  intro u hu
  rw [← h.choose_spec.2]
  exact Finset.mem_biUnion.mpr ⟨A, hA, hu⟩

theorem regionTile_agrees {U : Finset (Site d)} (h : FiniteRegionTiling P U)
    {A : AnchoredBox P} (hA : A ∈ h.choose) {v : Site d} (hv : v ∈ A.cells) :
    regionTile (P := P) U v = some A := by
  have hv' := (A.mem_finsetCells_iff v).mpr hv
  obtain ⟨B, hB, hvB, he⟩ := regionTile_spec h (covering_tile_subset h hA hv')
  have hab : A = B := by
    by_contra hne
    exact Finset.disjoint_left.mp (h.choose_spec.1 hA hB hne) hv' hvB
  simpa only [← hab] using he

end FiniteRegionTiling

/-- Finish an equivariant local partial tiling by filling its finite
residual regions. For an uncovered site, its chart gives a common origin
and translated region for every site of its residual piece. -/
theorem hasContinuousTiling_of_residual_fillings
    (prescribed : FreeBinaryShift d → Site d → Option (AnchoredBox P))
    (origin : FreeBinaryShift d → Site d → Site d)
    (region : FreeBinaryShift d → Site d → Finset (Site d))
    (hprescribed : ∀ x u A, prescribed x u = some A →
      u ∈ A.cells ∧ ∀ v ∈ A.cells, prescribed x v = some A)
    (hchart : ∀ x u, prescribed x u = none →
      u - origin x u ∈ region x u ∧
      ∀ v ∈ region x u, prescribed x (origin x u + v) = none ∧
        origin x (origin x u + v) = origin x u ∧ region x (origin x u + v) = region x u)
    (hfill : ∀ x u, prescribed x u = none → FiniteRegionTiling P (region x u))
    (hlocal : ∀ x u, ∀ᶠ y in 𝓝 x, prescribed y u = prescribed x u ∧
      origin y u = origin x u ∧ region y u = region x u)
    (hshift : ∀ g x u, prescribed (shiftFree g x) (g + u) =
        (prescribed x u).map (AnchoredBox.translate g) ∧
      origin (shiftFree g x) (g + u) = g + origin x u ∧
      region (shiftFree g x) (g + u) = region x u) :
    HasContinuousTiling P := by
  classical
  let choice (x : FreeBinaryShift d) (u : Site d) : Option (AnchoredBox P) :=
    match prescribed x u with
    | some A => some A
    | none => (FiniteRegionTiling.regionTile (P := P) (region x u) (u - origin x u)).map
        (AnchoredBox.translate (origin x u))
  have hchoice (x : FreeBinaryShift d) (u : Site d) :
      ∃ A, choice x u = some A ∧ u ∈ A.cells ∧ ∀ v ∈ A.cells, choice x v = some A := by
    cases hp : prescribed x u with
    | some A =>
      obtain ⟨hu, hA⟩ := hprescribed x u A hp
      exact ⟨A, by simp [choice, hp], hu, fun v hv => by simp [choice, hA v hv]⟩
    | none =>
      obtain ⟨hu, hdata⟩ := hchart x u hp
      let hU := hfill x u hp
      obtain ⟨A, hA, huA, hsel⟩ := FiniteRegionTiling.regionTile_spec hU hu
      let a := origin x u
      refine ⟨A.translate a, by simp [choice, hp, hsel, a], ?_, ?_⟩
      · have h0 := (A.mem_translate_iff a (u - a)).mpr
          ((A.mem_finsetCells_iff (u - a)).mp huA)
        rwa [show a + (u - a) = u by abel] at h0
      · intro w hw
        let v := w - a
        have hav : a + v = w := by dsimp [v]; abel
        have hv : v ∈ A.cells := (A.mem_translate_iff a v).mp (hav ▸ hw)
        have hvA := (A.mem_finsetCells_iff v).mpr hv
        have hvU := FiniteRegionTiling.covering_tile_subset hU hA hvA
        obtain ⟨hpre, ho, hr⟩ := hdata v hvU
        rw [hav] at hpre ho hr
        have hsel' := FiniteRegionTiling.regionTile_agrees hU hA hv
        simp only [choice, hpre, hr, ho]
        change (FiniteRegionTiling.regionTile (P := P) (region x u) v).map
          (AnchoredBox.translate a) = some (A.translate a)
        rw [hsel', Option.map_some]
  let A (x : FreeBinaryShift d) (u : Site d) := (hchoice x u).choose
  have hA (x : FreeBinaryShift d) (u : Site d) := (hchoice x u).choose_spec
  refine hasContinuousTiling_of_anchored_assignment A (fun x u => (hA x u).2.1) ?_ ?_ ?_
  · intro x u v hv
    exact Option.some.inj (((hA x v).1).symm.trans ((hA x u).2.2 v hv))
  · intro x u
    filter_upwards [hlocal x u] with y hy
    have he : choice y u = choice x u := by
      simp only [choice, hy.1, hy.2.1, hy.2.2]
    exact Option.some.inj (((hA y u).1).symm.trans (he.trans (hA x u).1))
  · intro g x u
    obtain ⟨hp, ho, hr⟩ := hshift g x u
    have he : choice (shiftFree g x) (g + u) = (choice x u).map (AnchoredBox.translate g) := by
      change _ = _
      simp only [choice, hp, ho, hr, add_sub_add_left_eq_sub]
      cases prescribed x u with
      | some B => rfl
      | none =>
        simp only [Option.map_none, Option.map_map, Function.comp_def, AnchoredBox.translate_add]
    rw [(hA (shiftFree g x) (g + u)).1, (hA x u).1] at he
    exact Option.some.inj he

namespace RegulatedFaceFamily

/-- The uncovered cells in the coarse box, measured from its lower corner. -/
noncomputable def residualCells {nearFactor gap : ℕ} (F : RegulatedFaceFamily d nearFactor gap)
    (prescribed : FreeBinaryShift d → Site d → Option (AnchoredBox P))
    (x : FreeBinaryShift d) (u : Site d) : Finset (Site d) := by
  classical
  let B := F.boxAt x u
  exact (B.finsetCells.filter (fun v => prescribed x v = none)).image (fun v => v - B.lower)

theorem mem_residualCells {nearFactor gap : ℕ} (F : RegulatedFaceFamily d nearFactor gap)
    (prescribed : FreeBinaryShift d → Site d → Option (AnchoredBox P))
    (x : FreeBinaryShift d) (u v : Site d) :
    v ∈ F.residualCells prescribed x u ↔
      (F.boxAt x u).lower + v ∈ (F.boxAt x u).finsetCells ∧
      prescribed x ((F.boxAt x u).lower + v) = none := by
  classical
  simp only [residualCells, Finset.mem_image, Finset.mem_filter]
  constructor
  · rintro ⟨w, hw, rfl⟩
    rwa [show (F.boxAt x u).lower + (w - (F.boxAt x u).lower) = w by abel]
  · intro hv
    exact ⟨(F.boxAt x u).lower + v, hv, by abel⟩

/-- Exact charge supplied by the prescribed tiles leaves zero charge in
the normalized residual piece. -/
theorem residualCells_charge_eq_zero_of_prescribed_balance {nearFactor gap : ℕ}
    (F : RegulatedFaceFamily d nearFactor gap)
    (prescribed : FreeBinaryShift d → Site d → Option (AnchoredBox P))
    (x : FreeBinaryShift d) (u : Site d)
    (hbalance : finiteRegionCharge P ((F.boxAt x u).finsetCells.filter
      (fun v => prescribed x v ≠ none)) = finiteRegionCharge P (F.boxAt x u).finsetCells) :
    finiteRegionCharge P (F.residualCells prescribed x u) = 0 := by
  classical
  let B := F.boxAt x u
  let uncovered := B.finsetCells.filter (fun v => prescribed x v = none)
  let covered := B.finsetCells.filter (fun v => prescribed x v ≠ none)
  have hd : Disjoint uncovered covered := Finset.disjoint_left.mpr
    (fun _ h₁ h₂ => (Finset.mem_filter.mp h₂).2 (Finset.mem_filter.mp h₁).2)
  have htotal : uncovered ∪ covered = B.finsetCells := by
    ext v
    simp only [uncovered, covered, Finset.mem_union, Finset.mem_filter]
    tauto
  have hz := finiteRegionCharge_union P uncovered covered hd
  rw [htotal] at hz
  change finiteRegionCharge P covered = finiteRegionCharge P B.finsetCells at hbalance
  have hzero : finiteRegionCharge P uncovered = 0 := by
    apply add_right_cancel (b := finiteRegionCharge P covered)
    rw [← hz, zero_add, hbalance]
  change finiteRegionCharge P (uncovered.image (fun v => v - B.lower)) = 0
  have hfun : (fun v : Site d => v - B.lower) = fun v => -B.lower + v := by
    funext v
    abel
  rw [hfun, finiteRegionCharge_translate_image, hzero, mul_zero]

/-- Positive local fillings of the uncovered portions of the actual
regulated boxes yield a continuous tiling with the prescribed crossing tiles. -/
theorem hasContinuousTiling_of_box_fillings {nearFactor gap : ℕ}
    (F : RegulatedFaceFamily d nearFactor gap)
    (prescribed : FreeBinaryShift d → Site d → Option (AnchoredBox P))
    (hprescribed : ∀ x u A, prescribed x u = some A →
      u ∈ A.cells ∧ ∀ v ∈ A.cells, prescribed x v = some A)
    (hlocal : ∀ x u, ∀ᶠ y in 𝓝 x, prescribed y u = prescribed x u)
    (hshift : ∀ g x u, prescribed (shiftFree g x) (g + u) =
      (prescribed x u).map (AnchoredBox.translate g))
    (hfill : ∀ x u, prescribed x u = none →
      FiniteRegionTiling P (F.residualCells prescribed x u)) :
    HasContinuousTiling P := by
  classical
  refine hasContinuousTiling_of_residual_fillings prescribed (fun x u => (F.boxAt x u).lower)
    (F.residualCells prescribed) hprescribed ?_ hfill ?_ ?_
  · intro x u hu
    refine ⟨?_, fun v hv => ?_⟩
    · rw [F.mem_residualCells, show (F.boxAt x u).lower + (u - (F.boxAt x u).lower) = u by abel]
      exact ⟨(HalfOpenLatticeBox.mem_finsetCells_iff _ _).mpr (F.boxAt_contains x u), hu⟩
    · obtain ⟨hvB, hvpre⟩ := (F.mem_residualCells prescribed x u v).mp hv
      have he := F.boxAt_agrees_on_box x
        ((HalfOpenLatticeBox.mem_finsetCells_iff _ _).mp hvB)
      refine ⟨hvpre, congrArg HalfOpenLatticeBox.lower he, ?_⟩
      simp only [residualCells, he]
  · intro x u
    have hbox : ∀ᶠ y in 𝓝 x, F.boxAt y u = F.boxAt x u :=
      ((isOpen_discrete ({F.boxAt x u} : Set (HalfOpenLatticeBox d))).preimage
        (F.continuous_boxAt u)).mem_nhds (by simp)
    have hfin : ∀ᶠ y in 𝓝 x, ∀ v ∈ (F.boxAt x u).finsetCells,
        prescribed y v = prescribed x v :=
      (Filter.eventually_all_finset _).mpr (fun v _ => hlocal x v)
    filter_upwards [hlocal x u, hbox, hfin] with y hpre hb hf
    refine ⟨hpre, congrArg HalfOpenLatticeBox.lower hb, ?_⟩
    ext v
    rw [F.mem_residualCells, F.mem_residualCells, hb]
    exact and_congr_right fun hv => by rw [hf _ hv]
  · intro g x u
    refine ⟨hshift g x u, ?_, ?_⟩
    · exact congrArg HalfOpenLatticeBox.lower (F.boxAt_translate g x u)
    · ext v
      rw [F.mem_residualCells, F.mem_residualCells, F.boxAt_translate]
      change ((g + (F.boxAt x u).lower) + v ∈ ((F.boxAt x u).translate g).finsetCells ∧
        prescribed (shiftFree g x) ((g + (F.boxAt x u).lower) + v) = none) ↔ _
      rw [add_assoc, hshift]
      simp only [HalfOpenLatticeBox.mem_finsetCells_iff, HalfOpenLatticeBox.mem_translate_iff,
        Option.map_eq_none_iff]

end RegulatedFaceFamily

/-- If every sufficiently large ordinary box tiles, a regulated coarse
partition gives a continuous tiling of the free shift. -/
theorem hasContinuousTiling_of_eventual_box_fillings (cutoff : ℕ)
    (hfill : ∀ B : HalfOpenLatticeBox d, (∀ i, (cutoff : ℤ) ≤ B.upper i - B.lower i) →
      FiniteRegionTiling P B.finsetCells) :
    HasContinuousTiling P := by
  obtain ⟨F⟩ := exists_regulatedFaceFamily d 1 cutoff
  refine F.hasContinuousTiling_of_box_fillings (fun _ _ => none)
    (by simp) (fun _ _ => Filter.Eventually.of_forall fun _ => rfl)
    (fun _ _ _ => rfl) ?_
  intro x u _
  let B := F.boxAt x u
  have hregion : F.residualCells (P := P) (fun _ _ => none) x u =
      (B.translate (-B.lower)).finsetCells := by
    ext v
    rw [F.mem_residualCells, HalfOpenLatticeBox.mem_finsetCells_iff,
      HalfOpenLatticeBox.mem_finsetCells_iff]
    simp only [and_true]
    change B.lower + v ∈ B.cells ↔ v ∈ (B.translate (-B.lower)).cells
    have he := B.mem_translate_iff (-B.lower) (B.lower + v)
    rw [show -B.lower + (B.lower + v) = v by abel] at he
    exact he.symm
  rw [hregion]
  apply hfill
  intro i
  have hwidth := (F.boxAt_width x u i).1
  change (cutoff : ℤ) < B.upper i - B.lower i at hwidth
  change (cutoff : ℤ) ≤ (-B.lower i + B.upper i) - (-B.lower i + B.lower i)
  omega

end ContinuousRectangleTilings

