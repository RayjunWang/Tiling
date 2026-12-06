import Theorems.RectangleTilingsForeignAnnularChart
import Theorems.RectangleTilingsProjectedOverlapOutlet

/-! Route a literal stationary enclosure's annular charge into a late receiver. -/
set_option autoImplicit false
set_option maxHeartbeats 2900000
noncomputable section

namespace ContinuousRectangleTilings

private theorem foreignAnnularChart_farDepth (outer inner : HalfOpenLatticeBox 3)
    {fat : ℤ} (A : ExteriorFatChart fat (outer.finsetCells \ inner.finsetCells))
    (hFat : 0 < fat) (hNest : inner.IsNestedIn outer)
    (hRead : ∀ c, AnnularGridValid outer inner c → ∃ v, A.cell v = annularGridCell outer inner c)
    (axis : Fin 3) (side : Bool) (depth : ℤ) (hDepth : 0 < depth)
    (hCollar : if side then depth ≤ inner.lower axis - outer.lower axis
      else depth ≤ outer.upper axis - inner.upper axis) (v : Fin A.count)
    (hv : if side then (A.cell v).lower axis = outer.lower axis
      else (A.cell v).upper axis = outer.upper axis) :
    depth ≤ (A.cell v).upper axis - (A.cell v).lower axis := by
  let x := (A.cell v).lower
  have hx : x ∈ (A.cell v).cells := fun j => ⟨le_rfl, by
    change (A.cell v).lower j < (A.cell v).upper j
    have h := A.width v j
    omega⟩
  have hIn := A.cell_subset v (((A.cell v).mem_finsetCells_iff x).mpr hx)
  rw [← annularGridCells_cover hNest] at hIn
  obtain ⟨c, hc, hIn⟩ := Finset.mem_biUnion.mp hIn
  obtain ⟨u, hu⟩ := hRead c ((mem_annularGridChoices outer inner c).mp hc)
  have he : v = u := by
    by_contra h
    exact Set.disjoint_left.mp (A.disjoint h) hx (((A.cell u).mem_finsetCells_iff x).mp (hu ▸ hIn))
  rw [he, hu] at hv ⊢
  have hOrder := (hNest axis).2.1
  cases hs : side <;> simp only [hs, Bool.false_eq_true, if_false, if_true] at hCollar hv
  all_goals
    cases hc : c axis with
    | none => simp only [annularGridCell, hc, annularGridInterval] at hv; omega
    | some b =>
      cases b <;> simp only [annularGridCell, hc, annularGridInterval] at hv ⊢ <;> omega

/-- No neutrality is needed of the raw stationary rod or its outward
coarse enclosure. A free side of its checked 27-cell clipped annulus
supplies the outgoing positive packet into the assigned wide neighbor. -/
theorem TwoAxisCondition.exists_positiveStationaryAnnularOutlet_three
    {Q : Finset (Box 3)} (hQ : TwoAxisCondition Q) :
    ∃ D : ℕ, 0 < D ∧ ∀ (M : ℕ+) (_hM : ∀ R ∈ Q, ∀ j, (R j : ℕ) ∣ (M : ℕ)),
      D ≤ (M : ℕ) → ∃ minimum : ℕ, 0 < minimum ∧
      ∀ a : ℕ, minimum ≤ a → Nat.ModEq (M : ℕ) a 1 →
      ∀ N : ℕ, 27 ≤ N → ∃ K fat clear : ℕ, 0 < fat ∧ 0 < clear ∧
      ∀ gap height : ℕ, clear ≤ gap → a * M + gap ≤ height →
      ∀ (R raw receiver : HalfOpenLatticeBox 3) (i : Fin 3) (side : Bool),
      raw.IsNestedIn R → ProjectedRodExterior.NonspanningTwo R raw →
      (∀ j, (fat : ℤ) ≤ raw.upper j - raw.lower j) →
      (∀ j, raw.lower j - R.lower j = 0 ∨ (fat : ℤ) ≤ raw.lower j - R.lower j) →
      (∀ j, R.upper j - raw.upper j = 0 ∨ (fat : ℤ) ≤ R.upper j - raw.upper j) →
      (if side then ((a * M + gap : ℕ) : ℤ) ≤ raw.lower i - R.lower i
        else ((a * M + gap : ℕ) : ℤ) ≤ R.upper i - raw.upper i) →
      (∀ j ≠ i, (((N * projectedOutletWindowWidth M a K gap : ℕ) : ℤ)) <
        min (R.upper j) (receiver.upper j) - max (R.lower j) (receiver.lower j)) →
      ∃ X : ExteriorReceiver Q M a K gap R,
        X.axis = i ∧ X.reflected = side ∧ X.height = height ∧
        (∀ j ≠ i, receiver.lower j ≤ X.frame.frame.box.lower j ∧
          X.frame.frame.box.upper j ≤ receiver.upper j) ∧
        FiniteRegionTiling Q ((R.finsetCells \ raw.finsetCells) ∪ X.output) ∧
        finiteRegionCharge Q X.output = -finiteRegionCharge Q (R.finsetCells \ raw.finsetCells) := by
  obtain ⟨D, hD, solve⟩ := hQ.exists_positiveProjectedOverlapOutlet_three
  refine ⟨D, hD, fun M hM hDM => ?_⟩
  obtain ⟨minimum, hMin, solve⟩ := solve M hM hDM
  refine ⟨minimum, hMin, fun a ha hMod N hN => ?_⟩
  obtain ⟨K, fat, clear, hFat, hClear, solve⟩ := solve a ha hMod N
  refine ⟨K, fat, clear, hFat, hClear, ?_⟩
  intro gap height hGap hHeight R raw receiver i side hNest hNonspan hInner hLower hUpper hCollar hWide
  have hFat' := Int.natCast_pos.mpr hFat
  have hDepth : 0 < ((a * M + gap : ℕ) : ℤ) := Int.natCast_pos.mpr (Nat.add_pos_right _ (hClear.trans_le hGap))
  have hPos (j : Fin 3) : R.lower j < R.upper j := by
    have h := hNest j
    have hw := hInner j
    omega
  obtain ⟨A, hCount, hRead⟩ := exists_foreignAnnularChart_with_cells R raw fat hFat' hNest
    hInner hLower hUpper hNonspan
  have hFree (x : Site 3) (hx : x ∈ R.finsetCells)
      (hFace : if side then x i = R.lower i else x i + 1 = R.upper i) :
      x ∈ R.finsetCells \ raw.finsetCells := by
    refine Finset.mem_sdiff.mpr ⟨hx, fun hy => ?_⟩
    have h := (raw.mem_finsetCells_iff x).mp hy i
    cases side <;> simp only [Bool.false_eq_true, if_false, if_true] at hFace hCollar <;> omega
  exact solve gap height hGap hHeight R A R receiver i side (hCount.trans hN)
    Finset.sdiff_subset (fun j => ⟨le_rfl, (hPos j).le, le_rfl⟩) hPos (by cases side <;> rfl) hFree
    (foreignAnnularChart_farDepth R raw A hFat' hNest hRead i side _ hDepth hCollar)
    (fun j hj => (Int.ofNat_le.mpr (Nat.mul_le_mul_right _ (hCount.trans hN))).trans_lt (hWide j hj))

end ContinuousRectangleTilings
