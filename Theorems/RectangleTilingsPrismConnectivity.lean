import Theorems.RectangleTilingsTerminalEscapeExterior

/-! Literal lattice connectivity of a prism over a connected finite region. -/

set_option autoImplicit false
set_option maxHeartbeats 1600000
noncomputable section

namespace ContinuousRectangleTilings.TerminalEscapes

def liftSite (z : ℤ) (p : Site 2) : Site 3 := Fin.cons z p

theorem liftSite_adjacent (z : ℤ) {p q : Site 2} (h : LatticeUnitAdjacent p q) :
    LatticeUnitAdjacent (liftSite z p) (liftSite z q) := by
  obtain ⟨j, hj, he⟩ := h
  refine ⟨j.succ, ?_, ?_⟩
  · simpa only [liftSite, Fin.cons_succ] using hj
  · intro k
    refine Fin.cases (fun _ => rfl) (fun i hk => ?_) k
    change p i = q i
    exact he i (fun hi => hk (congrArg Fin.succ hi))

theorem prism_normal_path (start : ℤ) (height : ℕ) (hHeight : 0 < height)
    (U : Finset (Site 2)) (p : Site 3) (hp : p ∈ tailPrismCells start height U) :
    Relation.ReflTransGen (RegionUnitAdjacent (tailPrismCells start height U)) p
      (liftSite start (fun j => p j.succ)) := by
  let q : Site 2 := fun j => p j.succ
  let C := tailPrismBox start height (lineBox q q)
  have hP := (mem_tailPrismCells start height U p).mp hp
  have hPos : start < start + (height : ℤ) := by
    have hh : (0 : ℤ) < height := Int.natCast_pos.mpr hHeight
    omega
  have hSub : C.finsetCells ⊆ tailPrismCells start height U := by
    intro z hz
    rw [show C.finsetCells = tailPrismCells start height (lineBox q q).finsetCells from (tailPrismCells_box _ _ _).symm] at hz
    obtain ⟨hzL, hzU, hzQ⟩ := (mem_tailPrismCells _ _ _ z).mp hz
    have he : (fun j => z j.succ) = q := by
      funext j
      have hj := (((lineBox q q).mem_finsetCells_iff _).mp hzQ) j
      change min (q j) (q j) ≤ z j.succ ∧ z j.succ < max (q j) (q j) + 1 at hj
      rw [min_self, max_self] at hj
      omega
    exact (mem_tailPrismCells _ _ _ z).mpr ⟨hzL, hzU, he ▸ hP.2.2⟩
  have hpC : p ∈ C.finsetCells := by
    rw [show C.finsetCells = tailPrismCells start height (lineBox q q).finsetCells from (tailPrismCells_box _ _ _).symm]
    exact (mem_tailPrismCells _ _ _ p).mpr ⟨hP.1, hP.2.1, line_source_mem q q⟩
  have hqC : liftSite start q ∈ C.finsetCells := by
    rw [show C.finsetCells = tailPrismCells start height (lineBox q q).finsetCells from (tailPrismCells_box _ _ _).symm]
    apply (mem_tailPrismCells _ _ _ _).mpr
    refine ⟨by simp [liftSite], by simpa [liftSite] using hPos, ?_⟩
    simpa only [liftSite, Fin.cons_succ] using line_source_mem q q
  apply Relation.ReflTransGen.mono ?_ (C.unit_connected ((C.mem_finsetCells_iff _).mp hpC) ((C.mem_finsetCells_iff _).mp hqC))
  intro x z h
  exact ⟨hSub ((C.mem_finsetCells_iff _).mpr h.1), hSub ((C.mem_finsetCells_iff _).mpr h.2.1), h.2.2⟩

theorem prism_unit_connected (start : ℤ) (height : ℕ) (hHeight : 0 < height)
    (U : Finset (Site 2))
    (hConnected : ∀ p ∈ U, ∀ q ∈ U, Relation.ReflTransGen (RegionUnitAdjacent U) p q)
    (p r : Site 3) (hp : p ∈ tailPrismCells start height U) (hr : r ∈ tailPrismCells start height U) :
    Relation.ReflTransGen (RegionUnitAdjacent (tailPrismCells start height U)) p r := by
  have hp' := (mem_tailPrismCells _ _ _ _).mp hp
  have hr' := (mem_tailPrismCells _ _ _ _).mp hr
  have hPos : start < start + (height : ℤ) := by have hh : (0 : ℤ) < height := Int.natCast_pos.mpr hHeight; omega
  have hBase := hConnected (fun j => p j.succ) hp'.2.2 (fun j => r j.succ) hr'.2.2
  have hMid : Relation.ReflTransGen (RegionUnitAdjacent (tailPrismCells start height U))
      (liftSite start (fun j => p j.succ)) (liftSite start (fun j => r j.succ)) := by
    apply Relation.ReflTransGen.lift (liftSite start) ?_ hBase
    intro x z h
    refine ⟨?_, ?_, liftSite_adjacent start h.2.2⟩
    · apply (mem_tailPrismCells _ _ _ _).mpr
      exact ⟨by simp [liftSite], by simpa [liftSite] using hPos, by simpa [liftSite] using h.1⟩
    · apply (mem_tailPrismCells _ _ _ _).mpr
      exact ⟨by simp [liftSite], by simpa [liftSite] using hPos, by simpa [liftSite] using h.2.1⟩
  exact ((prism_normal_path start height hHeight U p hp).trans hMid).trans
    (Relation.ReflTransGen.symmetric (RegionUnitAdjacent.symm _) (prism_normal_path start height hHeight U r hr))

end ContinuousRectangleTilings.TerminalEscapes
