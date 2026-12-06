import Theorems.RectangleTilingsPreselectedTransverseLanes
import Theorems.RectangleTilingsFatFaceClearance

/-! Reveal original sources after their transverse lane envelopes are fixed. -/

set_option autoImplicit false
set_option maxHeartbeats 6500000
noncomputable section

namespace ContinuousRectangleTilings.PreselectedTransverseLanes

open scoped Classical

variable {ι κ : Type} {mesh M : ℕ+} {phase : Site 3} {movie : Fin 4}
  {ambient : HalfOpenLatticeBox 3} {I : Finset ι} {J : Finset κ}
  {obstacle : κ → HalfOpenLatticeBox 3} {side gap margin : ℕ}
  (L : PreselectedTransverseLanes mesh phase ambient I J obstacle side gap margin)

/-- This shift depends only on this key's revealed clip and the already
selected envelope, never on any other source or its emission time. -/
def sourceShift (slack : ℕ) (source : ι → PeriodicMovieClip M movie) (p : ι) : Site 3 :=
  fun j => if j = (source p).normal then 0 else
    residueLaneStart (M : ℕ) ((L.box (p, (source p).normal)).lower j + (slack : ℤ)) 0
      ((source p).footprint.lower j) 0 - (source p).footprint.lower j

theorem sourceShift_normal (slack : ℕ) (source : ι → PeriodicMovieClip M movie) (p : ι) :
    L.sourceShift slack source p (source p).normal = 0 := by simp only [sourceShift, if_true]

theorem sourceShift_periodic (slack : ℕ) (source : ι → PeriodicMovieClip M movie)
    (p : ι) (j : Fin 3) : (M : ℤ) ∣ L.sourceShift slack source p j := by
  by_cases hj : j = (source p).normal
  · simp only [sourceShift, if_pos hj, dvd_zero]
  · have ha := residueLaneStart_spec (M : ℕ) M.pos
      ((L.box (p, (source p).normal)).lower j + (slack : ℤ)) 0 ((source p).footprint.lower j) 0
    simpa only [sourceShift, if_neg hj, Nat.cast_zero, zero_mul, add_zero] using ha.2.2.symm.dvd

/-- Every original normal endpoint is preserved literally. -/
theorem sourceShift_normal_support (slack : ℕ) (source : ι → PeriodicMovieClip M movie) (p : ι) :
    ((source p).translateFootprint (L.sourceShift slack source p)).normalStart = (source p).normalStart ∧
      ((source p).translateFootprint (L.sourceShift slack source p)).normalLength = (source p).normalLength :=
  ⟨(source p).translateFootprint_normalStart _ (L.sourceShift_normal slack source p),
    (source p).translateFootprint_normalLength _⟩

/-- A residue correction of less than M fits inside its preselected room.
The two transverse gaps are at least the requested shell threshold. -/
theorem sourceShift_geometry (slack width : ℕ) (source : ι → PeriodicMovieClip M movie)
    (hRoom : width + (M : ℕ) + 2 * slack ≤ side)
    (hInside : ∀ p ∈ I, (source p).footprint.IsNestedIn ambient)
    (hWidth : ∀ p ∈ I, ∀ j ≠ (source p).normal,
      (source p).footprint.upper j - (source p).footprint.lower j ≤ (width : ℤ)) :
    ∀ p ∈ I,
      ((source p).translateFootprint (L.sourceShift slack source p)).footprint.IsNestedIn
        (L.box (p, (source p).normal)) ∧
      ∀ j ≠ (source p).normal,
        (L.box (p, (source p).normal)).lower j + (slack : ℤ) ≤
          ((source p).translateFootprint (L.sourceShift slack source p)).footprint.lower j ∧
        ((source p).translateFootprint (L.sourceShift slack source p)).footprint.upper j + (slack : ℤ) ≤
          (L.box (p, (source p).normal)).upper j := by
  intro p hp
  have hTrans (j : Fin 3) (hj : j ≠ (source p).normal) :
      (L.box (p, (source p).normal)).lower j + (slack : ℤ) ≤
        ((source p).translateFootprint (L.sourceShift slack source p)).footprint.lower j ∧
      ((source p).translateFootprint (L.sourceShift slack source p)).footprint.upper j + (slack : ℤ) ≤
        (L.box (p, (source p).normal)).upper j := by
    have ha := residueLaneStart_spec (M : ℕ) M.pos
      ((L.box (p, (source p).normal)).lower j + (slack : ℤ)) 0 ((source p).footprint.lower j) 0
    simp only [Nat.cast_zero, zero_mul, add_zero] at ha
    have hs := L.transverse_width (p, (source p).normal) hp j hj
    have hw := hWidth p hp j hj
    have hr := Int.ofNat_le.mpr hRoom
    push_cast at hr
    change _ ≤ L.sourceShift slack source p j + (source p).footprint.lower j ∧
      L.sourceShift slack source p j + (source p).footprint.upper j + (slack : ℤ) ≤ _
    simp only [sourceShift, if_neg hj]
    omega
  refine ⟨?_, hTrans⟩
  intro j
  have ho := (source p).ordered j
  by_cases hj : j = (source p).normal
  · subst j
    change (L.box (p, (source p).normal)).lower (source p).normal ≤
        L.sourceShift slack source p (source p).normal + (source p).footprint.lower (source p).normal ∧
      L.sourceShift slack source p (source p).normal + (source p).footprint.lower (source p).normal ≤
        L.sourceShift slack source p (source p).normal + (source p).footprint.upper (source p).normal ∧
      L.sourceShift slack source p (source p).normal + (source p).footprint.upper (source p).normal ≤
        (L.box (p, (source p).normal)).upper (source p).normal
    rw [L.sourceShift_normal, zero_add, zero_add, L.normal_lower _ hp, L.normal_upper _ hp]
    exact hInside p hp (source p).normal
  · have ht := hTrans j hj
    have hn := Int.natCast_nonneg slack
    change (L.box (p, (source p).normal)).lower j ≤
        L.sourceShift slack source p j + (source p).footprint.lower j ∧
      L.sourceShift slack source p j + (source p).footprint.lower j ≤
        L.sourceShift slack source p j + (source p).footprint.upper j ∧
      L.sourceShift slack source p j + (source p).footprint.upper j ≤
        (L.box (p, (source p).normal)).upper j
    change _ ≤ L.sourceShift slack source p j + (source p).footprint.lower j ∧
      L.sourceShift slack source p j + (source p).footprint.upper j + (slack : ℤ) ≤ _ at ht
    exact ⟨by omega, by omega, by omega⟩

private theorem separated_nested {A B E F : HalfOpenLatticeBox 3} {g : ℤ}
    (h : E.SeparatedBy F g) (hA : A.IsNestedIn E) (hB : B.IsNestedIn F) : A.SeparatedBy B g := by
  obtain ⟨j, hj | hj⟩ := h
  · exact ⟨j, Or.inl (by have ha := hA j; have hb := hB j; omega)⟩
  · exact ⟨j, Or.inr (by have ha := hA j; have hb := hB j; omega)⟩

/-- Once actual emissions are known, their independently selected addresses
form the usual globally fixed parking certificate. The supplied original
source guard is geometric, and no positive filling is a premise. -/
def toParking_of_placedSourceClearance (slack width : ℕ) (source : ι → PeriodicMovieClip M movie)
    (hRoom : width + (M : ℕ) + 2 * slack ≤ side)
    (hInside : ∀ p ∈ I, (source p).footprint.IsNestedIn ambient)
    (hWidth : ∀ p ∈ I, ∀ j ≠ (source p).normal,
      (source p).footprint.upper j - (source p).footprint.lower j ≤ (width : ℤ))
    (hOriginal : ∀ p ∈ I, ∀ q ∈ I,
      ((source p).translateFootprint (L.sourceShift slack source p)).footprint.SeparatedBy
        (source q).footprint (gap : ℤ)) :
    FixedRunParking M movie ambient I source J obstacle gap margin where
  shift := L.sourceShift slack source
  shift_periodic := fun p _ j => L.sourceShift_periodic slack source p j
  normal_fixed := fun p _ => L.sourceShift_normal slack source p
  nested := by
    intro p hp j
    have ha := (L.sourceShift_geometry slack width source hRoom hInside hWidth p hp).1 j
    have hb := L.nested (p, (source p).normal) hp j
    exact ⟨hb.1.trans ha.1, ha.2.1, ha.2.2.trans hb.2.2⟩
  transverse_margin := by
    intro p hp j hj
    have ha := (L.sourceShift_geometry slack width source hRoom hInside hWidth p hp).1 j
    have hb := L.transverse_margin (p, (source p).normal) hp j hj
    exact ⟨hb.1.trans ha.1, by have hh := ha.2.2; omega⟩
  clears_obstacles := by
    intro p hp q hq
    obtain ⟨j, hj | hj⟩ := L.clears_obstacles (p, (source p).normal) hp q hq
    · exact ⟨j, Or.inl (by
        have ha := (L.sourceShift_geometry slack width source hRoom hInside hWidth p hp).1 j
        omega)⟩
    · exact ⟨j, Or.inr (by
        have ha := (L.sourceShift_geometry slack width source hRoom hInside hWidth p hp).1 j
        omega)⟩
  clears_sources := hOriginal
  separated := by
    intro p hp q hq hn
    have hne : (p, (source p).normal) ≠ (q, (source q).normal) :=
      fun h => hn (congrArg Prod.fst h)
    apply separated_nested (L.separated
      (Finset.mem_product.mpr ⟨hp, Finset.mem_univ _⟩)
      (Finset.mem_product.mpr ⟨hq, Finset.mem_univ _⟩)
      hne)
    · exact (L.sourceShift_geometry slack width source hRoom hInside hWidth p hp).1
    · exact (L.sourceShift_geometry slack width source hRoom hInside hWidth q hq).1

/-- The old stronger guard-coverage interface remains available. -/
def toParking_of_sourceClearance (slack width : ℕ) (source : ι → PeriodicMovieClip M movie)
    (hRoom : width + (M : ℕ) + 2 * slack ≤ side)
    (hInside : ∀ p ∈ I, (source p).footprint.IsNestedIn ambient)
    (hWidth : ∀ p ∈ I, ∀ j ≠ (source p).normal,
      (source p).footprint.upper j - (source p).footprint.lower j ≤ (width : ℤ))
    (hOriginal : ∀ p ∈ I, ∀ q ∈ I,
      (L.box (p, (source p).normal)).SeparatedBy (source q).footprint (gap : ℤ)) :
    FixedRunParking M movie ambient I source J obstacle gap margin :=
  L.toParking_of_placedSourceClearance slack width source hRoom hInside hWidth (by
    intro p hp q hq
    obtain ⟨j, hj | hj⟩ := hOriginal p hp q hq
    · exact ⟨j, Or.inl (by
        have ha := (L.sourceShift_geometry slack width source hRoom hInside hWidth p hp).1 j
        omega)⟩
    · exact ⟨j, Or.inr (by
        have ha := (L.sourceShift_geometry slack width source hRoom hInside hWidth p hp).1 j
        omega)⟩)

/-- In a full-normal reserved envelope, genuine disjointness from an
original positive source is witnessed on a transverse coordinate. -/
theorem transverse_avoidance_of_disjoint_sources (source : ι → PeriodicMovieClip M movie)
    (hSide : 0 < side)
    (hInside : ∀ p ∈ I, (source p).footprint.IsNestedIn ambient)
    (hPositive : ∀ p ∈ I, ∀ j, (source p).footprint.lower j < (source p).footprint.upper j)
    (hDisjoint : ∀ p ∈ I, ∀ q ∈ I,
      Disjoint (L.box (p, (source p).normal)).finsetCells (source q).footprint.finsetCells) :
    ∀ p ∈ I, ∀ q ∈ I, ∃ j : Fin 3, j ≠ (source p).normal ∧
      ((L.box (p, (source p).normal)).upper j ≤ (source q).footprint.lower j ∨
        (source q).footprint.upper j ≤ (L.box (p, (source p).normal)).lower j) := by
  intro p hp q hq
  have hEnvelope (j : Fin 3) :
      (L.box (p, (source p).normal)).lower j < (L.box (p, (source p).normal)).upper j := by
    by_cases hj : j = (source p).normal
    · subst j
      rw [L.normal_lower _ hp, L.normal_upper _ hp]
      change ambient.lower (source p).normal < ambient.upper (source p).normal
      have hh := hInside q hq (source p).normal
      have hpos := hPositive q hq (source p).normal
      omega
    · have hw := L.transverse_width (p, (source p).normal) hp j hj
      have hs := Int.natCast_pos.mpr hSide
      omega
  have hSet : Disjoint (L.box (p, (source p).normal)).cells (source q).footprint.cells := by
    apply Set.disjoint_left.mpr
    intro x hx hy
    exact Finset.disjoint_left.mp (hDisjoint p hp q hq)
      (((L.box (p, (source p).normal)).mem_finsetCells_iff x).mpr hx)
      (((source q).footprint.mem_finsetCells_iff x).mpr hy)
  obtain ⟨j, hj⟩ := HalfOpenLatticeBox.separatedBy_zero_of_cells_disjoint hEnvelope (hPositive q hq) hSet
  have hn : j ≠ (source p).normal := by
    intro he
    subst j
    rw [L.normal_lower _ hp, L.normal_upper _ hp] at hj
    have hi := hInside q hq (source p).normal
    have hqPos := hPositive q hq (source p).normal
    rcases hj with hj | hj <;> simp only [add_zero] at hj <;> omega
  exact ⟨j, hn, by simpa only [add_zero] using hj⟩

/-- Actual compiler sources need only avoid the reserved envelope. Inner
transverse slack supplies the full requested parking clearance. -/
def toParking_of_disjoint_sources (slack width : ℕ) (source : ι → PeriodicMovieClip M movie)
    (hRoom : width + (M : ℕ) + 2 * slack ≤ side) (hSlack : gap ≤ slack)
    (hInside : ∀ p ∈ I, (source p).footprint.IsNestedIn ambient)
    (hWidth : ∀ p ∈ I, ∀ j ≠ (source p).normal,
      (source p).footprint.upper j - (source p).footprint.lower j ≤ (width : ℤ))
    (hPositive : ∀ p ∈ I, ∀ j, (source p).footprint.lower j < (source p).footprint.upper j)
    (hDisjoint : ∀ p ∈ I, ∀ q ∈ I,
      Disjoint (L.box (p, (source p).normal)).finsetCells (source q).footprint.finsetCells) :
    FixedRunParking M movie ambient I source J obstacle gap margin :=
  L.toParking_of_placedSourceClearance slack width source hRoom hInside hWidth (by
    intro p hp q hq
    have hSide : 0 < side := by have hm := M.pos; omega
    obtain ⟨j, hj, hAvoid | hAvoid⟩ := L.transverse_avoidance_of_disjoint_sources source hSide
      hInside hPositive hDisjoint p hp q hq
    · refine ⟨j, Or.inl ?_⟩
      have hPad := (L.sourceShift_geometry slack width source hRoom hInside hWidth p hp).2 j hj
      have hg := Int.ofNat_le.mpr hSlack
      omega
    · refine ⟨j, Or.inr ?_⟩
      have hPad := (L.sourceShift_geometry slack width source hRoom hInside hWidth p hp).2 j hj
      have hg := Int.ofNat_le.mpr hSlack
      omega)

/-- Extending the revealed family never moves an already revealed key. -/
theorem sourceShift_eq_of_source_at (slack : ℕ)
    (source other : ι → PeriodicMovieClip M movie) (p : ι) (h : source p = other p) :
    L.sourceShift slack source p = L.sourceShift slack other p := by
  unfold sourceShift
  rw [h]

end ContinuousRectangleTilings.PreselectedTransverseLanes
