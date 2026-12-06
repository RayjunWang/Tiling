import Theorems.RectangleTilingsCapLeadTopologyRegistry

/-! Literal native prisms and cap relays give a geometric producer
catalogue. Slice shapes, exact regions, and active registry readback are
proved from these literal constructors. -/

set_option autoImplicit false
set_option maxHeartbeats 1000000
noncomputable section

namespace ContinuousRectangleTilings

open TerminalEscapes SparseDetours
open scoped Classical

inductive LiteralProducer (A : HalfOpenLatticeBox 2) : Type
  | native (R : HalfOpenLatticeBox 3)
      (nested : (RodPrivateColumns.transverse R).IsNestedIn A)
      (positive : ∀ j : Fin 2, R.lower j.succ < R.upper j.succ)
      (nonspanning : TwoNonspanningCoordinates A (RodPrivateColumns.transverse R))
  | cap (C : HalfOpenLatticeBox 2) (q : Site 2) (cut z : ℤ) (height wide lead : ℕ)
      (upper : Bool) (flip : Fin 2 → Bool)
      (width : 0 < wide) (positive : ∀ j, C.lower j < C.upper j) (nested : C.IsNestedIn A)
      (wall : ∀ j, if flip j then C.upper j = A.upper j else C.lower j = A.lower j)
      (far : ∀ j, if flip j then q j + (wide : ℤ) < C.lower j else C.upper j < q j)
      (inside : ∀ j, A.lower j < q j ∧ q j + (wide : ℤ) < A.upper j)

def LiteralProducer.cells {A : HalfOpenLatticeBox 2} (P : LiteralProducer A) : Finset (Site 3) := by
  cases P with
  | native R _ _ _ => exact R.finsetCells
  | cap C q cut z height wide lead upper flip _ _ _ _ _ _ =>
    exact Finset.univ.biUnion fun v => (capEscapeLeadCell C q cut z height wide lead upper (!(flip 1)) v).finsetCells

def LiteralProducer.registry {A : HalfOpenLatticeBox 2} (P : LiteralProducer A) : Finset (HalfOpenLatticeBox 3) := by
  cases P with
  | native R _ _ _ => exact {R}
  | cap C q cut z height wide lead upper flip _ _ _ _ _ _ =>
    exact Finset.univ.image (capEscapeTopologyCell C q cut z height wide lead upper (!(flip 1)))

theorem LiteralProducer.exists_sliceShape {A : HalfOpenLatticeBox 2} (P : LiteralProducer A) (t : ℤ) :
    ∃ S : Option (ProducerSliceShape A),
      {p | liftSite t p ∈ P.cells} = optionalProducerRegion S ∧
      ∀ Q ∈ optionalProducerComponents S, ∃ R ∈ P.registry,
        Q = RodPrivateColumns.transverse R ∧ R.lower 0 ≤ t ∧ t < R.upper 0 := by
  cases P with
  | native R hNest hPos hNonspan =>
    by_cases hActive : R.lower 0 ≤ t ∧ t < R.upper 0
    · let S : ProducerSliceShape A := .rectangle (RodPrivateColumns.transverse R) hNest hPos hNonspan
      refine ⟨some S, ?_, ?_⟩
      · ext p
        change liftSite t p ∈ R.finsetCells ↔ p ∈ (RodPrivateColumns.transverse R).cells
        rw [mem_liftSite_box]
        exact ⟨fun h => h.2.2, fun h => ⟨hActive.1, hActive.2, h⟩⟩
      · intro Q hQ
        have hEq : Q = RodPrivateColumns.transverse R := by
          simpa [S, optionalProducerComponents, ProducerSliceShape.components] using hQ
        exact ⟨R, Finset.mem_singleton_self _, hEq, hActive⟩
    · refine ⟨none, ?_, by simp [optionalProducerComponents]⟩
      ext p
      change liftSite t p ∈ R.finsetCells ↔ p ∈ (∅ : Set (Site 2))
      rw [mem_liftSite_box]
      simp only [Set.mem_empty_iff_false, iff_false]
      rintro ⟨hl, hu, _⟩
      exact hActive ⟨hl, hu⟩
  | cap C q cut z height wide lead upper flip hWide hPos hNest hWall hFar hInside =>
    obtain ⟨S, hRead, hComponents⟩ := exists_capEscapeLeadSliceShape_registered A C q cut z height wide lead
      upper flip t hWide hPos hNest hWall hFar hInside
    refine ⟨S, ?_, ?_⟩
    · rw [← hRead]
      ext p
      change liftSite t p ∈ Finset.univ.biUnion (fun v =>
        (capEscapeLeadCell C q cut z height wide lead upper (!(flip 1)) v).finsetCells) ↔
          ∃ v : Fin 4, liftSite t p ∈ (capEscapeLeadCell C q cut z height wide lead upper (!(flip 1)) v).finsetCells
      simp only [Finset.mem_biUnion, Finset.mem_univ, true_and]
    · intro Q hQ
      obtain ⟨v, hEq, hActive⟩ := hComponents Q hQ
      exact ⟨capEscapeTopologyCell C q cut z height wide lead upper (!(flip 1)) v,
        Finset.mem_image.mpr ⟨v, Finset.mem_univ _, rfl⟩, hEq, hActive⟩

def LiteralProducer.sliceShape {A : HalfOpenLatticeBox 2} (P : LiteralProducer A) (t : ℤ) :
    Option (ProducerSliceShape A) := (P.exists_sliceShape t).choose

theorem LiteralProducer.sliceShape_read {A : HalfOpenLatticeBox 2} (P : LiteralProducer A) (t : ℤ) :
    {p | liftSite t p ∈ P.cells} = optionalProducerRegion (P.sliceShape t) :=
  (P.exists_sliceShape t).choose_spec.1

theorem LiteralProducer.sliceShape_components {A : HalfOpenLatticeBox 2} (P : LiteralProducer A) (t : ℤ) :
    ∀ Q ∈ optionalProducerComponents (P.sliceShape t), ∃ R ∈ P.registry,
      Q = RodPrivateColumns.transverse R ∧ R.lower 0 ≤ t ∧ t < R.upper 0 :=
  (P.exists_sliceShape t).choose_spec.2

end ContinuousRectangleTilings
