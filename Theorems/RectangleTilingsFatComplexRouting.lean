import Theorems.RectangleTilingsFatFaceFrames
import Theorems.RectangleTilingsFatComplexAssembly

/-! Charged interface packets for an actual finite complex. -/

set_option autoImplicit false
noncomputable section

namespace ContinuousRectangleTilings

structure OrientedFatFaceFrame {V : Type*} (cell : V → HalfOpenLatticeBox 3) (D : ℕ)
    (source target : V) where
  frame : FatFaceFrame cell D
  incident : (frame.lowerCell = source ∧ frame.upperCell = target) ∨
    (frame.lowerCell = target ∧ frame.upperCell = source)

namespace OrientedFatFaceFrame

variable {V : Type*} {cell : V → HalfOpenLatticeBox 3} {D : ℕ}
variable {src dst : V} (W : OrientedFatFaceFrame cell D src dst)

theorem key_pair (v : V) : (v = W.frame.lowerCell ∨ v = W.frame.upperCell) ↔ v = src ∨ v = dst := by
  rcases W.incident with h | h
  · rw [h.1, h.2]
  · rw [h.1, h.2, or_comm]

theorem disjoint_of_ordered_ne [LinearOrder V]
    {src' dst' : V} (X : OrientedFatFaceFrame cell D src' dst')
    (hD : 0 < D) (hwidth : ∀ v k, 2 * (D : ℤ) ≤ (cell v).upper k - (cell v).lower k)
    (hcell : Pairwise fun v w => Disjoint (cell v).cells (cell w).cells)
    (h₁ : src < dst) (h₂ : src' < dst') (hne : (src, dst) ≠ (src', dst')) :
    Disjoint W.frame.box.cells X.frame.box.cells := by
  apply W.frame.disjoint_of_ne_key X.frame hD hwidth hcell
  intro hkey
  have hl := congrArg Prod.fst hkey
  have hu := congrArg (fun k : V × V × Fin 3 => k.2.1) hkey
  change W.frame.lowerCell = X.frame.lowerCell at hl
  change W.frame.upperCell = X.frame.upperCell at hu
  rcases W.incident with hw | hw <;> rcases X.incident with hx | hx
  · rw [hw.1, hx.1] at hl
    rw [hw.2, hx.2] at hu
    exact hne (Prod.ext hl hu)
  · rw [hw.1, hx.1] at hl
    rw [hw.2, hx.2] at hu
    rw [hl, hu] at h₁
    exact (not_lt_of_gt h₂) h₁
  · rw [hw.1, hx.1] at hl
    rw [hw.2, hx.2] at hu
    rw [hl, hu] at h₁
    exact (not_lt_of_gt h₂) h₁
  · rw [hw.1, hx.1] at hl
    rw [hw.2, hx.2] at hu
    exact hne (Prod.ext hu hl)

end OrientedFatFaceFrame

open scoped BigOperators

structure DirectedFacePacket {V : Type*} (P : Finset (Box 3))
    {cell : V → HalfOpenLatticeBox 3} {M a K : ℕ} {src dst : V}
    (W : OrientedFatFaceFrame cell (a * M) src dst) (q : RectangleChargeRing P) (gap : ℕ) where
  count : ℕ
  count_le : count ≤ K
  boxes : Fin count → HalfOpenLatticeBox 3
  disjoint : Pairwise fun k l => Disjoint (boxes k).cells (boxes l).cells
  separated : Pairwise fun k l => (boxes k).SeparatedBy (boxes l) (gap : ℤ)
  thickness : ∀ k j, (a : ℤ) ≤ (boxes k).upper j - (boxes k).lower j ∧
    (boxes k).upper j - (boxes k).lower j ≤ 2 * ((a * M : ℕ) : ℤ) ∧
    (a : ℤ) ∣ (boxes k).upper j - (boxes k).lower j
  cross : ∀ k, (boxes k).lower W.frame.axis ≤ W.frame.level - (a : ℤ) ∧
    W.frame.level + (a : ℤ) ≤ (boxes k).upper W.frame.axis ∧
    (a : ℤ) ∣ W.frame.level - (boxes k).lower W.frame.axis ∧
    (a : ℤ) ∣ (boxes k).upper W.frame.axis - W.frame.level
  inside : (Finset.univ.biUnion fun k => (boxes k).finsetCells) ⊆ W.frame.box.finsetCells
  incident : (Finset.univ.biUnion fun k => (boxes k).finsetCells) ⊆
    (cell src).finsetCells ∪ (cell dst).finsetCells
  positive : FiniteRegionTiling P (Finset.univ.biUnion fun k => (boxes k).finsetCells)
  sourceCharge : finiteRegionCharge P ((cell src).finsetCells ∩
    (Finset.univ.biUnion fun k => (boxes k).finsetCells)) = -q
  targetCharge : finiteRegionCharge P ((cell dst).finsetCells ∩
    (Finset.univ.biUnion fun k => (boxes k).finsetCells)) = q

def DirectedFacePacket.region {V : Type*} {P : Finset (Box 3)}
    {cell : V → HalfOpenLatticeBox 3} {M a K : ℕ} {src dst : V}
    {W : OrientedFatFaceFrame cell (a * M) src dst} {q : RectangleChargeRing P} {gap : ℕ}
    (T : DirectedFacePacket (K := K) P W q gap) : Finset (Site 3) :=
  Finset.univ.biUnion fun k => (T.boxes k).finsetCells

theorem TwoAxisCondition.exists_uniform_directedFacePackets {P : Finset (Box 3)}
    (hP : TwoAxisCondition P) (M a : ℕ) (hMpos : 0 < M) (ha : 0 < a)
    (haM : Nat.ModEq M a 1) (hM : ∀ R ∈ P, ∀ j, (R j : ℕ) ∣ M)
    (Q : Finset (RectangleChargeRing P)) :
    ∃ K : ℕ, ∀ {V : Type} (cell : V → HalfOpenLatticeBox 3) {src dst : V}
      (W : OrientedFatFaceFrame cell (a * M) src dst) (q : RectangleChargeRing P), q ∈ Q →
      ∀ gap : ℕ, (∀ k, k ≠ W.frame.axis →
        ((K * (a * M + M + gap) : ℕ) : ℤ) ≤ W.frame.box.upper k - W.frame.box.lower k) →
      Nonempty (DirectedFacePacket (K := K) P W q gap) := by
  classical
  let Q' := Q ∪ Q.image Neg.neg
  obtain ⟨K, hK⟩ := hP.exists_uniform_fatFacePacket_inFrames M a hMpos ha haM hM Q'
  refine ⟨K, fun {V} cell {src dst} W q hq gap hwidth => ?_⟩
  rcases W.incident with hor | hor
  · have hn : -q ∈ Q' := Finset.mem_union_right _ (Finset.mem_image_of_mem Neg.neg hq)
    obtain ⟨m, hm, B, hd, hsep, hthick, hcross, hframe, hwhole, htile, hneg, hpos⟩ :=
      hK cell W.frame (-q) hn gap hwidth
    rw [hor.1, hor.2] at hwhole
    rw [hor.1] at hneg
    rw [hor.2, neg_neg] at hpos
    exact ⟨⟨m, hm, B, hd, hsep, hthick, hcross, hframe, hwhole, htile, hneg, hpos⟩⟩
  · obtain ⟨m, hm, B, hd, hsep, hthick, hcross, hframe, hwhole, htile, hneg, hpos⟩ :=
      hK cell W.frame q (Finset.mem_union_left _ hq) gap hwidth
    rw [hor.1, hor.2, Finset.union_comm] at hwhole
    rw [hor.1] at hneg
    rw [hor.2] at hpos
    exact ⟨⟨m, hm, B, hd, hsep, hthick, hcross, hframe, hwhole, htile, hpos, hneg⟩⟩

end ContinuousRectangleTilings
