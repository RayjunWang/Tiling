import Theorems.RectangleTilingsRoutedPhysicalFiller

/-! Route charges from a fixed finite edge alphabet through a chart of
unbounded size. The positive local hole filler only sees the degree of
the routed subgraph, so its minimum widths do not grow with path length. -/

set_option autoImplicit false
set_option maxHeartbeats 7000000
noncomputable section

namespace ContinuousRectangleTilings

open scoped BigOperators Classical

namespace RoutedFragmentHoles.Family

variable {V E : Type} [Fintype E] {P : Finset (Box 3)} {cell : V → HalfOpenLatticeBox 3} {M a K gap : ℕ}
    (F : Family (E := E) P cell M a K gap)

def incidentEdges (v : V) : Finset E :=
  Finset.univ.filter fun e => v = F.source e ∨ v = F.target e

@[simp] theorem mem_incidentEdges (v : V) (e : E) :
    e ∈ F.incidentEdges v ↔ v = F.source e ∨ v = F.target e := by
  simp [incidentEdges]

theorem indices_card_le_incident_mul (v : V) :
    (F.indices v).card ≤ (F.incidentEdges v).card * K := by
  let incident := F.incidentEdges v
  let embed (p : ↥(F.indices v)) : Σ e : ↥incident, Fin (F.packet e.val).count :=
    ⟨⟨p.val.1, Finset.mem_filter.mpr ⟨Finset.mem_univ _,
      ((F.outer p.val.1).key_pair v).mp ((F.mem_indices v p.val).mp p.property)⟩⟩, p.val.2⟩
  have hinj : Function.Injective embed := by
    intro x y h
    apply Subtype.ext
    have g := congrArg
      (fun p : (Σ e : ↥incident, Fin (F.packet e.val).count) => (⟨p.1.val, p.2⟩ : F.Index)) h
    exact g
  calc
    (F.indices v).card = Fintype.card ↥(F.indices v) := (Fintype.card_coe _).symm
    _ ≤ Fintype.card (Σ e : ↥incident, Fin (F.packet e.val).count) := Fintype.card_le_of_injective embed hinj
    _ = ∑ e : ↥incident, (F.packet e.val).count := by rw [Fintype.card_sigma]; simp only [Fintype.card_fin]
    _ ≤ ∑ _e : ↥incident, K := Finset.sum_le_sum fun e _ => (F.packet e.val).count_le
    _ = incident.card * K := by simp [Finset.sum_const]

theorem all_count_le_incident_mul {ι : Type} (old : Finset ι) (v : V) :
    (F.allIndices old v).card ≤ old.card + (F.incidentEdges v).card * K := by
  rw [allIndices, Finset.card_disjSum]
  exact Nat.add_le_add_left (F.indices_card_le_incident_mul v) _

end RoutedFragmentHoles.Family

theorem TwoAxisCondition.exists_positiveRoutedChart_of_localDegree_three {P : Finset (Box 3)}
    (hP : TwoAxisCondition P) :
    ∃ D : ℕ, 0 < D ∧ ∀ (M : ℕ+) (hM : ∀ R ∈ P, ∀ j, (R j : ℕ) ∣ (M : ℕ)),
    D ≤ (M : ℕ) → ∃ minimum a : ℕ,
    0 < minimum ∧ minimum ≤ a ∧ Nat.ModEq (M : ℕ) a 1 ∧
    ∀ degree oldCount oldBound : ℕ, ∀ Q : Finset (RectangleChargeRing P),
    ∃ K gap room : ℕ, 0 < room ∧
    ∀ {V ι : Type} [Fintype V] [LinearOrder V] (cell : V → HalfOpenLatticeBox 3)
      (old : V → Finset ι) (H : V → ι → HalfOpenLatticeBox 3)
      (f : V → V → RectangleChargeRing P),
    (Pairwise fun v w => Disjoint (cell v).cells (cell w).cells) →
    (∀ v j, (room : ℤ) ≤ (cell v).upper j - (cell v).lower j) →
    (∀ v, (old v).card ≤ oldCount) →
    (∀ v p, p ∈ old v → (H v p).IsNestedIn (cell v)) →
    (∀ v p, p ∈ old v → ∀ j, (minimum : ℤ) ≤ (H v p).upper j - (H v p).lower j ∧
      (H v p).upper j - (H v p).lower j ≤ (oldBound : ℤ)) →
    (∀ v p, p ∈ old v → ∀ j,
      ((H v p).lower j = (cell v).lower j ∨ (gap : ℤ) ≤ (H v p).lower j - (cell v).lower j) ∧
      ((H v p).upper j = (cell v).upper j ∨ (gap : ℤ) ≤ (cell v).upper j - (H v p).upper j)) →
    (∀ v, (old v : Set ι).Pairwise fun p q => (H v p).SeparatedBy (H v q) (gap : ℤ)) →
    (∀ u v, f u v ≠ 0 → u < v) →
    (∀ e : V × V, f e.1 e.2 ≠ 0 → f e.1 e.2 ∈ Q) →
    (∀ v, ((Finset.univ : Finset (V × V)).filter
      (fun e => f e.1 e.2 ≠ 0 ∧ (v = e.1 ∨ v = e.2))).card ≤ degree) →
    (∀ v, (∑ u, f u v) - (∑ u, f v u) =
      finiteRegionCharge P ((cell v).finsetCells \ (old v).biUnion (fun p => (H v p).finsetCells))) →
    ∀ frame : ∀ e : V × V, f e.1 e.2 ≠ 0 → OrientedFatFaceFrame cell (a * M + gap) e.1 e.2,
    (∀ e h j, j ≠ (frame e h).frame.axis →
      2 * (gap : ℤ) + ((K * (a * M + M + gap) : ℕ) : ℤ) ≤
        (frame e h).frame.box.upper j - (frame e h).frame.box.lower j) →
    (∀ e h, Disjoint (frame e h).frame.box.finsetCells
      ((old e.1).biUnion (fun p => (H e.1 p).finsetCells) ∪
        (old e.2).biUnion (fun p => (H e.2 p).finsetCells))) →
    FiniteRegionTiling P (Finset.univ.biUnion (fun v =>
      (cell v).finsetCells \ (old v).biUnion (fun p => (H v p).finsetCells))) := by
  classical
  obtain ⟨D, hD, getPhysical⟩ := hP.exists_boundedPhysicalHoleFiller_three
  refine ⟨D, hD, fun M hM hDM => ?_⟩
  obtain ⟨minimum, hMin, getPhysical⟩ := getPhysical M hM hDM
  let a := (minimum + 1) * (M : ℕ) + 1
  have hMinA : minimum ≤ a := by
    have h := Nat.mul_le_mul_left (minimum + 1) M.pos
    dsimp only [a]
    omega
  have ha := hMin.trans_le hMinA
  have haM : Nat.ModEq (M : ℕ) a 1 := by simp [Nat.ModEq, a, Nat.add_mod]
  refine ⟨minimum, a, hMin, hMinA, haM, fun degree oldCount oldBound Q => ?_⟩
  obtain ⟨K, place⟩ := hP.exists_positive_fatComplexTransfers_by_label (τ := Unit)
    M a M.pos ha haM hM (fun _ => Q)
  let k := K ()
  obtain ⟨margin, separation, room₀, fill⟩ := getPhysical (oldCount + degree * k)
    (max oldBound (2 * (a * M)))
  let gap := max margin separation
  let room := max room₀ (2 * (a * M + gap))
  have hAM : 0 < a * (M : ℕ) := Nat.mul_pos ha M.pos
  refine ⟨k, gap, room, by dsimp only [room]; omega, ?_⟩
  intro V ι inst instL cell old H f hDis hRoom hCount hNested hThickness hBoundary hOldSep
    hOrdered hAlphabet hDegree hBalance frame hSlot hClear
  let hole (v : V) := (old v).biUnion (fun p => (H v p).finsetCells)
  let U (v : V) := (cell v).finsetCells \ hole v
  have hSubDis : Pairwise fun v w => Disjoint (U v) (U w) := by
    intro v w hvw
    apply Finset.disjoint_left.mpr
    intro u hu hv
    exact Set.disjoint_left.mp (hDis hvw)
      (((cell v).mem_finsetCells_iff u).mp (Finset.mem_sdiff.mp hu).1)
      (((cell w).mem_finsetCells_iff u).mp (Finset.mem_sdiff.mp hv).1)
  have hWide (v : V) (j : Fin 3) :
      2 * ((a * M + gap : ℕ) : ℤ) ≤ (cell v).upper j - (cell v).lower j :=
    (Int.ofNat_le.mpr (le_max_right _ _)).trans (hRoom v j)
  let inner (e : V × V) (h : f e.1 e.2 ≠ 0) := (frame e h).trim (a * M) gap le_rfl
  obtain ⟨cross, hPair, hSub, hTile, hRead, hFrom, hInactive⟩ := place cell hole f (fun _ => ())
    hDis (fun v j => by have h := hWide v j; push_cast at h ⊢; omega) hOrdered
    hAlphabet inner gap
    (fun e h j hj => by
      change _ ≤ ((frame e h).frame.trim (a * M) gap le_rfl).box.upper j -
        ((frame e h).frame.trim (a * M) gap le_rfl).box.lower j
      rw [(frame e h).frame.trim_tangent_width (a * M) gap le_rfl hj]
      have hs := hSlot e h j hj
      change ((k * (a * M + M + gap) : ℕ) : ℤ) ≤
        (frame e h).frame.box.upper j - (frame e h).frame.box.lower j - 2 * (gap : ℤ)
      omega)
    (fun e h => (hClear e h).mono_left (RoutedFragmentHoles.trim_box_subset (frame e h)))
  apply fatComplex_assemble_of_literal_transfers U hSubDis f hBalance cross hPair hSub hTile hRead
  intro v hZero
  let edges := (Finset.univ : Finset (V × V)).filter (fun e => f e.1 e.2 ≠ 0)
  have active (e : ↥edges) : f e.val.1 e.val.2 ≠ 0 := (Finset.mem_filter.mp e.property).2
  choose packet hRegion using (fun e : ↥edges => hFrom e.val (active e))
  let F : RoutedFragmentHoles.Family (E := ↥edges) P cell M a k gap :=
    { source := fun e => e.val.1
      target := fun e => e.val.2
      outer := fun e => frame e.val (active e)
      charge := fun e => f e.val.1 e.val.2
      packet := packet }
  have hRegions : Finset.univ.biUnion (fun e : ↥edges => (F.packet e).region) = Finset.univ.biUnion cross := by
    ext u
    simp only [Finset.mem_biUnion, Finset.mem_univ, true_and]
    constructor
    · rintro ⟨e, hu⟩
      exact ⟨e.val, (hRegion e).symm ▸ hu⟩
    · rintro ⟨e, hu⟩
      have he : e ∈ edges := Finset.mem_filter.mpr ⟨Finset.mem_univ _,
        fun hz => (Finset.notMem_empty u) (hInactive e hz ▸ hu)⟩
      exact ⟨⟨e, he⟩, (hRegion ⟨e, he⟩) ▸ hu⟩
  have hLoc : (F.incidentEdges v).card ≤ degree := by
    let there := (Finset.univ : Finset (V × V)).filter
      (fun e => f e.1 e.2 ≠ 0 ∧ (v = e.1 ∨ v = e.2))
    have hMap : Set.MapsTo (fun e : ↥edges => e.val) (F.incidentEdges v : Set ↥edges)
        (there : Set (V × V)) := by
      intro e he
      change e ∈ F.incidentEdges v at he
      have hEnd : v = e.val.1 ∨ v = e.val.2 := (F.mem_incidentEdges v e).mp he
      change e.val ∈ there
      exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, active e, hEnd⟩
    exact (Finset.card_le_card_of_injOn Subtype.val hMap Subtype.val_injective.injOn).trans (hDegree v)
  have hOuter := F.outer_disjoint_of_ordered (by omega : 0 < a * M + gap) hWide hDis
    (fun e => hOrdered e.val.1 e.val.2 (active e)) (fun e e' he => Subtype.ext he)
  have hAvoid : ∀ e, Disjoint (F.outer e).frame.box.finsetCells (hole (F.source e) ∪ hole (F.target e)) :=
    fun e => hClear e.val (active e)
  change finiteRegionCharge P (((cell v).finsetCells \ hole v) \ Finset.univ.biUnion cross) = 0 at hZero
  change FiniteRegionTiling P (((cell v).finsetCells \ hole v) \ Finset.univ.biUnion cross)
  rw [← hRegions, F.residual_eq hDis (old v) (H v) v] at hZero ⊢
  have hOrder₀ : (cell v).lower 0 ≤ (cell v).upper 0 := by
    have h := hRoom v 0
    have hn : (0 : ℤ) ≤ room := Int.natCast_nonneg _
    omega
  have hPrism := BoundedHoleSchedule.prismCells_eq (cell v) hOrder₀
  rw [← hPrism] at hZero ⊢
  have hRoom₀ (j : Fin 3) : (room₀ : ℤ) ≤ (cell v).upper j - (cell v).lower j :=
    (Int.ofNat_le.mpr (le_max_left _ _)).trans (hRoom v j)
  apply fill (BoundedHoleSchedule.footprint (cell v)) (F.allIndices (old v) v) (F.allBox (H v) v)
    ((cell v).lower 0) (BoundedHoleSchedule.depth (cell v)) (fun j => hRoom₀ j.succ)
  · have hd := BoundedHoleSchedule.depth_cast (cell v) hOrder₀
    have hr := hRoom₀ 0
    omega
  · exact (F.all_count_le_incident_mul (old v) v).trans (Nat.add_le_add (hCount v) (Nat.mul_le_mul_right k hLoc))
  · exact F.all_physical_geometry minimum oldBound margin separation hMin hMinA
      (le_max_left _ _) (le_max_right _ _) (old v) (H v) v hOrder₀ (hNested v) (hThickness v)
      (hBoundary v) (hOldSep v) hOuter (fun e he => F.avoids_incident_holes hole hAvoid e v he)
  · exact hZero

end ContinuousRectangleTilings
