import Theorems.RectangleTilingsCausalOutsideConstruction

/-! The next gap reads its stationary mask from the literal right edge of
the previously constructed batch, before any future batches are known. -/

set_option autoImplicit false
set_option maxHeartbeats 6400000
noncomputable section

namespace ContinuousRectangleTilings.ProjectedArray.OutsideCellBatch

open scoped Classical

variable {M : ℕ+} {movie : Fin 4} {start finish : ℤ}
  {C : LiteralMovieChronology start finish M} {base : Finset (Site 3)}

theorem priorFootprint_subset (D : ∀ k : Fin C.count, OutsideCellBatch C movie base k) (k : ℕ) :
    priorFootprint D k ⊆ base := by
  unfold priorFootprint parkedFootprint
  exact Finset.biUnion_subset.mpr (fun j _ => Finset.biUnion_subset.mpr (fun p _ => (D j).parked_inside p))

theorem priorFootprint_succ (D : ∀ k : Fin C.count, OutsideCellBatch C movie base k) (k : Fin C.count) :
    priorFootprint D (k.val + 1) = priorFootprint D k.val ∪ parkedFootprint (D k) := by
  have hKeys : ((Finset.univ : Finset (Fin C.count)).filter (fun j => j.val < k.val + 1)) =
      insert k ((Finset.univ : Finset (Fin C.count)).filter (fun j => j.val < k.val)) := by
    ext j
    simp only [Finset.mem_filter, Finset.mem_univ, Finset.mem_insert, true_and, Fin.ext_iff]
    omega
  unfold priorFootprint
  rw [hKeys, Finset.biUnion_insert, Finset.union_comm]

theorem cellWorld_right_edge (physical : Finset (Site 4)) (prior : Finset (Site 3))
    {j : Fin C.count} (B : OutsideCellBatch C movie base j)
    (hPrior : prior ⊆ base)
    (hStrict : ∀ p, (B.original p).arrival + ((B.original p).arrivalWidth : ℤ) < (C.cell j.val).upper)
    (hParked : ∀ p, (B.parked p).outgoing.start < (C.cell j.val).upper) :
    let z := (C.cell j.val).upper - 1
    maskedMovieSlice movie z (cellWorld physical prior B) base =
      maskedMovieSlice movie z physical base ∪ (prior ∪ parkedFootprint B) := by
  intro z
  let W := C.cell j.val
  have hClock := W.width_cast
  have hAfter : z < W.lower + (W.width : ℤ) := by dsimp only [z, W] at *; omega
  have hBefore : W.lower ≤ z := by
    have h := C.cell_positive j.isLt
    dsimp only [z, W]
    omega
  ext u
  simp only [maskedMovieSlice, cellWorld, mem_projectedRegionSlice, Finset.mem_inter,
    Finset.mem_union, parkedFootprint, Finset.mem_biUnion, Finset.mem_univ, true_and]
  let point := Fin.insertNth (α := fun _ : Fin 4 => ℤ) movie z u
  have hOld : point ∈ extrudedRegion movie W.lower W.width prior ↔ u ∈ prior := by
    rw [mem_extrudedRegion movie W.lower W.width prior point]
    simp only [point, Fin.insertNth_apply_same, Fin.removeNth_insertNth,
      hBefore, hAfter, true_and]
  have hX (p : Fin B.count) : point ∉ (B.original p).cells := by
    intro hp
    have hh := (((B.original p).movieCells_mem point).mp hp).2.1
    simp only [point, Fin.insertNth_apply_same] at hh
    have hs := hStrict p
    dsimp only [z] at hh
    omega
  have hY (p : Fin B.count) : point ∈ (B.parked p).cells ↔ u ∈ (B.parked p).outgoing.footprint.finsetCells := by
    rw [(B.parked p).movieCells_mem]
    simp only [point, Fin.insertNth_apply_same, Fin.removeNth_insertNth]
    have hs := hParked p
    have ha := (C.cell_bounds j.isLt).2.trans (B.parked_end p)
    have hw := Int.natCast_nonneg (B.parked p).arrivalWidth
    dsimp only [z]
    exact ⟨fun h => h.2.2, fun hu => ⟨by omega, by omega, hu⟩⟩
  change ((point ∈ physical ∨ point ∈ extrudedRegion movie W.lower W.width prior ∨
      ∃ p, point ∈ (B.original p).cells ∨ point ∈ (B.parked p).cells) ∧ u ∈ base) ↔
    ((point ∈ physical ∧ u ∈ base) ∨ u ∈ prior ∨ ∃ p, u ∈ (B.parked p).outgoing.footprint.finsetCells)
  simp only [hOld, hX, hY, false_or]
  constructor
  · rintro ⟨hPhys | hPrior' | hPort, hBase⟩
    · exact Or.inl ⟨hPhys, hBase⟩
    · exact Or.inr (Or.inl hPrior')
    · exact Or.inr (Or.inr hPort)
  · rintro (⟨hPhys, hBase⟩ | hPrior' | ⟨p, hp⟩)
    · exact ⟨Or.inl hPhys, hBase⟩
    · exact ⟨Or.inr (Or.inl hPrior'), hPrior hPrior'⟩
    · exact ⟨Or.inr (Or.inr ⟨p, hp⟩), B.parked_inside p hp⟩

theorem CellPositive.wait_after_local_batch {P : Finset (Box 4)} {scale : ℕ}
    (physical : Finset (Site 4)) {j k : Fin C.count} (B : OutsideCellBatch C movie base j)
    (prior : Finset (Site 3)) (hPrior : prior ⊆ base)
    (hAdjacent : j.val + 1 = k.val)
    (hStrict : ∀ p, (B.original p).arrival + ((B.original p).arrivalWidth : ℤ) < (C.cell j.val).upper)
    (hParked : ∀ p, (B.parked p).outgoing.start < (C.cell j.val).upper)
    (before held : ArrayBoundary P movie scale)
    (hM : ∀ R ∈ P, (R movie : ℕ) ∣ (M : ℕ))
    (hPrevious : CellPositive physical prior B before held)
    (hPhysical : physical ∩ slit (movie := movie) (base := base) (C := C) k.val =
      extrudedRegion movie (C.cell k.val).lower (C.cell k.val).width
        (maskedMovieSlice movie ((C.cell k.val).lower - 1) physical base)) :
    CellPositive physical (prior ∪ parkedFootprint B) (empty (base := base) k) held held := by
  have hEdge : (C.cell j.val).upper = (C.cell k.val).lower := by
    simpa only [hAdjacent] using C.cell_next (k := j.val) (show j.val + 1 < C.count by rw [hAdjacent]; exact k.isLt)
  obtain ⟨_, _, _, _, _, hSeed⟩ := hPrevious
  rw [hEdge] at hSeed
  apply CellPositive.wait k physical (cellWorld physical prior B) _ held hM hSeed
  have hRead := cellWorld_right_edge physical prior B hPrior hStrict hParked
  dsimp only at hRead
  rw [hEdge] at hRead
  rw [hRead]
  have hInside : prior ∪ parkedFootprint B ⊆ base := Finset.union_subset hPrior
    (Finset.biUnion_subset.mpr (fun p _ => B.parked_inside p))
  have hNoPorts : (Finset.univ : Finset (Fin (empty (movie := movie) (base := base) k).count)) = ∅ := by
    change (Finset.univ : Finset (Fin 0)) = ∅
    exact Finset.univ_eq_empty
  simp only [cellWorld, hNoPorts, Finset.biUnion_empty, Finset.union_empty, Finset.union_inter_distrib_right, hPhysical]
  ext u
  simp only [slit, mem_extrudedRegion, Finset.mem_union, Finset.mem_inter]
  constructor
  · tauto
  · rintro ⟨hl, hu, hPhys | hLane⟩
    · exact Or.inl ⟨hl, hu, hPhys⟩
    · exact Or.inr ⟨⟨hl, hu, hLane⟩, hl, hu, hInside (Finset.mem_union.mpr hLane)⟩

def StrictAtRight {k : Fin C.count} (D : OutsideCellBatch C movie base k) : Prop :=
  ∀ p, (D.original p).arrival + ((D.original p).arrivalWidth : ℤ) < (C.cell k.val).upper ∧
    (D.parked p).outgoing.start < (C.cell k.val).upper

theorem empty_strictAtRight (k : Fin C.count) : (empty (movie := movie) (base := base) k).StrictAtRight :=
  fun p => Fin.elim0 p

theorem exists_causalBatches_of_taggedEvents {α : Type} {P : Finset (Box 4)} {scale : ℕ}
    (tag : ℕ → Option α) (physical : Finset (Site 4)) (initial : ArrayBoundary P movie scale)
    (hM : ∀ R ∈ P, (R movie : ℕ) ∣ (M : ℕ))
    (hFirstGap : ∀ k : Fin C.count, k.val = 0 → tag k.val = none →
      CellPositive physical ∅ (empty (movie := movie) (base := base) k) initial initial)
    (hStationary : ∀ k : Fin C.count, tag k.val = none →
      physical ∩ slit (movie := movie) (base := base) (C := C) k.val =
        extrudedRegion movie (C.cell k.val).lower (C.cell k.val).width
          (maskedMovieSlice movie ((C.cell k.val).lower - 1) physical base))
    (batchGood : ∀ k : Fin C.count, OutsideCellBatch C movie base k → Prop)
    (stateGood : ℕ → ArrayBoundary P movie scale → Prop)
    (hInitialGood : stateGood 0 initial)
    (hGapBatch : ∀ k : Fin C.count, tag k.val = none → batchGood k (empty k))
    (hGapState : ∀ (k : Fin C.count) (held : ArrayBoundary P movie scale),
      tag k.val = none → stateGood k.val held → stateGood (k.val + 1) held) :
    let valid (k : Fin C.count) (D : OutsideCellBatch C movie base k) (after : ArrayBoundary P movie scale) :=
      (tag k.val = none → D.count = 0) ∧ D.StrictAtRight ∧ batchGood k D ∧ stateGood (k.val + 1) after
    (∀ (D : ∀ k : Fin C.count, OutsideCellBatch C movie base k)
      (state : ℕ → ArrayBoundary P movie scale) (k : Fin C.count) (c : α),
      tag k.val = some c → state 0 = initial → stateGood k.val (state k.val) →
      (∀ j : Fin C.count, j.val < k.val → valid j (D j) (state (j.val + 1)) ∧
        CellPositive physical (priorFootprint D j.val) (D j) (state j.val) (state (j.val + 1))) →
      ∃ batch : OutsideCellBatch C movie base k, ∃ after : ArrayBoundary P movie scale,
        batch.StrictAtRight ∧ batchGood k batch ∧ stateGood (k.val + 1) after ∧
          CellPositive physical (priorFootprint D k.val) batch (state k.val) after) →
    ∃ (D : ∀ k : Fin C.count, OutsideCellBatch C movie base k)
      (state : ℕ → ArrayBoundary P movie scale),
      state 0 = initial ∧ ∀ k : Fin C.count, valid k (D k) (state (k.val + 1)) ∧
        CellPositive physical (priorFootprint D k.val) (D k) (state k.val) (state (k.val + 1)) := by
  intro valid buildEvent
  apply OutsideCellBatch.exists_causal_cellBatches physical initial valid
  intro D state k hInit hPrevious
  have hCurrent : stateGood k.val (state k.val) := by
    by_cases hk : k.val = 0
    · rwa [hk, hInit]
    · let j : Fin C.count := ⟨k.val - 1, by omega⟩
      have hPrev : j.val < k.val := by dsimp only [j]; omega
      have h := (hPrevious j hPrev).1.2.2.2
      have hNext : j.val + 1 = k.val := by dsimp only [j]; omega
      rwa [hNext] at h
  cases ht : tag k.val with
  | none =>
      by_cases hk : k.val = 0
      · have hprior : priorFootprint D k.val = ∅ := by simp [priorFootprint, hk]
        have hFirst := hFirstGap k hk ht
        have hState : state k.val = initial := by rw [hk, hInit]
        refine ⟨empty k, state k.val, ⟨fun _ => rfl, empty_strictAtRight k,
          hGapBatch k ht, hGapState k _ ht hCurrent⟩, ?_⟩
        rwa [hprior, hState]
      have hPos := Nat.pos_of_ne_zero hk
      let j : Fin C.count := ⟨k.val - 1, by omega⟩
      have hAdj : j.val + 1 = k.val := by dsimp only [j]; omega
      have hPrev : j.val < k.val := by dsimp only [j]; omega
      obtain ⟨hOld, hStage⟩ := hPrevious j hPrev
      have hWait := CellPositive.wait_after_local_batch physical (D j)
        (priorFootprint D j.val) (priorFootprint_subset D j.val) hAdj
        (fun p => (hOld.2.1 p).1) (fun p => (hOld.2.1 p).2)
        (state j.val) (state (j.val + 1)) hM hStage (hStationary k ht)
      have hSupport : priorFootprint D j.val ∪ parkedFootprint (D j) = priorFootprint D k.val := by
        rw [← priorFootprint_succ D j, hAdj]
      rw [hSupport, hAdj] at hWait
      exact ⟨empty k, state k.val, ⟨fun _ => rfl, empty_strictAtRight k,
        hGapBatch k ht, hGapState k _ ht hCurrent⟩, hWait⟩
  | some c =>
      obtain ⟨batch, after, hStrict, hGood, hNext, hCell⟩ := buildEvent D state k c ht hInit hCurrent hPrevious
      refine ⟨batch, after, ⟨?_, hStrict, hGood, hNext⟩, hCell⟩
      intro h
      rw [ht] at h
      cases h

end ContinuousRectangleTilings.ProjectedArray.OutsideCellBatch
