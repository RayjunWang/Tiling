import Theorems.RectangleTilingsArrayBoundaryJoins

/-! Phase-matched composition of literal four-dimensional array stages. -/

set_option autoImplicit false
set_option maxHeartbeats 3100000
noncomputable section

namespace ContinuousRectangleTilings.ProjectedArray

abbrev ArrayCarrier (P : Finset (Box 4)) := ↥P × Site 3

structure ArrayBoundary (P : Finset (Box 4)) (movie : Fin 4) (scale : ℕ) where
  carriers : Finset (ArrayCarrier P)
  height : ArrayCarrier P → ℕ
  disjoint : (carriers : Set (ArrayCarrier P)).PairwiseDisjoint
    (fun p => (arrayFootprint movie ⟨p.1, p.2, 0⟩ scale).finsetCells)

namespace ArrayBoundary

variable {P : Finset (Box 4)} {movie : Fin 4} {scale : ℕ}

def atom (A : ArrayBoundary P movie scale) (p : ArrayCarrier P) : Atom P :=
  ⟨p.1, p.2, A.height p⟩

def below (A : ArrayBoundary P movie scale) (start : ℤ) : Finset (Site 4) :=
  arrayInputPrefix A.carriers movie scale start A.atom

def above (A : ArrayBoundary P movie scale) (start : ℤ) (height : ℕ) : Finset (Site 4) :=
  arrayOutputTail A.carriers movie scale start height A.atom

def Fits (A : ArrayBoundary P movie scale) (base : Finset (Site 3)) (height : ℕ) : Prop :=
  ∀ p ∈ A.carriers, A.height p ≤ height ∧ (arrayFootprint movie (A.atom p) scale).finsetCells ⊆ base

def PhaseMatched (M : ℕ) (A B : ArrayBoundary P movie scale) : Prop :=
  A.carriers = B.carriers ∧ ∀ p ∈ A.carriers, Nat.ModEq M (A.height p) (B.height p)

def shiftHeight (A : ArrayBoundary P movie scale) (k : ℕ) : ArrayBoundary P movie scale :=
  { A with height := fun p => k + A.height p }

def empty (P : Finset (Box 4)) (movie : Fin 4) (scale : ℕ) : ArrayBoundary P movie scale where
  carriers := ∅
  height := fun _ => 0
  disjoint := by simp

theorem below_subset {A : ArrayBoundary P movie scale} {base : Finset (Site 3)} {height : ℕ}
    (hA : A.Fits base height) (start : ℤ) : A.below start ⊆ extrudedRegion movie start height base := by
  intro u hu
  obtain ⟨p, hp, hu⟩ := Finset.mem_biUnion.mp hu
  obtain ⟨hl, hh, hx⟩ := (mem_extrudedRegion _ _ _ _ _).mp hu
  have ht : ((A.height p : ℕ) : ℤ) ≤ (height : ℤ) := Int.ofNat_le.mpr (hA p hp).1
  change u movie < start + (A.height p : ℤ) at hh
  exact (mem_extrudedRegion _ _ _ _ _).mpr ⟨hl, by omega, (hA p hp).2 hx⟩

theorem above_subset {A : ArrayBoundary P movie scale} {base : Finset (Site 3)} {height : ℕ}
    (hA : A.Fits base height) (start : ℤ) : A.above start height ⊆ extrudedRegion movie start height base := by
  intro u hu
  obtain ⟨p, hp, hu⟩ := Finset.mem_biUnion.mp hu
  obtain ⟨hl, hh, hx⟩ := (mem_extrudedRegion _ _ _ _ _).mp hu
  change start + (A.height p : ℤ) ≤ u movie at hl
  change u movie < start + (A.height p : ℤ) + ((height - A.height p : ℕ) : ℤ) at hh
  rw [Nat.cast_sub (hA p hp).1] at hh
  exact (mem_extrudedRegion _ _ _ _ _).mpr ⟨by omega, by omega, (hA p hp).2 hx⟩

theorem shiftHeight_above (A : ArrayBoundary P movie scale) (start : ℤ) (H K : ℕ) :
    (A.shiftHeight H).above start (H + K) = A.above (start + (H : ℤ)) K := by
  unfold above arrayOutputTail
  apply Finset.biUnion_congr rfl
  intro p _
  simp only [shiftHeight, atom, Nat.add_sub_add_left, Nat.cast_add, add_assoc]
  rfl

theorem shiftHeight_fits {A : ArrayBoundary P movie scale} {base : Finset (Site 3)} {K : ℕ}
    (h : A.Fits base K) (H : ℕ) : (A.shiftHeight H).Fits base (H + K) := by
  intro p hp
  exact ⟨Nat.add_le_add_left (h p hp).1 H, (h p hp).2⟩

theorem fits_mono {A : ArrayBoundary P movie scale} {base : Finset (Site 3)} {H K : ℕ}
    (h : A.Fits base H) (hHK : H ≤ K) : A.Fits base K := fun p hp => ⟨(h p hp).1.trans hHK, (h p hp).2⟩

theorem PhaseMatched.join_positive {M H : ℕ} {A B : ArrayBoundary P movie scale}
    (h : PhaseMatched M A B) (hM : ∀ R ∈ P, (R movie : ℕ) ∣ M) (hH : M ∣ H)
    (hFit : ∀ p ∈ A.carriers, A.height p ≤ H) (start : ℤ) :
    FiniteRegionTiling P (A.above start H ∪ B.below (start + (H : ℤ))) := by
  have hNew : B.below (start + (H : ℤ)) = arrayInputPrefix A.carriers movie scale (start + (H : ℤ))
      (fun p => { A.atom p with height := B.height p }) := by
    unfold below arrayInputPrefix
    rw [h.1]
    rfl
  rw [hNew]
  exact (phaseCorrect_arrayBoundaryJoin_positive A.carriers movie M scale H start A.atom B.height
    hM hH hFit h.2 A.disjoint).2

/-- Keep the same literal array prisms when changing their indexing from
an arbitrary finite table to the carrier keys used for stage joins. -/
theorem exists_of_placed {ι : Type*} (I : Finset ι) (arrays : ι → Atom P) (hScale : 0 < scale)
    (hSep : (I : Set ι).PairwiseDisjoint (fun p => (arrayFootprint movie (arrays p) scale).finsetCells)) :
    ∃ A : ArrayBoundary P movie scale,
      A.carriers.card = I.card ∧
      (∀ p ∈ I, ((arrays p).tile, (arrays p).anchor) ∈ A.carriers ∧
        A.atom ((arrays p).tile, (arrays p).anchor) = arrays p) ∧
      (∀ start, A.below start = arrayInputPrefix I movie scale start arrays) ∧
      (∀ start H, A.above start H = arrayOutputTail I movie scale start H arrays) ∧
      (∀ p ∈ A.carriers, ∃ j ∈ I, A.atom p = arrays j) := by
  classical
  let key (p : ι) : ArrayCarrier P := ((arrays p).tile, (arrays p).anchor)
  have hPositive (p : ι) : (arrays p).anchor ∈ (arrayFootprint movie (arrays p) scale).finsetCells := by
    apply ((arrayFootprint movie (arrays p) scale).mem_finsetCells_iff _).mpr
    intro j
    have hWidth : (0 : ℤ) < ((scale * (deleteAxisBox movie (arrays p).tile.val j : ℕ) : ℕ) : ℤ) := by
      exact_mod_cast Nat.mul_pos hScale (deleteAxisBox movie (arrays p).tile.val j).pos
    change (arrays p).anchor j ≤ (arrays p).anchor j ∧
      (arrays p).anchor j < (arrays p).anchor j + ((scale * (deleteAxisBox movie (arrays p).tile.val j : ℕ) : ℕ) : ℤ)
    exact ⟨le_rfl, by omega⟩
  have hKey : Set.InjOn key (I : Set ι) := by
    intro p hp q hq he
    by_contra hn
    have ht : (arrays p).tile = (arrays q).tile := congrArg Prod.fst he
    have ha : (arrays p).anchor = (arrays q).anchor := congrArg Prod.snd he
    have hF : arrayFootprint movie (arrays p) scale = arrayFootprint movie (arrays q) scale := by
      simp only [arrayFootprint, ht, ha]
    have hm : (arrays p).anchor ∈ (arrayFootprint movie (arrays q) scale).finsetCells := by
      rw [← hF]
      exact hPositive p
    exact Finset.disjoint_left.mp (hSep hp hq hn) (hPositive p) hm
  let carriers := I.image key
  let height (c : ArrayCarrier P) := if h : ∃ p ∈ I, key p = c then (arrays h.choose).height else 0
  let A : ArrayBoundary P movie scale := ⟨carriers, height, by
    intro p hp q hq hn
    obtain ⟨i, hi, hpi⟩ := Finset.mem_image.mp hp
    obtain ⟨j, hj, hqj⟩ := Finset.mem_image.mp hq
    rw [← hpi, ← hqj]
    exact hSep hi hj (fun h => hn (hpi.symm.trans ((congrArg key h).trans hqj)))⟩
  have hAtom (p : ι) (hp : p ∈ I) : A.atom (key p) = arrays p := by
    have hFound : ∃ q ∈ I, key q = key p := ⟨p, hp, rfl⟩
    have hEq : hFound.choose = p := hKey hFound.choose_spec.1 hp hFound.choose_spec.2
    apply Atom.ext
    · rfl
    · rfl
    · change height (key p) = _
      unfold height
      rw [dif_pos hFound, hEq]
  have hRead (U : Atom P → Finset (Site 4)) :
      A.carriers.biUnion (fun c => U (A.atom c)) = I.biUnion (fun p => U (arrays p)) := by
    ext u
    constructor
    · intro hu
      obtain ⟨c, hc, hu⟩ := Finset.mem_biUnion.mp hu
      obtain ⟨p, hp, rfl⟩ := Finset.mem_image.mp hc
      rw [hAtom p hp] at hu
      exact Finset.mem_biUnion.mpr ⟨p, hp, hu⟩
    · intro hu
      obtain ⟨p, hp, hu⟩ := Finset.mem_biUnion.mp hu
      refine Finset.mem_biUnion.mpr ⟨key p, Finset.mem_image.mpr ⟨p, hp, rfl⟩, ?_⟩
      rw [hAtom p hp]
      exact hu
  refine ⟨A, Finset.card_image_of_injOn hKey, fun p hp => ⟨Finset.mem_image.mpr ⟨p, hp, rfl⟩, hAtom p hp⟩, ?_, ?_, ?_⟩
  · intro start
    exact hRead (fun x => extrudedRegion movie start x.height (arrayFootprint movie x scale).finsetCells)
  · intro start H
    exact hRead (fun x => extrudedRegion movie (start + (x.height : ℤ)) (H - x.height)
      (arrayFootprint movie x scale).finsetCells)
  · intro p hp
    obtain ⟨j, hj, rfl⟩ := Finset.mem_image.mp hp
    exact ⟨j, hj, hAtom j hj⟩

end ArrayBoundary

structure PositiveArrayStage {P : Finset (Box 4)} {movie : Fin 4} {scale : ℕ}
    (base : Finset (Site 3)) (input output : ArrayBoundary P movie scale)
    (reserve : Finset (Site 4)) (start : ℤ) (height : ℕ) : Prop where
  inputFits : input.Fits base height
  outputFits : output.Fits base height
  reserveSubset : reserve ⊆ extrudedRegion movie start height base
  boundaryDisjoint : Disjoint (input.below start) (output.above start height)
  reserveDisjoint : Disjoint reserve (input.below start ∪ output.above start height)
  positive : FiniteRegionTiling P (extrudedRegion movie start height base \
    (reserve ∪ (input.below start ∪ output.above start height)))

namespace PositiveArrayStage

variable {P : Finset (Box 4)} {movie : Fin 4} {scale : ℕ} {base : Finset (Site 3)}

/-- The interface is filled by the same original array types. This
composes stages even when their two external array inventories differ. -/
theorem append {a b c d : ArrayBoundary P movie scale} {L R : Finset (Site 4)}
    {start : ℤ} {H K M : ℕ}
    (left : PositiveArrayStage base a b L start H)
    (right : PositiveArrayStage base c d R (start + (H : ℤ)) K)
    (hM : ∀ B ∈ P, (B movie : ℕ) ∣ M) (hH : M ∣ H) (hPhase : ArrayBoundary.PhaseMatched M b c) :
    PositiveArrayStage base a (d.shiftHeight H) (L ∪ R) start (H + K) := by
  let cut := start + (H : ℤ)
  let first := extrudedRegion movie start H base
  let second := extrudedRegion movie cut K base
  let input := a.below start
  let out := d.above cut K
  let old := b.above start H
  let next := c.below cut
  have hBand : Disjoint first second ∧ first ∪ second = extrudedRegion movie start (H + K) base :=
    extrudedRegion_append movie base start H K
  have hIn : input ⊆ first := ArrayBoundary.below_subset left.inputFits start
  have hOut : out ⊆ second := ArrayBoundary.above_subset right.outputFits cut
  have hOld : old ⊆ first := ArrayBoundary.above_subset left.outputFits start
  have hNext : next ⊆ second := ArrayBoundary.below_subset right.inputFits cut
  have hL : L ⊆ first := left.reserveSubset
  have hR : R ⊆ second := right.reserveSubset
  have hOldDisj : Disjoint old (L ∪ input) := Finset.disjoint_union_right.mpr
    ⟨(Finset.disjoint_union_right.mp left.reserveDisjoint).2.symm, left.boundaryDisjoint.symm⟩
  have hNewDisj : Disjoint next (R ∪ out) := Finset.disjoint_union_right.mpr
    ⟨(Finset.disjoint_union_right.mp right.reserveDisjoint).1.symm, right.boundaryDisjoint⟩
  have hTileL : FiniteRegionTiling P (first \ ((L ∪ input) ∪ old)) := by
    simpa only [Finset.union_assoc] using left.positive
  have hTileR : FiniteRegionTiling P (second \ ((R ∪ out) ∪ next)) := by
    simpa only [Finset.union_assoc, Finset.union_comm, Finset.union_left_comm] using right.positive
  have hJoin : FiniteRegionTiling P (old ∪ next) :=
    hPhase.join_positive hM hH (fun p hp => (left.outputFits p hp).1) start
  have hTile := FiniteRegionTiling.join_disjoint_stageCuts first second (L ∪ input) (R ∪ out) old next
    hBand.1 (Finset.union_subset hL hIn) (Finset.union_subset hR hOut) hOld hNext
    hOldDisj hNewDisj hTileL hTileR hJoin
  have hTail : (d.shiftHeight H).above start (H + K) = out := d.shiftHeight_above start H K
  refine ⟨ArrayBoundary.fits_mono left.inputFits (Nat.le_add_right _ _),
    ArrayBoundary.shiftHeight_fits right.outputFits H, ?_, ?_, ?_, ?_⟩
  · rw [← hBand.2]
    exact Finset.union_subset (hL.trans Finset.subset_union_left) (hR.trans Finset.subset_union_right)
  · rw [hTail]
    exact hBand.1.mono hIn hOut
  · rw [hTail]
    exact Finset.disjoint_union_left.mpr
      ⟨Finset.disjoint_union_right.mpr ⟨(Finset.disjoint_union_right.mp left.reserveDisjoint).1, hBand.1.mono hL hOut⟩,
        Finset.disjoint_union_right.mpr ⟨hBand.1.symm.mono hR hIn, (Finset.disjoint_union_right.mp right.reserveDisjoint).2⟩⟩
  · rw [hTail, ← hBand.2]
    simpa only [Finset.union_assoc, Finset.union_comm, Finset.union_left_comm] using hTile

/-- A final stage has no outgoing array. Compose it with a periodic
prefix while keeping the literal empty state at the outer boundary. -/
theorem appendFinal {a b c : ArrayBoundary P movie scale} {L R : Finset (Site 4)}
    {start : ℤ} {H K M : ℕ}
    (left : PositiveArrayStage base a b L start H)
    (right : PositiveArrayStage base c (ArrayBoundary.empty P movie scale) R (start + (H : ℤ)) K)
    (hM : ∀ B ∈ P, (B movie : ℕ) ∣ M) (hH : M ∣ H) (hPhase : ArrayBoundary.PhaseMatched M b c) :
    PositiveArrayStage base a (ArrayBoundary.empty P movie scale) (L ∪ R) start (H + K) := by
  have h := left.append right hM hH hPhase
  have hTail : ((ArrayBoundary.empty P movie scale).shiftHeight H).above start (H + K) =
      (ArrayBoundary.empty P movie scale).above start (H + K) := by
    simp [ArrayBoundary.above, ArrayBoundary.shiftHeight, ArrayBoundary.empty, arrayOutputTail]
  refine ⟨h.inputFits, by simp [ArrayBoundary.Fits, ArrayBoundary.empty], h.reserveSubset, ?_, ?_, ?_⟩
  · rw [← hTail]
    exact h.boundaryDisjoint
  · rw [← hTail]
    exact h.reserveDisjoint
  · rw [← hTail]
    exact h.positive

theorem closed {physical channels : Finset (Site 4)} {start : ℤ} {height : ℕ}
    (h : PositiveArrayStage base (ArrayBoundary.empty P movie scale) (ArrayBoundary.empty P movie scale)
        (physical ∪ channels) start height) :
    FiniteRegionTiling P ((extrudedRegion movie start height base \ physical) \ channels) := by
  have he : (extrudedRegion movie start height base \ physical) \ channels =
      extrudedRegion movie start height base \ (physical ∪ channels) := by
    ext u
    simp only [Finset.mem_sdiff, Finset.mem_union]
    tauto
  rw [he]
  simpa [ArrayBoundary.empty, ArrayBoundary.below, ArrayBoundary.above, arrayInputPrefix, arrayOutputTail] using h.positive

theorem closed_channels_charge_zero {physical channels : Finset (Site 4)} {start : ℤ} {height : ℕ}
    (h : PositiveArrayStage base (ArrayBoundary.empty P movie scale) (ArrayBoundary.empty P movie scale)
        (physical ∪ channels) start height)
    (hDis : Disjoint physical channels)
    (hZero : finiteRegionCharge P (extrudedRegion movie start height base \ physical) = 0) :
    finiteRegionCharge P channels = 0 := by
  have hSub : channels ⊆ extrudedRegion movie start height base \ physical := by
    intro u hu
    exact Finset.mem_sdiff.mpr ⟨h.reserveSubset (Finset.mem_union_right _ hu),
      fun hp => Finset.disjoint_left.mp hDis hp hu⟩
  have hCharge := finiteRegionCharge_sdiff_of_subset P _ _ hSub
  rw [h.closed.charge_eq_zero, hZero, zero_sub] at hCharge
  exact neg_eq_zero.mp hCharge.symm

theorem finish {physical channels : Finset (Site 4)} {start : ℤ} {height : ℕ}
    (h : PositiveArrayStage base (ArrayBoundary.empty P movie scale) (ArrayBoundary.empty P movie scale)
        (physical ∪ channels) start height)
    (hDis : Disjoint physical channels) (hChannels : FiniteRegionTiling P channels) :
    FiniteRegionTiling P (extrudedRegion movie start height base \ physical) := by
  have hSub : channels ⊆ extrudedRegion movie start height base \ physical := by
    intro u hu
    exact Finset.mem_sdiff.mpr ⟨h.reserveSubset (Finset.mem_union_right _ hu),
      fun hp => Finset.disjoint_left.mp hDis hp hu⟩
  rw [← Finset.sdiff_union_of_subset hSub]
  exact h.closed.union hChannels Finset.sdiff_disjoint

end PositiveArrayStage
end ContinuousRectangleTilings.ProjectedArray
