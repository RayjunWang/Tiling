import Theorems.RectangleTilingsParticleTransportPlan
import Theorems.RectangleTilingsSparseParticleBoundaryMotion
import Theorems.RectangleTilingsParticleStageChain

/-! # Positive stages for the indexed two-leg transport plan -/

set_option autoImplicit false
set_option maxHeartbeats 1000000
noncomputable section

namespace ContinuousRectangleTilings.ParticleTransportStages

open SparseDetours SparseDetourStages ParticleBoundaryStages ParticleTransportPlan
open scoped Classical

variable {N : ℕ}

def emittedHeight (M : ℕ) (h : Fin N → ℕ) (active j : Fin N) : ℕ :=
  if j = active then 16 * M + h j else h j

theorem emittedHeight_modEq (M : ℕ) (h : Fin N → ℕ) (i j : Fin N) :
    Nat.ModEq M (emittedHeight M h i j) (h j) := by
  unfold emittedHeight
  split_ifs
  · change (16 * M + h j) % M = h j % M
    simp [Nat.add_mod]
  · exact Nat.ModEq.refl _

theorem erase_disjoint {a : ℕ} {f : Fin N ↪ Site 2}
    (hf : ((Finset.univ : Finset (Fin N)) : Set (Fin N)).PairwiseDisjoint
      fun i => (square a (f i)).finsetCells) (active : Fin N) :
    (((Finset.univ : Finset (Fin N)).erase active) : Set (Fin N)).PairwiseDisjoint
      fun i => (square a (f i)).finsetCells := by
  intro i _ j _ hij
  exact hf (Finset.mem_univ _) (Finset.mem_univ _) hij

theorem PositiveBoundaryStage.of_agrees {a H : ℕ} {P : Finset (Box 3)}
    {base : Finset (Site 2)} {S T U V : Boundary a} {X : Finset (Site 3)} {start : ℤ}
    (hstage : PositiveBoundaryStage P base S T X start H)
    (hS : S.Agrees U) (hT : T.Agrees V) :
    PositiveBoundaryStage P base U V X start H := by
  refine ⟨hS.fits hstage.inputFits, hT.fits hstage.outputFits, hstage.extraSubset, ?_, ?_, ?_⟩
  · rw [← hS.prefix, ← hT.tail]
    exact hstage.reservesDisjoint
  · rw [← hS.prefix, ← hT.tail]
    exact hstage.extrasDisjoint
  · simpa only [stageRegion, ← hS.prefix, ← hT.tail] using hstage.tile

/-- The single sparse-motion primitive on literal indexed boundaries.
Every nonselected index keeps both its anchor and its canonical height. -/
theorem exists_indexed_motion_uniform_threshold {P : Finset (Box 3)} (hP : TwoAxisCondition P) :
    ∃ C : ℕ, 0 < C ∧ ∀ (M : ℕ+), (∀ R ∈ P, ∀ j, (R j : ℕ) ∣ (M : ℕ)) →
      ∀ (a g B₀ : ℕ) (base : HalfOpenLatticeBox 2) (start : ℤ)
        (f k : Fin N ↪ Site 2) (h : Fin N → ℕ) (active : Fin N)
        (hf : ((Finset.univ : Finset (Fin N)) : Set (Fin N)).PairwiseDisjoint fun i => (square a (f i)).finsetCells)
        (hk : ((Finset.univ : Finset (Fin N)) : Set (Fin N)).PairwiseDisjoint fun i => (square a (k i)).finsetCells),
      C ≤ (M : ℕ) → C ≤ a → 6 * C ≤ g → a ≤ B₀ →
      (∀ i, (M : ℕ) ≤ h i ∧ h i < 2 * (M : ℕ)) →
      (∀ i, i ≠ active → f i = k i) →
      StationaryGeometry C base
        ((Boundary.ofIndexed a ((Finset.univ : Finset (Fin N)).erase active) f h
          (erase_disjoint hf active)).anchors) (square a) →
      (∀ i, BoundaryMargin a g base (f i)) →
      BoundaryMargin a g base (k active) →
      (∀ j, Int.ModEq ((M : ℕ) : ℤ) (f active j) (k active j)) →
      (∀ j, 2 * reach N (M : ℕ) B₀ a g + (a : ℤ) + 2 * (g : ℤ) ≤
        base.upper j - base.lower j) →
      (∀ i, i ≠ active → (square a (f active)).SeparatedBy (square a (f i))
        (isolation N (M : ℕ) B₀ a g)) →
      (∀ i, i ≠ active → (square a (k active)).SeparatedBy (square a (f i))
        (isolation N (M : ℕ) B₀ a g)) →
      PositiveBoundaryStage P base.finsetCells
        (Boundary.ofIndexed a Finset.univ f h hf)
        (Boundary.ofIndexed a Finset.univ k (emittedHeight (M : ℕ) h active) hk)
        ∅ start (20 * (M : ℕ)) := by
  obtain ⟨C, hC, hmove⟩ := exists_sparseParticleBoundaryMotion_uniform_threshold hP
  refine ⟨C, hC, ?_⟩
  intro M hM a g B₀ base start f k h active hf hk hCM hCa hg haB hh he hstat hm hkm hphase hroom hs ht
  let I : Finset (Fin N) := Finset.univ
  let stable := Boundary.ofIndexed a (I.erase active) f h (erase_disjoint hf active)
  have hlow : C ≤ h active := hCM.trans (hh active).1
  have hhigh : C ≤ 4 * (M : ℕ) - h active := by have := hh active; omega
  have hsum : h active + (4 * (M : ℕ) - h active) = 4 * (M : ℕ) := by have := hh active; omega
  have hH : 5 * (h active + (4 * (M : ℕ) - h active)) = 20 * (M : ℕ) := by omega
  have hemit : 20 * (M : ℕ) - (4 * (M : ℕ) - h active) =
      emittedHeight (M : ℕ) h active active := by simp only [emittedHeight, ite_true]; have := hh active; omega
  have hstable : stable.Fits base.finsetCells (20 * (M : ℕ)) := by
    apply Boundary.ofIndexed_fits
    intro i hi
    refine ⟨by have := hh i; omega, ?_⟩
    intro u hu
    apply (base.mem_finsetCells_iff u).mpr
    intro j
    have hb := hm i j
    have hu' := ((square a (f i)).mem_finsetCells_iff u).mp hu j
    change f i j ≤ u j ∧ u j < f i j + (a : ℤ) at hu'
    constructor <;> omega
  have hcard : stable.anchors.card ≤ N := by
    change ((I.erase active).map f).card ≤ N
    rw [Finset.card_map]
    exact Finset.card_erase_le.trans (by simp [I])
  have hs' : ∀ t ∈ stable.anchors, (square a (f active)).SeparatedBy (square a t)
      (isolation N (M : ℕ) B₀ a g) := by
    intro t ht
    obtain ⟨i, hi, rfl⟩ := Finset.mem_map.mp ht
    exact hs i (Finset.mem_erase.mp hi).1
  have ht' : ∀ t ∈ stable.anchors, (square a (k active)).SeparatedBy (square a t)
      (isolation N (M : ℕ) B₀ a g) := by
    intro t hmem
    obtain ⟨i, hi, rfl⟩ := Finset.mem_map.mp hmem
    exact ht i (Finset.mem_erase.mp hi).1
  obtain ⟨hi, ho, hfit, hkfit, hd, htile⟩ := hmove M hM N B₀ a g (h active)
    (4 * (M : ℕ) - h active) base stable start (f active) (k active)
    hCM hCa hlow hhigh (by rw [hsum]; exact dvd_mul_left _ _) hg hcard haB
    hstat (by simpa only [hH] using hstable) (hm active) hkm hphase hroom hs' ht'
  have hin := indexed_erase_append_single_agrees I active (Finset.mem_univ _) f f h h
    (erase_disjoint hf active) hf (fun i _ => ⟨rfl, rfl⟩) hi
  have hout := indexed_erase_append_single_agrees I active (Finset.mem_univ _) f k h
    (emittedHeight (M : ℕ) h active) (erase_disjoint hf active) hk
    (fun i hi => ⟨he i (Finset.mem_erase.mp hi).1, by
      simp [emittedHeight, (Finset.mem_erase.mp hi).1]⟩)
    (by simpa only [hH, hemit] using ho)
  have hstage : PositiveBoundaryStage P base.finsetCells
      (stable.append (Boundary.single a (f active) (h active)) hi)
      (stable.append (Boundary.single a (k active)
        (emittedHeight (M : ℕ) h active active)) (by simpa only [hH, hemit] using ho))
      ∅ start (20 * (M : ℕ)) := by
    refine ⟨?_, ?_, Finset.empty_subset _, ?_, by simp, ?_⟩
    · simpa only [hH] using hfit
    · simpa only [hH, hemit] using hkfit
    · simpa only [hH, hemit] using hd
    · simpa only [hH, hemit] using htile
  exact PositiveBoundaryStage.of_agrees hstage hin hout

def pathEmbedding {ι : Type*} {p q : Fin N → Site 2}
    {base : HalfOpenLatticeBox 2} {F : Finset ι} {O : ι → HalfOpenLatticeBox 2}
    {a S M : ℕ} (R : FreshParking p q base F O a S M) (ha : 0 < a)
    (hp : Separated a S p) (hq : Separated a S q) (t : ℕ) : Fin N ↪ Site 2 :=
  ⟨configuration p R.anchor q t, separated_injective ha (configuration_separated R hp hq t)⟩

theorem pathDisjoint {ι : Type*} {p q : Fin N → Site 2}
    {base : HalfOpenLatticeBox 2} {F : Finset ι} {O : ι → HalfOpenLatticeBox 2}
    {a S M : ℕ} (R : FreshParking p q base F O a S M) (ha : 0 < a)
    (hp : Separated a S p) (hq : Separated a S q) (t : ℕ) :
    ((Finset.univ : Finset (Fin N)) : Set (Fin N)).PairwiseDisjoint
      fun i => (square a (pathEmbedding R ha hp hq t i)).finsetCells := by
  intro i _ j _ hij
  exact (configuration_separated R hp hq t i j hij).disjoint_finsetCells (Int.natCast_nonneg _)

def inputBoundary {ι : Type*} {p q : Fin N → Site 2}
    {base : HalfOpenLatticeBox 2} {F : Finset ι} {O : ι → HalfOpenLatticeBox 2}
    {a S M : ℕ} (R : FreshParking p q base F O a S M) (ha : 0 < a)
    (hp : Separated a S p) (hq : Separated a S q) (h : Fin N → ℕ) (t : ℕ) : Boundary a :=
  Boundary.ofIndexed a Finset.univ (pathEmbedding R ha hp hq t) h (pathDisjoint R ha hp hq t)

def outputBoundary {ι : Type*} {p q : Fin N → Site 2}
    {base : HalfOpenLatticeBox 2} {F : Finset ι} {O : ι → HalfOpenLatticeBox 2}
    {a S M : ℕ} (R : FreshParking p q base F O a S M) (ha : 0 < a)
    (hp : Separated a S p) (hq : Separated a S q) (h : Fin N → ℕ) (t : Fin (2 * N)) : Boundary a :=
  Boundary.ofIndexed a Finset.univ (pathEmbedding R ha hp hq (t.val + 1))
    (emittedHeight M h (movingIndex t)) (pathDisjoint R ha hp hq (t.val + 1))

theorem output_phase_matches_input {ι : Type*} {p q : Fin N → Site 2}
    {base : HalfOpenLatticeBox 2} {F : Finset ι} {O : ι → HalfOpenLatticeBox 2}
    {a S M : ℕ} (R : FreshParking p q base F O a S M) (ha : 0 < a)
    (hp : Separated a S p) (hq : Separated a S q) (h : Fin N → ℕ) (t : Fin (2 * N)) :
    PhaseMatched M (outputBoundary R ha hp hq h t) (inputBoundary R ha hp hq h (t.val + 1)) := by
  exact PhaseMatched.ofIndexed (fun i _ => emittedHeight_modEq M h (movingIndex t) i)

theorem inputBoundary_anchors {ι : Type*} {p q : Fin N → Site 2}
    {base : HalfOpenLatticeBox 2} {F : Finset ι} {O : ι → HalfOpenLatticeBox 2}
    {a S M : ℕ} (R : FreshParking p q base F O a S M) (ha : 0 < a)
    (hp : Separated a S p) (hq : Separated a S q) (h : Fin N → ℕ) (t : ℕ) :
    (inputBoundary R ha hp hq h t).anchors =
      (Finset.univ : Finset (Fin N)).image (configuration p R.anchor q t) := by
  exact Finset.map_eq_image _ _

theorem inputBoundary_height {ι : Type*} {p q : Fin N → Site 2}
    {base : HalfOpenLatticeBox 2} {F : Finset ι} {O : ι → HalfOpenLatticeBox 2}
    {a S M : ℕ} (R : FreshParking p q base F O a S M) (ha : 0 < a)
    (hp : Separated a S p) (hq : Separated a S q) (h : Fin N → ℕ) (t : ℕ) (i : Fin N) :
    (inputBoundary R ha hp hq h t).height (configuration p R.anchor q t i) = h i :=
  Boundary.ofIndexed_height _ _ _ _ _ _

theorem inputBoundary_start_anchors {ι : Type*} {p q : Fin N → Site 2}
    {base : HalfOpenLatticeBox 2} {F : Finset ι} {O : ι → HalfOpenLatticeBox 2}
    {a S M : ℕ} (R : FreshParking p q base F O a S M) (ha : 0 < a)
    (hp : Separated a S p) (hq : Separated a S q) (h : Fin N → ℕ) :
    (inputBoundary R ha hp hq h 0).anchors = (Finset.univ : Finset (Fin N)).image p := by
  rw [inputBoundary_anchors, configuration_start]

theorem inputBoundary_finish_anchors {ι : Type*} {p q : Fin N → Site 2}
    {base : HalfOpenLatticeBox 2} {F : Finset ι} {O : ι → HalfOpenLatticeBox 2}
    {a S M : ℕ} (R : FreshParking p q base F O a S M) (ha : 0 < a)
    (hp : Separated a S p) (hq : Separated a S q) (h : Fin N → ℕ) :
    (inputBoundary R ha hp hq h (2 * N)).anchors = (Finset.univ : Finset (Fin N)).image q := by
  rw [inputBoundary_anchors, configuration_finish]

theorem final_output_phase_matches {ι : Type*} {p q : Fin N → Site 2}
    {base : HalfOpenLatticeBox 2} {F : Finset ι} {O : ι → HalfOpenLatticeBox 2}
    {a S M : ℕ} (R : FreshParking p q base F O a S M) (ha : 0 < a)
    (hp : Separated a S p) (hq : Separated a S q) (h : Fin N → ℕ) (hN : 0 < N) :
    PhaseMatched M
      ((outputBoundary R ha hp hq h ⟨2 * N - 1, by omega⟩).shiftHeight
        ((2 * N - 1) * (20 * M)))
      (inputBoundary R ha hp hq h (2 * N)) := by
  have hmatch := output_phase_matches_input R ha hp hq h ⟨2 * N - 1, by omega⟩
  have hend : (2 * N - 1) + 1 = 2 * N := by omega
  change PhaseMatched M (outputBoundary R ha hp hq h ⟨2 * N - 1, by omega⟩)
    (inputBoundary R ha hp hq h ((2 * N - 1) + 1)) at hmatch
  rw [hend] at hmatch
  exact hmatch.shiftHeight_left (dvd_mul_of_dvd_right (dvd_mul_left M 20) _)

theorem separated_mono {A B : HalfOpenLatticeBox 2} {s t : ℤ}
    (h : A.SeparatedBy B s) (hst : t ≤ s) : A.SeparatedBy B t := by
  obtain ⟨j, h | h⟩ := h
  · exact ⟨j, Or.inl (by omega)⟩
  · exact ⟨j, Or.inr (by omega)⟩

theorem stationaryGeometry_of_indexed {a C g S : ℕ} {base : HalfOpenLatticeBox 2}
    (I : Finset (Fin N)) (f : Fin N ↪ Site 2) (h : Fin N → ℕ)
    (hd : (I : Set (Fin N)).PairwiseDisjoint fun i => (square a (f i)).finsetCells)
    (hCa : C ≤ a) (hCg : C ≤ g) (hCS : 6 * C ≤ S)
    (hbase : ∀ j, (C : ℤ) ≤ base.upper j - base.lower j)
    (hm : ∀ i, BoundaryMargin a g base (f i)) (hs : Separated a S f) :
    StationaryGeometry C base (Boundary.ofIndexed a I f h hd).anchors (square a) := by
  have hCa' : (C : ℤ) ≤ a := by exact_mod_cast hCa
  have hCg' : (C : ℤ) ≤ g := by exact_mod_cast hCg
  have hCS' : 6 * (C : ℤ) ≤ S := by exact_mod_cast hCS
  refine ⟨hbase, ?_, ?_, ?_, ?_, ?_⟩
  · intro t ht
    obtain ⟨i, _, rfl⟩ := Finset.mem_map.mp ht
    intro j
    have hh := hm i j
    change base.lower j ≤ f i j ∧ f i j ≤ f i j + (a : ℤ) ∧ f i j + a ≤ base.upper j
    constructor
    · omega
    · constructor <;> omega
  · intro t ht j
    obtain ⟨i, _, rfl⟩ := Finset.mem_map.mp ht
    change (C : ℤ) ≤ f i j + (a : ℤ) - f i j
    omega
  · intro t ht j
    obtain ⟨i, _, rfl⟩ := Finset.mem_map.mp ht
    have hh := hm i j
    right
    change (C : ℤ) ≤ f i j - base.lower j
    omega
  · intro t ht j
    obtain ⟨i, _, rfl⟩ := Finset.mem_map.mp ht
    have hh := hm i j
    right
    change (C : ℤ) ≤ base.upper j - (f i j + (a : ℤ))
    omega
  · intro t ht s hs' hts
    obtain ⟨i, _, rfl⟩ := Finset.mem_map.mp ht
    obtain ⟨j, _, rfl⟩ := Finset.mem_map.mp hs'
    exact separated_mono (hs i j (fun he => hts (congrArg f he))) hCS'

/-- Every scheduled move in the fresh-parking plan has an actual positive
stage of the same literal height `20*M`. -/
theorem exists_transport_step_uniform_threshold {P : Finset (Box 3)} (hP : TwoAxisCondition P) :
    ∃ C : ℕ, 0 < C ∧ ∀ (M : ℕ+), (∀ R ∈ P, ∀ j, (R j : ℕ) ∣ (M : ℕ)) →
      ∀ {ι : Type} {p q : Fin N → Site 2} {base : HalfOpenLatticeBox 2}
        {F : Finset ι} {O : ι → HalfOpenLatticeBox 2} {a S : ℕ},
      (R : FreshParking p q base F O a S (M : ℕ)) →
      (ha : 0 < a) → (hp : Separated a S p) → (hq : Separated a S q) →
      ∀ (g B₀ : ℕ) (h : Fin N → ℕ),
      C ≤ (M : ℕ) → C ≤ a → 6 * C ≤ g → g ≤ S → 6 * C ≤ S → a ≤ B₀ →
      (∀ i, (M : ℕ) ≤ h i ∧ h i < 2 * (M : ℕ)) →
      (∀ i, BoundaryMargin a g base (p i)) → (∀ i, BoundaryMargin a g base (q i)) →
      (∀ i j, Int.ModEq ((M : ℕ) : ℤ) (p i j) (q i j)) →
      isolation N (M : ℕ) B₀ a g ≤ (S : ℤ) →
      (∀ j, 2 * reach N (M : ℕ) B₀ a g + (a : ℤ) + 2 * (g : ℤ) ≤
        base.upper j - base.lower j) →
      ∀ (start : ℤ) (t : Fin (2 * N)),
      PositiveBoundaryStage P base.finsetCells
        (inputBoundary R ha hp hq h t.val)
        (outputBoundary R ha hp hq h t) ∅ start (20 * (M : ℕ)) := by
  obtain ⟨C, hC, hstep⟩ := exists_indexed_motion_uniform_threshold (N := N) hP
  refine ⟨C, hC, ?_⟩
  intro M hM ι p q base F O a S R ha hp hq g B₀ h hCM hCa hg hgS hCS haB hh hpm hqm hpq hiso hroom start t
  have hm (t : ℕ) (i : Fin N) := configuration_margin R hgS hpm hqm t i
  have hbase (j : Fin 2) : (C : ℤ) ≤ base.upper j - base.lower j := by
    have hr := reach_nonneg N (M : ℕ) B₀ a g M.pos
    have hc : (C : ℤ) ≤ a := by exact_mod_cast hCa
    have hroom' := hroom j
    have hg0 : (0 : ℤ) ≤ g := Int.natCast_nonneg _
    omega
  have hunchanged (i : Fin N) (hi : i ≠ movingIndex t) :
      pathEmbedding R ha hp hq t.val i = pathEmbedding R ha hp hq (t.val + 1) i :=
    (configuration_step_unchanged p R.anchor q t i hi).symm
  have hstat := stationaryGeometry_of_indexed
    ((Finset.univ : Finset (Fin N)).erase (movingIndex t))
    (pathEmbedding R ha hp hq t.val) h (erase_disjoint (pathDisjoint R ha hp hq t.val) (movingIndex t))
    hCa (by omega) hCS hbase (hm t.val) (configuration_separated R hp hq t.val)
  apply hstep M hM a g B₀ base start (pathEmbedding R ha hp hq t.val)
    (pathEmbedding R ha hp hq (t.val + 1)) h (movingIndex t)
    (pathDisjoint R ha hp hq t.val) (pathDisjoint R ha hp hq (t.val + 1))
    hCM hCa hg haB hh hunchanged hstat (hm t.val) (hm (t.val + 1) (movingIndex t))
    (configuration_step_residue R hpq t) hroom
  · intro i hi
    exact separated_mono (moving_endpoints_clear_stationary R hp hq t i hi).1 hiso
  · intro i hi
    exact separated_mono (moving_endpoints_clear_stationary R hp hq t i hi).2 hiso

def scheduledOutput {ι : Type*} {p q : Fin N → Site 2}
    {base : HalfOpenLatticeBox 2} {F : Finset ι} {O : ι → HalfOpenLatticeBox 2}
    {a S M : ℕ} (R : FreshParking p q base F O a S M) (ha : 0 < a)
    (hp : Separated a S p) (hq : Separated a S q) (h : Fin N → ℕ) (t : ℕ) : Boundary a :=
  if ht : t < 2 * N then outputBoundary R ha hp hq h ⟨t, ht⟩
    else inputBoundary R ha hp hq h (t + 1)

theorem scheduledOutput_phase_matches {ι : Type*} {p q : Fin N → Site 2}
    {base : HalfOpenLatticeBox 2} {F : Finset ι} {O : ι → HalfOpenLatticeBox 2}
    {a S M : ℕ} (R : FreshParking p q base F O a S M) (ha : 0 < a)
    (hp : Separated a S p) (hq : Separated a S q) (h : Fin N → ℕ) (t : ℕ) :
    PhaseMatched M (scheduledOutput R ha hp hq h t) (inputBoundary R ha hp hq h (t + 1)) := by
  unfold scheduledOutput
  split_ifs with ht
  · exact output_phase_matches_input R ha hp hq h ⟨t, ht⟩
  · exact ⟨rfl, fun _ _ => Nat.ModEq.refl _⟩

theorem stageOffset_constant (H n : ℕ) : stageOffset (fun _ => H) n = n * H := by
  simp [stageOffset]

/-- Glue all `2*N` actual transport stages. Only the literal first prefix
and final tail remain; the total height is exactly `2*N*(20*M)`. -/
theorem exists_transport_chain_uniform_threshold {P : Finset (Box 3)} (hP : TwoAxisCondition P) :
    ∃ C : ℕ, 0 < C ∧ ∀ (M : ℕ+), (∀ R ∈ P, ∀ j, (R j : ℕ) ∣ (M : ℕ)) →
      ∀ {ι : Type} {p q : Fin N → Site 2} {base : HalfOpenLatticeBox 2}
        {F : Finset ι} {O : ι → HalfOpenLatticeBox 2} {a S : ℕ},
      (R : FreshParking p q base F O a S (M : ℕ)) →
      (ha : 0 < a) → (hp : Separated a S p) → (hq : Separated a S q) →
      ∀ (g B₀ : ℕ) (h : Fin N → ℕ),
      C ≤ (M : ℕ) → C ≤ a → 6 * C ≤ g → g ≤ S → 6 * C ≤ S → a ≤ B₀ →
      (∀ i, (M : ℕ) ≤ h i ∧ h i < 2 * (M : ℕ)) →
      (∀ i, BoundaryMargin a g base (p i)) → (∀ i, BoundaryMargin a g base (q i)) →
      (∀ i j, Int.ModEq ((M : ℕ) : ℤ) (p i j) (q i j)) →
      isolation N (M : ℕ) B₀ a g ≤ (S : ℤ) →
      (∀ j, 2 * reach N (M : ℕ) B₀ a g + (a : ℤ) + 2 * (g : ℤ) ≤
        base.upper j - base.lower j) →
      ∀ (start : ℤ) (hN : 0 < N),
      PositiveBoundaryStage P base.finsetCells
        (inputBoundary R ha hp hq h 0)
        ((outputBoundary R ha hp hq h ⟨2 * N - 1, by omega⟩).shiftHeight
          ((2 * N - 1) * (20 * (M : ℕ))))
        ∅ start ((2 * N) * (20 * (M : ℕ))) := by
  obtain ⟨Cm, hCm, hmove⟩ := exists_transport_step_uniform_threshold (N := N) hP
  obtain ⟨Cj, hjoin⟩ := exists_positive_boundary_chain_uniform_threshold hP
  refine ⟨max Cm Cj, lt_of_lt_of_le hCm (Nat.le_max_left _ _), ?_⟩
  intro M hM ι p q base F O a S R ha hp hq g B₀ h hCM hCa hg hgS hCS haB hh hpm hqm hpq hiso hroom start hN
  have hmM : Cm ≤ (M : ℕ) := (Nat.le_max_left _ _).trans hCM
  have hma : Cm ≤ a := (Nat.le_max_left _ _).trans hCa
  have hmg : 6 * Cm ≤ g := (Nat.mul_le_mul_left 6 (Nat.le_max_left _ _)).trans hg
  have hmS : 6 * Cm ≤ S := (Nat.mul_le_mul_left 6 (Nat.le_max_left _ _)).trans hCS
  have hstages (t : ℕ) (ht : t < 2 * N) :
      PositiveBoundaryStage P base.finsetCells (inputBoundary R ha hp hq h t)
        (scheduledOutput R ha hp hq h t) ∅
        (start + (stageOffset (fun _ => 20 * (M : ℕ)) t : ℤ)) (20 * (M : ℕ)) := by
    simpa only [scheduledOutput, dif_pos ht] using
      hmove M hM R ha hp hq g B₀ h hmM hma hmg hgS hmS haB hh hpm hqm hpq hiso hroom
        (start + (stageOffset (fun _ => 20 * (M : ℕ)) t : ℤ)) ⟨t, ht⟩
  have hresult := hjoin (M : ℕ) hM a base.finsetCells start (fun _ => 20 * (M : ℕ))
    (inputBoundary R ha hp hq h) (scheduledOutput R ha hp hq h) (fun _ => ∅)
    ((Nat.le_max_right _ _).trans hCa) (2 * N) (by omega)
    (fun _ _ => dvd_mul_left _ _) hstages
    (fun t _ => scheduledOutput_phase_matches R ha hp hq h t)
  have hempty : (Finset.range (2 * N)).biUnion (fun _ => (∅ : Finset (Site 3))) = ∅ := by
    ext u
    simp
  rw [hempty] at hresult
  simpa [stageOffset_constant, scheduledOutput, show 2 * N - 1 < 2 * N by omega] using hresult

end ContinuousRectangleTilings.ParticleTransportStages
