import Theorems.RectangleTilingsUniformDenseTransfer
import Theorems.RectangleTilingsProtectedRelationLayout

/-! Protected local transfer at an original bottom carrier's literal anchor. -/

set_option autoImplicit false
set_option maxHeartbeats 2500000
noncomputable section

namespace ContinuousRectangleTilings.BottomCarrierTransfer
open TypedParticle ParticleBoundaryStages ParticleRestGaps SparseDetours SparseDetourStages
open DenseDispersalPlan ProtectedRelationLayout RealizedParticleReplacement ParticleParking
open scoped Classical

def workWidth (P T M S g B₀ a : ℕ) : ℕ :=
  max (ParticleParking.threshold 1 P T M S)
    ((2 * reach (P + 1) M B₀ a g + (a : ℤ) + 2 * (g : ℤ)).toNat)

/-- Fresh sparse parking is allocated around the existing carrier,
without changing its anchor or any occupied cell. -/
theorem exists_anchored_geometry {sizes : Box 2} {occupied : Finset (Offset sizes)} {axis : Fin 2}
    (E : PeelingOrder occupied axis) (base : HalfOpenLatticeBox 2) (p : Site 2)
    (C a M g S P T B₀ : ℕ) (ha : 0 < a) (hM : 0 < M)
    (hCM : C ≤ M) (hCa : C ≤ a) (hg : 6 * C ≤ g) (hgS : g ≤ S)
    (hIso : isolation (P + 1) M B₀ a g ≤ (S : ℤ)) (hP : occupied.card ≤ P)
    (haT : a ≤ T) (haB : a ≤ B₀)
    (hW : ∀ j, workspaceSides a S M sizes axis j ≤ T)
    (hB : ∀ j, a * (sizes j : ℕ) ≤ B₀)
    (hMargin : BoxMargin S base (denseOutwardWorkspace (macroGridBox p a sizes) axis a S M))
    (hbase : ∀ j, (workWidth P T M S g B₀ a : ℤ) ≤ base.upper j - base.lower j) :
    ∃ K : ParkedTargets E p a M S,
      DenseContextMovies.Geometry C E K (Boundary.empty a) base g (P + 1) B₀ := by
  let W := denseOutwardWorkspace (macroGridBox p a sizes) axis a S M
  have hcut : (ParticleParking.threshold 1 P T M S : ℤ) ≤ workWidth P T M S g B₀ a := by
    exact_mod_cast Nat.le_max_left (ParticleParking.threshold 1 P T M S)
      ((2 * reach (P + 1) M B₀ a g + (a : ℤ) + 2 * (g : ℤ)).toNat)
  have hroom (j : Fin 2) : 2 * reach (P + 1) M B₀ a g + (a : ℤ) + 2 * (g : ℤ) ≤
      base.upper j - base.lower j := by
    have hcN : (2 * reach (P + 1) M B₀ a g + (a : ℤ) + 2 * (g : ℤ)).toNat ≤
        workWidth P T M S g B₀ a := Nat.le_max_right _ _
    have hc : ((2 * reach (P + 1) M B₀ a g + (a : ℤ) + 2 * (g : ℤ)).toNat : ℤ) ≤
        workWidth P T M S g B₀ a := by exact_mod_cast hcN
    exact (Int.self_le_toNat _).trans (hc.trans (hbase j))
  have hwidth (_i : Fin 1) (_hi : _i ∈ (Finset.univ : Finset (Fin 1))) (j : Fin 2) :
      W.upper j - W.lower j ≤ (T : ℤ) := by
    dsimp only [W]
    rw [← workspace_eq]
    change p j + (workspaceSides a S M sizes axis j : ℤ) - p j ≤ (T : ℤ)
    have h : (workspaceSides a S M sizes axis j : ℤ) ≤ T := by exact_mod_cast hW j
    omega
  obtain ⟨park, hres, hmp, _, hclear, hsep⟩ := exists_simultaneous_residue_parking base
    (Finset.univ : Finset (Fin 1)) (fun _ => W) (Finset.univ : Finset (Fin occupied.card))
    (fun _ _ => a) (denseAnchor E p a) 1 P T M S hM (by simp) (by simpa using hP)
    hwidth (fun _ _ _ => haT) (fun j => hcut.trans (hbase j))
  let K : ParkedTargets E p a M S := ParkedTargets.of_protected E p a M S W
    (DenseContextMovies.carrier_nested_workspace p a S M sizes axis) park
    (fun i j hij => hsep i (Finset.mem_univ _) j (Finset.mem_univ _) hij)
    (fun i => hclear i (Finset.mem_univ _) 0 (Finset.mem_univ _))
    (fun i j => hres i (Finset.mem_univ _) j)
  have hbM : BoxMargin S base (macroGridBox p a sizes) :=
    BoxMargin.of_nested (DenseContextMovies.carrier_nested_workspace p a S M sizes axis) hMargin
  have hgS' : (g : ℤ) ≤ S := by exact_mod_cast hgS
  refine ⟨K, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · refine ⟨hCM, hCa, hg, hgS, hIso, ?_, ?_, ?_, ?_, by omega, haB, ?_, hroom⟩
    · intro j
      have h := hbM j
      constructor <;> omega
    · have h : W.upper axis + (S : ℤ) ≤ base.upper axis := (hMargin axis).2
      change W.upper axis + (g : ℤ) ≤ base.upper axis
      omega
    · intro i
      exact ParticleTransportPlan.separated_symm (hclear i (Finset.mem_univ _) 0 (Finset.mem_univ _))
    · intro i j
      have h := hmp i (Finset.mem_univ _) j
      change base.lower j + (S : ℤ) ≤ park i j ∧ park i j + (a : ℤ) + S ≤ base.upper j at h
      change base.lower j + (g : ℤ) ≤ park i j ∧ park i j + (a : ℤ) + g ≤ base.upper j
      constructor <;> omega
    · intro j
      change p j + ((a * (sizes j : ℕ) : ℕ) : ℤ) - p j ≤ (B₀ : ℤ)
      have hh : ((a * (sizes j : ℕ) : ℕ) : ℤ) ≤ B₀ := by exact_mod_cast hB j
      omega
  · simp [Boundary.empty]
  · simp [Boundary.empty]
  · simp [Boundary.empty]
  · simp [Boundary.empty]
  · simpa only [Boundary.empty, Finset.card_empty, Nat.zero_add] using Nat.add_le_add_right hP 1

/-- A genuine local transfer is built at the original bottom-carrier
anchor. The cutoff is independent of the period and packet shape. -/
theorem exists_anchored_transfer_uniform_threshold {palette : Finset (Box 3)}
    (hpalette : TwoAxisCondition palette) :
    ∃ C : ℕ, 0 < C ∧ ∀ (M : ℕ+), (∀ R ∈ palette, ∀ j, (R j : ℕ) ∣ (M : ℕ)) →
      ∀ {sizes : Box 2} {occupied : Finset (Offset sizes)} {axis : Fin 2}
      (E : PeelingOrder occupied axis) (base : HalfOpenLatticeBox 2) (p : Site 2)
      (a g S P T₀ B₀ : ℕ) (ha : 0 < a) (height : Offset sizes → ℕ),
      C ≤ (M : ℕ) → C ≤ a → 6 * C ≤ g → g ≤ S →
      isolation (P + 1) (M : ℕ) B₀ a g ≤ (S : ℤ) → occupied.card ≤ P →
      a ≤ T₀ → a ≤ B₀ →
      (∀ j, workspaceSides a S (M : ℕ) sizes axis j ≤ T₀) →
      (∀ j, a * (sizes j : ℕ) ≤ B₀) →
      BoxMargin S base (denseOutwardWorkspace (macroGridBox p a sizes) axis a S (M : ℕ)) →
      (∀ j, (workWidth P T₀ (M : ℕ) S g B₀ a : ℤ) ≤ base.upper j - base.lower j) →
      (∀ o ∈ occupied, (M : ℕ) ≤ height o ∧ height o < 2 * (M : ℕ)) → 0 < occupied.card →
      ∃ (K : ParkedTargets E p a (M : ℕ) S)
        (G : DenseContextMovies.Geometry C E K (Boundary.empty a) base g (P + 1) B₀)
        (T : BoundaryTransfer palette M (a := a) base.finsetCells),
        T.dense.Agrees (Boundary.macroSubset p a ha sizes occupied height) ∧
        T.sparse.Agrees (parkedBoundary E K ha height occupied.card) ∧
        T.duration = occupied.card * (6 * (4 * (M : ℕ))) ∧
        0 < T.duration ∧ T.duration ≤ P * (24 * (M : ℕ)) := by
  obtain ⟨C, hC, htransfer⟩ := exists_dense_context_transfer_all_shapes_uniform_threshold hpalette
  refine ⟨C, hC, ?_⟩
  intro M hM sizes occupied axis E base p a g S P T₀ B₀ ha height hCM hCa hg hgS hIso hP haT haB hW hB hMargin hbase hh hn
  obtain ⟨K, G⟩ := exists_anchored_geometry E base p C a (M : ℕ) g S P T₀ B₀ ha M.pos
    hCM hCa hg hgS hIso hP haT haB hW hB hMargin hbase
  obtain ⟨T, hd, hs, ht⟩ := htransfer M hM E K ha (Boundary.empty a) height base g (P + 1) B₀ G
    (4 * (M : ℕ)) (dvd_mul_left _ _) le_rfl hh (by simp [Boundary.empty]) hn
  have hDense : T.dense.Agrees (Boundary.macroSubset p a ha sizes occupied height) := by
    rw [hd]
    refine ⟨?_, ?_⟩
    · simp [DenseContextMovies.denseBoundary, Boundary.append, Boundary.empty]
    · intro u hu
      simp [DenseContextMovies.denseBoundary, Boundary.append, Boundary.empty]
  have hSparse : T.sparse.Agrees (parkedBoundary E K ha height occupied.card) := by
    rw [hs]
    refine ⟨?_, ?_⟩
    · simp [DenseContextMovies.sparseBoundary, DenseContextMovies.foreignPrefix, Boundary.append, Boundary.empty]
    · intro u hu
      simp [DenseContextMovies.sparseBoundary, DenseContextMovies.foreignPrefix, Boundary.append, Boundary.empty]
  refine ⟨K, G, T, hDense, hSparse, ht, ?_, ?_⟩
  · rw [ht]
    exact Nat.mul_pos hn (Nat.mul_pos (by decide) (Nat.mul_pos (by decide) M.pos))
  · rw [ht]
    simpa only [show 6 * (4 * (M : ℕ)) = 24 * (M : ℕ) by ring] using
      Nat.mul_le_mul_right (6 * (4 * (M : ℕ))) hP

def paddedWorkspace (W : HalfOpenLatticeBox 2) (L : ℕ) : HalfOpenLatticeBox 2 where
  lower j := W.lower j - (L : ℤ)
  upper j := W.upper j + (L : ℤ)

theorem paddedWorkspace_margin (W : HalfOpenLatticeBox 2) {S L : ℕ} (h : S ≤ L) :
    BoxMargin S (paddedWorkspace W L) W := by
  have h' : (S : ℤ) ≤ L := by exact_mod_cast h
  intro j
  change W.lower j - (L : ℤ) + (S : ℤ) ≤ W.lower j ∧ W.upper j + S ≤ W.upper j + L
  constructor <;> omega

theorem paddedWorkspace_width (W : HalfOpenLatticeBox 2) (L : ℕ) (j : Fin 2) :
    (paddedWorkspace W L).upper j - (paddedWorkspace W L).lower j =
      W.upper j - W.lower j + 2 * (L : ℤ) := by
  dsimp [paddedWorkspace]
  ring

/-- Allocate a concrete bounded protected rectangle around the original
carrier and construct its actual transfer there. The allocation width
depends only on the displayed numerical packet bounds. -/
theorem exists_allocated_transfer_uniform_threshold {palette : Finset (Box 3)}
    (hpalette : TwoAxisCondition palette) :
    ∃ C : ℕ, 0 < C ∧ ∀ (M : ℕ+), (∀ R ∈ palette, ∀ j, (R j : ℕ) ∣ (M : ℕ)) →
      ∀ {sizes : Box 2} {occupied : Finset (Offset sizes)} {axis : Fin 2}
      (E : PeelingOrder occupied axis) (p : Site 2) (a g S P T₀ B₀ : ℕ) (ha : 0 < a)
      (height : Offset sizes → ℕ), C ≤ (M : ℕ) → C ≤ a → 6 * C ≤ g → g ≤ S →
      isolation (P + 1) (M : ℕ) B₀ a g ≤ (S : ℤ) → occupied.card ≤ P →
      a ≤ T₀ → a ≤ B₀ →
      (∀ j, workspaceSides a S (M : ℕ) sizes axis j ≤ T₀) →
      (∀ j, a * (sizes j : ℕ) ≤ B₀) →
      (∀ o ∈ occupied, (M : ℕ) ≤ height o ∧ height o < 2 * (M : ℕ)) → 0 < occupied.card →
      let L := max S (workWidth P T₀ (M : ℕ) S g B₀ a)
      let Q := denseOutwardWorkspace (macroGridBox p a sizes) axis a S (M : ℕ)
      let base := paddedWorkspace Q L
      ∃ (K : ParkedTargets E p a (M : ℕ) S)
        (G : DenseContextMovies.Geometry C E K (Boundary.empty a) base g (P + 1) B₀)
        (T : BoundaryTransfer palette M (a := a) base.finsetCells),
        T.dense.Agrees (Boundary.macroSubset p a ha sizes occupied height) ∧
        T.sparse.Agrees (parkedBoundary E K ha height occupied.card) ∧
        T.duration = occupied.card * (6 * (4 * (M : ℕ))) ∧
        0 < T.duration ∧ T.duration ≤ P * (24 * (M : ℕ)) ∧
        BoxMargin S base (macroGridBox p a sizes) ∧
        (∀ j, base.upper j - base.lower j ≤ ((T₀ + 2 * L : ℕ) : ℤ)) := by
  obtain ⟨C, hC, htransfer⟩ := exists_anchored_transfer_uniform_threshold hpalette
  refine ⟨C, hC, ?_⟩
  intro M hM sizes occupied axis E p a g S P T₀ B₀ ha height hCM hCa hg hgS hIso hP haT haB hW hB hh hn
  dsimp only
  let L := max S (workWidth P T₀ (M : ℕ) S g B₀ a)
  let Q := denseOutwardWorkspace (macroGridBox p a sizes) axis a S (M : ℕ)
  let base := paddedWorkspace Q L
  have hMargin : BoxMargin S base Q := paddedWorkspace_margin Q (Nat.le_max_left _ _)
  have hQWidth (j : Fin 2) : Q.upper j - Q.lower j = (workspaceSides a S (M : ℕ) sizes axis j : ℤ) := by
    dsimp only [Q]
    rw [← workspace_eq]
    dsimp [runGeometryBox]
    omega
  have hbase (j : Fin 2) : (workWidth P T₀ (M : ℕ) S g B₀ a : ℤ) ≤ base.upper j - base.lower j := by
    rw [paddedWorkspace_width, hQWidth]
    have hl : (workWidth P T₀ (M : ℕ) S g B₀ a : ℤ) ≤ L := by exact_mod_cast Nat.le_max_right S (workWidth P T₀ (M : ℕ) S g B₀ a)
    have hw := Int.natCast_nonneg (workspaceSides a S (M : ℕ) sizes axis j)
    have hL := Int.natCast_nonneg L
    omega
  obtain ⟨K, G, T, hd, hs, ht, hpos, hbound⟩ := htransfer M hM E base p a g S P T₀ B₀ ha height
    hCM hCa hg hgS hIso hP haT haB hW hB hMargin hbase hh hn
  refine ⟨K, G, T, hd, hs, ht, hpos, hbound,
    BoxMargin.of_nested (DenseContextMovies.carrier_nested_workspace p a S (M : ℕ) sizes axis) hMargin, ?_⟩
  intro j
  rw [paddedWorkspace_width, hQWidth]
  have hw : (workspaceSides a S (M : ℕ) sizes axis j : ℤ) ≤ T₀ := by exact_mod_cast hW j
  push_cast
  omega

end ContinuousRectangleTilings.BottomCarrierTransfer
