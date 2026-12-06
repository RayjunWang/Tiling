import Theorems.RectangleTilingsPreparedParticleReplacement
import Theorems.RectangleTilingsParticleStageChain

/-! # Prepared positive neutral replacements on literal boundaries -/

set_option autoImplicit false
set_option maxHeartbeats 1000000
noncomputable section

namespace ContinuousRectangleTilings.TypedParticle

open ParticleBoundaryStages SparseDetourStages SparseDetours
open scoped Classical

/-- A primitive with physical boundary states and exact inventory
readback in its unchanged context. -/
structure ReplacementStage (P : Finset (Box 3)) (M : ℕ+) {a : ℕ}
    (base : Finset (Site 2)) (stable : Boundary a) (x y : Inventory M)
    (start : ℤ) (H : ℕ) where
  input : Boundary a
  output : Boundary a
  positive : PositiveBoundaryStage P base input output ∅ start H
  inputInventory : input.inventory M = stable.inventory M + x
  outputInventory : output.inventory M = stable.inventory M + y

theorem ReplacementStage.contextReplacement {P : Finset (Box 3)} {M : ℕ+} {a : ℕ}
    {base : Finset (Site 2)} {stable : Boundary a} {x y : Inventory M} {start : ℤ} {H : ℕ}
    (S : ReplacementStage P M base stable x y start H)
    (h : Replacement P M x y ∨ Replacement P M y x) :
    ContextReplacement (Replacement P M) (S.input.inventory M) (S.output.inventory M) :=
  ⟨stable.inventory M, x, y, h, S.inputInventory, S.outputInventory⟩

theorem packet_geometry_readback {a C : ℕ} {base F : HalfOpenLatticeBox 2}
    {stable : Boundary a} (hG : StageGeometry C base stable.anchors (square a) F) :
    F.finsetCells ⊆ base.finsetCells ∧ Disjoint stable.footprints F.finsetCells := by
  constructor
  · intro u hu
    apply (base.mem_finsetCells_iff u).mpr
    intro j
    have h := (F.mem_finsetCells_iff u).mp hu j
    have hg : F.IsNestedIn base := hG.nested none (by simp [holeTags])
    exact ⟨(hg j).1.trans h.1, h.2.trans_le (hg j).2.2⟩
  · apply Finset.disjoint_left.mpr
    intro u hu hv
    obtain ⟨p, hp, hpu⟩ := Finset.mem_biUnion.mp hu
    have hg : F.SeparatedBy (square a p) (6 * (C : ℤ)) :=
      hG.separated none (by simp [holeTags]) (some p) (by simpa [holeTags] using hp) (by simp)
    exact Finset.disjoint_left.mp (hg.disjoint_finsetCells (by positivity)) hv hpu

private theorem prefix_tail_disjoint_of_footprints {a : ℕ} (S T : Boundary a)
    (h : Disjoint S.footprints T.footprints) (start : ℤ) (H : ℕ) :
    Disjoint (S.prefix start) (T.tail start H) := by
  apply Finset.disjoint_left.mpr
  intro u hu hv
  obtain ⟨p, hp, hpu⟩ := Finset.mem_biUnion.mp hu
  obtain ⟨q, hq, hqu⟩ := Finset.mem_biUnion.mp hv
  exact Finset.disjoint_left.mp h
    (Finset.mem_biUnion.mpr ⟨p, hp, ((mem_tailPrismCells _ _ _ u).mp hpu).2.2⟩)
    (Finset.mem_biUnion.mpr ⟨q, hq, ((mem_tailPrismCells _ _ _ u).mp hqu).2.2⟩)

theorem Boundary.append_empty_agrees {a : ℕ} (S : Boundary a)
    (hd : Disjoint S.footprints (Boundary.empty a).footprints) :
    (S.append (Boundary.empty a) hd).Agrees S := by
  refine ⟨by simp [Boundary.append, Boundary.empty], ?_⟩
  intro p hp
  have hp' : p ∈ S.anchors := by simpa [Boundary.append, Boundary.empty] using hp
  simp only [Boundary.append, if_pos hp']

/-- Turn the two literal neutral-carrier tilings into actual birth and
death stages. The empty active boundary is represented by `stable`
itself; no height-zero particles are added. -/
theorem certify_neutral_boundary_stages {P : Finset (Box 3)} {a H height : ℕ}
    (ha : 0 < a) (base F : HalfOpenLatticeBox 2) (stable active : Boundary a)
    (start : ℤ) (hheight : height ≤ H)
    (hstable : stable.Fits base.finsetCells H)
    (hfoot : active.footprints = F.finsetCells) (hsub : F.finsetCells ⊆ base.finsetCells)
    (hgap : Disjoint stable.footprints F.finsetCells)
    (hconstant : ∀ p ∈ active.anchors, active.height p = height)
    (hbirth : FiniteRegionTiling P (region base.finsetCells stable.footprints
      F.finsetCells F.finsetCells start H 0 (H - height)))
    (hdeath : FiniteRegionTiling P (region base.finsetCells stable.footprints
      F.finsetCells F.finsetCells start H height 0)) :
    ∃ hc : Disjoint stable.footprints active.footprints,
      PositiveBoundaryStage P base.finsetCells stable (stable.append active hc) ∅ start H ∧
      PositiveBoundaryStage P base.finsetCells (stable.append active hc) stable ∅ start H ∧
      ∀ M : ℕ+, (stable.append active hc).inventory M = stable.inventory M + active.inventory M := by
  have hc : Disjoint stable.footprints active.footprints := hfoot ▸ hgap
  have hempty : Disjoint stable.footprints (Boundary.empty a).footprints := by
    rw [Boundary.empty_footprints]
    simp
  have he := Boundary.append_empty_agrees stable hempty
  have hfit : (stable.append active hc).Fits base.finsetCells H :=
    Boundary.fits_append ha hc hstable (Boundary.fits_of_footprints (hfoot ▸ hsub)
      (fun p hp => (hconstant p hp).trans_le hheight))
  have hfront : active.prefix start = tailPrismCells start height F.finsetCells := by
    rw [Boundary.prefix_constant active start height hconstant, hfoot]
  have hback : active.tail start H =
      tailPrismCells (start + (H : ℤ) - ((H - height : ℕ) : ℤ)) (H - height) F.finsetCells := by
    rw [Boundary.tail_constant active start H height hconstant, hfoot, Nat.cast_sub hheight]
    congr 1
    ring
  have hzeroFront : (Boundary.empty a).prefix start = tailPrismCells start 0 F.finsetCells := by
    rw [Boundary.empty_prefix, tailPrismCells_zero]
  have hzeroBack : (Boundary.empty a).tail start H =
      tailPrismCells (start + (H : ℤ) - (0 : ℤ)) 0 F.finsetCells := by
    rw [Boundary.empty_tail, tailPrismCells_zero]
  have hbirthRegion := stageRegion_eq_stable_and_active ha base.finsetCells F.finsetCells F.finsetCells
    stable (Boundary.empty a) active start H 0 (H - height) hempty hc
    (fun p hp => (hstable p hp).1) hzeroFront hback ∅
  have hdeathRegion := stageRegion_eq_stable_and_active ha base.finsetCells F.finsetCells F.finsetCells
    stable active (Boundary.empty a) start H height 0 hc hempty
    (fun p hp => (hstable p hp).1) hfront hzeroBack ∅
  have hbirth' : FiniteRegionTiling P
      (stageRegion base.finsetCells stable (stable.append active hc) ∅ start H) := by
    have heq : stageRegion base.finsetCells stable (stable.append active hc) ∅ start H =
        region base.finsetCells stable.footprints F.finsetCells F.finsetCells start H 0 (H - height) := by
      simpa only [stageRegion, he.prefix, Finset.sdiff_empty] using hbirthRegion
    rwa [heq]
  have hdeath' : FiniteRegionTiling P
      (stageRegion base.finsetCells (stable.append active hc) stable ∅ start H) := by
    have heq : stageRegion base.finsetCells (stable.append active hc) stable ∅ start H =
        region base.finsetCells stable.footprints F.finsetCells F.finsetCells start H height 0 := by
      simpa only [stageRegion, he.tail, Finset.sdiff_empty] using hdeathRegion
    rwa [heq]
  refine ⟨hc, ⟨hstable, hfit, Finset.empty_subset _, ?_, by simp, hbirth'⟩,
    ⟨hfit, hstable, Finset.empty_subset _, ?_, by simp, hdeath'⟩,
    fun M => stable.append_inventory active ha M hc⟩
  · rw [stable.tail_append active ha hc]
    exact Finset.disjoint_union_right.mpr ⟨stable.prefix_tail_disjoint start H,
      prefix_tail_disjoint_of_footprints stable active hc start H⟩
  · rw [stable.prefix_append active ha hc]
    exact Finset.disjoint_union_left.mpr ⟨stable.prefix_tail_disjoint start H,
      prefix_tail_disjoint_of_footprints active stable hc.symm start H⟩

/-- Row and column births and deaths, including the exact abstract line
replacement and its actual macro-grid footprint. -/
theorem exists_prepared_lineBoundaryStage_threshold {P : Finset (Box 3)} (hP : TwoAxisCondition P)
    (M : ℕ+) (hM : ∀ R ∈ P, ∀ i, (R i : ℕ) ∣ (M : ℕ)) :
    ∃ C : ℕ, 0 < C ∧ ∀ (base : HalfOpenLatticeBox 2) (a : ℕ) (ha : 0 < a)
      (stable : Boundary a) (axis : Fin 2) (p : Site 2) (start z : ℤ),
      let A := Boundary.macro p a ha (axisBar axis M) (canonicalHeight M z)
      let F := macroGridBox p a (axisBar axis M)
      let H := 4 * (M : ℕ)
      StageGeometry C base stable.anchors (square a) F → C ≤ a → C ≤ (M : ℕ) →
      Nat.ModEq (M : ℕ) a 1 → stable.Fits base.finsetCells H →
      ∃ hc : Disjoint stable.footprints A.footprints,
        PositiveBoundaryStage P base.finsetCells stable (stable.append A hc) ∅ start H ∧
        PositiveBoundaryStage P base.finsetCells (stable.append A hc) stable ∅ start H ∧
        A.footprints = F.finsetCells ∧
        A.inventory M = phaseRow M axis (anchorAtHeight p z) ∧
        (stable.append A hc).inventory M = stable.inventory M + phaseRow M axis (anchorAtHeight p z) ∧
        Replacement P M 0 (A.inventory M) ∧
        Nonempty (ReplacementStage P M base.finsetCells stable 0
          (phaseRow M axis (anchorAtHeight p z)) start H) ∧
        Nonempty (ReplacementStage P M base.finsetCells stable
          (phaseRow M axis (anchorAtHeight p z)) 0 start H) := by
  obtain ⟨C, hC, hline⟩ := exists_lineReplacement_stage_threshold hP M hM
  refine ⟨C, hC, ?_⟩
  intro base a ha stable axis p start z
  dsimp only
  intro hG hCa hCM hphase hstable
  obtain ⟨hfoot, hgap⟩ := packet_geometry_readback hG
  obtain ⟨hbirth, hdeath⟩ := hline base stable.anchors (square a) axis p a start z hG hCa hCM
  let A := Boundary.macro p a ha (axisBar axis M) (canonicalHeight M z)
  have hA : A.footprints = (macroGridBox p a (axisBar axis M)).finsetCells :=
    Boundary.macro_footprints _ _ _ _ _
  have hH : canonicalHeight M z ≤ 4 * (M : ℕ) := by have := canonicalHeight_range M z; omega
  obtain ⟨hc, hb, hd, hinv⟩ := certify_neutral_boundary_stages ha base
    (macroGridBox p a (axisBar axis M)) stable A start hH hstable hA hfoot hgap
    (fun _ _ => rfl) hbirth hdeath
  have hAi : A.inventory M = phaseRow M axis (anchorAtHeight p z) := by
    rw [Boundary.macro_inventory]
    exact physicalRow_inventory M axis p a (canonicalHeight M z) z hphase (canonicalHeight_modEq M z)
  have hfull : (stable.append A hc).inventory M = stable.inventory M + phaseRow M axis (anchorAtHeight p z) := by
    rw [hinv M, hAi]
  refine ⟨hc, hb, hd, hA, hAi, hfull, ?_, ?_, ?_⟩
  · rw [hAi]
    exact Replacement.line axis (anchorAtHeight p z)
  · exact ⟨⟨stable, stable.append A hc, hb, (add_zero _).symm, hfull⟩⟩
  · exact ⟨⟨stable.append A hc, stable, hd, hfull, (add_zero _).symm⟩⟩

/-- A phase-zero particle is a genuine positive-height `M` column.
Both directions have the literal empty active boundary on one side. -/
theorem exists_prepared_phaseZeroBoundaryStage_threshold {P : Finset (Box 3)} (hP : TwoAxisCondition P)
    (M : ℕ+) (hM : ∀ R ∈ P, ∀ i, (R i : ℕ) ∣ (M : ℕ)) :
    ∃ C : ℕ, 0 < C ∧ ∀ (base : HalfOpenLatticeBox 2) (a : ℕ)
      (stable : Boundary a) (p : Site 2) (start : ℤ),
      let A := Boundary.single a p (M : ℕ)
      let F := square a p
      let H := 4 * (M : ℕ)
      StageGeometry C base stable.anchors (square a) F → C ≤ a → C ≤ (M : ℕ) →
      stable.Fits base.finsetCells H →
      ∃ hc : Disjoint stable.footprints A.footprints,
        PositiveBoundaryStage P base.finsetCells stable (stable.append A hc) ∅ start H ∧
        PositiveBoundaryStage P base.finsetCells (stable.append A hc) stable ∅ start H ∧
        A.footprints = F.finsetCells ∧
        A.inventory M = inventoryAtom M (anchorAtHeight p 0) ∧
        (stable.append A hc).inventory M = stable.inventory M + inventoryAtom M (anchorAtHeight p 0) ∧
        Replacement P M 0 (A.inventory M) ∧
        Nonempty (ReplacementStage P M base.finsetCells stable 0
          (inventoryAtom M (anchorAtHeight p 0)) start H) ∧
        Nonempty (ReplacementStage P M base.finsetCells stable
          (inventoryAtom M (anchorAtHeight p 0)) 0 start H) := by
  obtain ⟨C, hC, hzero⟩ := exists_phaseZeroReplacement_stage_threshold hP M hM
  refine ⟨C, hC, ?_⟩
  intro base a stable p start
  dsimp only
  intro hG hCa hCM hstable
  have ha : 0 < a := hC.trans_le hCa
  obtain ⟨hfoot, hgap⟩ := packet_geometry_readback hG
  obtain ⟨hbirth, hdeath⟩ := hzero base stable.anchors (square a) p a start hG hCa hCM
  let A := Boundary.single a p (M : ℕ)
  have hA : A.footprints = (square a p).finsetCells := Boundary.single_footprints _ _ _
  obtain ⟨hc, hb, hd, hinv⟩ := certify_neutral_boundary_stages ha base
    (square a p) stable A start (show (M : ℕ) ≤ 4 * (M : ℕ) by omega)
    hstable hA hfoot hgap (fun _ _ => rfl) hbirth hdeath
  have hAi : A.inventory M = inventoryAtom M (anchorAtHeight p 0) := by
    rw [Boundary.single_inventory]
    unfold inventoryAtom
    exact congrArg (fun t : TypeAtPeriod M => ({t} : Inventory M)) (phaseZero_kind M p)
  have hfull : (stable.append A hc).inventory M = stable.inventory M + inventoryAtom M (anchorAtHeight p 0) := by
    rw [hinv M, hAi]
  refine ⟨hc, hb, hd, hA, hAi, hfull, ?_, ?_, ?_⟩
  · rw [hAi]
    exact Replacement.phaseZero p
  · exact ⟨⟨stable, stable.append A hc, hb, (add_zero _).symm, hfull⟩⟩
  · exact ⟨⟨stable.append A hc, stable, hd, hfull, (add_zero _).symm⟩⟩

/-- The previously checked original-tile primitive has the same physical
certificate as the neutral rules, in both replacement orientations. -/
theorem exists_prepared_tileReplacementStage_threshold {P : Finset (Box 3)} (hP : TwoAxisCondition P)
    (M : ℕ+) (hM : ∀ R ∈ P, ∀ i, (R i : ℕ) ∣ (M : ℕ)) :
    ∃ C : ℕ, 0 < C ∧ ∀ (base : HalfOpenLatticeBox 2) (a : ℕ)
      (stable : Boundary a) (R : ↥P) (p : Site 2) (start z : ℤ),
      StageGeometry C base stable.anchors (square a) (updatePacketFootprint R.val a p) → C ≤ a →
      Nat.ModEq (M : ℕ) a 1 → stable.Fits base.finsetCells (4 * (M : ℕ)) →
      Nonempty (ReplacementStage P M base.finsetCells stable (tilePacket M R.val p z)
        (tilePacket M R.val p (z + (R.val 0 : ℤ))) start (4 * (M : ℕ))) ∧
      Nonempty (ReplacementStage P M base.finsetCells stable
        (tilePacket M R.val p (z + (R.val 0 : ℤ))) (tilePacket M R.val p z) start (4 * (M : ℕ))) := by
  obtain ⟨C, hC, htile⟩ := exists_prepared_tileBoundaryStage_threshold hP M hM
  refine ⟨C, hC, ?_⟩
  intro base a stable R p start z hG hCa hphase hstable
  have ha : 0 < a := hC.trans_le hCa
  obtain ⟨hf, hr⟩ := htile base a ha stable R p start z hG hCa hphase hstable
  have hcert (x y : Inventory M) (b c : ℕ)
      (hi : Disjoint stable.footprints (Boundary.macro p a ha (tailBox R.val) b).footprints)
      (ho : Disjoint stable.footprints (Boundary.macro p a ha (tailBox R.val) c).footprints)
      (hinfit : (stable.append (Boundary.macro p a ha (tailBox R.val) b) hi).Fits base.finsetCells (4 * (M : ℕ)))
      (houtfit : (stable.append (Boundary.macro p a ha (tailBox R.val) c) ho).Fits base.finsetCells (4 * (M : ℕ)))
      (hd : Disjoint ((stable.append (Boundary.macro p a ha (tailBox R.val) b) hi).prefix start)
        ((stable.append (Boundary.macro p a ha (tailBox R.val) c) ho).tail start (4 * (M : ℕ))))
      (ht : FiniteRegionTiling P (stageRegion base.finsetCells
        (stable.append (Boundary.macro p a ha (tailBox R.val) b) hi)
        (stable.append (Boundary.macro p a ha (tailBox R.val) c) ho) ∅ start (4 * (M : ℕ))))
      (hin : (stable.append (Boundary.macro p a ha (tailBox R.val) b) hi).inventory M = stable.inventory M + x)
      (hout : (stable.append (Boundary.macro p a ha (tailBox R.val) c) ho).inventory M = stable.inventory M + y) :
      Nonempty (ReplacementStage P M base.finsetCells stable x y start (4 * (M : ℕ))) := by
    exact ⟨⟨_, _, ⟨hinfit, houtfit, Finset.empty_subset _, hd, by simp, ht⟩, hin, hout⟩⟩
  obtain ⟨bf, cf, _, _, _, hif, hof, hffit, hgfit, hdf, htf, hfin, hfout⟩ := hf
  obtain ⟨br, cr, _, _, _, hir, hor, hrfit, hsfit, hdr, htr, hrin, hrout⟩ := hr
  exact ⟨hcert _ _ bf cf hif hof hffit hgfit hdf htf hfin hfout,
    hcert _ _ br cr hir hor hrfit hsfit hdr htr hrin hrout⟩

end ContinuousRectangleTilings.TypedParticle
