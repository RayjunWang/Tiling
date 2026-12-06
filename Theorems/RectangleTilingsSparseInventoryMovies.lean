import Theorems.RectangleTilingsSparseTileRealization
import Theorems.RectangleTilingsParticleStationaryStages

/-! Finite positive movies realizing the actual particle presentation. -/

set_option autoImplicit false
set_option maxHeartbeats 3000000
noncomputable section

namespace ContinuousRectangleTilings.SparseRelationRealization
open TypedParticle ParticleBoundaryStages SparseDetours SparseDetourStages DenseDispersalPlan
open ProtectedRelationLayout RealizedParticleReplacement SparseContextTransport
open scoped Classical

def BoundedMovie (palette : Finset (Box 3)) (M : ℕ+) {a : ℕ}
    (base : HalfOpenLatticeBox 2) (source target : Boundary a) (J : Inventory M) : Prop :=
  ∀ start : ℤ, ∃ (H : ℕ) (U : Boundary a),
    PositiveBoundaryStage palette base.finsetCells source U ∅ start H ∧
    PhaseMatched (M : ℕ) U target ∧ U.inventory M = J ∧
    ContextReplacement (Replacement palette M) (source.inventory M) (U.inventory M) ∧
    (M : ℕ) ∣ H ∧ 0 < H ∧ H ≤ 88 * (M : ℕ) ^ 3 + 4 * (M : ℕ)

def SparseStep (palette : Finset (Box 3)) (M : ℕ+) {a : ℕ} (g Q : ℕ)
    (base : HalfOpenLatticeBox 2) (source : Boundary a) (J : Inventory M) : Prop :=
  ∃ target : Boundary a, target.inventory M = J ∧
    IsSparse M base (relationGap Q a (M : ℕ) g) g target ∧
    target.anchors.card ≤ source.anchors.card + (M : ℕ) ∧
    BoundedMovie palette M base source target J

theorem sparseStep_of_card_result {palette : Finset (Box 3)} {M : ℕ+} {a g Q : ℕ}
    {base : HalfOpenLatticeBox 2} {source : Boundary a} {J : Inventory M}
    (φ : Boundary a → Prop)
    (hcard : ∀ target, φ target → target.anchors.card ≤ source.anchors.card + (M : ℕ))
    (h : ∃ target : Boundary a, target.inventory M = J ∧
      IsSparse M base (relationGap Q a (M : ℕ) g) g target ∧ φ target ∧
      BoundedMovie palette M base source target J) :
    SparseStep palette M g Q base source J := by
  obtain ⟨target, hi, hs, hc, hm⟩ := h
  exact ⟨target, hi, hs, hcard target hc, hm⟩

/-- Every selected relation in its actual positive context has a real
bounded stage. Only the motion cutoff must precede the period choice. -/
theorem exists_sparseStep_uniform_motion_threshold {palette : Finset (Box 3)}
    (hpalette : TwoAxisCondition palette) :
    ∃ C₀ : ℕ, 0 < C₀ ∧ ∀ (M : ℕ+) (hM : ∀ R ∈ palette, ∀ j, (R j : ℕ) ∣ (M : ℕ)),
      ∃ C : ℕ, 0 < C ∧ C₀ ≤ C ∧ ∀ (a g Q : ℕ) (ha : 0 < a)
      (base : HalfOpenLatticeBox 2) (source : Boundary a) (J : Inventory M),
      C₀ ≤ (M : ℕ) → C ≤ a → Nat.ModEq (M : ℕ) a 1 → 6 * C ≤ g → source.anchors.card ≤ Q →
      IsSparse M base (relationGap Q a (M : ℕ) g) g source →
      ContextReplacement (Replacement palette M) (source.inventory M) J →
      (∀ j, (relationWidth Q a (M : ℕ) g : ℤ) ≤ base.upper j - base.lower j) →
      SparseStep palette M g Q base source J := by
  obtain ⟨Cb, _, hbirth⟩ := exists_phaseZero_birth_uniform_threshold hpalette
  obtain ⟨Cd, _, hdeath⟩ := exists_phaseZero_deletion_uniform_threshold hpalette
  obtain ⟨Clb, _, hlinebirth⟩ := exists_line_birth_uniform_threshold hpalette
  obtain ⟨Cld, _, hlinedeath⟩ := exists_line_deletion_uniform_threshold hpalette
  obtain ⟨Ct, _, htile⟩ := exists_tile_update_uniform_motion_threshold hpalette
  let C₀ := Cb + Cd + Clb + Cld + Ct + 1
  have hb : Cb ≤ C₀ := by dsimp [C₀]; omega
  have hd : Cd ≤ C₀ := by dsimp [C₀]; omega
  have hlb : Clb ≤ C₀ := by dsimp [C₀]; omega
  have hld : Cld ≤ C₀ := by dsimp [C₀]; omega
  have ht : Ct ≤ C₀ := by dsimp [C₀]; omega
  refine ⟨C₀, by dsimp [C₀]; omega, ?_⟩
  intro M hM
  obtain ⟨Cg, hCg, htCg, htilestep⟩ := htile M hM
  let C := C₀ + Cg
  have hC₀ : C₀ ≤ C := by dsimp [C]; omega
  have hCgC : Cg ≤ C := by dsimp [C]; omega
  refine ⟨C, by dsimp [C]; omega, hC₀, ?_⟩
  intro a g Q ha base source J hCM hCa hphase hg hCount hSparse hRule hBase
  obtain ⟨c, x, y, hxy, hSource, rfl⟩ := hRule
  rcases hxy with hr | hr
  · cases hr with
    | line axis u =>
      apply sparseStep_of_card_result (fun T => T.anchors.card = source.anchors.card + (M : ℕ))
        (fun _ he => he.le)
      simpa only [anchorAtHeight_tailAnchor] using
        hlinebirth M hM a g Q ha base source c axis (tailAnchor u) (u 0) (hlb.trans hCM)
          ((hlb.trans hC₀).trans hCa) hphase ((Nat.mul_le_mul_left 6 (hlb.trans hC₀)).trans hg)
          hCount hSparse (by simpa only [add_zero] using hSource) hBase
    | phaseZero p =>
      apply sparseStep_of_card_result (fun T => T.anchors.card = source.anchors.card + 1)
        (by intro T he; have := M.pos; omega)
      exact hbirth M hM a g Q ha base source c p (hb.trans hCM) ((hb.trans hC₀).trans hCa)
        ((Nat.mul_le_mul_left 6 (hb.trans hC₀)).trans hg) hCount hSparse
        (by simpa only [add_zero] using hSource) hBase
    | tile R p z =>
      apply sparseStep_of_card_result (fun T => T.anchors.card = source.anchors.card)
        (by intro T he; omega)
      exact htilestep a g Q ha base source c R p z false (ht.trans hCM) (hCgC.trans hCa)
        hphase ((Nat.mul_le_mul_left 6 hCgC).trans hg) hCount hSparse hSource hBase
  · cases hr with
    | line axis u =>
      simp only [add_zero]
      apply sparseStep_of_card_result (fun T => T.anchors.card + (M : ℕ) = source.anchors.card)
        (by intro T he; omega)
      simpa only [anchorAtHeight_tailAnchor] using
        hlinedeath M hM a g Q ha base source c axis (tailAnchor u) (u 0) (hld.trans hCM)
          ((hld.trans hC₀).trans hCa) hphase ((Nat.mul_le_mul_left 6 (hld.trans hC₀)).trans hg)
          hCount hSparse (by simpa only [anchorAtHeight_tailAnchor] using hSource) hBase
    | phaseZero p =>
      simp only [add_zero]
      apply sparseStep_of_card_result (fun T => T.anchors.card + 1 = source.anchors.card)
        (by intro T he; have := M.pos; omega)
      exact hdeath M hM a g Q ha base source c p (hd.trans hCM) ((hd.trans hC₀).trans hCa)
        ((Nat.mul_le_mul_left 6 (hd.trans hC₀)).trans hg) hCount hSparse hSource hBase
    | tile R p z =>
      apply sparseStep_of_card_result (fun T => T.anchors.card = source.anchors.card)
        (by intro T he; omega)
      exact htilestep a g Q ha base source c R p z true (ht.trans hCM) (hCgC.trans hCa)
        hphase ((Nat.mul_le_mul_left 6 hCgC).trans hg) hCount hSparse hSource hBase

end ContinuousRectangleTilings.SparseRelationRealization
