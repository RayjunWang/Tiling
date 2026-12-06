import Theorems.RectangleTilingsOrientedCarrierTransfer

/-! Concrete clipped local work rectangles with all corner orientations. -/
set_option autoImplicit false
set_option maxHeartbeats 2500000
noncomputable section

namespace ContinuousRectangleTilings.ClippedCarrierWorkspaces
open TypedParticle ParticleBoundaryStages SparseDetours SparseDetourStages MultiDenseTransferChain
open OrientedCarrierTransfer
open scoped Classical

structure CoordinateAllocation (C L : ℕ) (ambientLo ambientHi coreLo coreHi : ℤ) where
  lower : ℤ
  upper : ℤ
  flip : Bool
  nested : ambientLo ≤ lower ∧ lower ≤ upper ∧ upper ≤ ambientHi
  contains : lower ≤ coreLo ∧ coreHi ≤ upper
  corner : if flip then upper = coreHi else lower = coreLo
  width : (L : ℤ) ≤ upper - lower ∧ upper - lower ≤ ((L + C : ℕ) : ℤ)
  lowerGap : lower = ambientLo ∨ (C : ℤ) ≤ lower - ambientLo
  upperGap : upper = ambientHi ∨ (C : ℤ) ≤ ambientHi - upper
  extendsLower : coreLo - ((L + C : ℕ) : ℤ) ≤ lower
  extendsUpper : upper ≤ coreHi + ((L + C : ℕ) : ℤ)

theorem exists_coordinateAllocation (C L : ℕ) (alo ahi blo bhi : ℤ)
    (hn : alo ≤ blo ∧ blo ≤ bhi ∧ bhi ≤ ahi) (hcore : bhi - blo ≤ (L : ℤ))
    (hbase : ((2 * L : ℕ) : ℤ) ≤ ahi - alo)
    (hlo : blo = alo ∨ (C : ℤ) ≤ blo - alo) (hhi : bhi = ahi ∨ (C : ℤ) ≤ ahi - bhi) :
    Nonempty (CoordinateAllocation C L alo ahi blo bhi) := by
  have hL : (0 : ℤ) ≤ L := Int.natCast_nonneg _
  have hC : (0 : ℤ) ≤ C := Int.natCast_nonneg _
  push_cast at hbase
  by_cases hfree : blo + (L : ℤ) ≤ ahi
  · let upper := if ahi - (blo + (L : ℤ)) < (C : ℤ) then ahi else blo + (L : ℤ)
    refine ⟨⟨blo, upper, false, ?_, ?_, rfl, ?_, hlo, ?_, ?_, ?_⟩⟩
    · dsimp [upper]; split_ifs <;> omega
    · dsimp [upper]; split_ifs <;> constructor <;> omega
    · dsimp [upper]; split_ifs <;> constructor <;> push_cast <;> omega
    · dsimp [upper]; split_ifs
      · exact Or.inl rfl
      · exact Or.inr (by omega)
    · push_cast; omega
    · dsimp [upper]; split_ifs <;> push_cast <;> omega
  · have hleft : alo ≤ bhi - (L : ℤ) := by omega
    let lower := if bhi - (L : ℤ) - alo < (C : ℤ) then alo else bhi - (L : ℤ)
    refine ⟨⟨lower, bhi, true, ?_, ?_, rfl, ?_, ?_, hhi, ?_, ?_⟩⟩
    · dsimp [lower]; split_ifs <;> omega
    · dsimp [lower]; split_ifs <;> constructor <;> omega
    · dsimp [lower]; split_ifs <;> constructor <;> push_cast <;> omega
    · dsimp [lower]; split_ifs
      · exact Or.inl rfl
      · exact Or.inr (by omega)
    · dsimp [lower]; split_ifs <;> push_cast <;> omega
    · push_cast; omega

structure WorkAllocation (C L : ℕ) (ambient core : HalfOpenLatticeBox 2) where
  work : HalfOpenLatticeBox 2
  flip : Fin 2 → Bool
  nested : work.IsNestedIn ambient
  contains : core.IsNestedIn work
  contact : AmbientContact C ambient work
  width : ∀ j, (L : ℤ) ≤ work.upper j - work.lower j ∧ work.upper j - work.lower j ≤ ((L + C : ℕ) : ℤ)
  corner : ∀ j, if flip j then work.upper j = core.upper j else work.lower j = core.lower j
  extendsLower : ∀ j, core.lower j - ((L + C : ℕ) : ℤ) ≤ work.lower j
  extendsUpper : ∀ j, work.upper j ≤ core.upper j + ((L + C : ℕ) : ℤ)

/-- Allocate inside the actual ambient box. A short leftover endpoint
gap is absorbed by clipping the work rectangle to that ambient face. -/
theorem exists_workAllocation {C L : ℕ} (ambient core : HalfOpenLatticeBox 2)
    (hcore : AmbientContact C ambient core)
    (hwidth : ∀ j, core.upper j - core.lower j ≤ (L : ℤ))
    (hbase : ∀ j, ((2 * L : ℕ) : ℤ) ≤ ambient.upper j - ambient.lower j) :
    Nonempty (WorkAllocation C L ambient core) := by
  let A : ∀ j : Fin 2, CoordinateAllocation C L (ambient.lower j) (ambient.upper j) (core.lower j) (core.upper j) :=
    fun j => Classical.choice (exists_coordinateAllocation C L _ _ _ _ (hcore.nested j)
      (hwidth j) (hbase j) (hcore.lowerGap j) (hcore.upperGap j))
  let W : HalfOpenLatticeBox 2 := ⟨fun j => (A j).lower, fun j => (A j).upper⟩
  refine ⟨⟨W, fun j => (A j).flip, (fun j => (A j).nested), ?_, ?_,
    (fun j => (A j).width), (fun j => (A j).corner), (fun j => (A j).extendsLower), (fun j => (A j).extendsUpper)⟩⟩
  · intro j
    exact ⟨(A j).contains.1, (hcore.nested j).2.1, (A j).contains.2⟩
  · exact ⟨fun j => (A j).nested, fun j => (A j).lowerGap, fun j => (A j).upperGap⟩

def cornerAxes (flip : Fin 2 → Bool) : List (Fin 2) :=
  (if flip 0 then [0] else []) ++ (if flip 1 then [1] else [])

theorem WorkAllocation.reflected_corner {C L a : ℕ} {sizes : Box 2}
    {ambient : HalfOpenLatticeBox 2} (packet : Packet sizes)
    (A : WorkAllocation C L ambient (packet.carrier a)) :
    ∀ j, (reflectedBoxList A.work (cornerAxes A.flip)).lower j =
      (packet.reflectList a (cornerAxes A.flip)).origin j := by
  have h0 := A.corner (0 : Fin 2)
  have h1 := A.corner (1 : Fin 2)
  cases hf0 : A.flip 0 <;> cases hf1 : A.flip 1 <;>
    simp only [hf0, hf1, Bool.false_eq_true, ↓reduceIte] at h0 h1 <;>
    intro j <;> fin_cases j <;>
    simp [cornerAxes, hf0, hf1, reflectedBoxList, Packet.reflectList, Packet.reflect,
      reflectedMacroAnchor, HalfOpenLatticeBox.reflect] <;>
    dsimp [Packet.carrier, macroGridBox, runGeometryBox] at h0 h1 <;> omega

theorem WorkAllocation.separated {C L S : ℕ} {ambient core other : HalfOpenLatticeBox 2}
    (A : WorkAllocation C L ambient core) (B : WorkAllocation C L ambient other)
    (h : core.SeparatedBy other (((S + 2 * (L + C) : ℕ) : ℤ))) :
    A.work.SeparatedBy B.work (S : ℤ) := by
  obtain ⟨j, hj | hj⟩ := h
  · refine ⟨j, Or.inl ?_⟩
    have ha := A.extendsUpper j
    have hb := B.extendsLower j
    push_cast at hj ha hb
    omega
  · refine ⟨j, Or.inr ?_⟩
    have ha := A.extendsLower j
    have hb := B.extendsUpper j
    push_cast at hj ha hb
    omega

end ContinuousRectangleTilings.ClippedCarrierWorkspaces
