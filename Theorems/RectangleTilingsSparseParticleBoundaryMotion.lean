import Theorems.RectangleTilingsParticleMatching

/-!
# Sparse motion as a literal boundary transition

A selected sparse path moves one square, leaves the stable context at
the same anchors, and exposes exactly the two boundary inventories
needed for subsequent joins.
-/

set_option autoImplicit false
noncomputable section

namespace ContinuousRectangleTilings.ParticleBoundaryStages

open SparseDetourStages SparseDetours

def Boundary.single (a : ℕ) (p : Site 2) (h : ℕ) : Boundary a where
  anchors := {p}
  height _ := h
  disjoint := by simp

@[simp] theorem Boundary.single_footprints (a : ℕ) (p : Site 2) (h : ℕ) :
    (Boundary.single a p h).footprints = (square a p).finsetCells := by
  simp [Boundary.single, Boundary.footprints]

@[simp] theorem Boundary.single_prefix (a : ℕ) (p : Site 2) (h : ℕ) (start : ℤ) :
    (Boundary.single a p h).prefix start = tailPrismCells start h (square a p).finsetCells := by
  simp [Boundary.single, Boundary.prefix]

@[simp] theorem Boundary.single_tail (a : ℕ) (p : Site 2) (h : ℕ) (start : ℤ) (H : ℕ) :
    (Boundary.single a p h).tail start H =
      tailPrismCells (start + (h : ℤ)) (H - h) (square a p).finsetCells := by
  simp [Boundary.single, Boundary.tail]

@[simp] theorem Boundary.single_inventory (a : ℕ) (p : Site 2) (h : ℕ) (M : ℕ+) :
    (Boundary.single a p h).inventory M = TypedParticle.inventoryAtom M (TypedParticle.anchorAtHeight p (h : ℤ)) := by
  rw [Boundary.inventory, TypedParticle.placedInventory_eq_sum]
  simp [Boundary.single, TypedParticle.inventoryAtom, TypedParticle.PlacedParticle.kind]

private theorem prefix_disjoint_tail_of_disjoint_footprints {a : ℕ} {S T : Boundary a}
    (h : Disjoint S.footprints T.footprints) (start : ℤ) (H : ℕ) :
    Disjoint (S.prefix start) (T.tail start H) := by
  apply Finset.disjoint_left.mpr
  intro u hu hv
  obtain ⟨p, hp, hu'⟩ := Finset.mem_biUnion.mp hu
  obtain ⟨q, hq, hv'⟩ := Finset.mem_biUnion.mp hv
  exact Finset.disjoint_left.mp h
    (Finset.mem_biUnion.mpr ⟨p, hp, ((mem_tailPrismCells _ _ _ u).mp hu').2.2⟩)
    (Finset.mem_biUnion.mpr ⟨q, hq, ((mem_tailPrismCells _ _ _ u).mp hv').2.2⟩)

/-- Convert the actual sparse sweep region into the common boundary
interface. The output type cut is its literal cut in the total height. -/
theorem certify_single_particle_motion {P : Finset (Box 3)} {a H low high : ℕ}
    (ha : 0 < a) (base : HalfOpenLatticeBox 2) (stable : Boundary a) (p q : Site 2) (start : ℤ)
    (hH : low + high ≤ H) (hS : stable.Fits base.finsetCells H)
    (hp : (square a p).finsetCells ⊆ base.finsetCells) (hq : (square a q).finsetCells ⊆ base.finsetCells)
    (hdp : Disjoint stable.footprints (square a p).finsetCells)
    (hdq : Disjoint stable.footprints (square a q).finsetCells)
    (hmove : FiniteRegionTiling P (region base.finsetCells stable.footprints
      (square a p).finsetCells (square a q).finsetCells start H low high)) :
    let A := Boundary.single a p low
    let B := Boundary.single a q (H - high)
    ∃ hi : Disjoint stable.footprints A.footprints,
      ∃ ho : Disjoint stable.footprints B.footprints,
      let S := stable.append A hi
      let T := stable.append B ho
      S.Fits base.finsetCells H ∧ T.Fits base.finsetCells H ∧
      Disjoint (S.prefix start) (T.tail start H) ∧
      FiniteRegionTiling P (stageRegion base.finsetCells S T ∅ start H) := by
  let A := Boundary.single a p low
  let B := Boundary.single a q (H - high)
  have hi : Disjoint stable.footprints A.footprints := by simpa [A] using hdp
  have ho : Disjoint stable.footprints B.footprints := by simpa [B] using hdq
  have hle : high ≤ H := by omega
  have hlow : low ≤ H := by omega
  have haFit : A.Fits base.finsetCells H :=
    Boundary.fits_of_footprints (by simpa [A] using hp) (fun _ _ => hlow)
  have hbFit : B.Fits base.finsetCells H :=
    Boundary.fits_of_footprints (by simpa [B] using hq) (fun _ _ => Nat.sub_le _ _)
  have hstart : start + ((H - high : ℕ) : ℤ) = start + (H : ℤ) - (high : ℤ) := by
    rw [Nat.cast_sub hle]
    ring
  have hA : A.prefix start = tailPrismCells start low (square a p).finsetCells :=
    Boundary.single_prefix _ _ _ _
  have hB : B.tail start H = tailPrismCells (start + (H : ℤ) - (high : ℤ)) high (square a q).finsetCells := by
    rw [show B = Boundary.single a q (H - high) from rfl, Boundary.single_tail,
      Nat.sub_sub_self hle, hstart]
  refine ⟨hi, ho, Boundary.fits_append ha hi hS haFit, Boundary.fits_append ha ho hS hbFit, ?_, ?_⟩
  · rw [stable.prefix_append A ha hi, stable.tail_append B ha ho]
    apply Finset.disjoint_union_left.mpr
    refine ⟨Finset.disjoint_union_right.mpr ⟨stable.prefix_tail_disjoint start H,
      prefix_disjoint_tail_of_disjoint_footprints ho start H⟩, Finset.disjoint_union_right.mpr
        ⟨prefix_disjoint_tail_of_disjoint_footprints hi.symm start H, ?_⟩⟩
    rw [hA, hB]
    apply Finset.disjoint_left.mpr
    intro u hu hv
    have ha' := ((mem_tailPrismCells _ _ _ u).mp hu).2.1
    have hb' := ((mem_tailPrismCells _ _ _ u).mp hv).1
    have hh : (low : ℤ) + (high : ℤ) ≤ (H : ℤ) := by exact_mod_cast hH
    omega
  · rw [stageRegion_eq_stable_and_active ha _ _ _ stable A B start H low high hi ho
      (fun u hu => (hS u hu).1) hA hB, Finset.sdiff_empty]
    exact hmove

/-- A five-segment detour gives one joinable stage on its literal
boundaries. Stationary heights remain unchanged. -/
theorem exists_sparseParticleBoundaryMotion_uniform_threshold {P : Finset (Box 3)} (hP : TwoAxisCondition P) :
    ∃ C : ℕ, 0 < C ∧ ∀ (M : ℕ+), (∀ R ∈ P, ∀ i, (R i : ℕ) ∣ (M : ℕ)) →
      ∀ (N B0 a g low high : ℕ) (base : HalfOpenLatticeBox 2) (stable : Boundary a)
      (start : ℤ) (p q : Site 2),
      let H := 5 * (low + high)
      let A := Boundary.single a p low
      let B := Boundary.single a q (H - high)
      C ≤ (M : ℕ) → C ≤ a → C ≤ low → C ≤ high → (M : ℕ) ∣ low + high → 6 * C ≤ g →
      stable.anchors.card ≤ N → a ≤ B0 →
      StationaryGeometry C base stable.anchors (square a) → stable.Fits base.finsetCells H →
      BoundaryMargin a g base p → BoundaryMargin a g base q →
      (∀ i, Int.ModEq ((M : ℕ) : ℤ) (p i) (q i)) →
      (∀ i, 2 * reach N (M : ℕ) B0 a g + (a : ℤ) + 2 * (g : ℤ) ≤ base.upper i - base.lower i) →
      (∀ t ∈ stable.anchors, (square a p).SeparatedBy (square a t) (isolation N (M : ℕ) B0 a g)) →
      (∀ t ∈ stable.anchors, (square a q).SeparatedBy (square a t) (isolation N (M : ℕ) B0 a g)) →
      ∃ hi : Disjoint stable.footprints A.footprints,
        ∃ ho : Disjoint stable.footprints B.footprints,
          let S := stable.append A hi
          let T := stable.append B ho
          S.Fits base.finsetCells H ∧ T.Fits base.finsetCells H ∧
          Disjoint (S.prefix start) (T.tail start H) ∧
          FiniteRegionTiling P (stageRegion base.finsetCells S T ∅ start H) := by
  obtain ⟨C, hC, hfill⟩ := exists_positive_sparse_detour_uniform_threshold hP
  refine ⟨C, hC, ?_⟩
  intro M hM N B0 a g low high base stable start p q
  dsimp only
  intro hCPeriod hCa hlow hhigh hpH hg hcard haB hstat hstable hp hq hpq hroom hpsep hqsep
  let H := 5 * (low + high)
  have hapos : 0 < a := hC.trans_le hCa
  have hsub (x : Site 2) (hm : BoundaryMargin a g base x) : (square a x).finsetCells ⊆ base.finsetCells := by
    intro u hu
    apply (base.mem_finsetCells_iff u).mpr
    intro i
    have hi := ((square a x).mem_finsetCells_iff u).mp hu i
    have hx := hm i
    change x i ≤ u i ∧ u i < x i + (a : ℤ) at hi
    exact ⟨by omega, by omega⟩
  have hs0 : 0 ≤ isolation N (M : ℕ) B0 a g := by
    obtain ⟨_, hstride, _⟩ := roundUpMultiple_spec M.pos (((B0 + a + 2 * g + 2 * (M : ℕ) : ℕ) : ℤ))
    have hs : 0 ≤ stride (M : ℕ) B0 a g := (Int.natCast_nonneg _).trans hstride
    have hn : 0 ≤ ((N : ℤ) + 2) * stride (M : ℕ) B0 a g := mul_nonneg (by positivity) hs
    unfold isolation
    omega
  have hsep (x : Site 2)
      (hs : ∀ t ∈ stable.anchors, (square a x).SeparatedBy (square a t) (isolation N (M : ℕ) B0 a g)) :
      Disjoint stable.footprints (square a x).finsetCells := by
    apply Finset.disjoint_left.mpr
    intro u hu hu'
    obtain ⟨t, ht, hut⟩ := Finset.mem_biUnion.mp hu
    exact Finset.disjoint_left.mp ((hs t ht).disjoint_finsetCells hs0) hu' hut
  have hmove := hfill (M : ℕ) hM stable.anchors (square a) N B0 a g low high base start p q
    hCPeriod hCa hlow hhigh hpH hg hcard
    (fun t _ i => by
      change t i + (a : ℤ) - t i ≤ (B0 : ℤ)
      rw [add_sub_cancel_left]
      exact_mod_cast haB) hstat hp hq hpq hroom hpsep hqsep
  have hH : low + high ≤ H := by dsimp [H]; omega
  exact certify_single_particle_motion hapos base stable p q start hH
    hstable (hsub p hp) (hsub q hq) (hsep p hpsep) (hsep q hqsep) hmove

theorem Boundary.single_motion_inventory_eq {a H low high : ℕ} (M : ℕ+)
    (p q : Site 2) (hH : low + high ≤ H) (hMT : (M : ℕ) ∣ H)
    (hMS : (M : ℕ) ∣ low + high) (hpq : ∀ i, Int.ModEq ((M : ℕ) : ℤ) (p i) (q i)) :
    (Boundary.single a p low).inventory M = (Boundary.single a q (H - high)).inventory M := by
  simp only [Boundary.single_inventory, TypedParticle.inventoryAtom]
  congr 1
  funext i
  refine Fin.cases ?_ (fun j => TypedParticle.phase_congr M (hpq j)) i
  apply TypedParticle.phase_congr M
  apply Int.modEq_iff_dvd.mpr
  have hd : ((M : ℕ) : ℤ) ∣ ((H - (low + high) : ℕ) : ℤ) := by exact_mod_cast Nat.dvd_sub hMT hMS
  rw [Nat.cast_sub hH, Nat.cast_add] at hd
  simpa only [TypedParticle.anchorAtHeight_zero, Nat.cast_sub (show high ≤ H by omega), sub_sub, add_comm]
    using hd

end ContinuousRectangleTilings.ParticleBoundaryStages
