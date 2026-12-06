import Theorems.RectangleTilingsActualCompactInverseFamily

/-!
# Actual uniformly bounded positive compact replacement families

Every geometric premise for compact inverse reduction is derived from
the source's genuine radius-five endpoint atlas. The resulting components
have at most three actual cuts, their own genuine padded atomic strata,
and exactly the signed source vector at every actual coarse owner.
-/

set_option autoImplicit false
noncomputable section

namespace ContinuousRectangleTilings

open scoped BigOperators Classical

theorem exists_actualSignedCompactReplacementFamily {P : Finset (Box 4)}
    (hV : VolumeGCDOne P) (hP : TwoAxisCondition P)
    (M : ℕ) (hMpos : 0 < M) (hM : ∀ R ∈ P, ∀ i, (R i : ℕ) ∣ M)
    (a : ℕ) (ha : 0 < a) (haM : Int.ModEq (M : ℤ) (a : ℤ) 1) :
    ∃ depth bound collar : ℕ, a ≤ depth ∧ 0 < collar ∧
      ∀ (nearFactor gap width : ℕ) (F : RegulatedFaceFamily 4 nearFactor gap)
      (x : FreeBinaryShift 4) (C : HalfOpenLatticeBox 4) (R : ↥P) (positive : Bool),
      10 ≤ nearFactor → 2 * (collar + a) + width ≤ gap →
      (∀ i, (depth : ℤ) ≤ C.upper i - C.lower i ∧ C.upper i - C.lower i ≤ (width : ℤ)) →
      (∀ i, (R.val i : ℤ) ∣ C.upper i - C.lower i) →
      (∀ i level, level ∈ actualEndpointLevels F x 5 C.lower i →
        (depth : ℤ) ≤ |C.lower i - level| ∧ (depth : ℤ) ≤ |C.upper i - level|) →
      ∃ (g : Site 4) (I : Type) (S : Finset I) (B : I → HalfOpenLatticeBox 4) (tile : I → ↥P),
        S.card ≤ bound ∧
        (∀ D ∈ S, (B D).IsNestedIn (compactPacketWorkBox C (collar : ℤ)) ∧
          IsFatCompactGrid (a : ℤ) (tile D) ((B D).translate (-g)) ∧
          (actualCoreCuts F x (B D)).card ≤ 3 ∧
          (∀ i, (a : ℤ) ≤ (B D).upper i - (B D).lower i ∧
            (B D).upper i - (B D).lower i ≤ ((width + 2 * collar : ℕ) : ℤ)) ∧
          (∀ i level, level ∈ actualEndpointLevels F x 3 (B D).lower i →
            ((B D).lower i = level ∨ (a : ℤ) ≤ |(B D).lower i - level|) ∧
              ((B D).upper i = level ∨ (a : ℤ) ≤ |(B D).upper i - level|)) ∧
          FiniteRegionTiling P (B D).finsetCells ∧
          ∃ T : ActualAtomicStratum F x (B D) (actualCoreCuts F x (B D)),
            BoxEndpointsPadded (B D) T.box (a : ℤ)) ∧
        ∀ H, (∑ D ∈ S, actualCarrierVector F x P (B D).finsetCells H) =
          if positive then actualCarrierVector F x P C.finsetCells H
          else -actualCarrierVector F x P C.finsetCells H := by
  have haZ : (0 : ℤ) < a := by exact_mod_cast ha
  obtain ⟨d, bound, c, hd, hc, reduce⟩ :=
    exists_signedCompactReductionAt_actualOwners hV hP M hMpos hM (a : ℤ) haZ haM
  have hd0 : 0 ≤ d := haZ.le.trans hd
  have hdNat : (d.toNat : ℤ) = d := Int.toNat_of_nonneg hd0
  have hcNat : (c.toNat : ℤ) = c := Int.toNat_of_nonneg hc.le
  refine ⟨d.toNat, bound, c.toNat, ?_, ?_, ?_⟩
  · exact_mod_cast (show (a : ℤ) ≤ (d.toNat : ℤ) by rwa [hdNat])
  · exact_mod_cast (show (0 : ℤ) < (c.toNat : ℤ) by rwa [hcNat])
  · intro nf gap width F x C R positive hnear hbudget hwidth hdiv havoid
    have hpos (i : Fin 4) : C.lower i < C.upper i := by
      have hi := (hwidth i).1
      rw [hdNat] at hi
      omega
    obtain ⟨g, hg, hf⟩ := exists_actualCompactAtlasJunction (A := 5) F x C hpos
      (fun i => (hwidth i).2) hnear hbudget
    have hwork := actualCompactAtlasJunction_workBox (A := 5) F x C g c (by decide) hc.le
      (show c ≤ ((c.toNat + a : ℕ) : ℤ) by rw [Nat.cast_add, hcNat]; omega)
      (fun i => (hwidth i).2) hbudget hf
    have hfat : IsFatCompactGrid d R (C.translate (-g)) := by
      apply isFatCompactGrid_translate_of_atlas_avoidance F x C R g d hg
      · intro i
        simpa only [hdNat] using (hwidth i).1
      · exact hdiv
      · intro i level hl
        simpa only [hdNat] using havoid i level hl
    obtain ⟨I, S, B, tile, hcard, hboxes, hvector⟩ := reduce nf gap F x 5 C.lower g C R positive hfat hwork
    have hsmallBudget : (width : ℤ) + c ≤ (gap : ℤ) := by
      have hb : 2 * ((c.toNat : ℤ) + (a : ℤ)) + (width : ℤ) ≤ (gap : ℤ) := by exact_mod_cast hbudget
      rw [hcNat] at hb
      omega
    have hf' : ∀ i level, level ∈ actualEndpointLevels F x 5 C.lower i → level ≠ g i →
        level + c ≤ C.lower i ∨ C.upper i + c ≤ level := by
      intro i level hl hn
      have hh := hf i level hl hn
      simp only [Nat.cast_add, hcNat] at hh
      rcases hh with hh | hh
      · exact Or.inl (by omega)
      · exact Or.inr (by omega)
    refine ⟨g, I, S, B, tile, hcard, ?_, hvector⟩
    intro D hD
    obtain ⟨hn, hfatD, hmiss⟩ := hboxes D hD
    have hphysical (i : Fin 4) :
        (a : ℤ) ≤ (B D).upper i - (B D).lower i ∧
        ((tile D).val i : ℤ) ∣ (B D).upper i - (B D).lower i := by
      have hh := hfatD i
      have he : ((B D).translate (-g)).upper i - ((B D).translate (-g)).lower i =
          (B D).upper i - (B D).lower i := by
        simp only [HalfOpenLatticeBox.translate, Pi.add_apply, Pi.neg_apply]
        ring
      rw [he] at hh
      exact ⟨hh.1, hh.2.1⟩
    have hbound (i : Fin 4) : (B D).upper i - (B D).lower i ≤ ((width + 2 * c.toNat : ℕ) : ℤ) := by
      have hn' := hn i
      have hw := (hwidth i).2
      simp only [compactPacketWorkBox] at hn'
      simp only [Nat.cast_add, Nat.cast_mul, Nat.cast_ofNat, hcNat]
      omega
    have hcuts := compactInverseComponent_actual_cuts_card_le_three F x C (B D) g c hc.le
      (fun i => (hwidth i).2) hsmallBudget hn hf' hmiss
    have hpad := compactInverseComponent_actual_endpoint_padding F x C (B D) g (tile D) c (a : ℤ)
      hc.le haZ.le (fun i => (hwidth i).2) hsmallBudget hn hfatD
      (show c + (a : ℤ) ≤ ((c.toNat + a : ℕ) : ℤ) by simp only [Nat.cast_add, hcNat]; rfl) hf
    obtain ⟨T⟩ := exists_actualAtomicStratum_canonical F x (B D)
      (fun i => by have hh := (hphysical i).1; omega)
      (fun i => by
        have hh := hbound i
        have hb : ((width + 2 * c.toNat : ℕ) : ℤ) ≤ (gap : ℤ) := by
          exact_mod_cast (show width + 2 * c.toNat ≤ gap by omega)
        have hgap : (gap : ℤ) ≤ 2 * (F.scale : ℤ) := by
          have hg : gap ≤ 2 * F.scale := by have hh := F.gap_lt_width; omega
          exact_mod_cast hg
        have hs : (0 : ℤ) ≤ F.scale := Nat.cast_nonneg _
        omega)
    have hTile : FiniteRegionTiling P (B D).finsetCells := by
      obtain ⟨tiles, _, hdisj, hcover⟩ := exists_multipleGridTiling (B D) (tile D)
        (fun i => by have hh := (hphysical i).1; omega) (fun i => (hphysical i).2)
      exact ⟨tiles, hdisj, hcover⟩
    refine ⟨?_, hfatD, hcuts, fun i => ⟨(hphysical i).1, hbound i⟩, hpad, hTile, T, ?_⟩
    · simpa only [hcNat] using hn
    · exact T.source_endpoints_padded_of_zero_or_avoidance (a : ℤ) (fun i => (hphysical i).1) hpad

end ContinuousRectangleTilings
