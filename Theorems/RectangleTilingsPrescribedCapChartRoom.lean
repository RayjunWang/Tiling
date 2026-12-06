import Theorems.RectangleTilingsRetainedEnclosureAtlas
import Theorems.RectangleTilingsForeignAnnuliPreservingCells
import Theorems.RectangleTilingsForeignEnclosureGeometry
import Theorems.RectangleTilingsSparseRegularEndpointCuts

/-! Retain an actual preselected endpoint room in the cap core chart. -/

set_option autoImplicit false
set_option maxHeartbeats 6500000
noncomputable section

namespace ContinuousRectangleTilings

open ProjectedRodExterior
open scoped Classical

/-- The room is kept whole even if an unrelated collar projects a cut
across it. Foreign collar annuli are attached before the rounded room
is restored as one chart cell. -/
theorem exists_capCoreChart_containing_prescribed_room
    {ι : Type} (I : Finset ι) (B room : HalfOpenLatticeBox 3) (raw : ι → HalfOpenLatticeBox 3)
    (fat C : ℕ) (hFat : 0 < fat) (hBig : 27 * fat < C)
    (hB : ∀ j, (C : ℤ) ≤ B.upper j - B.lower j)
    (hRoom : room.IsNestedIn B) (hRoomPos : ∀ j, room.lower j < room.upper j)
    (hRoomLower : ∀ j, 4 * (C : ℤ) ≤ room.lower j - B.lower j)
    (hRoomUpper : ∀ j, 4 * (C : ℤ) ≤ B.upper j - room.upper j)
    (hNest : ∀ p ∈ I, (raw p).IsNestedIn B)
    (hSize : ∀ p ∈ I, ∀ j, (C : ℤ) ≤ (raw p).upper j - (raw p).lower j)
    (hSpan : ∀ p ∈ I, NonspanningTwo B (raw p))
    (hLo : ∀ p ∈ I, ∀ j, (raw p).lower j = B.lower j ∨ 4 * (C : ℤ) ≤ (raw p).lower j - B.lower j)
    (hHi : ∀ p ∈ I, ∀ j, (raw p).upper j = B.upper j ∨ 4 * (C : ℤ) ≤ B.upper j - (raw p).upper j)
    (hPair : (I : Set ι).Pairwise fun p q => (raw p).SeparatedBy (raw q) (6 * (C : ℤ) + 1))
    (hClear : ∀ p ∈ I, room.SeparatedBy (raw p) (6 * (C : ℤ) + 1)) :
    ∃ A : ExteriorFatChart fat (B.finsetCells \ I.biUnion (fun p => (raw p).finsetCells)),
      A.count ≤ ((2 * (I.card + 1) + 2) * (2 * (I.card + 1) + 2)) ^ 3 + 27 * I.card + 1 ∧
      ∃ mark, room.IsNestedIn (A.cell mark) := by
  let J := (Finset.univ : Finset Unit).disjSum I
  let original : Unit ⊕ ι → HalfOpenLatticeBox 3 := Sum.elim (fun _ => room) raw
  have hC : 0 < C := by omega
  have hCZ := Int.natCast_pos.mpr hC
  have hFine : fat ≤ C := by omega
  have hjNest (p : Unit ⊕ ι) (hp : p ∈ J) : (original p).IsNestedIn B := by
    cases p with
    | inl p => exact hRoom
    | inr p => exact hNest p (Finset.inr_mem_disjSum.mp hp)
  have hjPos (p : Unit ⊕ ι) (hp : p ∈ J) (j : Fin 3) : (original p).lower j < (original p).upper j := by
    cases p with
    | inl p => exact hRoomPos j
    | inr p => exact lt_of_sub_pos (hCZ.trans_le (hSize p (Finset.inr_mem_disjSum.mp hp) j))
  have hjLo (p : Unit ⊕ ι) (hp : p ∈ J) (j : Fin 3) :
      (original p).lower j = B.lower j ∨ 4 * (C : ℤ) ≤ (original p).lower j - B.lower j := by
    cases p with
    | inl p => exact Or.inr (hRoomLower j)
    | inr p => exact hLo p (Finset.inr_mem_disjSum.mp hp) j
  have hjHi (p : Unit ⊕ ι) (hp : p ∈ J) (j : Fin 3) :
      (original p).upper j = B.upper j ∨ 4 * (C : ℤ) ≤ B.upper j - (original p).upper j := by
    cases p with
    | inl p => exact Or.inr (hRoomUpper j)
    | inr p => exact hHi p (Finset.inr_mem_disjSum.mp hp) j
  have hjSpan (p : Unit ⊕ ι) (hp : p ∈ J) : NonspanningTwo B (original p) := by
    cases p with
    | inl p =>
      have h (j : Fin 3) : B.lower j < room.lower j := by have hh := hRoomLower j; omega
      exact ⟨0, 1, by decide, Or.inl (h 0), Or.inl (h 1)⟩
    | inr p => exact hSpan p (Finset.inr_mem_disjSum.mp hp)
  obtain ⟨lower, upper, hlo, hhi, hRin, hPadLo, hPadHi, hContLo, hContHi⟩ :=
    exists_boundaryControlledRegularEnclosures hC B J original hB hjNest
      (fun p hp j => (hjLo p hp j).imp_right (fun h => by omega))
      (fun p hp j => (hjHi p hp j).imp_right (fun h => by omega))
  let near (p : Unit ⊕ ι) := regularBoxEnclosure B C (lower p) (upper p)
  let host := near (.inl ())
  let E (p : ι) := near (.inr p)
  have hNear (p : Unit ⊕ ι) (hp : p ∈ J) : (near p).IsNestedIn B :=
    regularBoxEnclosure_nested_of_ordered hC B (lower p) (upper p) hB (hlo p) (hhi p)
      (fun j => ((hRin p hp j).1.trans (hRin p hp j).2.1).trans (hRin p hp j).2.2)
  have hPos (p : Unit ⊕ ι) (hp : p ∈ J) (j : Fin 3) :
      (near p).lower j < (near p).upper j :=
    (hRin p hp j).1.trans_lt ((hjPos p hp j).trans_le (hRin p hp j).2.2)
  have hStep (p : Unit ⊕ ι) (hp : p ∈ J) (j : Fin 3) :
      (near p).upper j - (original p).upper j ≤ 3 * (C : ℤ) ∧
      (original p).lower j - (near p).lower j ≤ 3 * (C : ℤ) :=
    ⟨(hPadHi p hp j).2, (hPadLo p hp j).2⟩
  have hSpans (p : Unit ⊕ ι) (hp : p ∈ J) : NonspanningTwo B (near p) ∧ NonspanningTwo (near p) (original p) :=
    controlled_enclosure_nonspanning_two B (original p) (near p) C hCZ (hStep p hp)
      (hjLo p hp) (hjHi p hp) (hContLo p hp) (hContHi p hp) (hjSpan p hp)
  have hReg (p : Unit ⊕ ι) (_hp : p ∈ J) : HasRegularEndpoints B C (near p) :=
    regularBoxEnclosure_hasRegularEndpoints B C (lower p) (upper p) (hlo p) (hhi p)
  have hRoomJ : (Sum.inl () : Unit ⊕ ι) ∈ J := Finset.inl_mem_disjSum.mpr (Finset.mem_univ _)
  have hInJ (p : ι) (hp : p ∈ I) : (Sum.inr p : Unit ⊕ ι) ∈ J := Finset.inr_mem_disjSum.mpr hp
  have hSeparated : (J : Set (Unit ⊕ ι)).Pairwise fun p q => (near p).SeparatedBy (near q) 1 := by
    intro p hp q hq hn
    apply controlled_enclosures_separated (original p) (original q) (near p) (near q) C 1
      (hStep p hp) (hStep q hq)
    rcases p with p | p <;> rcases q with q | q
    · exact (hn (congrArg Sum.inl (Subsingleton.elim _ _))).elim
    · exact hClear q (Finset.inr_mem_disjSum.mp hq)
    · obtain ⟨j, hj⟩ := hClear p (Finset.inr_mem_disjSum.mp hp)
      exact ⟨j, hj.symm⟩
    · exact hPair (Finset.inr_mem_disjSum.mp hp) (Finset.inr_mem_disjSum.mp hq) (fun h => hn (congrArg Sum.inr h))
  let fixed (_ : Unit) := host
  let coarse := B.finsetCells \ (host.finsetCells ∪ I.biUnion fun p => (E p).finsetCells)
  have hRegion : cohortCommonExterior B J near = coarse := by
    unfold cohortCommonExterior
    congr 1
    ext x
    simp only [Finset.mem_biUnion, Finset.mem_union]
    constructor
    · rintro ⟨p | p, hp, hx⟩
      · cases p
        exact Or.inl hx
      · exact Or.inr ⟨p, Finset.inr_mem_disjSum.mp hp, hx⟩
    · rintro (hx | ⟨p, hp, hx⟩)
      · exact ⟨.inl (), hRoomJ, hx⟩
      · exact ⟨.inr p, hInJ p hp, hx⟩
  have hHostFace : B.lower 0 < host.lower 0 := by
    have h := hRoomLower 0
    have hs := (hStep (.inl ()) hRoomJ 0).2
    change room.lower 0 - host.lower 0 ≤ _ at hs
    omega
  have hSite := enclosureFaceNeighborSite_mem_exterior B J near (.inl ()) hRoomJ host rfl 0 true
    (hNear (.inl ()) hRoomJ) (hPos (.inl ()) hRoomJ) hHostFace
    (fun q hq hn => hSeparated hRoomJ hq hn.symm)
  obtain ⟨levels, hLevelCount, hWall, hCut, hGaps⟩ :=
    exists_sparseRegularEndpointCuts hC B J near (I.card + 1) (by simp [J, Nat.add_comm]) hB hReg
  obtain ⟨n, boxes, root, hCount, hCover, hBoxes, hWidth, hGrid, hPath⟩ :=
    exists_fatCohortCommonExterior_grid_with_grid levels B J near (2 * (I.card + 1) + 2) C
      hLevelCount hWall hCut hGaps (connected_exterior J B near hNear hPos (fun p hp => (hSpans p hp).1) hSeparated)
      ⟨_, hSite⟩
  let chart : ExteriorFatChart C (B.finsetCells \
      ((Finset.univ.biUnion fun v => (fixed v).finsetCells) ∪ I.biUnion fun p => (E p).finsetCells)) :=
    ⟨n, boxes, root, by simpa [fixed, coarse] using hCover.trans hRegion, hBoxes, hWidth, hPath⟩
  have hFree (p : ι) (hp : p ∈ I) := controlled_enclosure_free_face B (raw p) (E p) C hCZ
    (hStep (.inr p) (hInJ p hp)) (hLo p hp) (hHi p hp)
    (hContLo (.inr p) (hInJ p hp)) (hContHi (.inr p) (hInJ p hp)) (hSpan p hp)
  obtain ⟨A, hA, hKeep, _⟩ := exists_attachForeignAnnuli_preserving_cells fat hFat C (Int.ofNat_lt.mpr hBig)
    B fixed I E raw levels chart hGrid (fun p hp => hCut (.inr p) (hInJ p hp))
    (fun p hp => hNear (.inr p) (hInJ p hp)) (fun p hp => hRin (.inr p) (hInJ p hp))
    (fun p hp j => (Int.ofNat_le.mpr hFine).trans (hSize p hp j))
    (fun p hp j => (hPadLo (.inr p) (hInJ p hp) j).1.imp_right ((Int.ofNat_le.mpr hFine).trans ·))
    (fun p hp j => (hPadHi (.inr p) (hInJ p hp) j).1.imp_right ((Int.ofNat_le.mpr hFine).trans ·))
    (fun p hp => (hSpans (.inr p) (hInJ p hp)).2)
    (fun p hp q hq hn => hSeparated (hInJ p hp) (hInJ q hq) (fun he => hn (Sum.inr.inj he)))
    (fun p hp v => by cases v; exact hSeparated (hInJ p hp) hRoomJ (by simp))
    hFree
  have hSite' : enclosureFaceNeighborSite host 0 true ∈
      B.finsetCells \ ((Finset.univ.biUnion fun v => (fixed v).finsetCells) ∪ I.biUnion fun p => (E p).finsetCells) := by
    simpa [fixed, coarse, ← hRegion] using hSite
  obtain ⟨v, hContact, hTangent⟩ := chart.enclosure_face_grid_neighbor levels hGrid host 0 true
    (hCut (.inl ()) hRoomJ) (hPos (.inl ()) hRoomJ) hSite'
  obtain ⟨owner, hOwner⟩ := hKeep v
  have hHW (j : Fin 3) : (fat : ℤ) ≤ host.upper j - host.lower j := by
    have p := hPadLo (.inl ()) hRoomJ j
    have hne : room.lower j ≠ B.lower j := by have h := hRoomLower j; omega
    have hMargin := (hContLo (.inl ()) hRoomJ j).resolve_left hne
    have h := hRin (.inl ()) hRoomJ j
    have hf := Int.ofNat_le.mpr hFine
    change room.lower j - host.lower j ≥ _ at hMargin
    change host.lower j ≤ room.lower j ∧ room.lower j ≤ room.upper j ∧ room.upper j ≤ host.upper j at h
    omega
  let patch (_ : Unit) := ExteriorFatChart.of_box host fat hHW
  have hAttach (_ : Unit) : ∃ u w, FatRectangularFaceAdjacent fat (A.cell u) ((patch ()).cell w) := by
    refine ⟨owner, (patch ()).root, 0, ?_, ?_⟩
    · change (A.cell owner).upper 0 = host.lower 0 ∨ host.upper 0 = (A.cell owner).lower 0
      rw [hOwner]
      exact Or.inl hContact.symm
    · intro j hj
      change (fat : ℤ) ≤ min ((A.cell owner).upper j) (host.upper j) -
        max ((A.cell owner).lower j) (host.lower j)
      rw [hOwner, min_comm, max_comm]
      exact (Int.ofNat_le.mpr hFine).trans (hTangent j hj)
  have hAway (_ : Unit) : Disjoint (B.finsetCells \
      ((Finset.univ.biUnion fun v => (fixed v).finsetCells) ∪ I.biUnion fun p => (raw p).finsetCells))
      host.finsetCells := by
    apply Finset.disjoint_left.mpr
    intro x hx h
    exact (Finset.mem_sdiff.mp hx).2 (Finset.mem_union_left _ (Finset.mem_biUnion.mpr ⟨(), Finset.mem_univ _, h⟩))
  obtain ⟨F, hF, _, hMark⟩ := A.attach_preserving (fun _ : Unit => host.finsetCells) patch hAway
    (fun _ _ hn => (hn (Subsingleton.elim _ _)).elim) hAttach
  have hHostOutside : host.finsetCells ⊆ B.finsetCells \ I.biUnion (fun p => (raw p).finsetCells) := by
    intro x hx
    refine Finset.mem_sdiff.mpr ⟨(hNear (.inl ()) hRoomJ).finsetCells_subset hx, ?_⟩
    intro hu
    obtain ⟨p, hp, hpX⟩ := Finset.mem_biUnion.mp hu
    have h := hSeparated hRoomJ (hInJ p hp) (by simp)
    exact Finset.disjoint_left.mp (h.disjoint_finsetCells (by norm_num)) hx
      ((hRin (.inr p) (hInJ p hp)).finsetCells_subset hpX)
  have hFinal : (B.finsetCells \ ((Finset.univ.biUnion fun v => (fixed v).finsetCells) ∪
      I.biUnion (fun p => (raw p).finsetCells))) ∪ (Finset.univ.biUnion fun _ : Unit => host.finsetCells) =
      B.finsetCells \ I.biUnion (fun p => (raw p).finsetCells) := by
    ext x
    have hs : x ∈ host.finsetCells → x ∈ B.finsetCells ∧ x ∉ I.biUnion (fun p => (raw p).finsetCells) :=
      fun h => Finset.mem_sdiff.mp (hHostOutside h)
    simp only [fixed, Finset.mem_union, Finset.mem_sdiff]
    have hc : (Finset.univ.biUnion fun _ : Unit => host.finsetCells) = host.finsetCells := by simp
    simp only [hc]
    tauto
  have hFData : F.count ≤ ((2 * (I.card + 1) + 2) * (2 * (I.card + 1) + 2)) ^ 3 + 27 * I.card + 1 ∧
      ∃ mark, room.IsNestedIn (F.cell mark) := by
    refine ⟨?_, ?_⟩
    · rw [hF]
      have hb : A.count ≤ ((2 * (I.card + 1) + 2) * (2 * (I.card + 1) + 2)) ^ 3 + 27 * I.card :=
        hA.trans (Nat.add_le_add_right hCount _)
      simpa [patch, ExteriorFatChart.of_box] using Nat.add_le_add_right hb 1
    · obtain ⟨v, hv⟩ := hMark () (patch ()).root
      change F.cell v = host at hv
      exact ⟨v, hv.symm ▸ hRin (.inl ()) hRoomJ⟩
  exact hFinal ▸ ⟨F, hFData⟩

end ContinuousRectangleTilings
