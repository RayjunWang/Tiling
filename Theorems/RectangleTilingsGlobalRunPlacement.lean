import Theorems.RectangleTilingsPositiveRunPlacement

/-!
# Global coordinate separation of positive run carriers

The actual coarse chart controls request density. If two placed carriers
meet, their negative-owner lower corners are nearby. Regulated endpoint
separation then handles different base levels, while the conflict palette
handles requests at the same base level.
-/

set_option autoImplicit false
noncomputable section

namespace ContinuousRectangleTilings

open scoped BigOperators

/-- Requests anchored at canonical actual owner lower corners have
bounded density by actual coarse-chart packing. -/
theorem actual_owner_requestChart_card_le {d nearFactor gap : ℕ} {κ : Type*} [LinearOrder κ]
    (F : RegulatedFaceFamily d nearFactor gap) (x : FreeBinaryShift d)
    (requests : Site d → Finset κ) (K : ℕ)
    (hcanonical : ∀ p, (requests p).Nonempty → (F.boxAt x p).lower = p)
    (hcount : ∀ p, (requests p).card ≤ K) (center : Site d) :
    (requestChart requests F.scale center).card ≤ actualCoarseChartBound d 1 * K := by
  classical
  let S := (latticeCube d F.scale).filter (fun z => (requests (center + z)).Nonempty)
  have hScard : S.card ≤ actualCoarseChartBound d 1 := by
    have hc := Finset.card_le_card_of_injOn (fun z => F.boxAt x (center + z))
      (s := S) (t := nearbyAssignedBoxes F x 1 center) (by
        intro z hz
        have hz' := (Finset.mem_filter.mp hz).1
        apply nearbyAssignedBoxes_mem F x 1 center (center + z)
        intro i
        simpa only [Nat.one_mul, Pi.add_apply, add_sub_cancel_left] using (mem_latticeCube z).mp hz' i) (by
        intro z hz w hw he
        have hz' := hcanonical (center + z) (Finset.mem_filter.mp hz).2
        have hw' := hcanonical (center + w) (Finset.mem_filter.mp hw).2
        exact add_left_cancel (hz'.symm.trans ((congrArg HalfOpenLatticeBox.lower he).trans hw')))
    exact hc.trans (nearbyAssignedBoxes_card_le F x 1 center)
  calc
    (requestChart requests F.scale center).card ≤
        ∑ z ∈ latticeCube d F.scale, (requests (center + z)).card := by
      unfold requestChart
      have hc : ((latticeCube d F.scale).biUnion (fun z => (requests (center + z)).map
          ⟨fun k => (z, k), fun _ _ h => congrArg Prod.snd h⟩)).card ≤
          ∑ z ∈ latticeCube d F.scale, ((requests (center + z)).map
            ⟨fun k => (z, k), fun _ _ h => congrArg Prod.snd h⟩).card := Finset.card_biUnion_le
      simpa only [Finset.card_map] using hc
    _ = ∑ z ∈ S, (requests (center + z)).card := by
      symm
      exact Finset.sum_filter_of_ne (fun z _ hne => Finset.card_pos.mp (Nat.pos_of_ne_zero hne))
    _ ≤ ∑ _z ∈ S, K := Finset.sum_le_sum (fun z _ => hcount (center + z))
    _ = S.card * K := by simp
    _ ≤ _ := Nat.mul_le_mul_right K hScard

/-- Once actual request descriptors are locally constant and equivariant,
their conflict coloring needs no additional neighbor-count hypothesis. -/
theorem exists_continuous_actual_owner_request_coloring
    {d nearFactor gap : ℕ} {κ : Type*} [LinearOrder κ]
    (F : RegulatedFaceFamily d nearFactor gap) (C L K : ℕ) (hL : C + 1 ≤ L)
    (requests : FreeBinaryShift d → Site d → Finset κ)
    (hreq : ∀ p, IsLocallyConstant (fun x => requests x p))
    (htranslate : ∀ g x p, requests (shiftFree g x) (g + p) = requests x p)
    (hcanonical : ∀ x p, (requests x p).Nonempty → (F.boxAt x p).lower = p)
    (hcount : ∀ x p, (requests x p).card ≤ K) :
    ∃ color : FreeBinaryShift d → Site d → κ → Site d × ℕ,
      (∀ p k, IsLocallyConstant (fun x => color x p k)) ∧
      (∀ g x p k, color (shiftFree g x) (g + p) k = color x p k) ∧
      (∀ x p k, k ∈ requests x p →
        color x p k ∈ requestConflictPalette d L (actualCoarseChartBound d 1 * K)) ∧
      (∀ x p q k l, k ∈ requests x p → l ∈ requests x q →
        CoordinateDistLE (C * F.scale) p q → (p, k) ≠ (q, l) → color x p k ≠ color x q l) := by
  apply exists_continuous_requestConflictColoring F.scale_pos hL requests hreq htranslate
  exact fun x p => actual_owner_requestChart_card_le F x (requests x) K (hcanonical x) (hcount x) p

theorem ActualCarrierOwnersAdjacent.union_near_negative_lower {d nearFactor gap : ℕ}
    {F : RegulatedFaceFamily d nearFactor gap} {x : FreeBinaryShift d}
    {U : Finset (Site d)} {D E : HalfOpenLatticeBox d}
    (h : ActualCarrierOwnersAdjacent F x U D E) {z : Site d} (hz : z ∈ D.cells ∨ z ∈ E.cells) :
    CoordinateDistLE (7 * F.scale) z D.lower := by
  obtain ⟨_, u, _, v, _, huv, huD, hvE⟩ := h
  have hDwidth (i : Fin d) : D.upper i - D.lower i ≤ 3 * (F.scale : ℤ) := by
    simpa only [huD] using (F.boxAt_width x u i).2
  have nearD {w : Site d} (hw : w ∈ D.cells) : CoordinateDistLE (3 * F.scale) w D.lower := by
    intro i
    have hi := hw i
    have hd := hDwidth i
    rw [abs_le]
    push_cast
    omega
  rcases hz with hz | hz
  · exact (nearD hz).mono (by omega)
  · have hzE : z ∈ (F.boxAt x v).cells := by rw [hvE]; exact hz
    have hzv := actual_coarse_site_near_reference F x v hzE
    have hvu := huv.coordinateDist.symm
    have huDnear := nearD (huD ▸ F.boxAt_contains x u)
    have hall := hzv.triangle (hvu.triangle huDnear)
    apply hall.mono
    have hs := F.scale_pos
    omega

theorem actual_face_carrier_near_anchor {d nearFactor gap : ℕ}
    {F : RegulatedFaceFamily d nearFactor gap} {x : FreeBinaryShift d}
    {U : Finset (Site d)} {D E B : HalfOpenLatticeBox d} {face : Fin d} {level : ℤ}
    (hadj : ActualCarrierOwnersAdjacent F x U D E)
    (hfit : FitsOrientedSharedFace D E face level B) {z : Site d} (hz : z ∈ B.cells) :
    CoordinateDistLE (7 * F.scale) z D.lower := by
  apply hadj.union_near_negative_lower
  by_cases hneg : z face < level
  · exact Or.inl ((hfit.owner_cells hz).1 hneg)
  · exact Or.inr ((hfit.owner_cells hz).2 (by omega))

/-- Potentially intersecting placed requests have nearby canonical
negative-owner anchors, with an explicit scale-independent factor. -/
theorem actual_face_carriers_anchor_near {d nearFactor gap : ℕ}
    {F : RegulatedFaceFamily d nearFactor gap} {x : FreeBinaryShift d}
    {U V : Finset (Site d)} {D E D' E' B C : HalfOpenLatticeBox d}
    {face face' : Fin d} {level level' : ℤ}
    (h : ActualCarrierOwnersAdjacent F x U D E) (h' : ActualCarrierOwnersAdjacent F x V D' E')
    (hfit : FitsOrientedSharedFace D E face level B)
    (hfit' : FitsOrientedSharedFace D' E' face' level' C)
    {z : Site d} (hz : z ∈ B.cells) (hz' : z ∈ C.cells) :
    CoordinateDistLE (14 * F.scale) D.lower D'.lower := by
  have hB := actual_face_carrier_near_anchor h hfit hz
  have hC := actual_face_carrier_near_anchor h' hfit' hz'
  simpa only [show 7 * F.scale + 7 * F.scale = 14 * F.scale by omega] using hB.symm.triangle hC

theorem actual_two_pair_levels_separated {d nearFactor gap : ℕ}
    {F : RegulatedFaceFamily d nearFactor gap} {x : FreeBinaryShift d}
    {U V : Finset (Site d)} {D E D' E' : HalfOpenLatticeBox d}
    (h : ActualCarrierOwnersAdjacent F x U D E) (h' : ActualCarrierOwnersAdjacent F x V D' E')
    (hfactor : 28 ≤ nearFactor) (hnear : CoordinateDistLE (14 * F.scale) D.lower D'.lower)
    (i : Fin d) (a b : ℤ)
    (ha : (a = D.lower i ∨ a = D.upper i) ∨ (a = E.lower i ∨ a = E.upper i))
    (hb : (b = D'.lower i ∨ b = D'.upper i) ∨ (b = E'.lower i ∨ b = E'.upper i))
    (hab : a ≠ b) : (gap : ℤ) < |a - b| := by
  have close {u v : Site d} (hu : u ∈ D.cells ∨ u ∈ E.cells) (hv : v ∈ D'.cells ∨ v ∈ E'.cells) :
      CoordinateDistLE (nearFactor * F.scale) v u := by
    have hlu := h.union_near_negative_lower hu
    have hlv := h'.union_near_negative_lower hv
    have hall := hlv.triangle (hnear.symm.triangle hlu.symm)
    apply hall.mono
    have hmul := Nat.mul_le_mul_right F.scale hfactor
    omega
  obtain ⟨_, u, _, v, _, _, huD, hvE⟩ := h
  obtain ⟨_, s, _, t, _, _, hsD, htE⟩ := h'
  have hu := huD ▸ F.boxAt_contains x u
  have hv := hvE ▸ F.boxAt_contains x v
  have hs := hsD ▸ F.boxAt_contains x s
  have ht := htE ▸ F.boxAt_contains x t
  rw [← huD, ← hvE] at ha
  rw [← hsD, ← htE] at hb
  rcases ha with ha | ha <;> rcases hb with hb | hb
  · exact F.boxAt_levels_separated x (close (Or.inl hu) (Or.inl hs)) ha hb hab
  · exact F.boxAt_levels_separated x (close (Or.inl hu) (Or.inr ht)) ha hb hab
  · exact F.boxAt_levels_separated x (close (Or.inr hv) (Or.inl hs)) ha hb hab
  · exact F.boxAt_levels_separated x (close (Or.inr hv) (Or.inr ht)) ha hb hab

theorem crossed_private_axis_separated {B C : HalfOpenLatticeBox 4}
    (j : Fin 4) (plane base : ℤ) (extent clearance width gap : ℕ)
    (hB : plane - (extent : ℤ) ≤ B.lower j ∧ B.upper j ≤ plane + (extent : ℤ))
    (hC : base + (clearance : ℤ) ≤ C.lower j ∧ C.upper j ≤ base + (width : ℤ))
    (hclear : extent ≤ clearance) (hgap : extent + width ≤ gap)
    (hlevels : plane = base ∨ (gap : ℤ) < |plane - base|) : B.SeparatedOnAxis C j := by
  have hc : (extent : ℤ) ≤ (clearance : ℤ) := by exact_mod_cast hclear
  have hg : (extent : ℤ) + (width : ℤ) ≤ (gap : ℤ) := by exact_mod_cast hgap
  have hw : (0 : ℤ) ≤ (width : ℤ) := Nat.cast_nonneg _
  have he : (0 : ℤ) ≤ (extent : ℤ) := Nat.cast_nonneg _
  rcases hlevels with hsame | hfar
  · exact Or.inl (by omega)
  · by_cases hle : plane ≤ base
    · rw [abs_of_nonpos (sub_nonpos.mpr hle)] at hfar
      exact Or.inl (by omega)
    · rw [abs_of_nonneg (sub_nonneg.mpr (le_of_not_ge hle))] at hfar
      exact Or.inr (by omega)

def globalRunPrivateExtent (slots clearance pitch : ℕ) : ℕ := clearance + slots * pitch

structure GlobalRunCarrier {nearFactor gap : ℕ}
    (F : RegulatedFaceFamily 4 nearFactor gap) (x : FreeBinaryShift 4) (P : Finset (Box 4))
    (slots extent clearance pitch guard : ℕ) where
  box : HalfOpenLatticeBox 4
  negativeOwner : HalfOpenLatticeBox 4
  positiveOwner : HalfOpenLatticeBox 4
  face : Fin 4
  run : Fin 4
  level : ℤ
  source : Finset (Site 4)
  adjacent : ActualCarrierOwnersAdjacent F x source negativeOwner positiveOwner
  fits : FitsOrientedSharedFace negativeOwner positiveOwner face level box
  slot : ℕ
  slot_lt : slot < slots
  crossed : level - (extent : ℤ) ≤ box.lower face ∧ box.upper face ≤ level + (extent : ℤ)
  lane : ∀ j, j ≠ face → j ≠ run →
    sharedFaceLower negativeOwner positiveOwner j + (clearance : ℤ) + (slot : ℤ) * (pitch : ℤ) ≤ box.lower j ∧
      box.upper j + (guard : ℤ) ≤ sharedFaceLower negativeOwner positiveOwner j +
        (clearance : ℤ) + ((slot : ℤ) + 1) * (pitch : ℤ)
  tiling : FiniteRegionTiling P box.finsetCells

namespace GlobalRunCarrier

variable {nearFactor gap slots extent clearance pitch guard : ℕ}
  {F : RegulatedFaceFamily 4 nearFactor gap} {x : FreeBinaryShift 4} {P : Finset (Box 4)}

theorem private_bounds (A : GlobalRunCarrier F x P slots extent clearance pitch guard)
    (j : Fin 4) (hjface : j ≠ A.face) (hjrun : j ≠ A.run) :
    sharedFaceLower A.negativeOwner A.positiveOwner j + (clearance : ℤ) ≤ A.box.lower j ∧
      A.box.upper j ≤ sharedFaceLower A.negativeOwner A.positiveOwner j +
        (globalRunPrivateExtent slots clearance pitch : ℤ) := by
  have hl := A.lane j hjface hjrun
  have hp : (0 : ℤ) ≤ (pitch : ℤ) := Nat.cast_nonneg _
  have hslot0 : (0 : ℤ) ≤ (A.slot : ℤ) * (pitch : ℤ) := mul_nonneg (Nat.cast_nonneg _) hp
  have hslot := mul_le_mul_of_nonneg_right (show (A.slot : ℤ) + 1 ≤ (slots : ℤ) by exact_mod_cast A.slot_lt) hp
  have hg : (0 : ℤ) ≤ (guard : ℤ) := Nat.cast_nonneg _
  simp only [globalRunPrivateExtent, Nat.cast_add, Nat.cast_mul]
  constructor <;> omega

theorem shared_lower_endpoint (A : GlobalRunCarrier F x P slots extent clearance pitch guard) (j : Fin 4) :
    (sharedFaceLower A.negativeOwner A.positiveOwner j = A.negativeOwner.lower j ∨
      sharedFaceLower A.negativeOwner A.positiveOwner j = A.negativeOwner.upper j) ∨
    (sharedFaceLower A.negativeOwner A.positiveOwner j = A.positiveOwner.lower j ∨
      sharedFaceLower A.negativeOwner A.positiveOwner j = A.positiveOwner.upper j) := by
  by_cases h : A.negativeOwner.lower j ≤ A.positiveOwner.lower j
  · exact Or.inr (Or.inl (max_eq_right h))
  · exact Or.inl (Or.inl (max_eq_left (le_of_not_ge h)))

/-- Different-face and exchanged face/run interactions use the same
actual level-separation and common-private-lane argument. -/
theorem disjoint (A B : GlobalRunCarrier F x P slots extent clearance pitch guard)
    (hfactor : 28 ≤ nearFactor) (hclear : extent ≤ clearance)
    (hgap : extent + globalRunPrivateExtent slots clearance pitch ≤ gap)
    (hslot : CoordinateDistLE (14 * F.scale) A.negativeOwner.lower B.negativeOwner.lower → A.slot ≠ B.slot) :
    Disjoint A.box.cells B.box.cells := by
  apply Set.disjoint_left.mpr
  intro z hzA hzB
  have hnear := actual_face_carriers_anchor_near A.adjacent B.adjacent A.fits B.fits hzA hzB
  have hslots := hslot hnear
  have levels (j : Fin 4) (a b : ℤ)
      (ha : (a = A.negativeOwner.lower j ∨ a = A.negativeOwner.upper j) ∨
        (a = A.positiveOwner.lower j ∨ a = A.positiveOwner.upper j))
      (hb : (b = B.negativeOwner.lower j ∨ b = B.negativeOwner.upper j) ∨
        (b = B.positiveOwner.lower j ∨ b = B.positiveOwner.upper j)) (hab : a ≠ b) :
      (gap : ℤ) < |a - b| :=
    actual_two_pair_levels_separated A.adjacent B.adjacent hfactor hnear j a b ha hb hab
  have hdis : Disjoint A.box.cells B.box.cells := by
    apply rod_rod_disjoint A.face A.run B.face B.run
    · intro hface hrun
      have hC := B.private_bounds A.face hface hrun
      apply crossed_private_axis_separated A.face A.level
        (sharedFaceLower B.negativeOwner B.positiveOwner A.face) extent clearance
        (globalRunPrivateExtent slots clearance pitch) gap A.crossed hC hclear hgap
      by_cases he : A.level = sharedFaceLower B.negativeOwner B.positiveOwner A.face
      · exact Or.inl he
      · exact Or.inr (levels A.face _ _ (Or.inl (Or.inr A.fits.negative_face.symm))
          (B.shared_lower_endpoint A.face) he)
    · intro j hjA hjAr hjB hjBr
      have hA := A.lane j hjA hjAr
      have hB := B.lane j hjB hjBr
      by_cases he : sharedFaceLower A.negativeOwner A.positiveOwner j =
          sharedFaceLower B.negativeOwner B.positiveOwner j
      · rw [he] at hA
        have hp : (0 : ℤ) ≤ (pitch : ℤ) := Nat.cast_nonneg _
        have hg : (0 : ℤ) ≤ (guard : ℤ) := Nat.cast_nonneg _
        rcases lt_trichotomy A.slot B.slot with hlt | hsame | hgt
        · have hm := mul_le_mul_of_nonneg_right (show (A.slot : ℤ) + 1 ≤ (B.slot : ℤ) by exact_mod_cast hlt) hp
          exact Or.inl (by omega)
        · exact (hslots hsame).elim
        · have hm := mul_le_mul_of_nonneg_right (show (B.slot : ℤ) + 1 ≤ (A.slot : ℤ) by exact_mod_cast hgt) hp
          exact Or.inr (by omega)
      · have hs := levels j _ _ (A.shared_lower_endpoint j) (B.shared_lower_endpoint j) he
        have hAb := A.private_bounds j hjA hjAr
        have hBb := B.private_bounds j hjB hjBr
        have hc : (0 : ℤ) ≤ (clearance : ℤ) := Nat.cast_nonneg _
        have hext : (0 : ℤ) ≤ (extent : ℤ) := Nat.cast_nonneg _
        have hg : (extent : ℤ) + (globalRunPrivateExtent slots clearance pitch : ℤ) ≤ (gap : ℤ) := by
          exact_mod_cast hgap
        exact HalfOpenLatticeBox.separatedOnAxis_of_separated_levels j
          (sharedFaceLower A.negativeOwner A.positiveOwner j) (sharedFaceLower B.negativeOwner B.positiveOwner j)
          (globalRunPrivateExtent slots clearance pitch : ℤ)
          ⟨by omega, hAb.2⟩ ⟨by omega, hBb.2⟩ (by omega)
  exact Set.disjoint_left.mp hdis hzA hzB

end GlobalRunCarrier

theorem global_run_carriers_pairwiseDisjoint {nearFactor gap slots extent clearance pitch guard : ℕ}
    {F : RegulatedFaceFamily 4 nearFactor gap} {x : FreeBinaryShift 4} {P : Finset (Box 4)} {ι : Type*}
    (carrier : ι → GlobalRunCarrier F x P slots extent clearance pitch guard)
    (hfactor : 28 ≤ nearFactor) (hclear : extent ≤ clearance)
    (hgap : extent + globalRunPrivateExtent slots clearance pitch ≤ gap)
    (hslot : ∀ u v, u ≠ v → CoordinateDistLE (14 * F.scale)
      (carrier u).negativeOwner.lower (carrier v).negativeOwner.lower → (carrier u).slot ≠ (carrier v).slot) :
    Pairwise fun u v => Disjoint (carrier u).box.cells (carrier v).box.cells := by
  intro u v hne
  exact (carrier u).disjoint (carrier v) hfactor hclear hgap (hslot u v hne)

/-- The globally separated original-grid carriers have positive finite
unions and retain every actual owner component of their literal charge. -/
theorem global_positive_run_union {nearFactor gap slots extent clearance pitch guard : ℕ}
    {F : RegulatedFaceFamily 4 nearFactor gap} {x : FreeBinaryShift 4} {P : Finset (Box 4)}
    {ι : Type*} [DecidableEq ι]
    (carrier : ι → GlobalRunCarrier F x P slots extent clearance pitch guard)
    (hfactor : 28 ≤ nearFactor) (hclear : extent ≤ clearance)
    (hgap : extent + globalRunPrivateExtent slots clearance pitch ≤ gap)
    (hslot : ∀ u v, u ≠ v → CoordinateDistLE (14 * F.scale)
      (carrier u).negativeOwner.lower (carrier v).negativeOwner.lower → (carrier u).slot ≠ (carrier v).slot)
    (s : Finset ι) :
    FiniteRegionTiling P (s.biUnion (fun u => (carrier u).box.finsetCells)) ∧
      ∀ H, actualCarrierVector F x P (s.biUnion (fun u => (carrier u).box.finsetCells)) H =
        ∑ u ∈ s, actualCarrierVector F x P (carrier u).box.finsetCells H := by
  classical
  have hd := global_run_carriers_pairwiseDisjoint carrier hfactor hclear hgap hslot
  have hfin : (s : Set ι).PairwiseDisjoint (fun u => (carrier u).box.finsetCells) := by
    intro u _ v _ hne
    apply Finset.disjoint_left.mpr
    intro z hz hz'
    exact Set.disjoint_left.mp (hd hne)
      (((carrier u).box.mem_finsetCells_iff z).mp hz) (((carrier v).box.mem_finsetCells_iff z).mp hz')
  exact ⟨FiniteRegionTiling.biUnion s _ hfin (fun u _ => (carrier u).tiling),
    fun H => actualCarrierVector_biUnion F x P s _ hfin H⟩

def finitePaletteIndex {α : Type*} (palette : Finset α) (a : α) : ℕ := by
  classical
  exact if h : a ∈ palette then (Fintype.equivFin ↥palette ⟨a, h⟩).val else 0

theorem finitePaletteIndex_lt {α : Type*} (palette : Finset α) {a : α} (ha : a ∈ palette) :
    finitePaletteIndex palette a < palette.card := by
  classical
  unfold finitePaletteIndex
  rw [dif_pos ha]
  simpa only [Fintype.card_coe] using (Fintype.equivFin ↥palette ⟨a, ha⟩).isLt

theorem finitePaletteIndex_injOn {α : Type*} (palette : Finset α) :
    Set.InjOn (finitePaletteIndex palette) (palette : Set α) := by
  classical
  intro a ha b hb he
  change a ∈ palette at ha
  change b ∈ palette at hb
  unfold finitePaletteIndex at he
  rw [dif_pos ha, dif_pos hb] at he
  exact congrArg Subtype.val ((Fintype.equivFin ↥palette).injective (Fin.ext he))

theorem private_packet_slot_ne {K m n : ℕ} (c d : ℕ) (k : Fin m) (l : Fin n)
    (hm : m ≤ K) (hn : n ≤ K) (hcd : c ≠ d) : c * K + k.val ≠ d * K + l.val := by
  intro he
  have hk : k.val + 1 ≤ K := (Nat.succ_le_of_lt k.isLt).trans hm
  have hl : l.val + 1 ≤ K := (Nat.succ_le_of_lt l.isLt).trans hn
  rcases lt_trichotomy c d with hlt | heq | hgt
  · have hmul := Nat.mul_le_mul_right K (Nat.succ_le_of_lt hlt)
    nlinarith
  · exact hcd heq
  · have hmul := Nat.mul_le_mul_right K (Nat.succ_le_of_lt hgt)
    nlinarith

/-- Different nearby request colors, together with each packet's own
carrier index, supply exactly the global slot-separation premise. -/
theorem colored_packet_slots_ne {ι : Type*} (anchor : ι → Site 4) (color count : ι → ℕ)
    (N K : ℕ) (hcount : ∀ r, count r ≤ K)
    (hcolor : ∀ r s, r ≠ s → CoordinateDistLE N (anchor r) (anchor s) → color r ≠ color s)
    (u v : Σ r : ι, Fin (count r)) (hne : u ≠ v)
    (hnear : CoordinateDistLE N (anchor u.1) (anchor v.1)) :
    color u.1 * K + u.2.val ≠ color v.1 * K + v.2.val := by
  classical
  rcases u with ⟨r, k⟩
  rcases v with ⟨s, l⟩
  by_cases hrs : r = s
  · subst s
    intro he
    have hkl : k = l := Fin.ext (Nat.add_left_cancel he)
    exact hne (hkl ▸ rfl)
  · exact private_packet_slot_ne (color r) (color s) k l (hcount r) (hcount s) (hcolor r s hrs hnear)

theorem CenteredPositiveRunPacket.box_tiling {P : Finset (Box 4)} {i : Fin 4}
    {axes : Fin 3 ≃ Fin 3} {M a : ℕ} {hM : ∀ A ∈ P, ∀ j : Fin 4, (A j : ℕ) ∣ M}
    {c : RectangleChargeRing (deleteAxisPalette P i)} {origin : Site 3} {guard : ℕ}
    {start : ℤ} {L : ℕ} {hML : M ∣ L} {m : ℕ}
    (T : CenteredPositiveRunPacket P i axes M a hM c origin guard start L hML m) (k : Fin m) :
    FiniteRegionTiling P (T.box k).finsetCells := by
  obtain ⟨tiles, _, hd, hc⟩ := exists_multipleGridTiling (T.box k) (T.tile k) (by
    intro j
    obtain rfl | ⟨j', rfl⟩ := Fin.eq_self_or_eq_succAbove i j
    · rw [(T.normal k).1, (T.normal k).2]
      exact le_add_of_nonneg_right (Nat.cast_nonneg _)
    · have hf := T.fat k j'
      have ha : (0 : ℤ) ≤ (a : ℤ) := Nat.cast_nonneg _
      omega) (T.grid k)
  exact ⟨tiles, hd, hc⟩

theorem HalfOpenLatticeBox.finsetCells_translate_image {d : ℕ} (B : HalfOpenLatticeBox d) (g : Site d) :
    (B.translate g).finsetCells = B.finsetCells.image (fun u => g + u) := by
  classical
  ext u
  constructor
  · intro hu
    refine Finset.mem_image.mpr ⟨u - g, ?_, by abel⟩
    apply (B.mem_finsetCells_iff _).mpr
    apply (B.mem_translate_iff g (u - g)).mp
    have he : g + (u - g) = u := by abel
    rw [he]
    exact ((B.translate g).mem_finsetCells_iff u).mp hu
  · intro hu
    obtain ⟨v, hv, rfl⟩ := Finset.mem_image.mp hu
    exact ((B.translate g).mem_finsetCells_iff _).mpr ((B.mem_translate_iff g v).mpr
      ((B.mem_finsetCells_iff v).mp hv))

def ScheduledFacePacket.toGlobalCarrier {nearFactor gap M a colors K clearance guard : ℕ}
    {F : RegulatedFaceFamily 4 nearFactor gap} {x : FreeBinaryShift 4} {P : Finset (Box 4)}
    {hM : ∀ C ∈ P, ∀ k : Fin 4, (C k : ℕ) ∣ M} {face : Fin 4} {level : ℤ}
    {D E : HalfOpenLatticeBox 4} {request : FaceRunPacketRequest P M a hM face level}
    (rank : Fin colors) (packet : ScheduledFacePacket D E request K clearance guard rank.val)
    (hcount : request.count ≤ K) {U : Finset (Site 4)} (hadj : ActualCarrierOwnersAdjacent F x U D E)
    (hfactor : 28 ≤ nearFactor) (hDface : D.upper face = level) (hEface : E.lower face = level)
    (hoverlap : ∀ j ≠ face, sharedFaceLower D E j < sharedFaceUpper D E j)
    (hextent : a * M ≤ gap)
    (hgap : 2 * clearance + (colors * K) * positiveFacePacketPitch M a guard ≤ gap)
    (hinterval : sharedFaceLower D E request.run ≤ request.start ∧
      request.start + (request.length : ℤ) ≤ sharedFaceUpper D E request.run)
    (k : Fin request.count) :
    GlobalRunCarrier F x P (colors * K) (a * M) clearance (positiveFacePacketPitch M a guard) guard := by
  have hnear : 1 ≤ nearFactor * F.scale := by
    have hnf : 0 < nearFactor := by omega
    have hp := Nat.mul_pos hnf F.scale_pos
    omega
  have hcap := hadj.face_packet_capacity hnear face level hDface hEface hoverlap
    M a colors K clearance guard hextent hgap
  have hfit := packet.fits_shared_face rank hcount hDface hEface hcap.1 hcap.2.1 hcap.2.2 hinterval k
  have hbounds := packet.face k
  rw [request.face_eq] at hbounds
  refine {
    box := scheduledFaceBox packet k
    negativeOwner := D
    positiveOwner := E
    face := face
    run := request.run
    level := level
    source := U
    adjacent := hadj
    fits := hfit
    slot := rank.val * K + k.val
    slot_lt := by have hs := face_packet_slot_le_capacity rank k hcount; omega
    crossed := ?_
    lane := ?_
    tiling := ?_ }
  · simp only [scheduledFaceBox, HalfOpenLatticeBox.translate, Pi.add_apply, Pi.single_eq_same]
    constructor <;> omega
  · intro j hjface hjrun
    simpa only [Nat.cast_add, Nat.cast_one] using packet.free_axis_lane k j hjrun hjface
  · rw [scheduledFaceBox, HalfOpenLatticeBox.finsetCells_translate_image]
    exact (packet.box_tiling k).translate_image _

theorem exists_continuous_actual_owner_slot_coloring
    {d nearFactor gap : ℕ} {κ : Type*} [LinearOrder κ]
    (F : RegulatedFaceFamily d nearFactor gap) (C L K : ℕ) (hL : C + 1 ≤ L)
    (requests : FreeBinaryShift d → Site d → Finset κ)
    (hreq : ∀ p, IsLocallyConstant (fun x => requests x p))
    (htranslate : ∀ g x p, requests (shiftFree g x) (g + p) = requests x p)
    (hcanonical : ∀ x p, (requests x p).Nonempty → (F.boxAt x p).lower = p)
    (hcount : ∀ x p, (requests x p).card ≤ K) :
    ∃ color : FreeBinaryShift d → Site d → κ → ℕ,
      (∀ p k, IsLocallyConstant (fun x => color x p k)) ∧
      (∀ g x p k, color (shiftFree g x) (g + p) k = color x p k) ∧
      (∀ x p k, k ∈ requests x p → color x p k < (2 * L) ^ d * (actualCoarseChartBound d 1 * K)) ∧
      (∀ x p q k l, k ∈ requests x p → l ∈ requests x q →
        CoordinateDistLE (C * F.scale) p q → (p, k) ≠ (q, l) → color x p k ≠ color x q l) := by
  obtain ⟨color, hlocal, hshift, hpalette, hnear⟩ :=
    exists_continuous_actual_owner_request_coloring F C L K hL requests hreq htranslate hcanonical hcount
  let palette := requestConflictPalette d L (actualCoarseChartBound d 1 * K)
  refine ⟨fun x p k => finitePaletteIndex palette (color x p k), ?_, ?_, ?_, ?_⟩
  · intro p k
    exact (hlocal p k).comp (finitePaletteIndex palette)
  · intro g x p k
    exact congrArg (finitePaletteIndex palette) (hshift g x p k)
  · intro x p k hk
    have h := finitePaletteIndex_lt palette (hpalette x p k hk)
    simpa only [palette, requestConflictPalette_card] using h
  · intro x p q k l hk hl hdist hne he
    apply hnear x p q k l hk hl hdist hne
    exact finitePaletteIndex_injOn palette (hpalette x p k hk) (hpalette x q l hl) he

theorem global_colored_run_carriers_pairwiseDisjoint
    {nearFactor gap slots extent clearance pitch guard : ℕ}
    {F : RegulatedFaceFamily 4 nearFactor gap} {x : FreeBinaryShift 4} {P : Finset (Box 4)}
    {ι : Type*} (anchor : ι → Site 4) (color count : ι → ℕ) (K : ℕ)
    (hcount : ∀ r, count r ≤ K)
    (hcolor : ∀ r s, r ≠ s → CoordinateDistLE (14 * F.scale) (anchor r) (anchor s) → color r ≠ color s)
    (carrier : (Σ r : ι, Fin (count r)) → GlobalRunCarrier F x P slots extent clearance pitch guard)
    (hanchor : ∀ r k, (carrier ⟨r, k⟩).negativeOwner.lower = anchor r)
    (hslot : ∀ r k, (carrier ⟨r, k⟩).slot = color r * K + k.val)
    (hfactor : 28 ≤ nearFactor) (hclear : extent ≤ clearance)
    (hgap : extent + globalRunPrivateExtent slots clearance pitch ≤ gap) :
    Pairwise fun u v => Disjoint (carrier u).box.cells (carrier v).box.cells := by
  apply global_run_carriers_pairwiseDisjoint carrier hfactor hclear hgap
  intro u v hne hnear
  have hdist : CoordinateDistLE (14 * F.scale) (anchor u.1) (anchor v.1) := by
    simpa only [hanchor] using hnear
  simpa only [hslot] using colored_packet_slots_ne anchor color count (14 * F.scale) K hcount hcolor u v hne hdist

abbrev IncomingRunTransferLabel {d nearFactor gap : ℕ} (F : RegulatedFaceFamily d nearFactor gap)
    (x : FreeBinaryShift d) (R : Box d) (phase : Offset R) (reach margin : ℕ) (target : Site d) :=
  Σ label : IncomingInterfaceLabel F x R phase reach margin target,
    ↥(localWitnessBoxes F x R phase reach label.1.val.lower)

def incomingRunTransferLoadBound (d A : ℕ) : ℕ :=
  incomingInterfaceLoadBound d A * actualCoarseChartBound d (4 + A)

/-- The additional directed transfer endpoint is selected from the same
real source-owner chart. Its count is derived from actual packing. -/
theorem incomingRunTransferLabel_card_le {d nearFactor gap : ℕ}
    (F : RegulatedFaceFamily d nearFactor gap) (x : FreeBinaryShift d)
    (R : Box d) (phase : Offset R) (reach margin A : ℕ) (target : Site d)
    (hscale : ∀ i, (R i : ℕ) ≤ F.scale) (hreach : reach ≤ A * F.scale) :
    Fintype.card (IncomingRunTransferLabel F x R phase reach margin target) ≤ incomingRunTransferLoadBound d A := by
  rw [Fintype.card_sigma]
  calc
    _ ≤ ∑ _label : IncomingInterfaceLabel F x R phase reach margin target,
        actualCoarseChartBound d (4 + A) := by
      apply Finset.sum_le_sum
      intro label _
      rw [Fintype.card_coe]
      exact F.actualWitnessChart_card_le x R phase reach 4 A
        (ownerProfileOrigins (actualOwnerIndexDomain F x R phase label.1.val.lower)) label.1.val.lower
        (actual_owner_profile_origins_near F x R phase label.1.val.lower hscale) hreach
    _ = Fintype.card (IncomingInterfaceLabel F x R phase reach margin target) *
        actualCoarseChartBound d (4 + A) := by simp
    _ ≤ _ := Nat.mul_le_mul_right _ (incomingInterfaceLabel_card_le F x R phase reach margin A target hscale hreach)

theorem actual_encoded_run_requestChart_card_le
    {d nearFactor gap : ℕ} {κ : Type*} [LinearOrder κ]
    (F : RegulatedFaceFamily d nearFactor gap) (x : FreeBinaryShift d)
    (R : Box d) (phase : Offset R) (reach margin A : ℕ)
    (hscale : ∀ i, (R i : ℕ) ≤ F.scale) (hreach : reach ≤ A * F.scale)
    (requests : Site d → Finset κ)
    (hcanonical : ∀ p, (requests p).Nonempty → (F.boxAt x p).lower = p)
    (encode : ∀ p, ↥(requests p) ↪ IncomingRunTransferLabel F x R phase reach margin p) (center : Site d) :
    (requestChart requests F.scale center).card ≤ actualCoarseChartBound d 1 * incomingRunTransferLoadBound d A := by
  apply actual_owner_requestChart_card_le F x requests _ hcanonical _ center
  intro p
  have hcard := Fintype.card_le_of_injective (encode p) (encode p).injective
  rw [Fintype.card_coe] at hcard
  exact hcard.trans (incomingRunTransferLabel_card_le F x R phase reach margin A p hscale hreach)

theorem global_run_gap_of_face_capacity {slots extent clearance pitch gap : ℕ}
    (hclear : extent ≤ clearance) (hgap : 2 * clearance + slots * pitch ≤ gap) :
    extent + globalRunPrivateExtent slots clearance pitch ≤ gap := by
  unfold globalRunPrivateExtent
  omega

theorem global_colored_positive_run_union
    {nearFactor gap slots extent clearance pitch guard : ℕ}
    {F : RegulatedFaceFamily 4 nearFactor gap} {x : FreeBinaryShift 4} {P : Finset (Box 4)}
    {ι : Type*} [DecidableEq ι] (anchor : ι → Site 4) (color count : ι → ℕ) (K : ℕ)
    (hcount : ∀ r, count r ≤ K)
    (hcolor : ∀ r s, r ≠ s → CoordinateDistLE (14 * F.scale) (anchor r) (anchor s) → color r ≠ color s)
    (carrier : (Σ r : ι, Fin (count r)) → GlobalRunCarrier F x P slots extent clearance pitch guard)
    (hanchor : ∀ r k, (carrier ⟨r, k⟩).negativeOwner.lower = anchor r)
    (hslot : ∀ r k, (carrier ⟨r, k⟩).slot = color r * K + k.val)
    (hfactor : 28 ≤ nearFactor) (hclear : extent ≤ clearance)
    (hgap : extent + globalRunPrivateExtent slots clearance pitch ≤ gap)
    (s : Finset (Σ r : ι, Fin (count r))) :
    FiniteRegionTiling P (s.biUnion (fun u => (carrier u).box.finsetCells)) ∧
      ∀ H, actualCarrierVector F x P (s.biUnion (fun u => (carrier u).box.finsetCells)) H =
        ∑ u ∈ s, actualCarrierVector F x P (carrier u).box.finsetCells H := by
  apply global_positive_run_union carrier hfactor hclear hgap _ s
  intro u v hne hnear
  have hdist : CoordinateDistLE (14 * F.scale) (anchor u.1) (anchor v.1) := by
    simpa only [hanchor] using hnear
  simpa only [hslot] using colored_packet_slots_ne anchor color count (14 * F.scale) K hcount hcolor u v hne hdist

end ContinuousRectangleTilings
