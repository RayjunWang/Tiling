import Theorems.RectangleTilingsRunFragmentStretchBound
import Theorems.RectangleTilingsContractionFreeRunFrames
import Theorems.RectangleTilingsLongHoleExitFrameFloor
import Theorems.RectangleTilingsFaceFragmentBoxes

/-! Read an export inside a chosen projected face window after the
single-hole contraction is stretched back to the physical box. -/

set_option autoImplicit false
set_option maxHeartbeats 3000000
noncomputable section

namespace ContinuousRectangleTilings

theorem DirectedFacePacket.stretch_inside_longRunExit
    {P : Finset (Box 4)} (i : Fin 4) (M : ℕ+) {minimum a K gap : ℕ} (ha : 0 < a)
    (hM : ∀ R ∈ P, ∀ j, (R j : ℕ) ∣ (M : ℕ))
    {B physical : HalfOpenLatticeBox 3}
    (C : SingleHoleContraction (M : ℕ) minimum B physical)
    {cap : HalfOpenLatticeBox 3}
    {W : OrientedFatFaceFrame (fun b : Bool => if b then cap else C.base) (a * (M : ℕ)) false true}
    {q : RectangleChargeRing (deleteAxisPalette P i)}
    (T : DirectedFacePacket (K := K) (deleteAxisPalette P i) W q gap)
    (hLower : W.frame.lowerCell = false) (exit : Fin 3)
    (hAxis : W.frame.axis = exit) (hLevel : W.frame.level = C.base.upper exit)
    (start : ℤ) (length : ℕ) :
    let inside := C.base.finsetCells ∩ T.region
    let whole := extrudedRegion i start length C.base.finsetCells
    let hole := extrudedRegion i start length C.hole.finsetCells
    let exported := extrudedRegion i start length inside
    Disjoint hole exported → (hole ∪ exported) ⊆ whole →
    FiniteRegionTiling P (whole \ (hole ∪ exported)) →
    ∃ ports : Fin T.count → HalfOpenLatticeBox 4,
      let kept := (Finset.univ : Finset (Fin T.count)).biUnion (fun p => (ports p).finsetCells)
      let physicalCells := extrudedRegion i start length physical.finsetCells
      let boxCells := extrudedRegion i start length B.finsetCells
      (∀ p, (ports p).lower i = start ∧ (ports p).upper i = start + (length : ℤ) ∧
        (ports p).upper (i.succAbove exit) = B.upper exit ∧
        ∀ j ≠ i, (a : ℤ) ≤ (ports p).upper j - (ports p).lower j) ∧
      (∀ p j, (ports p).upper (i.succAbove j) - (ports p).lower (i.succAbove j) ≤
        2 * ((a * (M : ℕ) : ℕ) : ℤ) + (physical.upper j - physical.lower j)) ∧
      (∀ p j, C.stretch j (W.frame.box.lower j) ≤ (ports p).lower (i.succAbove j) ∧
        (ports p).upper (i.succAbove j) ≤ C.stretch j (W.frame.box.upper j)) ∧
      (∀ p j, (W.frame.box.upper j ≤ C.hole.lower j ∨ C.hole.upper j ≤ W.frame.box.lower j) →
        (ports p).upper (i.succAbove j) - (ports p).lower (i.succAbove j) ≤
          2 * ((a * (M : ℕ) : ℕ) : ℤ)) ∧
      (Pairwise fun p q => (ports p).SeparatedBy (ports q) (gap : ℤ)) ∧
      Pairwise (fun p q => Disjoint (ports p).finsetCells (ports q).finsetCells) ∧
      Disjoint physicalCells kept ∧ physicalCells ∪ kept ⊆ boxCells ∧
      FiniteRegionTiling P (boxCells \ (physicalCells ∪ kept)) := by
  classical
  intro inside whole hole exported hDis hSub hFill
  let fragments (j : Fin T.count) := clipBoxAtFace (T.boxes j) W.frame.axis W.frame.level false
  obtain ⟨hFrag, hWidth, hPair, hSep⟩ := T.literalFragments false
  change ((if W.frame.lowerCell then cap else C.base).finsetCells ∩ T.region =
    Finset.univ.biUnion (fun j => (fragments j).finsetCells)) at hFrag
  rw [hLower] at hFrag
  simp only [Bool.false_eq_true, if_false] at hFrag
  let φ := Fin.insertNth (α := fun _ : Fin 4 => ℤ → ℤ) i id C.stretch
  have hMono (j : Fin 4) : StrictMono (φ j) := by
    obtain he | ⟨k, rfl⟩ := Fin.eq_self_or_eq_succAbove i j
    · subst j
      simpa only [φ, Fin.insertNth_apply_same] using (strictMono_id : StrictMono (id : ℤ → ℤ))
    · simpa only [φ, Fin.insertNth_apply_succAbove] using C.increasing k
  have hPhase (j : Fin 4) : AdmissibleChargeMesh (M : ℕ) (φ j) := by
    obtain he | ⟨k, rfl⟩ := Fin.eq_self_or_eq_succAbove i j
    · subst j
      simp only [φ, Fin.insertNth_apply_same, AdmissibleChargeMesh, id_eq, add_sub_cancel_left, Int.ModEq.refl, implies_true]
    · simpa only [φ, Fin.insertNth_apply_succAbove] using C.admissible k
  let ports (j : Fin T.count) := extrudedBox i start length (stretchedLatticeBox C.stretch (fragments j))
  have hPorts : stretchFiniteRegion φ (extrudedRegion i start length (C.base.finsetCells ∩ T.region)) =
      Finset.univ.biUnion (fun j => (ports j).finsetCells) := by
    rw [hFrag, extrudedRegion_biUnion, stretchFiniteRegion_biUnion]
    apply Finset.biUnion_congr rfl
    intro j _
    rw [extrudedRegion_box, stretchFiniteRegion_box _ hMono, stretchedLatticeBox_extrudedBox]
  have hWhole : stretchFiniteRegion φ whole = extrudedRegion i start length B.finsetCells := by
    dsimp only [whole]
    rw [extrudedRegion_box, stretchFiniteRegion_box _ hMono, stretchedLatticeBox_extrudedBox,
      C.ambient_exact, extrudedRegion_box]
  have hHole : stretchFiniteRegion φ hole = extrudedRegion i start length physical.finsetCells := by
    dsimp only [hole]
    rw [extrudedRegion_box, stretchFiniteRegion_box _ hMono, stretchedLatticeBox_extrudedBox,
      C.physical_exact, extrudedRegion_box]
  change stretchFiniteRegion φ exported = _ at hPorts
  have hFragmentWithin (p : Fin T.count) (j : Fin 3) :
      W.frame.box.lower j ≤ (fragments p).lower j ∧
      (fragments p).upper j ≤ W.frame.box.upper j := by
    have hPositive (k : Fin 3) : (fragments p).lower k < (fragments p).upper k :=
      sub_pos.mp ((Int.natCast_pos.mpr ha).trans_le (hWidth p k).1)
    have hs : (fragments p).finsetCells ⊆ W.frame.box.finsetCells := by
      intro u hu
      apply T.inside
      change u ∈ T.region
      have h : u ∈ (Finset.univ : Finset (Fin T.count)).biUnion (fun j => (fragments j).finsetCells) :=
        Finset.mem_biUnion.mpr ⟨p, Finset.mem_univ _, hu⟩
      rw [← hFrag] at h
      exact (Finset.mem_inter.mp h).2
    exact HalfOpenLatticeBox.endpoint_bounds_of_finset_subset hPositive hs j
  refine ⟨ports, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · intro p
    refine ⟨extrudedBox_normal_lower _ _ _ _, extrudedBox_normal_upper _ _ _ _, ?_, ?_⟩
    · have hp : (fragments p).upper exit = C.base.upper exit := by
        simp only [fragments, clipBoxAtFace, Bool.false_eq_true, if_false, hAxis, Function.update_self]
        exact hLevel
      rw [show ports p = extrudedBox i start length (stretchedLatticeBox C.stretch (fragments p)) from rfl,
        extrudedBox_transverse_upper]
      change C.stretch exit ((fragments p).upper exit) = B.upper exit
      rw [hp]
      change (stretchedLatticeBox C.stretch C.base).upper exit = B.upper exit
      rw [C.ambient_exact]
    · intro j hj
      obtain ⟨k, rfl⟩ := Fin.exists_succAbove_eq hj
      have hf := (hWidth p k).1
      have hw : (fragments p).lower k ≤ (fragments p).upper k := (Int.natCast_nonneg a).trans hf |> sub_nonneg.mp
      change (a : ℤ) ≤ (extrudedBox i start length (stretchedLatticeBox C.stretch (fragments p))).upper
        (i.succAbove k) - (extrudedBox i start length (stretchedLatticeBox C.stretch (fragments p))).lower (i.succAbove k)
      rw [extrudedBox_transverse_upper, extrudedBox_transverse_lower]
      exact hf.trans (intervalLength_le_of_strictMono _ (C.increasing k) hw)
  · intro p j
    change (extrudedBox i start length (stretchedLatticeBox C.stretch (fragments p))).upper
        (i.succAbove j) - (extrudedBox i start length (stretchedLatticeBox C.stretch (fragments p))).lower
        (i.succAbove j) ≤ _
    rw [extrudedBox_transverse_upper, extrudedBox_transverse_lower]
    have hh := C.stretched_width_le_original j ((fragments p).lower j) ((fragments p).upper j)
    have hw : (fragments p).upper j - (fragments p).lower j ≤ 2 * ((a * (M : ℕ) : ℕ) : ℤ) :=
      (hWidth p j).2.1
    change C.stretch j ((fragments p).upper j) - C.stretch j ((fragments p).lower j) ≤ _
    omega
  · intro p j
    obtain ⟨hlo, hhi⟩ := hFragmentWithin p j
    change _ ≤ (extrudedBox i start length (stretchedLatticeBox C.stretch (fragments p))).lower
      (i.succAbove j) ∧ (extrudedBox i start length (stretchedLatticeBox C.stretch (fragments p))).upper
      (i.succAbove j) ≤ _
    rw [extrudedBox_transverse_lower, extrudedBox_transverse_upper]
    exact ⟨(C.increasing j).monotone hlo, (C.increasing j).monotone hhi⟩
  · intro p j hAway
    obtain ⟨hL, hU⟩ := hFragmentWithin p j
    have hOrd : (fragments p).lower j ≤ (fragments p).upper j :=
      sub_nonneg.mp ((Int.natCast_nonneg a).trans (hWidth p j).1)
    have hFixed := C.stretch_width_eq_of_outside j _ _ hOrd
      (hAway.imp (hU.trans) (fun h => h.trans hL))
    change (extrudedBox i start length (stretchedLatticeBox C.stretch (fragments p))).upper
        (i.succAbove j) - (extrudedBox i start length (stretchedLatticeBox C.stretch (fragments p))).lower
        (i.succAbove j) ≤ _
    rw [extrudedBox_transverse_upper, extrudedBox_transverse_lower]
    change C.stretch j ((fragments p).upper j) - C.stretch j ((fragments p).lower j) ≤ _
    rw [hFixed]
    exact (hWidth p j).2.1
  · intro p q hpq
    exact ((hSep hpq).stretchedLatticeBox (Int.natCast_nonneg gap) C.stretch C.increasing).extrudedBox
      i start start length length
  · intro p r hpq
    have h := stretchFiniteRegion_disjoint C.increasing (hPair hpq)
    rw [stretchFiniteRegion_box _ C.increasing, stretchFiniteRegion_box _ C.increasing] at h
    rw [show (ports p).finsetCells = _ from (extrudedRegion_box _ _ _ _).symm,
      show (ports r).finsetCells = _ from (extrudedRegion_box _ _ _ _).symm]
    exact extrudedRegion_disjoint _ _ _ h
  · rw [← hHole, ← hPorts]
    exact stretchFiniteRegion_disjoint hMono hDis
  · rw [← hHole, ← hPorts, ← stretchFiniteRegion_union, ← hWhole]
    exact stretchFiniteRegion_mono φ hSub
  · have h := hFill.stretchFiniteRegion (M : ℕ) hM φ hMono hPhase
    rw [stretchFiniteRegion_sdiff φ hMono, stretchFiniteRegion_union, hWhole, hHole, hPorts] at h
    exact h

end ContinuousRectangleTilings
