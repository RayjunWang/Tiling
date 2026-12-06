import Theorems.RectangleTilingsUpperCapArrayCollars
import Theorems.RectangleTilingsCountedCapRoom
import Theorems.RectangleTilingsActualHoldingRoomReadback

/-! Choose the real cap array and compile the exact auxiliary core after
its enlarged positive collars have been included in the marked chart. -/

set_option autoImplicit false
set_option maxHeartbeats 14000000
noncomputable section

namespace ContinuousRectangleTilings

open ProjectedArray StationaryColumnCollar
open scoped Classical

theorem TwoAxisCondition.exists_countedCollaredCapCore_four {P : Finset (Box 4)}
    (hP : TwoAxisCondition P) (M : ℕ+) (hM : ∀ V ∈ P, ∀ j, (V j : ℕ) ∣ (M : ℕ))
    (movie : Fin 4) (radius : ℤ) (hRadius : 0 ≤ radius) (pad width : ℕ) (hWidth : 0 < width) :
    ∃ minimum : ℕ, 0 < minimum ∧
    ∀ scale ≥ minimum, Nat.ModEq (M : ℕ) scale 1 →
    ∀ oldCount chartCount : ℕ, ∃ K fat limit : ℕ, 0 < fat ∧
    ∀ arrayGap : ℕ, ∀ W ≥ minimum, pad ≤ W → (M : ℕ) ∣ W → ∀ space : ℤ, 0 ≤ space → space + 2 * radius + (M : ℤ) < (W : ℤ) →
    ∃ roomFloor : ℕ,
    ∀ {ι : Type} (base : HalfOpenLatticeBox 3) (I : Finset ι) (E : ι → HalfOpenLatticeBox 3),
    let V := base.finsetCells \ I.biUnion fun p => (E p).finsetCells
    I.card ≤ oldCount → (∀ p ∈ I, (E p).IsNestedIn base) →
    ((I : Set ι).PairwiseDisjoint fun p => (E p).finsetCells) →
    finiteRegionCharge (ContinuousRectangleTilings.deleteAxisPalette P movie) V = 0 →
    ∀ (chart : ExteriorFatChart fat V) (mark : Fin chart.count) (room : HalfOpenLatticeBox 3) (start : ℤ) (height : ℕ),
    chart.count ≤ chartCount → room.IsNestedIn (chart.cell mark) →
    (∀ j, (roomFloor : ℤ) ≤ room.upper j - room.lower j) → minimum ≤ height →
    ∃ U : ArrayBoundary P movie scale,
    let box (p : ArrayCarrier P) := arrayFootprint movie (U.atom p) scale
    let outer (p : ArrayCarrier P) := ambientColumnCollar room (box p) W
    let core := V \ U.carriers.biUnion (fun p => (outer p).finsetCells)
    U.carriers.card ≤ K ∧ (∀ p ∈ U.carriers, U.height p = height) ∧
    (∀ p ∈ U.carriers, (box p).IsNestedIn (outer p) ∧ (outer p).IsNestedIn room) ∧
    (∀ p ∈ U.carriers, ∀ j, room.lower j + (arrayGap : ℤ) ≤ (box p).lower j ∧
      (box p).upper j + (arrayGap : ℤ) ≤ room.upper j) ∧
    ((U.carriers : Set (ArrayCarrier P)).Pairwise fun p q => (box p).SeparatedBy (box q) (arrayGap : ℤ)) ∧
    ((U.carriers : Set (ArrayCarrier P)).PairwiseDisjoint fun p => (outer p).finsetCells) ∧
    (∀ p ∈ U.carriers, ∀ j, (pad : ℤ) ≤ (outer p).upper j - (outer p).lower j) ∧
    (∀ p ∈ U.carriers, ∀ Q : HalfOpenLatticeBox 3, Q.SeparatedBy (outer p) 0 → Q.SeparatedBy (box p) space) ∧
    (∃ S : ∀ p : ↥U.carriers, CapCollarPrimitives P M movie start height radius space (outer p.val) (box p.val),
      ∀ p q, let j := (S p).normal q
        (pad : ℤ) ≤ ((S p).box q).upper j - ((S p).box q).lower j ∧
        room.lower j + (pad : ℤ) ≤ ((S p).box q).lower j ∧ ((S p).box q).upper j + (pad : ℤ) ≤ room.upper j) ∧
    ∃ H : AuxiliaryBasePrimitiveCover M width limit core,
      0 < H.count ∧ ∀ p j, (width : ℤ) ≤ (H.box p).upper j - (H.box p).lower j := by
  obtain ⟨collarMin, hCollarMin, collar⟩ := hP.exists_upperCapArrayCollars_four M hM movie radius hRadius pad
  obtain ⟨compilerMin, _, compile⟩ := hP.exists_countedCapRoom_four M hM movie width hWidth
  refine ⟨max (M : ℕ) (max collarMin compilerMin), M.pos.trans_le (le_max_left _ _), ?_⟩
  intro scale hScale hPhase oldCount chartCount
  have hScaleN := (le_max_right (M : ℕ) (max collarMin compilerMin)).trans hScale
  obtain ⟨K, fat, limit, hFat, compile⟩ :=
    compile scale ((le_max_right _ _).trans hScaleN) hPhase oldCount chartCount
  refine ⟨K, fat, limit, hFat, ?_⟩
  intro arrayGap W hW hPad hPeriod space hSpace hWide
  let gap := max arrayGap pad
  have hWN := (le_max_right (M : ℕ) (max collarMin compilerMin)).trans hW
  obtain ⟨roomFloor, compile⟩ := compile gap W ((le_max_left _ _).trans hW) hPeriod
  refine ⟨roomFloor, ?_⟩
  intro ι base I E V hOld hOldNest hOldApart hZero chart mark room start height hCount hRoom hRoomWidth hHeight
  obtain ⟨k, hk, atom, hAtomHeight, hInset, hPair, H, hHCount, hH⟩ := compile base I E hOld hOldNest hOldApart hZero
    chart mark room height hCount hRoom hRoomWidth
  have hAtomDis : ((Finset.univ : Finset (Fin k)) : Set (Fin k)).PairwiseDisjoint
      (fun p => (arrayFootprint movie (atom p) scale).finsetCells) :=
    fun _ _ _ _ hn => (hPair hn).disjoint_finsetCells (Int.natCast_nonneg (2 * W + gap))
  obtain ⟨U, hUCount, hTo, _, _, hFrom⟩ := ArrayBoundary.exists_of_placed Finset.univ atom
    (hCollarMin.trans_le ((le_max_left _ _).trans hScaleN)) hAtomDis
  have hK : U.carriers.card ≤ K := by simpa using hUCount.trans_le (show (Finset.univ : Finset (Fin k)).card ≤ K by simpa)
  let box (p : ArrayCarrier P) := arrayFootprint movie (U.atom p) scale
  let outer (p : ArrayCarrier P) := ambientColumnCollar room (box p) W
  have hUInset (p : ArrayCarrier P) (hp : p ∈ U.carriers) (j : Fin 3) :
      room.lower j + ((W + gap + 1 : ℕ) : ℤ) ≤ (box p).lower j ∧ (box p).upper j + ((W + gap + 1 : ℕ) : ℤ) ≤ room.upper j := by
    obtain ⟨q, _, he⟩ := hFrom p hp
    simpa only [box, he] using hInset q j
  have hUPair : (U.carriers : Set (ArrayCarrier P)).Pairwise fun p q => (box p).SeparatedBy (box q) ((2 * W + gap : ℕ) : ℤ) := by
    intro p hp q hq hn
    obtain ⟨r, _, hr⟩ := hFrom p hp
    obtain ⟨s, _, hs⟩ := hFrom q hq
    have hrs : r ≠ s := by
      intro e
      subst s
      have hSame := hr.trans hs.symm
      exact hn (Prod.ext (congrArg Atom.tile hSame) (congrArg Atom.anchor hSame))
    simpa only [box, hr, hs] using hPair hrs
  have hTileHeight (p : ArrayCarrier P) (hp : p ∈ U.carriers) : U.height p = height := by
    obtain ⟨q, _, he⟩ := hFrom p hp
    exact (congrArg Atom.height he).trans (hAtomHeight q)
  let inset := W + max arrayGap pad
  have hWcast : 0 < (W : ℤ) := Int.natCast_pos.mpr (M.pos.trans_le ((le_max_left _ _).trans hW))
  have hInset' (p : ArrayCarrier P) (hp : p ∈ U.carriers) (j : Fin 3) :
      room.lower j + (inset : ℤ) ≤ (box p).lower j ∧
      (box p).upper j + (inset : ℤ) ≤ room.upper j := by
    have hm := hUInset p hp j
    dsimp only [inset, gap] at hm ⊢
    push_cast at hm ⊢
    exact ⟨by omega, by omega⟩
  have hExact (p : ArrayCarrier P) (hp : p ∈ U.carriers) (j : Fin 3) :
      (outer p).lower j = (box p).lower j - (W : ℤ) ∧ (outer p).upper j = (box p).upper j + (W : ℤ) := by
    have hh := hInset' p hp j
    have hh' : (W : ℤ) ≤ inset := Int.ofNat_le.mpr (Nat.le_add_right _ _)
    have hl : (box p).lower j ≠ room.lower j := by omega
    have hu : (box p).upper j ≠ room.upper j := by omega
    simp [outer, ambientColumnCollar, hl, hu]
  have hOuterBudget := collar room scale height W arrayGap arrayGap start space U ((le_max_left _ _).trans hScaleN)
    ((le_max_left _ _).trans hWN) ((le_max_left _ _).trans ((le_max_right (M : ℕ) _).trans hHeight))
    hPad hPeriod hSpace hWide hInset'
    (fun p hp q hq hn => (hUPair hp hq hn).lower_gap (Int.ofNat_le.mpr (by
      have h := le_max_left arrayGap pad
      dsimp only [gap]
      omega)))
  obtain ⟨hNest, hSep, _, hCollars, _⟩ := hOuterBudget
  have hBoxWidth (p : ArrayCarrier P) (j : Fin 3) :
      (scale : ℤ) ≤ (box p).upper j - (box p).lower j ∧ (box p).upper j - (box p).lower j ≤ ((scale * (M : ℕ) : ℕ) : ℤ) := by
    have hs := (deleteAxisBox movie (U.atom p).tile.val j).pos
    have ht : (deleteAxisBox movie (U.atom p).tile.val j : ℕ) ≤ (M : ℕ) :=
      Nat.le_of_dvd M.pos (hM _ (U.atom p).tile.property (movie.succAbove j))
    change (scale : ℤ) ≤ (arrayFootprint movie (U.atom p) scale).upper j -
      (arrayFootprint movie (U.atom p) scale).lower j ∧ _ ≤ ((scale * (M : ℕ) : ℕ) : ℤ)
    rw [arrayFootprint_width]
    exact ⟨Int.ofNat_le.mpr (Nat.le_mul_of_pos_right _ hs), Int.ofNat_le.mpr (Nat.mul_le_mul_left _ ht)⟩
  have hRead : (Finset.univ.biUnion (fun i => (ambientColumnCollar room (arrayFootprint movie (atom i) scale) W).finsetCells)) =
      U.carriers.biUnion (fun p => (outer p).finsetCells) := by
    ext u
    constructor
    · intro hu
      obtain ⟨i, _, hi⟩ := Finset.mem_biUnion.mp hu
      obtain ⟨hp, he⟩ := hTo i (Finset.mem_univ _)
      exact Finset.mem_biUnion.mpr ⟨_, hp, by simpa only [outer, box, he] using hi⟩
    · intro hu
      obtain ⟨p, hp, hu⟩ := Finset.mem_biUnion.mp hu
      obtain ⟨i, _, he⟩ := hFrom p hp
      exact Finset.mem_biUnion.mpr ⟨i, Finset.mem_univ _, by simpa only [outer, box, he] using hu⟩
  have hShell := congrArg (V \ ·) hRead
  refine ⟨U, hK, hTileHeight, hNest, ?_, ?_, ?_, ?_, ?_, hCollars, H.castRegion hShell, hHCount, hH⟩
  · intro p hp j
    change room.lower j + (arrayGap : ℤ) ≤ (box p).lower j ∧
      (box p).upper j + (arrayGap : ℤ) ≤ room.upper j
    have hh := hUInset p hp j
    have hg : (arrayGap : ℤ) ≤ ((W + gap + 1 : ℕ) : ℤ) := Int.ofNat_le.mpr (by have h := le_max_left arrayGap pad; dsimp only [gap]; omega)
    exact ⟨by omega, by omega⟩
  · exact fun _ hp _ hq hn => (hUPair hp hq hn).lower_gap (Int.ofNat_le.mpr (by have h := le_max_left arrayGap pad; dsimp only [gap]; omega))
  · exact fun _ hp _ hq hn => (hSep hp hq hn).disjoint_finsetCells (Int.natCast_nonneg _)
  · intro p hp j
    change (pad : ℤ) ≤ (outer p).upper j - (outer p).lower j
    obtain ⟨hl, hu⟩ := hExact p hp j
    have h := (hBoxWidth p j).1
    have hPad : (pad : ℤ) ≤ W := Int.ofNat_le.mpr hPad
    omega
  · intro p hp Q hQ
    change Q.SeparatedBy (outer p) 0 at hQ
    change Q.SeparatedBy (box p) space
    obtain ⟨j, hj⟩ := hQ
    obtain ⟨hl, hu⟩ := hExact p hp j
    refine ⟨j, ?_⟩
    rcases hj with hj | hj
    · exact Or.inl (by omega)
    · exact Or.inr (by omega)

end ContinuousRectangleTilings

