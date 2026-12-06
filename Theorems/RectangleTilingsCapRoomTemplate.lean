import Theorems.RectangleTilingsCapRoomStretch
import Theorems.RectangleTilingsCohortCutGeometry
import Theorems.RectangleTilingsCohortStretchCover
import Theorems.RectangleTilingsRunFragmentStretchBound

/-! Make a bounded template of the marked room with enough slack for the real shoulders. -/

set_option autoImplicit false
set_option maxHeartbeats 6500000
noncomputable section

namespace ContinuousRectangleTilings

def capRoomTemplateSpan (M keep N expansion : ℕ) : ℕ :=
  M + (N + 2) * (keep + M) + keep + expansion

def capRoomTemplateWidth (M keep N expansion : ℕ) : ℕ :=
  let span := capRoomTemplateSpan M keep N expansion
  endpointAvoidanceWidth N 1 span + 2 * span

theorem exists_capRoomTemplate (M : ℕ+) (keep N expansion : ℕ) (hKeep : 0 < keep)
    (levels : Fin 3 → Finset ℤ) (hCount : ∀ j, (levels j).card ≤ N) (room : HalfOpenLatticeBox 3)
    (hRoom : ∀ j, (capRoomTemplateWidth (M : ℕ) keep N expansion : ℤ) ≤ room.upper j - room.lower j) :
    ∃ low high : Site 3, ∃ C : ∀ j, FiniteCutCompression (insert (low j) (insert (high j) (levels j))) M keep,
    let selected : HalfOpenLatticeBox 3 := ⟨low, high⟩
    let comp := compressCutBox C selected
    selected.IsNestedIn room ∧
    (∀ j, (keep : ℤ) ≤ comp.upper j - comp.lower j) ∧
    (∀ j z, z ∈ levels j → (C j).compressed z ≤ comp.lower j ∨ comp.upper j ≤ (C j).compressed z) ∧
    (∀ j, (C j).stretch (comp.lower j) = low j ∧ (C j).stretch (comp.upper j) = high j) ∧
    (∀ j, (expansion : ℤ) ≤ high j - low j - (comp.upper j - comp.lower j)) := by
  let span := capRoomTemplateSpan (M : ℕ) keep N expansion
  have get (j : Fin 3) := exists_capRoom_cutFreeInterval (levels j) N span (hCount j)
    (room.lower j) (room.upper j) (hRoom j)
  choose low high hL hH hSpan hFree using get
  let L (j : Fin 3) := insert (low j) (insert (high j) (levels j))
  let C (j : Fin 3) := Classical.choice (exists_finiteCutCompression (L j) M keep hKeep)
  let selected : HalfOpenLatticeBox 3 := ⟨low, high⟩
  let comp := compressCutBox C selected
  have hLo (j : Fin 3) : low j ∈ L j := Finset.mem_insert_self _ _
  have hHi (j : Fin 3) : high j ∈ L j := Finset.mem_insert_of_mem (Finset.mem_insert_self _ _)
  have hSize (j : Fin 3) : (L j).card ≤ N + 2 := by
    have h := (Finset.card_insert_le (a := low j) (s := insert (high j) (levels j)))
    have h' := (Finset.card_insert_le (a := high j) (s := levels j))
    have hc := hCount j
    change (L j).card ≤ _ at h
    omega
  have hS : (keep : ℤ) + (expansion : ℤ) + ((M : ℕ) : ℤ) + (N + 2 : ℤ) * ((keep : ℤ) + (M : ℤ)) = span := by
    dsimp only [span, capRoomTemplateSpan]
    push_cast
    ring
  have hWide (j : Fin 3) : (keep : ℤ) ≤ high j - low j := by
    have hs := hSpan j
    have hNat : keep ≤ span := by dsimp only [span, capRoomTemplateSpan]; omega
    have h := Int.ofNat_le.mpr hNat
    omega
  have hOrd (j : Fin 3) : low j ≤ high j := by
    have h := hWide j
    have hN := Int.natCast_nonneg keep
    omega
  refine ⟨low, high, C, (fun j => ⟨hL j, hOrd j, hH j⟩), ?_, ?_, ?_, ?_⟩
  · intro j
    exact (le_min le_rfl (hWide j)).trans ((C j).distances _ (hLo j) _ (hHi j)
      (by have h := hWide j; have hn := Int.natCast_nonneg keep; omega)).1
  · intro j z hz
    have hzL : z ∈ L j := Finset.mem_insert_of_mem (Finset.mem_insert_of_mem hz)
    rcases hFree j z hz with hl | hu
    · exact Or.inl (((C j).compressed_le_iff hzL (hLo j)).mpr hl.le)
    · exact Or.inr (((C j).compressed_le_iff (hHi j) hzL).mpr hu.le)
  · intro j
    exact ⟨(C j).recovers _ (hLo j), (C j).recovers _ (hHi j)⟩
  · intro j
    have hB : (L j).card * ((keep : ℤ) + (M : ℤ)) ≤ (N + 2 : ℤ) * ((keep : ℤ) + (M : ℤ)) :=
      mul_le_mul_of_nonneg_right (by exact_mod_cast hSize j) (by positivity)
    have hl := ((C j).bounded _ (hLo j)).1
    have hu := ((C j).bounded _ (hHi j)).2
    have hs := hSpan j
    change (expansion : ℤ) ≤ high j - low j - ((C j).compressed (high j) - (C j).compressed (low j))
    omega

theorem AuxiliaryBasePrimitiveCover.exists_capRoomStretch {M width limit : ℕ} {U : Finset (Site 3)}
    (A : AuxiliaryBasePrimitiveCover M width limit U) (hWidth : 0 < width)
    (hFat : ∀ p j, (width : ℤ) ≤ (A.box p).upper j - (A.box p).lower j)
    (g : Fin 3 → ℤ → ℤ) (hg : ∀ j, StrictMono (g j)) (hM : ∀ j u, g j u ≡ u [ZMOD (M : ℤ)]) :
    ∃ D : AuxiliaryBasePrimitiveCover M width limit (stretchRegion g U), D.count = A.count ∧
      ∀ p j, (width : ℤ) ≤ (D.box p).upper j - (D.box p).lower j := by
  let B (p : Fin A.count) := stretchedLatticeBox g (A.box p)
  have hPos (p : Fin A.count) (j : Fin 3) : (A.box p).lower j < (A.box p).upper j :=
    lt_of_sub_pos ((Int.ofNat_lt.mpr hWidth).trans_le (hFat p j))
  have hFat' (p : Fin A.count) (j : Fin 3) : (width : ℤ) ≤ (B p).upper j - (B p).lower j :=
    (hFat p j).trans (intervalLength_le_of_strictMono _ (hg j) (hPos p j).le)
  have hPrim (p : Fin A.count) : AuxiliaryPeriodicPrimitive M width (B p) (A.normal p) := by
    let j := A.normal p
    refine ⟨hg j (hPos p j), ?_, fun j _ => hFat' p j⟩
    have h := (hM j ((A.box p).upper j)).sub (hM j ((A.box p).lower j))
    exact Int.modEq_zero_iff_dvd.mp (h.trans (Int.modEq_zero_iff_dvd.mpr (A.geometry p).supportPeriod))
  have hDisjoint : Pairwise fun p q => Disjoint (B p).finsetCells (B q).finsetCells := by
    intro p q hpq
    change Disjoint (stretchedLatticeBox g (A.box p)).finsetCells (stretchedLatticeBox g (A.box q)).finsetCells
    rw [← stretchRegion_box g hg, ← stretchRegion_box g hg]
    exact wireGridLiftCells_disjoint g hg (A.disjoint hpq)
  have hCover : Finset.univ.biUnion (fun p => (B p).finsetCells) = stretchRegion g U := by
    calc
      _ = Finset.univ.biUnion (fun p => stretchRegion g (A.box p).finsetCells) :=
        Finset.biUnion_congr rfl fun p _ => (stretchRegion_box g hg (A.box p)).symm
      _ = stretchRegion g (Finset.univ.biUnion fun p => (A.box p).finsetCells) :=
        (stretchRegion_biUnion g _ _).symm
      _ = _ := congrArg (stretchRegion g) A.cover
  exact ⟨⟨A.count, A.count_le, B, A.normal, hPrim, hDisjoint, hCover⟩, rfl, hFat'⟩

end ContinuousRectangleTilings
