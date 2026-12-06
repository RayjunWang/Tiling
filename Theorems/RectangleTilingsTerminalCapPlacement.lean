import Theorems.RectangleTilingsTerminalCapThree
import Theorems.RectangleTilingsSourceWindowPalette

/-!
# Periodic arenas for the literal top carriers of a terminal cap

First give each physical top footprint its fixed-size macro-grid carrier.
Then round its requested outer margins to ordinary cuts of the room grid.
The last cut can absorb a remainder, so the arenas use only the preceding
cuts. Bounded enlargement preserves the prescribed separation.
-/

set_option autoImplicit false
noncomputable section

namespace ContinuousRectangleTilings

/-- A fixed `3*a*M` carrier whose macro grid contains the literal
footprint's lower anchor. -/
def terminalTopCarrier {d : ℕ} (a M : ℕ) (F : HalfOpenLatticeBox d) : HalfOpenLatticeBox d :=
  ⟨fun i => F.lower i - ((a * M : ℕ) : ℤ),
    fun i => F.lower i + 2 * ((a * M : ℕ) : ℤ)⟩

theorem terminalTopCarrier_spec {d : ℕ} (a M : ℕ) (F : HalfOpenLatticeBox d)
    (hF : ∀ i, 0 ≤ F.upper i - F.lower i ∧ F.upper i - F.lower i ≤ ((a * M : ℕ) : ℤ)) :
    let C := terminalTopCarrier a M F
    F.IsNestedIn C ∧
      (∀ i, C.upper i - C.lower i = 3 * ((a * M : ℕ) : ℤ)) ∧
      (∀ i, F.lower i - C.lower i = ((a * M : ℕ) : ℤ) ∧
        ((a * M : ℕ) : ℤ) ≤ C.upper i - F.upper i ∧ C.upper i - F.upper i ≤ 2 * ((a * M : ℕ) : ℤ)) := by
  dsimp only
  have hnon : (0 : ℤ) ≤ ((a * M : ℕ) : ℤ) := Int.natCast_nonneg _
  refine ⟨?_, ?_, ?_⟩
  · intro i
    have h := hF i
    change F.lower i - ((a * M : ℕ) : ℤ) ≤ F.lower i ∧ F.lower i ≤ F.upper i ∧
      F.upper i ≤ F.lower i + 2 * ((a * M : ℕ) : ℤ)
    exact ⟨by omega, by omega, by omega⟩
  · intro i
    dsimp only [terminalTopCarrier]
    omega
  · intro i
    have h := hF i
    dsimp only [terminalTopCarrier]
    exact ⟨by omega, by omega, by omega⟩

theorem terminalTopCarrier_periodic {d : ℕ} (a M : ℕ) (F : HalfOpenLatticeBox d) (i : Fin d) :
    let C := terminalTopCarrier a M F
    (M : ℤ) ∣ C.upper i - C.lower i := by
  have he : (terminalTopCarrier a M F).upper i - (terminalTopCarrier a M F).lower i =
      3 * ((a * M : ℕ) : ℤ) := by dsimp only [terminalTopCarrier]; omega
  dsimp only
  rw [he, Nat.cast_mul]
  exact dvd_mul_of_dvd_right (dvd_mul_left _ _) _

theorem terminalTopCarrier_macro_phase {d : ℕ} (a M : ℕ) (F : HalfOpenLatticeBox d) (i : Fin d) :
    let C := terminalTopCarrier a M F
    (a : ℤ) ∣ F.lower i - C.lower i ∧ (a : ℤ) ∣ C.upper i - F.lower i := by
  have hl : F.lower i - (terminalTopCarrier a M F).lower i = ((a * M : ℕ) : ℤ) := by
    dsimp only [terminalTopCarrier]
    omega
  have hu : (terminalTopCarrier a M F).upper i - F.lower i = 2 * ((a * M : ℕ) : ℤ) := by
    dsimp only [terminalTopCarrier]
    omega
  dsimp only
  rw [hl, hu, Nat.cast_mul]
  exact ⟨dvd_mul_right _ _, dvd_mul_of_dvd_right (dvd_mul_right _ _) _⟩

def terminalArenaLowerCut (origin lower : ℤ) (mesh padding : ℕ) : ℕ :=
  ((lower - (padding : ℤ) - origin) / (mesh : ℤ)).toNat

def terminalArenaUpperCut (origin upper : ℤ) (mesh padding : ℕ) : ℕ :=
  (roundUpMultiple mesh (upper + (padding : ℤ) - origin) / (mesh : ℤ)).toNat

/-- Two ordinary regular-grid indices bound the expanded interval.
Each outward expansion is at least the padding and strictly below one
grid step plus padding. -/
theorem terminalArena_interval_cuts_spec (origin lower upper : ℤ) (width mesh padding : ℕ)
    (hmesh : 0 < mesh) (horder : lower ≤ upper)
    (hleft : origin + (padding : ℤ) + (mesh : ℤ) ≤ lower)
    (hright : upper + (padding : ℤ) + 2 * (mesh : ℤ) ≤ origin + (width : ℤ)) :
    let lo := terminalArenaLowerCut origin lower mesh padding
    let hi := terminalArenaUpperCut origin upper mesh padding
    let l := regularIntervalCut origin width mesh lo
    let u := regularIntervalCut origin width mesh hi
    lo < width / mesh ∧ hi < width / mesh ∧
      ((padding : ℤ) ≤ lower - l ∧ lower - l < (padding : ℤ) + (mesh : ℤ)) ∧
      ((padding : ℤ) ≤ u - upper ∧ u - upper < (padding : ℤ) + (mesh : ℤ)) := by
  let x := lower - (padding : ℤ) - origin
  let y := upper + (padding : ℤ) - origin
  let left := x / (mesh : ℤ)
  let rounded := roundUpMultiple mesh y
  let right := rounded / (mesh : ℤ)
  let lo := left.toNat
  let hi := right.toNat
  have hm : (0 : ℤ) < mesh := by exact_mod_cast hmesh
  have hx : 0 ≤ x := by dsimp only [x]; omega
  have hxy : x ≤ y := by dsimp only [x, y]; omega
  have hx' := Int.emod_add_mul_ediv x (mesh : ℤ)
  change x % (mesh : ℤ) + (mesh : ℤ) * left = x at hx'
  rw [mul_comm (mesh : ℤ) left] at hx'
  have hxl := Int.emod_nonneg x hm.ne'
  have hxu := Int.emod_lt_of_pos x hm
  have hl : left * (mesh : ℤ) ≤ x ∧ x < left * (mesh : ℤ) + (mesh : ℤ) := by
    constructor <;> omega
  obtain ⟨hDvd, hRightLo, hRightHi⟩ := roundUpMultiple_spec hmesh y
  have hrd : right * (mesh : ℤ) = rounded := Int.ediv_mul_cancel hDvd
  have hr : y ≤ right * (mesh : ℤ) ∧ right * (mesh : ℤ) < y + (mesh : ℤ) := by
    rw [hrd]
    exact ⟨hRightLo, hRightHi⟩
  have hLoCast : (lo : ℤ) = left := Int.toNat_of_nonneg (Int.ediv_nonneg hx hm.le)
  have hHiCast : (hi : ℤ) = right := Int.toNat_of_nonneg (Int.ediv_nonneg
    (hx.trans (hxy.trans hRightLo)) hm.le)
  have hW : y + 2 * (mesh : ℤ) ≤ (width : ℤ) := by dsimp only [y]; omega
  have hlo : lo < width / mesh := by
    have h := (Int.le_ediv_iff_mul_le hm).mpr
      (show (left + 1) * (mesh : ℤ) ≤ (width : ℤ) by rw [add_mul, one_mul]; omega)
    have h' : (lo : ℤ) < ((width / mesh : ℕ) : ℤ) := by
      rw [hLoCast, Int.natCast_ediv]
      omega
    exact_mod_cast h'
  have hhi : hi < width / mesh := by
    have h := (Int.le_ediv_iff_mul_le hm).mpr
      (show (right + 1) * (mesh : ℤ) ≤ (width : ℤ) by rw [add_mul, one_mul]; omega)
    have h' : (hi : ℤ) < ((width / mesh : ℕ) : ℤ) := by
      rw [hHiCast, Int.natCast_ediv]
      omega
    exact_mod_cast h'
  have hOrdLo : regularIntervalCut origin width mesh lo = origin + left * (mesh : ℤ) := by
    rw [regularIntervalCut, if_pos hlo, Nat.cast_mul, hLoCast]
  have hOrdHi : regularIntervalCut origin width mesh hi = origin + right * (mesh : ℤ) := by
    rw [regularIntervalCut, if_pos hhi, Nat.cast_mul, hHiCast]
  change lo < width / mesh ∧ hi < width / mesh ∧
    ((padding : ℤ) ≤ lower - regularIntervalCut origin width mesh lo ∧
      lower - regularIntervalCut origin width mesh lo < (padding : ℤ) + (mesh : ℤ)) ∧
    ((padding : ℤ) ≤ regularIntervalCut origin width mesh hi - upper ∧
      regularIntervalCut origin width mesh hi - upper < (padding : ℤ) + (mesh : ℤ))
  rw [hOrdLo, hOrdHi]
  have hxEq : x = lower - (padding : ℤ) - origin := rfl
  have hyEq : y = upper + (padding : ℤ) - origin := rfl
  exact ⟨hlo, hhi, ⟨by omega, by omega⟩, ⟨by omega, by omega⟩⟩

/-- The actual cap arena on the given room grid. -/
def terminalTopArena {d : ℕ} (room C : HalfOpenLatticeBox d) (mesh padding : ℕ) :
    HalfOpenLatticeBox d :=
  regularBoxEnclosure room mesh
    (fun i => terminalArenaLowerCut (room.lower i) (C.lower i) mesh padding)
    (fun i => terminalArenaUpperCut (room.lower i) (C.upper i) mesh padding)

theorem terminalTopArena_spec {d : ℕ} (room C : HalfOpenLatticeBox d) (mesh padding : ℕ)
    (hmesh : 0 < mesh) (hRoom : ∀ i, (mesh : ℤ) ≤ room.upper i - room.lower i)
    (hC : ∀ i, C.lower i ≤ C.upper i)
    (hbuffer : ∀ i, room.lower i + (padding : ℤ) + (mesh : ℤ) ≤ C.lower i ∧
      C.upper i + (padding : ℤ) + 2 * (mesh : ℤ) ≤ room.upper i) :
    let E := terminalTopArena room C mesh padding
    (∀ i, terminalArenaLowerCut (room.lower i) (C.lower i) mesh padding < regularBoxWidth room i / mesh ∧
      terminalArenaUpperCut (room.lower i) (C.upper i) mesh padding < regularBoxWidth room i / mesh) ∧
    C.IsNestedIn E ∧ E.IsNestedIn room ∧
    (∀ i, (padding : ℤ) ≤ C.lower i - E.lower i ∧
      C.lower i - E.lower i < (padding : ℤ) + (mesh : ℤ) ∧
      (padding : ℤ) ≤ E.upper i - C.upper i ∧
      E.upper i - C.upper i < (padding : ℤ) + (mesh : ℤ)) := by
  let E := terminalTopArena room C mesh padding
  have hc (i : Fin d) := terminalArena_interval_cuts_spec
    (room.lower i) (C.lower i) (C.upper i) (regularBoxWidth room i) mesh padding hmesh (hC i)
    (hbuffer i).1 (by rw [regularBoxWidth_cast room mesh hRoom i]; have h := (hbuffer i).2; omega)
  have hmargin (i : Fin d) : (padding : ℤ) ≤ C.lower i - E.lower i ∧
      C.lower i - E.lower i < (padding : ℤ) + (mesh : ℤ) ∧
      (padding : ℤ) ≤ E.upper i - C.upper i ∧
      E.upper i - C.upper i < (padding : ℤ) + (mesh : ℤ) :=
    ⟨(hc i).2.2.1.1, (hc i).2.2.1.2, (hc i).2.2.2.1, (hc i).2.2.2.2⟩
  have hnest : C.IsNestedIn E := by
    intro i
    obtain ⟨hl, _, hu, _⟩ := hmargin i
    exact ⟨by omega, hC i, by omega⟩
  refine ⟨fun i => ⟨(hc i).1, (hc i).2.1⟩, hnest, ?_, hmargin⟩
  intro i
  obtain ⟨hleft, hright⟩ := hbuffer i
  obtain ⟨_, hl, _, hu⟩ := hmargin i
  obtain ⟨hlo, hmid, hhi⟩ := hnest i
  change room.lower i ≤ E.lower i ∧ E.lower i ≤ E.upper i ∧ E.upper i ≤ room.upper i
  exact ⟨by omega, hlo.trans (hmid.trans hhi), by omega⟩

theorem terminalTopArena_periodic {d : ℕ} (room C : HalfOpenLatticeBox d) (M mesh padding : ℕ)
    (hDiv : M ∣ mesh)
    (hCuts : ∀ i, terminalArenaLowerCut (room.lower i) (C.lower i) mesh padding < regularBoxWidth room i / mesh ∧
      terminalArenaUpperCut (room.lower i) (C.upper i) mesh padding < regularBoxWidth room i / mesh) :
    ∀ i, let E := terminalTopArena room C mesh padding
      ((M : ℤ) ∣ E.lower i - room.lower i) ∧
      ((M : ℤ) ∣ E.upper i - room.lower i) ∧ (M : ℤ) ∣ E.upper i - E.lower i := by
  intro i
  let E := terminalTopArena room C mesh padding
  let lo := terminalArenaLowerCut (room.lower i) (C.lower i) mesh padding
  let hi := terminalArenaUpperCut (room.lower i) (C.upper i) mesh padding
  have ordinary (n : ℕ) (hn : n < regularBoxWidth room i / mesh) :
      (M : ℤ) ∣ regularIntervalCut (room.lower i) (regularBoxWidth room i) mesh n - room.lower i := by
    rw [regularIntervalCut, if_pos hn, add_sub_cancel_left]
    exact_mod_cast dvd_mul_of_dvd_right hDiv n
  have hlo : (M : ℤ) ∣ E.lower i - room.lower i := ordinary lo (hCuts i).1
  have hhi : (M : ℤ) ∣ E.upper i - room.lower i := ordinary hi (hCuts i).2
  have he : E.upper i - E.lower i = (E.upper i - room.lower i) - (E.lower i - room.lower i) := by omega
  exact ⟨hlo, hhi, by rw [he]; exact dvd_sub hhi hlo⟩

/-- The bounded outward rounding preserves a positive clearance when
the original carrier separation includes both expansion allowances. -/
theorem terminalTopArenas_clear {d : ℕ} (room A B : HalfOpenLatticeBox d)
    (mesh padding : ℕ) (gap : ℤ)
    (hA : ∀ i,
      A.lower i - (terminalTopArena room A mesh padding).lower i < (padding : ℤ) + (mesh : ℤ) ∧
      (terminalTopArena room A mesh padding).upper i - A.upper i < (padding : ℤ) + (mesh : ℤ))
    (hB : ∀ i,
      B.lower i - (terminalTopArena room B mesh padding).lower i < (padding : ℤ) + (mesh : ℤ) ∧
      (terminalTopArena room B mesh padding).upper i - B.upper i < (padding : ℤ) + (mesh : ℤ))
    (h : sourceWindowsClear (gap + 2 * ((padding : ℤ) + (mesh : ℤ))) A B) :
    sourceWindowsClear gap (terminalTopArena room A mesh padding) (terminalTopArena room B mesh padding) := by
  obtain ⟨i, hi⟩ := h
  have hAl := (hA i).1
  have hAu := (hA i).2
  have hBl := (hB i).1
  have hBu := (hB i).2
  refine ⟨i, ?_⟩
  rcases hi with hi | hi
  · exact Or.inl (by omega)
  · exact Or.inr (by omega)

theorem sourceWindowsClear.disjoint_finsetCells {d : ℕ} {A B : HalfOpenLatticeBox d}
    {gap : ℤ} (h : sourceWindowsClear gap A B) (hGap : 0 ≤ gap) :
    Disjoint A.finsetCells B.finsetCells := by
  obtain ⟨i, hi⟩ := h
  apply Finset.disjoint_left.mpr
  intro x hA hB
  have ha := (A.mem_finsetCells_iff x).mp hA i
  have hb := (B.mem_finsetCells_iff x).mp hB i
  rcases hi with hi | hi <;> omega

private theorem terminalTopCarrier_room_buffer {d : ℕ} (room F : HalfOpenLatticeBox d)
    (a M mesh padding : ℕ)
    (hF : ∀ i, 0 ≤ F.upper i - F.lower i ∧ F.upper i - F.lower i ≤ ((a * M : ℕ) : ℤ))
    (hPhysical : ∀ i,
      room.lower i + (padding : ℤ) + (mesh : ℤ) + ((a * M : ℕ) : ℤ) ≤ F.lower i ∧
      F.upper i + (padding : ℤ) + 2 * (mesh : ℤ) + 2 * ((a * M : ℕ) : ℤ) ≤ room.upper i) :
    ∀ i, room.lower i + (padding : ℤ) + (mesh : ℤ) ≤ (terminalTopCarrier a M F).lower i ∧
      (terminalTopCarrier a M F).upper i + (padding : ℤ) + 2 * (mesh : ℤ) ≤ room.upper i := by
  intro i
  obtain ⟨hL, _hU, hU'⟩ := (terminalTopCarrier_spec a M F hF).2.2 i
  have h := hPhysical i
  exact ⟨by omega, by omega⟩

/-- The protected top arena is chosen from the actual footprint. This
keeps all of the footprint and provides explicit uniform outer margins. -/
theorem terminalTopPortArena_spec {d : ℕ} (room F : HalfOpenLatticeBox d)
    (a M mesh padding : ℕ) (hmesh : 0 < mesh) (hDiv : M ∣ mesh)
    (hRoom : ∀ i, (mesh : ℤ) ≤ room.upper i - room.lower i)
    (hF : ∀ i, 0 ≤ F.upper i - F.lower i ∧ F.upper i - F.lower i ≤ ((a * M : ℕ) : ℤ))
    (hPhysical : ∀ i,
      room.lower i + (padding : ℤ) + (mesh : ℤ) + ((a * M : ℕ) : ℤ) ≤ F.lower i ∧
      F.upper i + (padding : ℤ) + 2 * (mesh : ℤ) + 2 * ((a * M : ℕ) : ℤ) ≤ room.upper i) :
    let C := terminalTopCarrier a M F
    let E := terminalTopArena room C mesh padding
    F.IsNestedIn C ∧ C.IsNestedIn E ∧ E.IsNestedIn room ∧
    (∀ i, terminalArenaLowerCut (room.lower i) (C.lower i) mesh padding < regularBoxWidth room i / mesh ∧
      terminalArenaUpperCut (room.lower i) (C.upper i) mesh padding < regularBoxWidth room i / mesh) ∧
    (∀ i, (M : ℤ) ∣ C.upper i - C.lower i) ∧
    (∀ i, (M : ℤ) ∣ E.upper i - E.lower i) ∧
    ∀ i, ((a * M : ℕ) : ℤ) + (padding : ℤ) ≤ F.lower i - E.lower i ∧
      F.lower i - E.lower i < ((a * M : ℕ) : ℤ) + (padding : ℤ) + (mesh : ℤ) ∧
      ((a * M : ℕ) : ℤ) + (padding : ℤ) ≤ E.upper i - F.upper i ∧
      E.upper i - F.upper i < 2 * ((a * M : ℕ) : ℤ) + (padding : ℤ) + (mesh : ℤ) := by
  let C := terminalTopCarrier a M F
  let E := terminalTopArena room C mesh padding
  have hcarrier := terminalTopCarrier_spec a M F hF
  have hC (i : Fin d) : C.lower i ≤ C.upper i := by
    obtain ⟨hl, hm, hu⟩ := hcarrier.1 i
    exact hl.trans (hm.trans hu)
  obtain ⟨hcuts, hNest, hInside, hmargin⟩ :=
    terminalTopArena_spec room C mesh padding hmesh hRoom hC
      (terminalTopCarrier_room_buffer room F a M mesh padding hF hPhysical)
  refine ⟨hcarrier.1, hNest, hInside, hcuts, terminalTopCarrier_periodic a M F, ?_, ?_⟩
  · intro i
    exact (terminalTopArena_periodic room C M mesh padding hDiv hcuts i).2.2
  · intro i
    have hm := hcarrier.2.2 i
    have he := hmargin i
    change F.lower i - C.lower i = ((a * M : ℕ) : ℤ) ∧
      ((a * M : ℕ) : ℤ) ≤ C.upper i - F.upper i ∧
      C.upper i - F.upper i ≤ 2 * ((a * M : ℕ) : ℤ) at hm
    change (padding : ℤ) ≤ C.lower i - E.lower i ∧
      C.lower i - E.lower i < (padding : ℤ) + (mesh : ℤ) ∧
      (padding : ℤ) ≤ E.upper i - C.upper i ∧
      E.upper i - C.upper i < (padding : ℤ) + (mesh : ℤ) at he
    change ((a * M : ℕ) : ℤ) + (padding : ℤ) ≤ F.lower i - E.lower i ∧
      F.lower i - E.lower i < ((a * M : ℕ) : ℤ) + (padding : ℤ) + (mesh : ℤ) ∧
      ((a * M : ℕ) : ℤ) + (padding : ℤ) ≤ E.upper i - F.upper i ∧
      E.upper i - F.upper i < 2 * ((a * M : ℕ) : ℤ) + (padding : ℤ) + (mesh : ℤ)
    refine ⟨?_, ?_, ?_, ?_⟩ <;> omega

/-- A uniform clearance on the physical footprints suffices for all
periodic arenas at once, independent of the number of ports. -/
theorem terminalTopPortArenas_pairwiseClear {d : ℕ} {ι : Type*}
    (ports : Finset ι) (room : HalfOpenLatticeBox d) (F : ι → HalfOpenLatticeBox d)
    (a M mesh padding : ℕ) (gap : ℤ) (hmesh : 0 < mesh) (hDiv : M ∣ mesh)
    (hRoom : ∀ i, (mesh : ℤ) ≤ room.upper i - room.lower i)
    (hF : ∀ p ∈ ports, ∀ i, 0 ≤ (F p).upper i - (F p).lower i ∧
      (F p).upper i - (F p).lower i ≤ ((a * M : ℕ) : ℤ))
    (hPhysical : ∀ p ∈ ports, ∀ i,
      room.lower i + (padding : ℤ) + (mesh : ℤ) + ((a * M : ℕ) : ℤ) ≤ (F p).lower i ∧
      (F p).upper i + (padding : ℤ) + 2 * (mesh : ℤ) + 2 * ((a * M : ℕ) : ℤ) ≤ room.upper i)
    (hSep : ∀ p ∈ ports, ∀ q ∈ ports, p ≠ q →
      sourceWindowsClear (gap + 3 * ((a * M : ℕ) : ℤ) + 2 * ((padding : ℤ) + (mesh : ℤ))) (F p) (F q)) :
    ∀ p ∈ ports, ∀ q ∈ ports, p ≠ q →
      sourceWindowsClear gap (terminalTopArena room (terminalTopCarrier a M (F p)) mesh padding)
        (terminalTopArena room (terminalTopCarrier a M (F q)) mesh padding) := by
  intro p hp q hq hne
  obtain ⟨i, hSep⟩ := hSep p hp q hq hne
  let E (r : ι) := terminalTopArena room (terminalTopCarrier a M (F r)) mesh padding
  have hr (r : ι) (hr : r ∈ ports) :
      (F r).lower i - (E r).lower i < ((a * M : ℕ) : ℤ) + (padding : ℤ) + (mesh : ℤ) ∧
      (E r).upper i - (F r).upper i < 2 * ((a * M : ℕ) : ℤ) + (padding : ℤ) + (mesh : ℤ) := by
    obtain ⟨_, _, _, _, _, _, hmargin⟩ := terminalTopPortArena_spec room (F r) a M mesh padding
      hmesh hDiv hRoom (hF r hr) (hPhysical r hr)
    exact ⟨(hmargin i).2.1, (hmargin i).2.2.2⟩
  obtain ⟨hpl, hpu⟩ := hr p hp
  obtain ⟨hql, hqu⟩ := hr q hq
  change sourceWindowsClear gap (E p) (E q)
  refine ⟨i, ?_⟩
  rcases hSep with hab | hba
  · exact Or.inl (by omega)
  · exact Or.inr (by omega)

/-- A literal footprint made of whole macro intervals is an exact grid
enclosure in its carrier, which has `3M` macro intervals on each axis. -/
theorem terminalTopCarrier_macroGrid_footprint {d : ℕ} (F : HalfOpenLatticeBox d)
    (a M : ℕ) (ha : 0 < a) (hM : 0 < M)
    (hF : ∀ i, ∃ n : ℕ, n ≤ M ∧ F.upper i - F.lower i = ((a * n : ℕ) : ℤ)) :
    ∃ count : Fin d → ℕ, (∀ i, count i ≤ M) ∧
      F = regularBoxEnclosure (terminalTopCarrier a M F) a (fun _ => M) (fun i => M + count i) := by
  choose count hCount hWidth using hF
  let C := terminalTopCarrier a M F
  have hW (i : Fin d) : regularBoxWidth C i = a * (3 * M) := by
    have hwidth : C.upper i - C.lower i = ((a * (3 * M) : ℕ) : ℤ) := by
      dsimp only [C, terminalTopCarrier]
      push_cast
      ring
    simp only [regularBoxWidth, hwidth, Int.toNat_natCast]
  have hq (i : Fin d) : regularBoxWidth C i / a = 3 * M := by
    rw [hW]
    exact Nat.mul_div_cancel_left (3 * M) ha
  have hlo (i : Fin d) : M < regularBoxWidth C i / a := by rw [hq]; omega
  have hhi (i : Fin d) : M + count i < regularBoxWidth C i / a := by
    have h := hCount i
    rw [hq]
    omega
  refine ⟨count, hCount, ?_⟩
  apply HalfOpenLatticeBox.ext <;> funext i
  · change F.lower i = regularIntervalCut (C.lower i) (regularBoxWidth C i) a M
    rw [regularIntervalCut, if_pos (hlo i)]
    change F.lower i = F.lower i - ((a * M : ℕ) : ℤ) + ((M * a : ℕ) : ℤ)
    rw [Nat.mul_comm M a]
    omega
  · change F.upper i = regularIntervalCut (C.lower i) (regularBoxWidth C i) a (M + count i)
    rw [regularIntervalCut, if_pos (hhi i)]
    change F.upper i = F.lower i - ((a * M : ℕ) : ℤ) + (((M + count i) * a : ℕ) : ℤ)
    have he : (((M + count i) * a : ℕ) : ℤ) =
        ((a * M : ℕ) : ℤ) + ((a * count i : ℕ) : ℤ) := by
      push_cast
      ring
    rw [he]
    have hw := hWidth i
    omega

end ContinuousRectangleTilings
