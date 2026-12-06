import Theorems.RectangleTilingsFiniteCutCompression
import Theorems.RectangleTilingsWallGapStretch

/-! Reserve fixed period-wide wall strips before compressing the later interior chart. -/

set_option autoImplicit false
set_option maxHeartbeats 3900000
noncomputable section

namespace ContinuousRectangleTilings

namespace EarlyWallReserve

def restore (lo hi reserve : ℤ) (x : ℤ) : ℤ :=
  if x ≤ lo then x else if hi - 2 * reserve ≤ x then x + 2 * reserve else x + reserve

def shorten (lo hi reserve : ℤ) (x : ℤ) : ℤ :=
  if x ≤ lo then x else if hi ≤ x then x - 2 * reserve else x - reserve

def EligibleCut (lo hi reserve x : ℤ) : Prop :=
  x = lo ∨ x = hi ∨ (lo + reserve < x ∧ x < hi - reserve)

theorem restore_strictMono {lo hi reserve : ℤ} (hReserve : 0 ≤ reserve) : StrictMono (restore lo hi reserve) := by
  intro x y hxy
  unfold restore
  split_ifs <;> omega

theorem restore_phase {lo hi reserve period : ℤ} (h : period ∣ reserve) (x : ℤ) :
    restore lo hi reserve x ≡ x [ZMOD period] := by
  have hR := Int.modEq_zero_iff_dvd.mpr h
  have hTwo := hR.add hR
  unfold restore
  split_ifs
  · rfl
  · simpa only [zero_add, add_zero, mul_zero, ← two_mul] using (Int.ModEq.refl x).add hTwo
  · simpa only [add_zero] using (Int.ModEq.refl x).add hR

theorem recover_of_eligible {lo hi reserve x : ℤ} (hRoom : lo + 2 * reserve < hi) (hReserve : 0 ≤ reserve)
    (hx : EligibleCut lo hi reserve x) : restore lo hi reserve (shorten lo hi reserve x) = x := by
  rcases hx with he | he | ⟨hl, hu⟩
  · subst x
    simp only [shorten, restore, le_refl, if_true]
  · subst x
    have h : ¬hi ≤ lo := by omega
    have hs : ¬hi - 2 * reserve ≤ lo := by omega
    simp only [shorten, restore, h, hs, le_refl, if_true, if_false, sub_add_cancel]
  · have h : ¬x ≤ lo := by omega
    have h' : ¬hi ≤ x := by omega
    have hs : ¬x - reserve ≤ lo := by omega
    have hs' : ¬hi - 2 * reserve ≤ x - reserve := by omega
    simp only [shorten, restore, h, h', hs, hs', if_false, sub_add_cancel]

theorem shortened_gap {lo hi reserve x y : ℤ} (hReserve : 0 ≤ reserve) (hxy : x ≤ y) :
    y - x - 2 * reserve ≤ shorten lo hi reserve y - shorten lo hi reserve x ∧
      shorten lo hi reserve y - shorten lo hi reserve x ≤ y - x := by
  unfold shorten
  split_ifs <;> omega

theorem shortened_gap_interior {lo hi reserve x y : ℤ} (hReserve : 0 ≤ reserve)
    (hx : lo + reserve < x ∧ x < hi - reserve) (hy : lo + reserve < y ∧ y < hi - reserve) :
    shorten lo hi reserve y - shorten lo hi reserve x = y - x := by
  unfold shorten
  split_ifs <;> omega

/-- The fixed reserve is inserted after ordinary cut compression. Both
wall jumps are present regardless of the later retained-gap threshold. -/
theorem exists_wallReservedCutEmbedding (cuts : Finset ℤ) (period : ℕ+) (keep : ℕ)
    (lo hi reserve : ℤ) (hKeep : 0 < keep) (hReserve : 0 ≤ reserve) (hPeriod : (period : ℤ) ∣ reserve)
    (hRoom : lo + 2 * reserve < hi) (hLo : lo ∈ cuts) (hHi : hi ∈ cuts)
    (hEligible : ∀ x ∈ cuts, EligibleCut lo hi reserve x) :
    let shortened := cuts.image (shorten lo hi reserve)
    ∃ C : FiniteCutCompression shortened period keep,
      let φ := restore lo hi reserve ∘ C.stretch
      let l := C.compressed (shorten lo hi reserve lo)
      let u := C.compressed (shorten lo hi reserve hi)
      StrictMono φ ∧ (∀ x, φ x ≡ x [ZMOD (period : ℤ)]) ∧
      (∀ x ∈ cuts, φ (C.compressed (shorten lo hi reserve x)) = x) ∧
      φ l + reserve ≤ φ (l + 1) ∧ φ (u - 1) + reserve ≤ φ u := by
  intro shortened
  obtain ⟨C⟩ := exists_finiteCutCompression shortened period keep hKeep
  let φ := restore lo hi reserve ∘ C.stretch
  let l := C.compressed (shorten lo hi reserve lo)
  let u := C.compressed (shorten lo hi reserve hi)
  have hRecover (x : ℤ) (hx : x ∈ cuts) : φ (C.compressed (shorten lo hi reserve x)) = x := by
    change restore lo hi reserve (C.stretch (C.compressed (shorten lo hi reserve x))) = x
    rw [C.recovers _ (Finset.mem_image_of_mem _ hx)]
    exact recover_of_eligible hRoom hReserve (hEligible x hx)
  have hLeft : C.stretch l = lo := C.recovers _ (Finset.mem_image_of_mem _ hLo) |>.trans (by simp [shorten])
  have hRight : C.stretch u = hi - 2 * reserve :=
    C.recovers _ (Finset.mem_image_of_mem _ hHi) |>.trans (by
      have h : ¬hi ≤ lo := by omega
      simp [shorten, h])
  refine ⟨C, (restore_strictMono hReserve).comp C.mono, fun x =>
    (restore_phase hPeriod _).trans (C.phase x), hRecover, ?_, ?_⟩
  · have hx : lo < C.stretch (l + 1) := hLeft ▸ C.mono (by omega : l < l + 1)
    change φ l + reserve ≤ restore lo hi reserve (C.stretch (l + 1))
    rw [hRecover lo hLo]
    unfold restore
    split_ifs <;> omega
  · have hx : C.stretch (u - 1) < hi - 2 * reserve := hRight ▸ C.mono (by omega : u - 1 < u)
    change restore lo hi reserve (C.stretch (u - 1)) + reserve ≤ φ u
    rw [hRecover hi hHi]
    unfold restore
    split_ifs <;> omega

end EarlyWallReserve

end ContinuousRectangleTilings
