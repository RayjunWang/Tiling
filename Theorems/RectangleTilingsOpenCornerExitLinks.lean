import Theorems.RectangleTilingsOpenCornerAbsorption
import Theorems.RectangleTilingsNetworkCorridorShell

/-!
# Literal initial links out of open-corner absorption arenas

Each link begins at its true oriented exit plane. Its transverse core
continues the original window, while its two outer transverse widths
include the reserved margins.
-/

set_option autoImplicit false
noncomputable section

namespace ContinuousRectangleTilings

def openCornerFExitLink (a : Site 3) (s : Fin 3 → Bool) (L q : Fin 3 → ℕ)
    (width span : ℕ) : HalfOpenLatticeBox 3 :=
  openCornerRect a s (L 0) ((L 0 : ℤ) + span) (q 1) ((q 1 : ℤ) + width)
    (q 2) ((q 2 : ℤ) + width)

def openCornerGExitLink (a : Site 3) (s : Fin 3 → Bool) (f L q : Fin 3 → ℕ)
    (width span : ℕ) : HalfOpenLatticeBox 3 :=
  openCornerRect a s (q 0) ((q 0 : ℤ) + width) ((L 1 : ℤ) + f 1)
    ((L 1 : ℤ) + f 1 + span) (q 2) ((q 2 : ℤ) + width)

private theorem orientedStraightCorridor {anchor : Site 3} {s : Fin 3 → Bool}
    {lo hi lo' hi' : Site 3} {i : Fin 3} {g : ℤ}
    (hSame : lo i = lo' i ∧ hi i = hi' i) (hAlong : g ≤ hi i - lo i)
    (hOther : ∀ j ≠ i, g ≤ lo' j - lo j ∧ g ≤ hi' j - lo' j ∧ g ≤ hi j - hi' j) :
    StraightCorridorShell (openCornerBox anchor s lo hi) (openCornerBox anchor s lo' hi') i g := by
  refine ⟨?_, ?_, ?_, ?_⟩
  · simp [openCornerBox, hSame.1, hSame.2]
  · simp [openCornerBox, hSame.1, hSame.2]
  · simpa only [openCornerBox_width] using hAlong
  · intro j hj c
    obtain ⟨hl, hc, hu⟩ := hOther j hj
    cases h : s j <;> cases c with
    | none => simp [annularGridInterval, openCornerBox_width]; exact hc
    | some b => cases b <;> simp [annularGridInterval, openCornerBox, h] <;> omega

private theorem orientedAdjacent {anchor : Site 3} {s : Fin 3 → Bool}
    {lo hi lo' hi' : Site 3} {i : Fin 3} {g : ℤ}
    (hTouch : hi i = lo' i)
    (hOther : ∀ j ≠ i, lo j = lo' j ∧ hi j = hi' j ∧ g ≤ hi j - lo j) :
    FatRectangularFaceAdjacent g (openCornerBox anchor s lo hi) (openCornerBox anchor s lo' hi') := by
  refine ⟨i, ?_, ?_⟩
  · cases h : s i
    · exact Or.inl (by simp [openCornerBox, h, hTouch])
    · exact Or.inr (by simp [openCornerBox, h, hTouch])
  · intro j hj
    obtain ⟨hl, hh, hw⟩ := hOther j hj
    have h₁ : (openCornerBox anchor s lo hi).lower j = (openCornerBox anchor s lo' hi').lower j :=
      by simp [openCornerBox, hl, hh]
    have h₂ : (openCornerBox anchor s lo hi).upper j = (openCornerBox anchor s lo' hi').upper j :=
      by simp [openCornerBox, hl, hh]
    rw [← h₁, ← h₂, min_self, max_self, openCornerBox_width]
    exact hw

def openCornerExitOffset (q : Fin 3 → ℕ) (margin : ℕ) : Fin 3 → ℕ := fun j => q j + margin

/-- The initial F and G links have literal windows, actual mutually
disjoint outer pieces, and fat face contact with their original cores.
For a common period dividing width and margin, their two transverse
widths are periodic on both the core and outer piece. -/
theorem openCorner_exitLinks
    (anchor : Site 3) (reverse : Fin 3 → Bool) (f L qF qG : Fin 3 → ℕ)
    (M width margin spanF spanG : ℕ) (hWidth : margin ≤ width)
    (hSpanF : margin ≤ spanF) (hSpanG : margin ≤ spanG)
    (hF : ∀ j ≠ 0, qF j + (width + 2 * margin) ≤ f j)
    (hG : ∀ j ≠ 1, qG j + (width + 2 * margin) ≤ f j)
    (hPeriodicWidth : M ∣ width) (hPeriodicMargin : M ∣ margin) :
    let A := openCornerArenas anchor reverse f L
    let outerF := openCornerFExitLink anchor reverse L qF (width + 2 * margin) spanF
    let outerG := openCornerGExitLink anchor reverse f L qG (width + 2 * margin) spanG
    let coreF := openCornerFExitLink anchor reverse L (openCornerExitOffset qF margin) width spanF
    let coreG := openCornerGExitLink anchor reverse f L (openCornerExitOffset qG margin) width spanG
    StraightCorridorShell outerF coreF 0 margin ∧ StraightCorridorShell outerG coreG 1 margin ∧
      Disjoint outerF.finsetCells (A.fArena.finsetCells ∪ A.gArena) ∧
      Disjoint outerG.finsetCells (A.fArena.finsetCells ∪ A.gArena) ∧
      Disjoint outerF.finsetCells outerG.finsetCells ∧
      FatRectangularFaceAdjacent margin
        (openCornerFWindow anchor reverse f L (openCornerExitOffset qF margin) width) coreF ∧
      FatRectangularFaceAdjacent margin
        (openCornerGWindow anchor reverse f L (openCornerExitOffset qG margin) width) coreG ∧
      (∀ j ≠ 0, (M : ℤ) ∣ outerF.upper j - outerF.lower j) ∧
      (∀ j ≠ 1, (M : ℤ) ∣ outerG.upper j - outerG.lower j) ∧
      (∀ j ≠ 0, (M : ℤ) ∣ coreF.upper j - coreF.lower j) ∧
      (∀ j ≠ 1, (M : ℤ) ∣ coreG.upper j - coreG.lower j) := by
  dsimp only
  have hf1 : (qF 1 : ℤ) + (width + 2 * (margin : ℤ)) ≤ f 1 := by exact_mod_cast hF 1 (by decide)
  have hf2 : (qF 2 : ℤ) + (width + 2 * (margin : ℤ)) ≤ f 2 := by exact_mod_cast hF 2 (by decide)
  have hg0 : (qG 0 : ℤ) + (width + 2 * (margin : ℤ)) ≤ f 0 := by exact_mod_cast hG 0 (by decide)
  have hg2 : (qG 2 : ℤ) + (width + 2 * (margin : ℤ)) ≤ f 2 := by exact_mod_cast hG 2 (by decide)
  have hm : (margin : ℤ) ≤ width := by exact_mod_cast hWidth
  have hPeriodOuter : (M : ℤ) ∣ (width : ℤ) + 2 * (margin : ℤ) := by
    exact_mod_cast dvd_add hPeriodicWidth (dvd_mul_of_dvd_right hPeriodicMargin 2)
  have hPeriodCore : (M : ℤ) ∣ (width : ℤ) := by exact_mod_cast hPeriodicWidth
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · apply orientedStraightCorridor
    · simp
    · simpa using hSpanF
    · intro j hj
      fin_cases j <;>
        simp_all [openCornerExitOffset, Nat.cast_add, Nat.cast_mul] <;> omega
  · apply orientedStraightCorridor
    · simp
    · simpa using hSpanG
    · intro j hj
      fin_cases j <;>
        simp_all [openCornerExitOffset, Nat.cast_add, Nat.cast_mul] <;> omega
  · apply Finset.disjoint_left.mpr
    intro u hu hU
    simp only [Finset.mem_union] at hU
    simp [openCornerFExitLink, mem_openCornerRect] at hu
    simp [openCornerArenas, OpenCornerArenas.gArena, mem_openCornerRect] at hU
    omega
  · apply Finset.disjoint_left.mpr
    intro u hu hU
    simp only [Finset.mem_union] at hU
    simp [openCornerGExitLink, mem_openCornerRect] at hu
    simp [openCornerArenas, OpenCornerArenas.gArena, mem_openCornerRect] at hU
    omega
  · apply Finset.disjoint_left.mpr
    intro u hu hv
    simp [openCornerFExitLink, mem_openCornerRect] at hu
    simp [openCornerGExitLink, mem_openCornerRect] at hv
    omega
  · apply orientedAdjacent (i := 0)
    · rfl
    · intro j hj
      fin_cases j <;> simp_all
  · apply orientedAdjacent (i := 1)
    · rfl
    · intro j hj
      fin_cases j <;> simp_all
  · intro j hj
    fin_cases j <;> simp_all [openCornerFExitLink, openCornerRect_width]
  · intro j hj
    fin_cases j <;> simp_all [openCornerGExitLink, openCornerRect_width]
  · intro j hj
    fin_cases j <;> simp_all [openCornerFExitLink, openCornerRect_width]
  · intro j hj
    fin_cases j <;> simp_all [openCornerGExitLink, openCornerRect_width]

/-- A narrowed outer link preserves full-width face contact of each
of its ring boxes with the corresponding ring box in the wider arm. -/
theorem StraightCorridorShell.attach_narrower_shell
    {arm window link core : HalfOpenLatticeBox 3} {axis : Fin 3} {g : ℤ}
    (A : StraightCorridorShell arm window axis g) (B : StraightCorridorShell link core axis g)
    (hg : 0 < g) (hFace : arm.upper axis = link.lower axis ∨ link.upper axis = arm.lower axis)
    (hProfile : ∀ j ≠ axis, arm.lower j ≤ link.lower j ∧ link.upper j ≤ arm.upper j ∧
      window.lower j = core.lower j ∧ window.upper j = core.upper j)
    (c : ↥(annularGridChoices link core)) :
    c.val ∈ annularGridChoices arm window ∧ FatRectangularFaceAdjacent g
      (annularGridCell arm window c.val) (annularGridCell link core c.val) := by
  obtain ⟨hAxis, hNC⟩ := (B.valid_iff hg c.val).mp ((mem_annularGridChoices _ _ _).mp c.property)
  refine ⟨(mem_annularGridChoices _ _ _).mpr ((A.valid_iff hg c.val).mpr ⟨hAxis, hNC⟩), axis, ?_, ?_⟩
  · simpa only [annularGridCell, hAxis, annularGridInterval, A.lower_end, A.upper_end,
      B.lower_end, B.upper_end] using hFace
  · intro j hj
    obtain ⟨hl, hu, hl', hu'⟩ := hProfile j hj
    have hWidth := B.cell_width hg c j
    change g ≤ min (annularGridInterval arm window j (c.val j)).2
      (annularGridInterval link core j (c.val j)).2 -
      max (annularGridInterval arm window j (c.val j)).1
        (annularGridInterval link core j (c.val j)).1
    change g ≤ (annularGridInterval link core j (c.val j)).2 -
      (annularGridInterval link core j (c.val j)).1 at hWidth
    cases hChoice : c.val j with
    | none => simpa only [hChoice, annularGridInterval, hl', hu', min_self, max_self] using hWidth
    | some b =>
      cases b
      · simpa only [hChoice, annularGridInterval, hl', min_self, max_eq_right hl] using hWidth
      · simpa only [hChoice, annularGridInterval, hu', max_self, min_eq_right hu] using hWidth

theorem openCorner_windowArmShells
    (a : Site 3) (s : Fin 3 → Bool) (f L qF qG : Fin 3 → ℕ) (width margin : ℕ)
    (hW : margin ≤ width) (hNormF : f 0 + margin ≤ L 0) (hNormG : margin ≤ f 1)
    (hF : ∀ j ≠ 0, qF j + (width + 2 * margin) ≤ f j)
    (hG : ∀ j ≠ 1, qG j + (width + 2 * margin) ≤ f j) :
    let A := openCornerArenas a s f L
    StraightCorridorShell A.fArm (openCornerFWindow a s f L (openCornerExitOffset qF margin) width) 0 margin ∧
      StraightCorridorShell A.gArm (openCornerGWindow a s f L (openCornerExitOffset qG margin) width) 1 margin := by
  dsimp only
  have hW' : (margin : ℤ) ≤ width := by exact_mod_cast hW
  have hNormF' : (f 0 : ℤ) + margin ≤ L 0 := by exact_mod_cast hNormF
  have hF₁ : (qF 1 : ℤ) + (width + 2 * (margin : ℤ)) ≤ f 1 := by exact_mod_cast hF 1 (by decide)
  have hF₂ : (qF 2 : ℤ) + (width + 2 * (margin : ℤ)) ≤ f 2 := by exact_mod_cast hF 2 (by decide)
  have hG₀ : (qG 0 : ℤ) + (width + 2 * (margin : ℤ)) ≤ f 0 := by exact_mod_cast hG 0 (by decide)
  have hG₂ : (qG 2 : ℤ) + (width + 2 * (margin : ℤ)) ≤ f 2 := by exact_mod_cast hG 2 (by decide)
  constructor
  · apply orientedStraightCorridor
    · simp
    · simp
      omega
    · intro j hj
      fin_cases j <;> simp_all [openCornerExitOffset] <;> omega
  · apply orientedStraightCorridor
    · simp
    · simpa using hNormG
    · intro j hj
      fin_cases j <;> simp_all [openCornerExitOffset] <;> omega

/-- Each of the two literal node exits joins its whole inner window
and all eight protective annular boxes to its first periodic link. -/
theorem openCorner_exitShellAttaches
    (a : Site 3) (s : Fin 3 → Bool) (f L qF qG : Fin 3 → ℕ)
    (M width margin spanF spanG : ℕ) (hPos : 0 < margin) (hW : margin ≤ width)
    (hNormF : f 0 + margin ≤ L 0) (hNormG : margin ≤ f 1)
    (hSpanF : margin ≤ spanF) (hSpanG : margin ≤ spanG)
    (hF : ∀ j ≠ 0, qF j + (width + 2 * margin) ≤ f j)
    (hG : ∀ j ≠ 1, qG j + (width + 2 * margin) ≤ f j)
    (hPeriodicWidth : M ∣ width) (hPeriodicMargin : M ∣ margin) :
    let A := openCornerArenas a s f L
    let WF := openCornerFWindow a s f L (openCornerExitOffset qF margin) width
    let WG := openCornerGWindow a s f L (openCornerExitOffset qG margin) width
    let OF := openCornerFExitLink a s L qF (width + 2 * margin) spanF
    let OG := openCornerGExitLink a s f L qG (width + 2 * margin) spanG
    let CF := openCornerFExitLink a s L (openCornerExitOffset qF margin) width spanF
    let CG := openCornerGExitLink a s f L (openCornerExitOffset qG margin) width spanG
    (∀ c : ↥(annularGridChoices OF CF), c.val ∈ annularGridChoices A.fArm WF ∧
      FatRectangularFaceAdjacent margin (annularGridCell A.fArm WF c.val) (annularGridCell OF CF c.val)) ∧
    (∀ c : ↥(annularGridChoices OG CG), c.val ∈ annularGridChoices A.gArm WG ∧
      FatRectangularFaceAdjacent margin (annularGridCell A.gArm WG c.val) (annularGridCell OG CG c.val)) := by
  dsimp only
  have hp : (0 : ℤ) < margin := by exact_mod_cast hPos
  obtain ⟨aF, aG⟩ := openCorner_windowArmShells a s f L qF qG width margin hW hNormF hNormG hF hG
  obtain ⟨lF, lG, _⟩ := openCorner_exitLinks a s f L qF qG M width margin spanF spanG
    hW hSpanF hSpanG hF hG hPeriodicWidth hPeriodicMargin
  have hf1 : (qF 1 : ℤ) + (width + 2 * (margin : ℤ)) ≤ f 1 := by exact_mod_cast hF 1 (by decide)
  have hf2 : (qF 2 : ℤ) + (width + 2 * (margin : ℤ)) ≤ f 2 := by exact_mod_cast hF 2 (by decide)
  have hg0 : (qG 0 : ℤ) + (width + 2 * (margin : ℤ)) ≤ f 0 := by exact_mod_cast hG 0 (by decide)
  have hg2 : (qG 2 : ℤ) + (width + 2 * (margin : ℤ)) ≤ f 2 := by exact_mod_cast hG 2 (by decide)
  constructor
  · apply aF.attach_narrower_shell lF hp
    · cases hs : s 0 <;> simp [openCornerArenas, openCornerFExitLink, openCornerRect, openCornerBox, hs]
    · intro j hj
      fin_cases j
      · exact (hj rfl).elim
      · cases hs : s 1 <;>
          simp [openCornerArenas, openCornerFWindow, openCornerFExitLink, openCornerRect, openCornerBox, hs] <;>
          omega
      · cases hs : s 2 <;>
          simp [openCornerArenas, openCornerFWindow, openCornerFExitLink, openCornerRect, openCornerBox, hs] <;>
          omega
  · apply aG.attach_narrower_shell lG hp
    · cases hs : s 1 <;> simp [openCornerArenas, openCornerGExitLink, openCornerRect, openCornerBox, hs]
    · intro j hj
      fin_cases j
      · cases hs : s 0 <;>
          simp [openCornerArenas, openCornerGWindow, openCornerGExitLink, openCornerRect, openCornerBox, hs] <;>
          omega
      · exact (hj rfl).elim
      · cases hs : s 2 <;>
          simp [openCornerArenas, openCornerGWindow, openCornerGExitLink, openCornerRect, openCornerBox, hs] <;>
          omega

end ContinuousRectangleTilings

