import Theorems.RectangleTilingsPositiveAnnulus

/-!
# Separating compact carriers and long face rods

A core uses at most three cut coordinates. A face rod has one cut
coordinate, one long direction, and two private lane coordinates.
-/

set_option autoImplicit false

namespace ContinuousRectangleTilings

namespace HalfOpenLatticeBox

/-- The two coordinate intervals do not overlap. -/
def SeparatedOnAxis {d : ℕ} (B C : HalfOpenLatticeBox d) (i : Fin d) : Prop :=
  B.upper i ≤ C.lower i ∨ C.upper i ≤ B.lower i

theorem SeparatedOnAxis.disjoint {d : ℕ} {B C : HalfOpenLatticeBox d} {i : Fin d}
    (h : B.SeparatedOnAxis C i) : Disjoint B.cells C.cells := by
  apply Set.disjoint_left.mpr
  intro u hu hv
  have hB := hu i
  have hC := hv i
  rcases h with h | h <;> omega

/-- The same lane palette can be used at separated lower-corner levels. -/
theorem separatedOnAxis_of_separated_levels {d : ℕ} {B C : HalfOpenLatticeBox d}
    (i : Fin d) (a b extent : ℤ)
    (hB : a ≤ B.lower i ∧ B.upper i ≤ a + extent)
    (hC : b ≤ C.lower i ∧ C.upper i ≤ b + extent)
    (hlevels : extent ≤ |a - b|) : B.SeparatedOnAxis C i := by
  by_cases hab : a ≤ b
  · rw [abs_of_nonpos (sub_nonpos.mpr hab)] at hlevels
    exact Or.inl (by omega)
  · rw [abs_of_nonneg (sub_nonneg.mpr (le_of_not_ge hab))] at hlevels
    exact Or.inr (by omega)

end HalfOpenLatticeBox

private theorem exists_axis_outside_small_set {s : Finset (Fin 4)} (hs : s.card ≤ 3) :
    ∃ i, i ∉ s := by
  classical
  by_contra! h
  have he : s = Finset.univ := Finset.eq_univ_of_forall h
  rw [he] at hs
  norm_num at hs

private theorem faceRods_have_separating_axis
    (face₁ run₁ face₂ run₂ : Fin 4) :
    (face₁ ≠ face₂ ∧ face₁ ≠ run₂) ∨
    ∃ i, (i ≠ face₁ ∧ i ≠ run₁) ∧ i ≠ face₂ ∧ i ≠ run₂ := by
  classical
  by_cases hface : face₁ = face₂
  · obtain ⟨i, hi⟩ := exists_axis_outside_small_set (s := {face₂, run₁, run₂})
      Finset.card_le_three
    exact Or.inr ⟨i, by simpa [hface, and_assoc, and_left_comm, and_comm] using hi⟩
  · by_cases hrun : face₁ = run₂
    · obtain ⟨i, hi⟩ := exists_axis_outside_small_set (s := {face₂, run₁, run₂})
        Finset.card_le_three
      exact Or.inr ⟨i, by simpa [hrun, and_assoc, and_left_comm, and_comm] using hi⟩
    · exact Or.inl ⟨hface, hrun⟩

/-- Any lane coordinate of the second carrier separates it from a core.
A cut coordinate of the core uses clearance; a free coordinate uses the
two distinct lane assignments. -/
theorem core_disjoint_of_lane {B C : HalfOpenLatticeBox 4}
    (cuts : Finset (Fin 4)) (lane : Fin 4)
    (hcut : lane ∈ cuts → B.SeparatedOnAxis C lane)
    (hfree : lane ∉ cuts → B.SeparatedOnAxis C lane) :
    Disjoint B.cells C.cells := by
  by_cases h : lane ∈ cuts
  · exact (hcut h).disjoint
  · exact (hfree h).disjoint

/-- Compact carriers with at most three cuts separate using the lane of
the second carrier. -/
theorem core_core_disjoint {B C : HalfOpenLatticeBox 4}
    (cuts₁ cuts₂ : Finset (Fin 4)) (hcount : cuts₂.card ≤ 3)
    (hcut : ∀ i ∈ cuts₁, i ∉ cuts₂ → B.SeparatedOnAxis C i)
    (hlane : ∀ i ∉ cuts₁, i ∉ cuts₂ → B.SeparatedOnAxis C i) :
    Disjoint B.cells C.cells := by
  obtain ⟨i, hi⟩ := exists_axis_outside_small_set hcount
  exact core_disjoint_of_lane cuts₁ i (fun h => hcut i h hi) (fun h => hlane i h hi)

/-- A core and a face rod have the same separation argument even when the
rod's literal run approaches another cut plane. -/
theorem core_rod_disjoint {B C : HalfOpenLatticeBox 4}
    (cuts : Finset (Fin 4)) (face run : Fin 4)
    (hcut : ∀ i ∈ cuts, i ≠ face → i ≠ run → B.SeparatedOnAxis C i)
    (hlane : ∀ i ∉ cuts, i ≠ face → i ≠ run → B.SeparatedOnAxis C i) :
    Disjoint B.cells C.cells := by
  classical
  obtain ⟨i, hi⟩ := exists_axis_outside_small_set (s := {face, run})
    (Finset.card_le_two.trans (by decide))
  have h : i ≠ face ∧ i ≠ run := by simpa using hi
  exact core_disjoint_of_lane cuts i (fun hi => hcut i hi h.1 h.2)
    (fun hi => hlane i hi h.1 h.2)

/-- Face rods separate either by normal clearance or by a common private
lane. In the exchanged normal/run case the common lane is still available. -/
theorem rod_rod_disjoint {B C : HalfOpenLatticeBox 4}
    (face₁ run₁ face₂ run₂ : Fin 4)
    (hface : face₁ ≠ face₂ → face₁ ≠ run₂ → B.SeparatedOnAxis C face₁)
    (hlane : ∀ i, i ≠ face₁ → i ≠ run₁ → i ≠ face₂ → i ≠ run₂ → B.SeparatedOnAxis C i) :
    Disjoint B.cells C.cells := by
  obtain ⟨hf, hr⟩ | ⟨i, ⟨hf₁, hr₁⟩, hf₂, hr₂⟩ :=
    faceRods_have_separating_axis face₁ run₁ face₂ run₂
  · exact (hface hf hr).disjoint
  · exact (hlane i hf₁ hr₁ hf₂ hr₂).disjoint

/-- Start an interval in its private slot with the required residue. -/
def residueLaneStart (M : ℕ) (origin pitch residue : ℤ) (slot : ℕ) : ℤ :=
  residue + roundUpMultiple M (origin + (slot : ℤ) * pitch - residue)

theorem residueLaneStart_spec (M : ℕ) (hM : 0 < M) (origin pitch residue : ℤ) (slot : ℕ) :
    let lo := origin + (slot : ℤ) * pitch
    lo ≤ residueLaneStart M origin pitch residue slot ∧
      residueLaneStart M origin pitch residue slot < lo + (M : ℤ) ∧
      Int.ModEq (M : ℤ) (residueLaneStart M origin pitch residue slot) residue := by
  have ⟨hd, hlo, hhi⟩ := roundUpMultiple_spec hM (origin + (slot : ℤ) * pitch - residue)
  dsimp [residueLaneStart]
  refine ⟨by omega, by omega, Int.modEq_iff_dvd.mpr ?_⟩
  have he : residue - (residue + roundUpMultiple M (origin + (slot : ℤ) * pitch - residue)) =
      -roundUpMultiple M (origin + (slot : ℤ) * pitch - residue) := by abel
  rw [he]
  exact dvd_neg.mpr hd

theorem residueLaneStart_translate (M : ℕ) (origin pitch residue g : ℤ) (slot : ℕ) :
    residueLaneStart M (g + origin) pitch (g + residue) slot =
      g + residueLaneStart M origin pitch residue slot := by
  unfold residueLaneStart
  have he : g + origin + (slot : ℤ) * pitch - (g + residue) =
      origin + (slot : ℤ) * pitch - residue := by abel
  rw [he, add_assoc]

/-- Different slot labels separate intervals even when their phases differ. -/
theorem residueLane_intervals_separated (M : ℕ) (hM : 0 < M)
    (origin pitch r₁ r₂ width₁ : ℤ) (s₁ s₂ : ℕ)
    (hp : 0 ≤ pitch) (hw : width₁ + (M : ℤ) ≤ pitch) (hs : s₁ < s₂) :
    residueLaneStart M origin pitch r₁ s₁ + width₁ ≤
      residueLaneStart M origin pitch r₂ s₂ := by
  have h₁ := (residueLaneStart_spec M hM origin pitch r₁ s₁).2.1
  have h₂ := (residueLaneStart_spec M hM origin pitch r₂ s₂).1
  have hstep : (s₁ : ℤ) + 1 ≤ (s₂ : ℤ) := by omega
  have hm := mul_le_mul_of_nonneg_right hstep hp
  rw [add_mul, one_mul] at hm
  omega

end ContinuousRectangleTilings

