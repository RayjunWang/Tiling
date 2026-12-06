import Theorems.RectangleTilingsPainting
import Theorems.RectangleTilingsTorus

set_option autoImplicit false

namespace ContinuousRectangleTilings

/-- A sufficiently large period preserves the nonzero local displacements
used by the input palette. -/
private theorem quotient_ne_zero_of_mem_paintNeighbors {d R m : ℕ}
    (hm : 2 * R < m) {g : Site d} (hg : g ∈ paintNeighbors d R) :
    torusQuotient d m g ≠ 0 := by
  intro he
  obtain ⟨hnz, hcube⟩ := Finset.mem_erase.mp hg
  apply hnz
  funext i
  have hi : (g i : ZMod m) = 0 := congrFun he i
  have hdiv := (ZMod.intCast_zmod_eq_zero_iff_dvd (g i) m).mp hi
  by_contra hn
  have hmin := Int.natAbs_le_of_dvd_ne_zero hdiv hn
  have hmax := abs_le.mp ((mem_latticeCube g).mp hcube i)
  simp only [Int.natAbs_natCast] at hmin
  omega

/-- Proper painted-stage inputs have points periodic modulo every sufficiently
large common period. -/
theorem exists_periodic_paintInput (d R m : ℕ) (hm : 2 * R < m) :
    ∃ c ∈ paintInputs d R, ∀ g : Site d,
      torusQuotient d m g = 0 → shift g c = c := by
  classical
  letI : NeZero m := ⟨by omega⟩
  letI : Encodable (TorusSite d m) := (Fintype.truncEncodable (TorusSite d m)).out
  let Q := torusQuotient d m
  let D := (paintNeighbors d R).image Q
  have hzero : 0 ∉ D := by
    intro hz
    obtain ⟨g, hg, he⟩ := Finset.mem_image.mp hz
    exact quotient_ne_zero_of_mem_paintNeighbors hm hg he
  have hsymm : ∀ g ∈ D, -g ∈ D := by
    intro v hv
    obtain ⟨g, hg, rfl⟩ := Finset.mem_image.mp hv
    obtain ⟨hg0, hgc⟩ := Finset.mem_erase.mp hg
    exact Finset.mem_image.mpr ⟨-g, Finset.mem_erase.mpr ⟨neg_ne_zero.mpr hg0,
      neg_mem_latticeCube hgc⟩, Q.map_neg g⟩
  have hcard : D.card < paintColorCount d R :=
    Nat.lt_succ_of_le Finset.card_image_le
  obtain ⟨c, hc⟩ := properDisplacementColorings_nonempty hzero hsymm hcard
  refine ⟨c ∘ Q, ?_, ?_⟩
  · intro a _ b _ hab
    apply hc (Q a) (Set.mem_univ _) (Q b) (Set.mem_univ _)
    exact Finset.mem_image.mpr ⟨a - b, hab, Q.map_sub a b⟩
  · intro g hg
    funext u
    change c (Q (u - g)) = c (Q u)
    rw [Q.map_sub, show Q g = 0 from hg, sub_zero]

theorem paintingStage_has_periodic (d R m : ℕ) (h : Site d → Bool) (hm : 2 * R < m) :
    ∃ x ∈ paintingStage h R, ∀ g : Site d,
      torusQuotient d m g = 0 → shift g x = x := by
  obtain ⟨c, hc, hper⟩ := exists_periodic_paintInput d R m hm
  refine ⟨paintedConfiguration R h c, ⟨c, hc, rfl⟩, ?_⟩
  intro g hg
  rw [← paintedConfiguration_shift h hc, hper g hg]

end ContinuousRectangleTilings
