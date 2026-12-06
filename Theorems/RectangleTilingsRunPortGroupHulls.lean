import Theorems.RectangleTilingsRunPortSupportGroups

/-! A nonempty original run group is enclosed by the hull of its actual
fragments. Extrema are attained independently on each lateral coordinate. -/

set_option autoImplicit false
set_option maxHeartbeats 3600000
noncomputable section

namespace ContinuousRectangleTilings

open scoped Classical

namespace RunPortSupportGroups

variable {n : ℕ} {port : Fin n → HalfOpenLatticeBox 4} {movie normal : Fin 4} {guard : ℕ}

def fragments (S : RunPortSupportGroups port movie normal guard) (side : Bool) : Finset (Fin n) :=
  Finset.univ.filter fun p => S.side p = side

def hull (S : RunPortSupportGroups port movie normal guard) (side : Bool)
    (h : (S.fragments side).Nonempty) : HalfOpenLatticeBox 4 :=
  ⟨fun j => ((S.fragments side).image fun p => (port p).lower j).min' (h.image _),
    fun j => ((S.fragments side).image fun p => (port p).upper j).max' (h.image _)⟩

theorem hull_lower_attained (S : RunPortSupportGroups port movie normal guard) (side : Bool)
    (h : (S.fragments side).Nonempty) (j : Fin 4) :
    ∃ p ∈ S.fragments side, (S.hull side h).lower j = (port p).lower j := by
  obtain ⟨p, hp, he⟩ := Finset.mem_image.mp
    (((S.fragments side).image fun p => (port p).lower j).min'_mem (h.image _))
  exact ⟨p, hp, he.symm⟩

theorem hull_upper_attained (S : RunPortSupportGroups port movie normal guard) (side : Bool)
    (h : (S.fragments side).Nonempty) (j : Fin 4) :
    ∃ p ∈ S.fragments side, (S.hull side h).upper j = (port p).upper j := by
  obtain ⟨p, hp, he⟩ := Finset.mem_image.mp
    (((S.fragments side).image fun p => (port p).upper j).max'_mem (h.image _))
  exact ⟨p, hp, he.symm⟩

theorem hull_contains (S : RunPortSupportGroups port movie normal guard) (side : Bool)
    (h : (S.fragments side).Nonempty) {p : Fin n} (hp : p ∈ S.fragments side)
    (hOrder : ∀ j, (port p).lower j ≤ (port p).upper j) : (port p).IsNestedIn (S.hull side h) := by
  intro j
  let lower := fun p => (port p).lower j
  let upper := fun p => (port p).upper j
  exact ⟨Finset.min'_le _ _ (Finset.mem_image_of_mem lower hp), hOrder j,
    Finset.le_max' _ _ (Finset.mem_image_of_mem upper hp)⟩

theorem hull_nested (S : RunPortSupportGroups port movie normal guard) (side : Bool)
    (h : (S.fragments side).Nonempty) (ambient : HalfOpenLatticeBox 4)
    (hIn : ∀ p ∈ S.fragments side, (port p).IsNestedIn ambient) :
    (S.hull side h).IsNestedIn ambient := by
  intro j
  obtain ⟨p, hp, hl⟩ := S.hull_lower_attained side h j
  obtain ⟨q, hq, hu⟩ := S.hull_upper_attained side h j
  have hMember := h
  obtain ⟨r, hr⟩ := hMember
  refine ⟨hl ▸ (hIn p hp j).1, ?_, hu ▸ (hIn q hq j).2.2⟩
  obtain ⟨hLo, hOrd, hHi⟩ := S.hull_contains side h hr (fun j => (hIn r hr j).2.1) j
  exact hLo.trans (hOrd.trans hHi)

theorem hull_normal_exact (S : RunPortSupportGroups port movie normal guard) (side : Bool)
    (h : (S.fragments side).Nonempty) {p : Fin n} (hp : p ∈ S.fragments side) :
    (S.hull side h).lower normal = (port p).lower normal ∧
      (S.hull side h).upper normal = (port p).upper normal := by
  obtain ⟨l, hl, heL⟩ := S.hull_lower_attained side h normal
  obtain ⟨r, hr, heR⟩ := S.hull_upper_attained side h normal
  have hP : S.side p = side := (Finset.mem_filter.mp hp).2
  have hL : S.side l = S.side p := ((Finset.mem_filter.mp hl).2).trans hP.symm
  have hR : S.side r = S.side p := ((Finset.mem_filter.mp hr).2).trans hP.symm
  exact ⟨heL.trans (S.common l p hL).1, heR.trans (S.common r p hR).2⟩

theorem hull_transverse_width (S : RunPortSupportGroups port movie normal guard) (side : Bool)
    (h : (S.fragments side).Nonempty) (width : ℤ)
    (hWidth : ∀ p ∈ S.fragments side, ∀ q ∈ S.fragments side, ∀ j ≠ normal,
      j ≠ movie → (port p).upper j - (port q).lower j ≤ width) :
    ∀ j ≠ normal, j ≠ movie → (S.hull side h).upper j - (S.hull side h).lower j ≤ width := by
  intro j hn hm
  obtain ⟨l, hl, heL⟩ := S.hull_lower_attained side h j
  obtain ⟨r, hr, heR⟩ := S.hull_upper_attained side h j
  rw [heL, heR]
  exact hWidth r hr l hl j hn hm

theorem hull_split_separated (S : RunPortSupportGroups port movie normal guard)
    (hF : (S.fragments false).Nonempty) (hT : (S.fragments true).Nonempty) :
    (S.hull false hF).upper S.tangent + (guard : ℤ) ≤ (S.hull true hT).lower S.tangent := by
  obtain ⟨p, hp, heP⟩ := S.hull_upper_attained false hF S.tangent
  obtain ⟨q, hq, heQ⟩ := S.hull_lower_attained true hT S.tangent
  rw [heP, heQ]
  exact S.separate p q (Finset.mem_filter.mp hp).2 (Finset.mem_filter.mp hq).2

end RunPortSupportGroups

end ContinuousRectangleTilings

