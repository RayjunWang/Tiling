import Theorems.RectangleTilingsActualEventGuardInventory
import Theorems.RectangleTilingsScheduledCapInputs

/-! The cap and its adjacent event band share the same transverse
separation of the original physical boxes. -/

set_option autoImplicit false

namespace ContinuousRectangleTilings

/-- Includes both outside caps whenever the actual event band reaches them. -/
def attachedMovieBand (A : HalfOpenLatticeBox 4) (movie : Fin 4) (bottom top : ℕ)
    (band : EventInterval) : EventInterval := by
  refine ⟨runBandLower A movie bottom band, runBandUpper A movie top band, ?_⟩
  have h := band.ordered
  have hb := Int.natCast_nonneg bottom
  have ht := Int.natCast_nonneg top
  unfold runBandLower runBandUpper
  split <;> split <;> omega

theorem mem_attachedMovieBand_of_band {ι : Type} (I : Finset ι) (A : HalfOpenLatticeBox 4)
    (B : ι → HalfOpenLatticeBox 4) (movie : Fin 4) (bottom top : ℕ) (band : EventInterval)
    {p : ι} (hp : p ∈ physicalMovieBandInventory I B movie band) :
    p ∈ physicalMovieBandInventory I B movie (attachedMovieBand A movie bottom top band) := by
  obtain ⟨hI, z, hBand, hP⟩ := (mem_physicalMovieBandInventory I B movie band p).mp hp
  apply (mem_physicalMovieBandInventory I B movie _ p).mpr
  refine ⟨hI, z, ⟨?_, ?_⟩, hP⟩
  · change runBandLower A movie bottom band ≤ z
    unfold runBandLower
    have hB := Int.natCast_nonneg bottom
    split <;> omega
  · change z < runBandUpper A movie top band
    unfold runBandUpper
    have hT := Int.natCast_nonneg top
    split <;> omega

theorem mem_attachedMovieBand_of_cap {ι : Type} (I : Finset ι) (A : HalfOpenLatticeBox 4)
    (B : ι → HalfOpenLatticeBox 4) (movie : Fin 4) (bottom top : ℕ) (band : EventInterval)
    (upper : Bool) (hBottom : 0 < bottom) (hTop : 0 < top)
    (hAt : if upper then band.upper = A.upper movie - (top : ℤ)
      else band.lower = A.lower movie + (bottom : ℤ))
    {p : ι} (hp : p ∈ physicalCapInventory I A B movie upper)
    (hPos : (B p).lower movie < (B p).upper movie) :
    p ∈ physicalMovieBandInventory I B movie (attachedMovieBand A movie bottom top band) := by
  obtain ⟨hI, hTouch⟩ := (mem_physicalCapInventory I A B movie upper p).mp hp
  have hb : (0 : ℤ) < bottom := by exact_mod_cast hBottom
  have ht : (0 : ℤ) < top := by exact_mod_cast hTop
  have hOrder := band.ordered
  apply (mem_physicalMovieBandInventory I B movie _ p).mpr
  refine ⟨hI, ?_⟩
  cases upper
  · change band.lower = A.lower movie + (bottom : ℤ) at hAt
    change (B p).lower movie = A.lower movie at hTouch
    refine ⟨A.lower movie, ⟨?_, ?_⟩, by omega, by omega⟩
    · change runBandLower A movie bottom band ≤ A.lower movie
      simp [runBandLower, hAt]
    · change A.lower movie < runBandUpper A movie top band
      unfold runBandUpper
      split <;> omega
  · change band.upper = A.upper movie - (top : ℤ) at hAt
    change (B p).upper movie = A.upper movie at hTouch
    refine ⟨A.upper movie - 1, ⟨?_, ?_⟩, by omega, by omega⟩
    · change runBandLower A movie bottom band ≤ A.upper movie - 1
      unfold runBandLower
      split <;> omega
    · change A.upper movie - 1 < runBandUpper A movie top band
      simp [runBandUpper, hAt]

/-- The cap lookahead contains only owners absent from the cap itself. -/
noncomputable def capLookaheadInventory {ι : Type} (I : Finset ι) (A : HalfOpenLatticeBox 4)
    (B : ι → HalfOpenLatticeBox 4) (movie : Fin 4) (band : EventInterval) (upper : Bool) : Finset ι := by
  classical
  exact physicalMovieBandInventory I B movie band \ physicalCapInventory I A B movie upper

theorem capLookaheadInventory_card_le {ι : Type} (I : Finset ι) (A : HalfOpenLatticeBox 4)
    (B : ι → HalfOpenLatticeBox 4) (movie : Fin 4) (band : EventInterval) (upper : Bool) :
    (capLookaheadInventory I A B movie band upper).card ≤ I.card := by
  classical
  exact (Finset.card_le_card (Finset.sdiff_subset (s := physicalMovieBandInventory I B movie band)
    (t := physicalCapInventory I A B movie upper))).trans
    (physicalMovieBandInventory_card_le I B movie band)

/-- Enclosures of absent and active owners remain separated even if the
physical boxes occupy disjoint movie times. -/
theorem physicalCapLookahead_separation {ι κ : Type}
    (I : Finset ι) (A : HalfOpenLatticeBox 4) (B : ι → HalfOpenLatticeBox 4)
    (movie : Fin 4) (bottom top : ℕ) (band : EventInterval) (upper : Bool)
    (hBottom : 0 < bottom) (hTop : 0 < top)
    (hAt : if upper then band.upper = A.upper movie - (top : ℤ)
      else band.lower = A.lower movie + (bottom : ℤ))
    (hPos : ∀ p ∈ I, (B p).lower movie < (B p).upper movie)
    (G activeReach lookaheadReach clearance : ℤ)
    (hBand : ((band.width + bottom + top : ℕ) : ℤ) ≤ G)
    (hGap : clearance + (max activeReach lookaheadReach) + lookaheadReach ≤ G)
    (hSep : (I : Set ι).Pairwise fun p q => (B p).SeparatedBy (B q) G)
    (K : Finset κ) (owner : κ → ι) (X : κ → HalfOpenLatticeBox 3)
    (E : ι → HalfOpenLatticeBox 3)
    (hActive : ∀ p ∈ K, owner p ∈ physicalCapInventory I A B movie upper)
    (hX : ∀ p ∈ K, ∀ j,
      (projectedLatticeBox (B (owner p)) movie).lower j - (X p).lower j ≤ activeReach ∧
      (X p).upper j - (projectedLatticeBox (B (owner p)) movie).upper j ≤ activeReach)
    (hE : ∀ p ∈ capLookaheadInventory I A B movie band upper, ∀ j,
      (projectedLatticeBox (B p) movie).lower j - (E p).lower j ≤ lookaheadReach ∧
      (E p).upper j - (projectedLatticeBox (B p) movie).upper j ≤ lookaheadReach) :
    ((capLookaheadInventory I A B movie band upper : Set ι).Pairwise fun p q =>
      (E p).SeparatedBy (E q) clearance) ∧
    ∀ p ∈ K, ∀ q ∈ capLookaheadInventory I A B movie band upper,
      (X p).SeparatedBy (E q) clearance := by
  classical
  let J := capLookaheadInventory I A B movie band upper
  have hWidth : (attachedMovieBand A movie bottom top band).upper -
      (attachedMovieBand A movie bottom top band).lower ≤ G :=
    (runBand_width A movie bottom top band).trans hBand
  have hMember (p : ι) (hp : p ∈ J) :
      p ∈ physicalMovieBandInventory I B movie (attachedMovieBand A movie bottom top band) ∧
      p ∉ physicalCapInventory I A B movie upper := by
    obtain ⟨hp, hn⟩ := Finset.mem_sdiff.mp hp
    exact ⟨mem_attachedMovieBand_of_band I A B movie bottom top band hp, hn⟩
  have hProjected := physicalMovieBandInventory_projected_separation I B movie
    (attachedMovieBand A movie bottom top band) G hWidth hSep
  have hActiveGap : clearance + activeReach + lookaheadReach ≤ G := by
    have hh := le_max_left activeReach lookaheadReach
    omega
  have hLookaheadGap : clearance + lookaheadReach + lookaheadReach ≤ G := by
    have hh := le_max_right activeReach lookaheadReach
    omega
  refine ⟨?_, ?_⟩
  · intro p hp q hq hn
    have h := hProjected (hMember p hp).1 (hMember q hq).1 hn
    exact (h.lower_gap hLookaheadGap).expanded_both (hE p hp) (hE q hq)
  · intro p hp q hq
    have ha := hActive p hp
    have hi := (mem_physicalCapInventory I A B movie upper (owner p)).mp ha
    have hm := mem_attachedMovieBand_of_cap I A B movie bottom top band upper hBottom hTop hAt
      ha (hPos (owner p) hi.1)
    have hn : owner p ≠ q := fun he => (hMember q hq).2 (he ▸ ha)
    have h := hProjected hm (hMember q hq).1 hn
    exact (h.lower_gap hActiveGap).expanded_both (hX p hp) (hE q hq)

end ContinuousRectangleTilings
