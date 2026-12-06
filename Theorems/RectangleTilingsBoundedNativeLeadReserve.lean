import Theorems.RectangleTilingsBoundedLandingEnclosure
import Theorems.RectangleTilingsProtectedLeadPlacement

/-! Supply the actual late private-ray budget from an independent native width bound. -/
set_option autoImplicit false
set_option maxHeartbeats 4100000
noncomputable section

namespace ContinuousRectangleTilings

open RectilinearNetworkSkeleton

/-- The inner bound uses the raw footprint width, fixed period offset
and inward travel. The separately reserved private ray has no role. -/
theorem nativeInner_uniform_width_of_length_bounds
    (R : HalfOpenLatticeBox 3) (f L : Fin 3 → ℕ)
    (width margin period travel fat mesh : ℕ)
    (hWidth : ∀ j, f j ≤ width)
    (hL : ∀ j, L j ≤ f j + margin + period)
    (hInner : ∀ j, R.upper j - R.lower j ≤
      (openCornerReach f L j : ℤ) + travel + 2 * (fat : ℤ) + 2 * mesh) :
    ∀ j, R.upper j - R.lower j ≤ ((2 * width + margin + period + travel + 2 * fat + 2 * mesh : ℕ) : ℤ) := by
  intro j
  have h := hInner j
  have hW := Int.ofNat_le.mpr (hWidth j)
  have hR : (openCornerReach f L j : ℤ) ≤ (L j : ℤ) + f j := by
    fin_cases j <;> simp [openCornerReach, Nat.cast_add]
  have hM : (L j : ℤ) ≤ (f j : ℤ) + margin + period := by exact_mod_cast hL j
  push_cast
  omega

theorem nativeRay_nested_of_outer_reserve
    (R G : HalfOpenLatticeBox 3) (side : Bool) (ray depth : ℕ)
    (hRay : ray ≤ depth) (hR : R.IsNestedIn G) (hOut : (nativeFarReceiver R side depth).IsNestedIn G) :
    (nativeWideLeadGuard R side ray).IsNestedIn G := by
  apply nativeWideLeadGuard_nested R G side ray hR
  have h := hOut 2
  have hp := Int.ofNat_le.mpr hRay
  cases side <;> simp [nativeFarReceiver, HalfOpenLatticeBox.axisSlab] at h ⊢ <;> omega

/-- Allocate the actual lead room and full tube inside the already
chosen owner guard. This uses a certified radius for the literal old
enclosure width, independently of the outgoing ray allowances. -/
theorem exists_protectedNativeLeadSites_in_outerGuards {V I ρ : Type} [Fintype V] [Fintype I]
    (B : HalfOpenLatticeBox 3) (raw guard : V → HalfOpenLatticeBox 3) (owner : I → V)
    (T minimum rawWidth stationaryWidth allocatedRay : ℕ) (old : I → Site 3) (side : I → Bool)
    (S : Finset ρ) (obstacle : ρ → HalfOpenLatticeBox 3) (long : ρ → Fin 3)
    (hT : 0 < T) (hRG : ∀ v, (raw v).IsNestedIn (guard v)) (hGB : ∀ v, (guard v).IsNestedIn B)
    (hWidth : ∀ v, (raw v).upper 2 - (raw v).lower 2 ≤ (rawWidth : ℤ))
    (hShort : ∀ r ∈ S, ∀ j ≠ long r, (obstacle r).upper j - (obstacle r).lower j ≤ (stationaryWidth : ℤ))
    (hTangent : ∀ i j, j ≠ (2 : Fin 3) → (raw (owner i)).lower j ≤ (placedGridRoom T (old i)).lower j ∧
      (placedGridRoom T (old i)).upper j ≤ (raw (owner i)).upper j)
    (hBan : ∀ i j, j ≠ (2 : Fin 3) → old i j ∉ stationaryLeadBans S obstacle long T j)
    (hOld : Function.Injective fun i => old i 1)
    (hRay : minimum + (Fintype.card V * rawWidth + S.card * stationaryWidth + Fintype.card I + 1) *
      (4 * T) + 3 * T ≤ allocatedRay)
    (hOut : ∀ i, (nativeFarReceiver (raw (owner i)) (side i) allocatedRay).IsNestedIn (guard (owner i))) :
    ∃ q : I → Site 3,
      (Function.Injective fun i => q i 1) ∧ (Function.Injective fun i => q i 2) ∧
      (∀ i j, j ≠ (2 : Fin 3) → q i j = old i j) ∧
      (∀ i, q i 2 ∉ blockedCohortMeshLabels (Finset.univ : Finset V) raw T 2 ∧
        q i 2 ∉ blockedCohortMeshLabels (S.filter fun r => long r = 1) obstacle T 2) ∧
      let outer (i : I) := nativeWideLeadTube (raw (owner i)) T (q i) (side i) false
      (∀ i, (placedGridRoom T (q i)).IsNestedIn (guard (owner i)) ∧ (outer i).IsNestedIn (guard (owner i)) ∧
        (minimum : ℤ) ≤ (outer i).upper 2 - (outer i).lower 2) ∧
      (∀ i r, r ∈ S → Disjoint ((placedGridRoom T (q i)).cells ∪ (outer i).cells) (obstacle r).cells) ∧
      Pairwise fun i k => (outer i).SeparatedBy (outer k) (T : ℤ) := by
  let ray := minimum + (Fintype.card V * rawWidth + S.card * stationaryWidth + Fintype.card I + 1) * (4 * T) + 3 * T
  have hG (i : I) : (nativeWideLeadGuard (raw (owner i)) (side i) ray).IsNestedIn (guard (owner i)) :=
    nativeRay_nested_of_outer_reserve _ _ _ _ _ hRay (hRG (owner i)) (hOut i)
  have hDepth (i : I) : if side i then (ray : ℤ) ≤ (raw (owner i)).lower 2 - B.lower 2
      else (ray : ℤ) ≤ B.upper 2 - (raw (owner i)).upper 2 := by
    have h := hG i 2
    have hb := hGB (owner i) 2
    cases hs : side i <;> simp [nativeWideLeadGuard, HalfOpenLatticeBox.axisSlab, hs] at h ⊢ <;> omega
  have hRB (v : V) : (raw v).IsNestedIn B := fun j =>
    ⟨(hGB v j).1.trans (hRG v j).1, (hRG v j).2.1, (hRG v j).2.2.trans (hGB v j).2.2⟩
  obtain ⟨q, hX, hZ, hs, hb, hBG, hRayFit, hAvoid, hApart⟩ :=
    exists_protectedNativeLeadSites_withRayReadback B raw owner T minimum rawWidth stationaryWidth old side
      S obstacle long hT hRB hWidth hShort hTangent hBan hOld hDepth
  refine ⟨q, hX, hZ, hs, hb, ?_, hAvoid, hApart⟩
  intro i
  have h (R : HalfOpenLatticeBox 3) (hr : R.IsNestedIn (nativeWideLeadGuard (raw (owner i)) (side i) ray)) :
      R.IsNestedIn (guard (owner i)) := fun j =>
    ⟨(hG i j).1.trans (hr j).1, (hr j).2.1, (hr j).2.2.trans (hG i j).2.2⟩
  exact ⟨h _ (hRayFit i).1, h _ (hRayFit i).2, (hBG i).2.2⟩

end ContinuousRectangleTilings
