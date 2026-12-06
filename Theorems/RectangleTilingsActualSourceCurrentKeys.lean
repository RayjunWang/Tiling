import Theorems.RectangleTilingsCompactSourceTargets

/-!
# A finite key for the entire tagged actual source current

All outer signed coefficient copies retain their own macrobox, phase and
whole-class lookup table. The physical compact and original-run targets
factor through the resulting finite key. Its cardinality is used only
for coherent selection after the geometric scale has been fixed.
-/

set_option autoImplicit false
set_option maxHeartbeats 800000
noncomputable section

namespace ContinuousRectangleTilings

open scoped BigOperators Topology Classical

section

variable {I : Type*} [Fintype I] {P : Finset (Box 4)} {M base h0 A window N : ℕ}
    {nearFactor gap : ℕ} (F : RegulatedFaceFamily 4 nearFactor gap)
    (boxes : I → Box 4)
    (selected : ∀ tag, WholeClassSelectorFamily P (boxes tag) M base h0 A window N)
    (codes : I → Finset ℕ)
    (catalogue : ∀ tag, Finset (Option (WholeClassRunTuple P (boxes tag) M base h0 A window N)))
    (hbound : ∀ tag x p code, code ∈ codes tag → wholeClassLookupValue (selected tag) x p code ∈ catalogue tag)

abbrev ActualSourceCurrentKey (L : ℕ) :=
  NormalizedCoarseChartCode 4 L (L + 3 * F.scale) ×
    (∀ tag, WholeClassLookupCode (codes tag) (catalogue tag))

def actualSourceCurrentKey (L : ℕ) (x : FreeBinaryShift 4) (p : Site 4) :
    ActualSourceCurrentKey F boxes codes catalogue L :=
  (normalizedCoarseChartCode F L x p, fun tag =>
    wholeClassLookupCode (selected tag) (codes tag) (catalogue tag) (hbound tag) x p)

theorem actualSourceCurrentKey_isLocallyConstant (L : ℕ)
    (hlocal : ∀ tag phase rank p, IsLocallyConstant (fun x => selected tag phase rank x p))
    (p : Site 4) : IsLocallyConstant (fun x => actualSourceCurrentKey F boxes selected codes catalogue hbound L x p) := by
  have htuple : IsLocallyConstant (fun x => fun tag =>
      wholeClassLookupCode (selected tag) (codes tag) (catalogue tag) (hbound tag) x p) := by
    apply (IsLocallyConstant.iff_eventually_eq _).mpr
    intro x
    have ht (tag : I) : ∀ᶠ y in 𝓝 x,
        wholeClassLookupCode (selected tag) (codes tag) (catalogue tag) (hbound tag) y p =
          wholeClassLookupCode (selected tag) (codes tag) (catalogue tag) (hbound tag) x p :=
      (wholeClassLookupCode_isLocallyConstant (selected tag) (codes tag) (catalogue tag) (hbound tag) (hlocal tag) p).eventually_eq x
    filter_upwards [Filter.eventually_all.mpr ht] with y hy
    exact funext hy
  exact (normalizedCoarseChartCode_isLocallyConstant F L p).prodMk htuple

omit [Fintype I] in
theorem actualSourceCurrentKey_translate (L : ℕ)
    (hshift : ∀ tag phase rank g x p,
      selected tag phase rank (shiftFree g x) (g + p) = selected tag phase rank x p)
    (g : Site 4) (x : FreeBinaryShift 4) (p : Site 4) :
    actualSourceCurrentKey F boxes selected codes catalogue hbound L (shiftFree g x) (g + p) =
      actualSourceCurrentKey F boxes selected codes catalogue hbound L x p := by
  apply Prod.ext
  · exact normalizedCoarseChartCode_translate F L g x p
  · funext tag
    exact wholeClassLookupCode_translate (selected tag) (codes tag) (catalogue tag) (hbound tag) (hshift tag) g x p

def taggedActualSourceTarget {reach : ℕ} (margin : ℕ)
    (hM : ∀ C ∈ P, ∀ j : Fin 4, (C j : ℕ) ∣ M) (negative : I → Bool)
    (x : FreeBinaryShift 4) (p : Site 4) (H : HalfOpenLatticeBox 4) : RectangleChargeRing P :=
  ∑ tag, (compactSourceTarget (reach := reach) F margin (selected tag) (negative tag) x p H +
    originalRunSourceTarget (reach := reach) F margin (selected tag) hM (negative tag) x p H)

theorem taggedActualSourceTarget_congr {reach L : ℕ} (margin : ℕ)
    (hM : ∀ C ∈ P, ∀ j : Fin 4, (C j : ℕ) ∣ M) (negative : I → Bool)
    (hmesh : ∀ tag i, (boxes tag i : ℕ) ≤ F.scale) (hL : reach + 12 * F.scale ≤ L)
    (hW : 3 * F.scale + (base + M + h0) ≤ L)
    (hexcl : ∀ x tag phase, MarkedPlaneExclusion (MacroGridFaceMarked (F.boxAt x) (boxes tag) phase reach margin))
    (hcandidate : ∀ tag x p, actualRunCandidateCodes F (boxes tag) reach margin x p ⊆ codes tag)
    {x y : FreeBinaryShift 4} {p q : Site 4}
    (he : actualSourceCurrentKey F boxes selected codes catalogue hbound L x p =
      actualSourceCurrentKey F boxes selected codes catalogue hbound L y q) (H : HalfOpenLatticeBox 4) :
    taggedActualSourceTarget (reach := reach) F boxes selected margin hM negative x p H =
      taggedActualSourceTarget (reach := reach) F boxes selected margin hM negative y q H := by
  have hc := congrArg Prod.fst he
  have ht := congrArg Prod.snd he
  unfold taggedActualSourceTarget
  apply Finset.sum_congr rfl
  intro tag _
  have htag := congrFun ht tag
  change normalizedCoarseChartCode F L x p = normalizedCoarseChartCode F L y q at hc
  change wholeClassLookupCode (selected tag) (codes tag) (catalogue tag) (hbound tag) x p =
    wholeClassLookupCode (selected tag) (codes tag) (catalogue tag) (hbound tag) y q at htag
  rw [compactSourceTarget_congr F margin (selected tag) (negative tag) (codes tag) (catalogue tag)
    (hbound tag) (hmesh tag) hL hW (fun x phase => hexcl x tag phase) (hcandidate tag) hc htag H]
  rw [originalRunSourceTarget_congr F margin (selected tag) hM (negative tag) (codes tag) (catalogue tag)
    (hbound tag) (hmesh tag) hL (fun x phase => hexcl x tag phase) (hcandidate tag) hc htag H]

end

/-- Factor a complete vector through a key only after its constancy on
each actual key fibre has been proved. Unrealized keys receive zero. -/
def realizedKeyTarget {X Key H G : Type*} [Zero G]
    (key : X → Key) (target : X → H → G) (k : Key) (h : H) : G :=
  if hk : ∃ x, key x = k then target hk.choose h else 0

theorem realizedKeyTarget_readback {X Key H G : Type*} [Zero G]
    (key : X → Key) (target : X → H → G)
    (hcongr : ∀ x y, key x = key y → target x = target y) (x : X) :
    realizedKeyTarget key target (key x) = target x := by
  funext h
  have hx : ∃ y, key y = key x := ⟨x, rfl⟩
  simp only [realizedKeyTarget, dif_pos hx]
  exact congrFun (hcongr hx.choose x hx.choose_spec) h

/-- Complete tagged source currents and private-color metadata suffice
for coherent selection of the actual positive family. All charge and
physical-hole congruence tests are proved in the preceding leaves. -/
theorem exists_coherent_tagged_actual_source_family_selection
    {I : Type*} [Fintype I] {P : Finset (Box 4)} {M base h0 A window N : ℕ}
    {nearFactor gap reach L endpointA regionWindow extent pitch clearance terminal g0 B0 G : ℕ}
    {movie : Fin 4} {Extra Y : Type*} [Finite Extra]
    (F : RegulatedFaceFamily 4 nearFactor gap) (boxes : I → Box 4)
    (selected : ∀ tag, WholeClassSelectorFamily P (boxes tag) M base h0 A window N)
    (codes : I → Finset ℕ)
    (catalogue : ∀ tag, Finset (Option (WholeClassRunTuple P (boxes tag) M base h0 A window N)))
    (hbound : ∀ tag x p code, code ∈ codes tag → wholeClassLookupValue (selected tag) x p code ∈ catalogue tag)
    (hlocal : ∀ tag phase rank p, IsLocallyConstant (fun x => selected tag phase rank x p))
    (hshift : ∀ tag phase rank g x p,
      selected tag phase rank (shiftFree g x) (g + p) = selected tag phase rank x p)
    (extra : FreeBinaryShift 4 → Site 4 → Extra)
    (hExtraLocal : ∀ p, IsLocallyConstant (fun x => extra x p))
    (hExtraShift : ∀ g x p, extra (shiftFree g x) (g + p) = extra x p)
    (margin : ℕ) (hM : ∀ C ∈ P, ∀ j : Fin 4, (C j : ℕ) ∣ M) (negative : I → Bool)
    (hmesh : ∀ tag i, (boxes tag i : ℕ) ≤ F.scale) (hL : reach + 12 * F.scale ≤ L)
    (hW : 3 * F.scale + (base + M + h0) ≤ L)
    (hexcl : ∀ x tag phase, MarkedPlaneExclusion (MacroGridFaceMarked (F.boxAt x) (boxes tag) phase reach margin))
    (hcandidate : ∀ tag x p, actualRunCandidateCodes F (boxes tag) reach margin x p ⊆ codes tag)
    (family : Y → RelativeProtectedPacketFamily P movie regionWindow extent pitch clearance)
    (Allowed : (ActualSourceCurrentKey F boxes codes catalogue L × Extra) → Y → Prop)
    (hwindow : regionWindow ≤ L) (hA : endpointA * F.scale ≤ L)
    (hexists : ∀ x p, ∃ certificate : Y,
      Allowed (actualSourceCurrentKey F boxes selected codes catalogue hbound L x p, extra x p) certificate ∧
      (∀ center ∈ (family certificate).centers, ∀ i,
        p i + center i ∈ actualEndpointLevels F x endpointA p i) ∧
      (family certificate).PhysicalDirectional F x p terminal g0 B0 G ∧
      ∀ D, (family certificate).positiveRegion.normalizedVector F x p D =
        taggedActualSourceTarget (reach := reach) F boxes selected margin hM negative x p D) :
    ∃ chosen : FreeBinaryShift 4 → Site 4 → Y,
      (∀ x p, Allowed (actualSourceCurrentKey F boxes selected codes catalogue hbound L x p, extra x p) (chosen x p) ∧
        (∀ center ∈ (family (chosen x p)).centers, ∀ i,
          p i + center i ∈ actualEndpointLevels F x endpointA p i) ∧
        (family (chosen x p)).PhysicalDirectional F x p terminal g0 B0 G ∧
        ∀ D, (family (chosen x p)).positiveRegion.normalizedVector F x p D =
          taggedActualSourceTarget (reach := reach) F boxes selected margin hM negative x p D) ∧
      (∀ p, IsLocallyConstant (fun x => chosen x p)) ∧
      (∀ g x p, chosen (shiftFree g x) (g + p) = chosen x p) ∧
      ∃ S : Finset Y, ∀ x p, chosen x p ∈ S := by
  let key := fun x p => (actualSourceCurrentKey F boxes selected codes catalogue hbound L x p, extra x p)
  let current := fun xp : FreeBinaryShift 4 × Site 4 =>
    taggedActualSourceTarget (reach := reach) F boxes selected margin hM negative xp.1 xp.2
  have hcongr : ∀ xp yq : FreeBinaryShift 4 × Site 4, key xp.1 xp.2 = key yq.1 yq.2 → current xp = current yq := by
    intro xp yq he
    funext D
    exact taggedActualSourceTarget_congr F boxes selected codes catalogue hbound margin hM negative
      hmesh hL hW hexcl hcandidate (congrArg Prod.fst he) D
  let target := realizedKeyTarget (fun xp : FreeBinaryShift 4 × Site 4 => key xp.1 xp.2) current
  have htarget (x : FreeBinaryShift 4) (p : Site 4) : target (key x p) = current (x, p) :=
    realizedKeyTarget_readback _ current hcongr (x, p)
  have hkl (p : Site 4) : IsLocallyConstant (fun x => key x p) :=
    (actualSourceCurrentKey_isLocallyConstant F boxes selected codes catalogue hbound L hlocal p).prodMk (hExtraLocal p)
  have hks (g : Site 4) (x : FreeBinaryShift 4) (p : Site 4) : key (shiftFree g x) (g + p) = key x p := by
    exact Prod.ext (actualSourceCurrentKey_translate F boxes selected codes catalogue hbound L hshift g x p)
      (hExtraShift g x p)
  have hpoint (x : FreeBinaryShift 4) (p : Site 4) : ∃ certificate : Y,
      Allowed (key x p) certificate ∧
      (∀ center ∈ (family certificate).centers, ∀ i,
        p i + center i ∈ actualEndpointLevels F x endpointA p i) ∧
      (family certificate).PhysicalDirectional F x p terminal g0 B0 G ∧
      ∀ D, (family certificate).positiveRegion.normalizedVector F x p D = target (key x p) D := by
    obtain ⟨certificate, hallow, hreal, hphysical, hvector⟩ := hexists x p
    refine ⟨certificate, hallow, hreal, hphysical, ?_⟩
    intro D
    rw [htarget]
    exact hvector D
  obtain ⟨chosen, hchosen, hl, hs, hfinite⟩ :=
    exists_coherent_directional_protected_family_selection F key hkl hks family Allowed target hwindow hA hpoint
  refine ⟨chosen, ?_, hl, hs, hfinite⟩
  intro x p
  obtain ⟨ha, hr, hd, hv⟩ := hchosen x p
  refine ⟨ha, hr, hd, ?_⟩
  intro D
  rw [htarget] at hv
  exact hv D

end ContinuousRectangleTilings
