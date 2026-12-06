import Theorems.RectangleTilingsChosenActiveRunRequests

/-!
# Joint variant-tagged active request scheduling and literal positive union

The outer finite tag prevents collisions between natural descriptor codes
for different macroboxes. Actual owner packing gives the joint density;
one coloring schedules all variants simultaneously. Positive carrier
certificates then give an exact owner-vector sum for every finite union.
-/

set_option autoImplicit false
noncomputable section

namespace ContinuousRectangleTilings

open scoped BigOperators Topology Classical

def taggedRunRequestCode {v : ℕ} (variant : Fin v) (code : ℕ) : ℕ := Encodable.encode (variant, code)

theorem taggedRunRequestCode_injective {v : ℕ} : Function.Injective (fun p : Fin v × ℕ => taggedRunRequestCode p.1 p.2) := by
  intro a b he
  exact Encodable.encode_injective he

theorem decode_taggedRunRequestCode {v : ℕ} (variant : Fin v) (code : ℕ) :
    (Encodable.decode (taggedRunRequestCode variant code) : Option (Fin v × ℕ))=some (variant, code) :=
  Encodable.encodek _

def taggedRunRequests {v : ℕ} (requests : Fin v → FreeBinaryShift 4 → Site 4 → Finset ℕ)
    (x : FreeBinaryShift 4) (anchor : Site 4) : Finset ℕ :=
  Finset.univ.biUnion (fun variant => (requests variant x anchor).image (taggedRunRequestCode variant))

theorem mem_taggedRunRequests {v : ℕ} (requests : Fin v → FreeBinaryShift 4 → Site 4 → Finset ℕ)
    (x : FreeBinaryShift 4) (anchor : Site 4) (variant : Fin v) {code : ℕ} (hc : code ∈ requests variant x anchor) :
    taggedRunRequestCode variant code ∈ taggedRunRequests requests x anchor :=
  Finset.mem_biUnion.mpr ⟨variant, Finset.mem_univ _, Finset.mem_image.mpr ⟨code, hc, rfl⟩⟩

theorem taggedRunRequests_isLocallyConstant {v : ℕ}
    (requests : Fin v → FreeBinaryShift 4 → Site 4 → Finset ℕ)
    (hlocal : ∀ variant p, IsLocallyConstant (fun x => requests variant x p)) (anchor : Site 4) :
    IsLocallyConstant (fun x => taggedRunRequests requests x anchor) := by
  apply (IsLocallyConstant.iff_eventually_eq _).mpr
  intro x
  have h (variant : Fin v) : ∀ᶠ y in 𝓝 x, requests variant y anchor=requests variant x anchor :=
    (hlocal variant anchor).eventually_eq x
  filter_upwards [Filter.eventually_all.mpr h] with y hy
  apply Finset.biUnion_congr rfl
  intro variant _
  rw [hy variant]

theorem taggedRunRequests_translate {v : ℕ}
    (requests : Fin v → FreeBinaryShift 4 → Site 4 → Finset ℕ)
    (hshift : ∀ variant g x p, requests variant (shiftFree g x) (g+p)=requests variant x p)
    (g anchor : Site 4) (x : FreeBinaryShift 4) :
    taggedRunRequests requests (shiftFree g x) (g+anchor)=taggedRunRequests requests x anchor := by
  apply Finset.biUnion_congr rfl
  intro variant _
  rw [hshift]

theorem taggedRunRequests_card_le {v : ℕ}
    (requests : Fin v → FreeBinaryShift 4 → Site 4 → Finset ℕ) (bound : Fin v → ℕ)
    (hbound : ∀ variant x p, (requests variant x p).card ≤ bound variant) (x : FreeBinaryShift 4) (anchor : Site 4) :
    (taggedRunRequests requests x anchor).card ≤ ∑ variant, bound variant := by
  unfold taggedRunRequests
  calc
    _ ≤ ∑ variant, ((requests variant x anchor).image (taggedRunRequestCode variant)).card := Finset.card_biUnion_le
    _ ≤ ∑ variant, bound variant := Finset.sum_le_sum (fun variant _ => Finset.card_image_le.trans (hbound variant x anchor))

theorem taggedRunRequests_canonical {nearFactor gap v : ℕ} (F : RegulatedFaceFamily 4 nearFactor gap)
    (requests : Fin v → FreeBinaryShift 4 → Site 4 → Finset ℕ)
    (hcanonical : ∀ variant x p, (requests variant x p).Nonempty → (F.boxAt x p).lower=p)
    (x : FreeBinaryShift 4) (anchor : Site 4) (hne : (taggedRunRequests requests x anchor).Nonempty) :
    (F.boxAt x anchor).lower=anchor := by
  obtain ⟨code, hc⟩ := hne
  obtain ⟨variant, _, hc⟩ := Finset.mem_biUnion.mp hc
  obtain ⟨k, hk, _⟩ := Finset.mem_image.mp hc
  exact hcanonical variant x anchor ⟨k, hk⟩

theorem taggedRunRequests_actual_chart_bound {nearFactor gap v : ℕ} (F : RegulatedFaceFamily 4 nearFactor gap)
    (requests : Fin v → FreeBinaryShift 4 → Site 4 → Finset ℕ) (bound : Fin v → ℕ)
    (hbound : ∀ variant x p, (requests variant x p).card ≤ bound variant)
    (hcanonical : ∀ variant x p, (requests variant x p).Nonempty → (F.boxAt x p).lower=p)
    (x : FreeBinaryShift 4) (center : Site 4) :
    (requestChart (taggedRunRequests requests x) F.scale center).card ≤ actualCoarseChartBound 4 1*(∑ variant, bound variant) :=
  actual_owner_requestChart_card_le F x _ _ (taggedRunRequests_canonical F requests hcanonical x)
    (taggedRunRequests_card_le requests bound hbound x) center

abbrev TaggedActualRunRequestIndex {v : ℕ} (requests : Fin v → FreeBinaryShift 4 → Site 4 → Finset ℕ) (x : FreeBinaryShift 4) :=
  Σ anchor : Site 4, ↥(taggedRunRequests requests x anchor)

theorem taggedActualRunRequestIndex_pair_injective {v : ℕ}
    (requests : Fin v → FreeBinaryShift 4 → Site 4 → Finset ℕ) (x : FreeBinaryShift 4) :
    Function.Injective (fun r : TaggedActualRunRequestIndex requests x => (r.1, r.2.val)) := by
  rintro ⟨p, k⟩ ⟨q, l⟩ he
  have hp : p=q := congrArg Prod.fst he
  cases hp
  have hk : k=l := Subtype.ext (congrArg Prod.snd he)
  cases hk
  rfl

theorem exists_joint_tagged_run_coloring {nearFactor gap v : ℕ} (F : RegulatedFaceFamily 4 nearFactor gap)
    (requests : Fin v → FreeBinaryShift 4 → Site 4 → Finset ℕ) (bound : Fin v → ℕ) (C L : ℕ) (hL : C+1 ≤ L)
    (hlocal : ∀ variant p, IsLocallyConstant (fun x => requests variant x p))
    (hshift : ∀ variant g x p, requests variant (shiftFree g x) (g+p)=requests variant x p)
    (hbound : ∀ variant x p, (requests variant x p).card ≤ bound variant)
    (hcanonical : ∀ variant x p, (requests variant x p).Nonempty → (F.boxAt x p).lower=p) :
    ∃ color : FreeBinaryShift 4 → Site 4 → ℕ → ℕ,
      (∀ p k, IsLocallyConstant (fun x => color x p k)) ∧
      (∀ g x p k, color (shiftFree g x) (g+p) k=color x p k) ∧
      (∀ x p k, k ∈ taggedRunRequests requests x p → color x p k < (2*L)^4*(actualCoarseChartBound 4 1*(∑ t, bound t))) ∧
      (∀ x p q k l, k ∈ taggedRunRequests requests x p → l ∈ taggedRunRequests requests x q →
        CoordinateDistLE (C*F.scale) p q → (p,k)≠(q,l) → color x p k≠color x q l) := by
  apply exists_continuous_actual_owner_slot_coloring F C L (∑ t, bound t) hL (taggedRunRequests requests)
  · exact taggedRunRequests_isLocallyConstant requests hlocal
  · exact fun g x p => taggedRunRequests_translate requests hshift g p x
  · exact taggedRunRequests_canonical F requests hcanonical
  · exact taggedRunRequests_card_le requests bound hbound

/-- All finite macro variants share one genuine request schedule. Actual
positive packet carriers then give the exact literal owner-vector union. -/
theorem exists_joint_tagged_positive_run_overlay
    {nearFactor gap v slots extent clearance pitch guard K : ℕ} {P : Finset (Box 4)}
    (F : RegulatedFaceFamily 4 nearFactor gap) (requests : Fin v → FreeBinaryShift 4 → Site 4 → Finset ℕ) (bound : Fin v → ℕ)
    (hlocal : ∀ variant p, IsLocallyConstant (fun x => requests variant x p))
    (hshift : ∀ variant g x p, requests variant (shiftFree g x) (g+p)=requests variant x p)
    (hbound : ∀ variant x p, (requests variant x p).card ≤ bound variant)
    (hcanonical : ∀ variant x p, (requests variant x p).Nonempty → (F.boxAt x p).lower=p)
    (hfactor : 28 ≤ nearFactor) (hclear : extent ≤ clearance)
    (hgap : extent+globalRunPrivateExtent slots clearance pitch ≤ gap) :
    ∃ color : FreeBinaryShift 4 → Site 4 → ℕ → ℕ,
      (∀ p k, IsLocallyConstant (fun x => color x p k)) ∧
      (∀ g x p k, color (shiftFree g x) (g+p) k=color x p k) ∧
      ∀ x (count : TaggedActualRunRequestIndex requests x → ℕ) (_hcount : ∀ r, count r ≤ K)
        (carrier : (Σ r : TaggedActualRunRequestIndex requests x, Fin (count r)) → GlobalRunCarrier F x P slots extent clearance pitch guard)
        (_hanchor : ∀ r k, (carrier ⟨r,k⟩).negativeOwner.lower=r.1)
        (_hslot : ∀ r k, (carrier ⟨r,k⟩).slot=color x r.1 r.2.val*K+k.val)
        (s : Finset (Σ r : TaggedActualRunRequestIndex requests x, Fin (count r))),
        FiniteRegionTiling P (s.biUnion (fun u => (carrier u).box.finsetCells)) ∧
          ∀ H, actualCarrierVector F x P (s.biUnion (fun u => (carrier u).box.finsetCells)) H =
            ∑ u ∈ s, actualCarrierVector F x P (carrier u).box.finsetCells H := by
  obtain ⟨color, hcolorlocal, hcolorshift, _, hnear⟩ := exists_joint_tagged_run_coloring F requests bound 14 15 (by omega)
    hlocal hshift hbound hcanonical
  refine ⟨color, hcolorlocal, hcolorshift, ?_⟩
  intro x count hcount carrier hanchor hslot s
  apply global_colored_positive_run_union (fun r => r.1) (fun r => color x r.1 r.2.val) count K hcount _
    carrier hanchor hslot hfactor hclear hgap s
  intro r t hne hdist
  exact hnear x r.1 t.1 r.2.val t.2.val r.2.property t.2.property hdist
    (fun he => hne (taggedActualRunRequestIndex_pair_injective requests x he))

end ContinuousRectangleTilings
