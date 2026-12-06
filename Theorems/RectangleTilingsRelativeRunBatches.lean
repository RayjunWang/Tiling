import Theorems.RectangleTilingsRelativePacketSelection

/-!
# Actual candidate colors schedule positive relative packet batches

Each bounded batch is anchored at the negative owner's lower corner.
Actual candidate colors determine distinct flattened packet slots.
The resulting literal original-tile union has the exact summed owner
fragment vector.
-/

set_option autoImplicit false
noncomputable section

namespace ContinuousRectangleTilings

open scoped BigOperators Topology Classical

structure RelativeRunPacketBatch (P : Finset (Box 4)) (window slots extent clearance pitch guard K : ℕ) where
  count : ℕ
  count_le : count ≤ K
  packet : Fin count → RelativeRunPacket P window slots extent clearance pitch guard
  negative_anchor : ∀ k, (packet k).negativeOwner.lower = 0

def RelativeRunPacketBatch.IsRealized {nearFactor gap window slots extent clearance pitch guard K : ℕ}
    {P : Finset (Box 4)} (batch : RelativeRunPacketBatch P window slots extent clearance pitch guard K)
    (F : RegulatedFaceFamily 4 nearFactor gap) (x : FreeBinaryShift 4) (p : Site 4) : Prop :=
  ∀ k, (batch.packet k).IsRealized F x p

def RelativeRunPacketBatch.SlotsAgree {window slots extent clearance pitch guard K : ℕ}
    {P : Finset (Box 4)} (batch : RelativeRunPacketBatch P window slots extent clearance pitch guard K) (color : ℕ) : Prop :=
  ∀ k, (batch.packet k).slot = color*K+k.val

theorem RelativeRunPacketBatch.isRealized_congr {nearFactor gap window slots extent clearance pitch guard K : ℕ}
    {P : Finset (Box 4)} (batch : RelativeRunPacketBatch P window slots extent clearance pitch guard K)
    (F : RegulatedFaceFamily 4 nearFactor gap) {x y : FreeBinaryShift 4} {p q : Site 4}
    (he : normalizedCoarseChartCode F window x p = normalizedCoarseChartCode F window y q) :
    batch.IsRealized F x p ↔ batch.IsRealized F y q := by
  exact forall_congr' (fun k => (batch.packet k).isRealized_congr F he)

def RelativeRunPacketBatch.empty (P : Finset (Box 4)) (window slots extent clearance pitch guard K : ℕ) :
    RelativeRunPacketBatch P window slots extent clearance pitch guard K where
  count := 0
  count_le := Nat.zero_le _
  packet := Fin.elim0
  negative_anchor := by intro k; exact Fin.elim0 k

def RelativeRunPacketBatch.ofGlobalCarriers
    {nearFactor gap window slots extent clearance pitch guard K n : ℕ} {P : Finset (Box 4)}
    {F : RegulatedFaceFamily 4 nearFactor gap} {x : FreeBinaryShift 4}
    (carrier : Fin n → GlobalRunCarrier F x P slots extent clearance pitch guard) (anchor : Site 4)
    (hcount : n ≤ K) (hanchor : ∀ k, (carrier k).negativeOwner.lower = anchor)
    (hsource : ∀ k u, u ∈ (carrier k).source → CoordinateDistLE window u anchor) :
    RelativeRunPacketBatch P window slots extent clearance pitch guard K where
  count := n
  count_le := hcount
  packet k := (carrier k).normalize anchor (hsource k)
  negative_anchor := by
    intro k
    change -anchor+(carrier k).negativeOwner.lower = 0
    rw [hanchor k, neg_add_cancel]

theorem RelativeRunPacketBatch.ofGlobalCarriers_isRealized
    {nearFactor gap window slots extent clearance pitch guard K n : ℕ} {P : Finset (Box 4)}
    {F : RegulatedFaceFamily 4 nearFactor gap} {x : FreeBinaryShift 4}
    (carrier : Fin n → GlobalRunCarrier F x P slots extent clearance pitch guard) (anchor : Site 4)
    (hcount : n ≤ K) (hanchor : ∀ k, (carrier k).negativeOwner.lower = anchor)
    (hsource : ∀ k u, u ∈ (carrier k).source → CoordinateDistLE window u anchor) :
    (ofGlobalCarriers carrier anchor hcount hanchor hsource).IsRealized F x anchor := by
  intro k
  exact (carrier k).normalize_isRealized anchor (hsource k)

theorem RelativeRunPacketBatch.ofGlobalCarriers_slotsAgree
    {nearFactor gap window slots extent clearance pitch guard K n : ℕ} {P : Finset (Box 4)}
    {F : RegulatedFaceFamily 4 nearFactor gap} {x : FreeBinaryShift 4}
    (carrier : Fin n → GlobalRunCarrier F x P slots extent clearance pitch guard) (anchor : Site 4)
    (hcount : n ≤ K) (hanchor : ∀ k, (carrier k).negativeOwner.lower = anchor)
    (hsource : ∀ k u, u ∈ (carrier k).source → CoordinateDistLE window u anchor) (color : ℕ)
    (hslot : ∀ k, (carrier k).slot = color*K+k.val) :
    (ofGlobalCarriers carrier anchor hcount hanchor hsource).SlotsAgree color := hslot

abbrev ActualRunCandidateIndex {nearFactor gap : ℕ}
    (F : RegulatedFaceFamily 4 nearFactor gap) (R : Box 4) (reach margin : ℕ) (x : FreeBinaryShift 4) :=
  Σ p : Site 4, ↥(actualRunCandidateCodes F R reach margin x p)

theorem actualRunCandidateIndex_pair_injective {nearFactor gap : ℕ}
    (F : RegulatedFaceFamily 4 nearFactor gap) (R : Box 4) (reach margin : ℕ) (x : FreeBinaryShift 4) :
    Function.Injective (fun r : ActualRunCandidateIndex F R reach margin x => (r.1, r.2.val)) := by
  rintro ⟨p, k⟩ ⟨q, l⟩ he
  have hp : p=q := congrArg Prod.fst he
  cases hp
  have hk : k=l := Subtype.ext (congrArg Prod.snd he)
  cases hk
  rfl

/-- The schedule comes from the actual all-phase candidate field. The
metadata premises are literal positive packet witnesses, without a
postulated uniform graph-degree or request-density bound. -/
theorem exists_actual_candidate_positive_batch_schedule
    {nearFactor gap reach window slots extent clearance pitch guard K : ℕ}
    {P : Finset (Box 4)} (F : RegulatedFaceFamily 4 nearFactor gap) (R : Box 4) (margin A : ℕ)
    (hmesh : ∀ i, (R i : ℕ) ≤ F.scale) (hreach : reach ≤ A*F.scale)
    (hexcl : ∀ x phase, MarkedPlaneExclusion (MacroGridFaceMarked (F.boxAt x) R phase reach margin))
    (hfactor : 28 ≤ nearFactor) (hclear : extent ≤ clearance)
    (hgap : extent+globalRunPrivateExtent slots clearance pitch ≤ gap) :
    ∃ color : FreeBinaryShift 4 → Site 4 → ℕ → ℕ,
      (∀ p k, IsLocallyConstant (fun x => color x p k)) ∧
      (∀ g x p k, color (shiftFree g x) (g+p) k = color x p k) ∧
      (∀ x p k, k ∈ actualRunCandidateCodes F R reach margin x p →
        color x p k < 30^4*(actualCoarseChartBound 4 1*(volume R*incomingRunTransferLoadBound 4 A))) ∧
      ∀ x (batch : ActualRunCandidateIndex F R reach margin x → RelativeRunPacketBatch P window slots extent clearance pitch guard K)
        (hreal : ∀ r, (batch r).IsRealized F x r.1)
        (_hslots : ∀ r, (batch r).SlotsAgree (color x r.1 r.2.val))
        (s : Finset (Σ r : ActualRunCandidateIndex F R reach margin x, Fin (batch r).count)),
        let carrier := fun u : (Σ r : ActualRunCandidateIndex F R reach margin x, Fin (batch r).count) =>
          ((batch u.1).packet u.2).toGlobalCarrier F x u.1.1 (hreal u.1 u.2)
        FiniteRegionTiling P (s.biUnion (fun u => (carrier u).box.finsetCells)) ∧
          ∀ D, actualCarrierVector F x P (s.biUnion (fun u => (carrier u).box.finsetCells)) D =
            ∑ u ∈ s, actualCarrierVector F x P (carrier u).box.finsetCells D := by
  obtain ⟨color, hlocal, hshift, hbound, hnear⟩ :=
    exists_continuous_actual_run_candidate_coloring F R margin A 14 15 (by omega) hmesh hreach hexcl
  refine ⟨color, hlocal, hshift, ?_, ?_⟩
  · simpa only [show 2*15 = 30 by omega] using hbound
  · intro x batch hreal hslots s
    let carrier := fun u : (Σ r : ActualRunCandidateIndex F R reach margin x, Fin (batch r).count) =>
      ((batch u.1).packet u.2).toGlobalCarrier F x u.1.1 (hreal u.1 u.2)
    apply global_colored_positive_run_union (fun r => r.1) (fun r => color x r.1 r.2.val)
      (fun r => (batch r).count) K (fun r => (batch r).count_le) _ carrier _ _ hfactor hclear hgap s
    · intro r t hne hdist
      exact hnear x r.1 t.1 r.2.val t.2.val r.2.property t.2.property hdist
        (fun he => hne (actualRunCandidateIndex_pair_injective F R reach margin x he))
    · intro r k
      change r.1+((batch r).packet k).negativeOwner.lower = r.1
      rw [(batch r).negative_anchor k, add_zero]
    · intro r k
      exact hslots r k

/-- A full finite positive packet family preserves its literal balancing
certificate across equal source charts. Packets may meet different faces
and have different negative owners. -/
theorem relative_run_packet_family_balance_transport
    {nearFactor gap window slots extent clearance pitch guard n : ℕ} {P : Finset (Box 4)}
    (F : RegulatedFaceFamily 4 nearFactor gap) {x y : FreeBinaryShift 4} {p q : Site 4}
    (he : normalizedCoarseChartCode F window x p = normalizedCoarseChartCode F window y q)
    (packet : Fin n → RelativeRunPacket P window slots extent clearance pitch guard)
    (hx : ∀ k, (packet k).IsRealized F x p) (hy : ∀ k, (packet k).IsRealized F y q)
    (U : Finset (Site 4)) (hU : ∀ u ∈ U, CoordinateDistLE window u p)
    (hbalance : ∀ D : HalfOpenLatticeBox 4,
      (∑ k, normalizedActualCarrierVector F x P p ((packet k).toGlobalCarrier F x p (hx k)).box.finsetCells (D.translate p)) =
        normalizedActualCarrierVector F x P p U (D.translate p)) :
    ∀ D : HalfOpenLatticeBox 4,
      (∑ k, normalizedActualCarrierVector F y P q ((packet k).toGlobalCarrier F y q (hy k)).box.finsetCells (D.translate q)) =
        normalizedActualCarrierVector F y P q (U.image (fun u => q-p+u)) (D.translate q) := by
  intro D
  calc
    _ = ∑ k, normalizedActualCarrierVector F x P p ((packet k).toGlobalCarrier F x p (hx k)).box.finsetCells (D.translate p) := by
      apply Finset.sum_congr rfl
      intro k _
      exact (packet k).realizations_normalized_vector F he (hx k) (hy k) D
    _ = normalizedActualCarrierVector F x P p U (D.translate p) := hbalance D
    _ = _ := by
      have h := normalizedActualCarrierVector_transport F he P U (D.translate p) hU
      rw [HalfOpenLatticeBox.translate_add, sub_add_cancel] at h
      exact h.symm

end ContinuousRectangleTilings
