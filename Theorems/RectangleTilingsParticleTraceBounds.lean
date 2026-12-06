import Theorems.RectangleTilingsParticlePresentation
import Mathlib.Data.Multiset.Powerset

/-!
# Uniform bounds for positive particle traces

For a fixed period and endpoint particle count there are finitely many
endpoint inventories. Finite maxima control both the number of primitive
replacements and the largest inventory visited.
-/

set_option autoImplicit false
noncomputable section

namespace ContinuousRectangleTilings.TypedParticle

/-- A trace records its exact length and the largest inventory it visits. -/
inductive InventoryTrace {M : ℕ+} (r : Inventory M → Inventory M → Prop) :
    ℕ → ℕ → Inventory M → Inventory M → Prop
  | nil (s : Inventory M) : InventoryTrace r 0 s.card s s
  | append {s t u : Inventory M} {n K : ℕ} : InventoryTrace r n K s t →
      ContextReplacement r t u → InventoryTrace r (n + 1) (max K u.card) s u

theorem exists_inventoryTrace {M : ℕ+} {r : Inventory M → Inventory M → Prop}
    {s t : Inventory M} (h : Relation.ReflTransGen (ContextReplacement r) s t) :
    ∃ n K, InventoryTrace r n K s t := by
  induction h with
  | refl => exact ⟨0, s.card, .nil s⟩
  | tail _ hstep ih =>
    obtain ⟨n, K, htrace⟩ := ih
    exact ⟨_, _, htrace.append hstep⟩

theorem InventoryTrace.endpoint_card_le {M : ℕ+} {r : Inventory M → Inventory M → Prop}
    {n K : ℕ} {s t : Inventory M} (h : InventoryTrace r n K s t) :
    s.card ≤ K ∧ t.card ≤ K := by
  induction h with
  | nil => exact ⟨le_rfl, le_rfl⟩
  | append htrace _ ih => exact ⟨ih.1.trans (le_max_left _ _), le_max_right _ _⟩

def boundedInventories (M : ℕ+) (N : ℕ) : Finset (Inventory M) :=
  (N • (Finset.univ : Finset (TypeAtPeriod M)).val).powerset.toFinset

theorem mem_boundedInventories_of_card_le {M : ℕ+} {N : ℕ} {s : Inventory M} (hs : s.card ≤ N) :
    s ∈ boundedInventories M N := by
  classical
  apply Multiset.mem_toFinset.mpr
  apply Multiset.mem_powerset.mpr
  apply Multiset.le_iff_count.mpr
  intro t
  let univ : Multiset (TypeAtPeriod M) := (Finset.univ : Finset (TypeAtPeriod M)).val
  have hu : univ.count t = 1 := by
    apply (Multiset.nodup_iff_count_eq_one.mp (Finset.univ : Finset (TypeAtPeriod M)).nodup)
    exact Finset.mem_univ _
  have hc (n : ℕ) : (n • univ).count t = n := by
    induction n with
    | zero => simp
    | succ n ih =>
      rw [succ_nsmul, Multiset.count_add, ih, hu]
  change Multiset.count t s ≤ (N • univ).count t
  rw [hc]
  exact (Multiset.count_le_card t s).trans hs

/-- One length and one workspace-inventory bound suffice for every pair
of bounded endpoint inventories that is reachable. -/
theorem exists_uniform_inventoryTrace_bounds (M : ℕ+) (N : ℕ)
    (r : Inventory M → Inventory M → Prop) :
    ∃ L K : ℕ, ∀ s t : Inventory M, s.card ≤ N → t.card ≤ N →
      Relation.ReflTransGen (ContextReplacement r) s t →
      ∃ n ≤ L, ∃ B ≤ K, InventoryTrace r n B s t := by
  classical
  let family := boundedInventories M N
  let reachable := (family ×ˢ family).filter (fun p => Relation.ReflTransGen (ContextReplacement r) p.1 p.2)
  have htr (p : ↥reachable) : ∃ n K, InventoryTrace r n K p.val.1 p.val.2 :=
    exists_inventoryTrace (Finset.mem_filter.mp p.property).2
  choose len peak verified using htr
  let L := reachable.attach.sup len
  let K := reachable.attach.sup peak
  refine ⟨L, K, fun s t hs ht hp => ?_⟩
  have hmem : (s, t) ∈ reachable := Finset.mem_filter.mpr
    ⟨Finset.mem_product.mpr ⟨mem_boundedInventories_of_card_le hs, mem_boundedInventories_of_card_le ht⟩, hp⟩
  let pair : ↥reachable := ⟨(s, t), hmem⟩
  exact ⟨len pair, Finset.le_sup (Finset.mem_attach reachable pair), peak pair,
    Finset.le_sup (Finset.mem_attach reachable pair), verified pair⟩

theorem exists_uniform_equal_charge_trace_bounds {P : Finset (Box 3)} (M : ℕ+) (N : ℕ) :
    ∃ L K : ℕ, ∀ s t : Inventory M, s.card ≤ N → t.card ≤ N →
      Ideal.Quotient.mk (rectangleChargeIdeal P) (inventoryPolynomial M s) =
        Ideal.Quotient.mk (rectangleChargeIdeal P) (inventoryPolynomial M t) →
      ∃ n ≤ L, ∃ B ≤ K, InventoryTrace (Replacement P M) n B s t := by
  obtain ⟨L, K, h⟩ := exists_uniform_inventoryTrace_bounds M N (Replacement P M)
  exact ⟨L, K, fun s t hs ht he => h s t hs ht (contextPath_of_equal_charge M s t he)⟩

end ContinuousRectangleTilings.TypedParticle
