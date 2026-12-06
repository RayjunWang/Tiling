import Mathlib.Algebra.BigOperators.Group.Finset.Defs
import Mathlib.Algebra.GCDMonoid.Finset
import Mathlib.Data.Nat.Prime.Basic
import Mathlib.Data.PNat.Basic
import Mathlib.Tactic.Abel
import Mathlib.Topology.Constructions
import Mathlib.Topology.Order

set_option autoImplicit false

namespace ContinuousRectangleTilings

open scoped BigOperators

abbrev Site (d : ℕ) := Fin d → ℤ
abbrev Box (d : ℕ) := Fin d → ℕ+
abbrev Offset {d : ℕ} (R : Box d) := (i : Fin d) → Fin (R i : ℕ)

def offsetVector {d : ℕ} {R : Box d} (o : Offset R) : Site d :=
  fun i => ((o i).val : ℤ)

def shift {d : ℕ} {A : Type*} (g : Site d) (x : Site d → A) : Site d → A :=
  fun u => x (u - g)

def IsFree {d : ℕ} (x : Site d → Bool) : Prop :=
  ∀ g : Site d, shift g x = x → g = 0

abbrev FreeBinaryShift (d : ℕ) := {x : Site d → Bool // IsFree x}

def shiftFree {d : ℕ} (g : Site d) (x : FreeBinaryShift d) : FreeBinaryShift d := by
  refine ⟨shift g x.val, ?_⟩
  intro k hk
  apply x.property k
  funext u
  have e := congrFun hk (u + g)
  change x.val ((u + g) - k - g) = x.val ((u + g) - g) at e
  have h : (u + g) - k - g = u - k := by abel
  have h' : (u + g) - g = u := by abel
  rw [h, h'] at e
  exact e

structure TileLabel {d : ℕ} (palette : Finset (Box d)) where
  tile : ↥palette
  offset : Offset tile.val

instance {d : ℕ} {palette : Finset (Box d)} : TopologicalSpace (TileLabel palette) := ⊥

instance {d : ℕ} {palette : Finset (Box d)} : DiscreteTopology (TileLabel palette) := ⟨rfl⟩

def IsTiling {d : ℕ} {palette : Finset (Box d)} (x : Site d → TileLabel palette) : Prop :=
  ∀ (u : Site d) (v : Offset (x u).tile.val),
    x (u - offsetVector (x u).offset + offsetVector v) = ⟨(x u).tile, v⟩

abbrev TilingSpace {d : ℕ} (palette : Finset (Box d)) :=
  {x : Site d → TileLabel palette // IsTiling x}

def shiftTiling {d : ℕ} {palette : Finset (Box d)}
    (g : Site d) (x : TilingSpace palette) : TilingSpace palette := by
  refine ⟨shift g x.val, ?_⟩
  intro u v
  change x.val (u - offsetVector (x.val (u - g)).offset + offsetVector v - g) =
    ⟨(x.val (u - g)).tile, v⟩
  have h : u - offsetVector (x.val (u - g)).offset + offsetVector v - g =
      u - g - offsetVector (x.val (u - g)).offset + offsetVector v := by abel
  rw [h]
  exact x.property (u - g) v

def HasContinuousTiling {d : ℕ} (palette : Finset (Box d)) : Prop :=
  ∃ f : FreeBinaryShift d → TilingSpace palette, Continuous f ∧
    ∀ (g : Site d) (x : FreeBinaryShift d), f (shiftFree g x) = shiftTiling g (f x)

def volume {d : ℕ} (R : Box d) : ℕ :=
  ∏ i : Fin d, (R i : ℕ)

def VolumeGCDOne {d : ℕ} (palette : Finset (Box d)) : Prop :=
  palette.gcd volume = 1

def TwoAxisCondition {d : ℕ} (palette : Finset (Box d)) : Prop :=
  ∀ (i j : Fin d), i ≠ j → ∀ (p q : ℕ), Nat.Prime p → Nat.Prime q →
    ∃ R ∈ palette, ¬ (p ∣ (R i : ℕ)) ∧ ¬ (q ∣ (R j : ℕ))

end ContinuousRectangleTilings
