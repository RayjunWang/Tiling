import Theorems.RectangleTilingsCausalOutsideConstruction
import Theorems.RectangleTilingsPreselectedBatchParking

/-! Allocate finite lane addresses before the actual source counts.
Every prefix uses the same address and residue correction for a port. -/

set_option autoImplicit false
set_option maxHeartbeats 5000000
noncomputable section

namespace ContinuousRectangleTilings.ProjectedArray.OutsideCellBatch

open scoped Classical

variable {M : ℕ+} {movie : Fin 4} {start finish : ℤ}
  {C : LiteralMovieChronology start finish M} {base : Finset (Site 3)}
  (D : ∀ k : Fin C.count, OutsideCellBatch C movie base k)

def bankSlot {cells ports : ℕ} (hTime : C.count ≤ cells)
    (hCount : ∀ k : Fin C.count, (D k).count ≤ ports) : Key D ↪ Fin cells × Fin ports where
  toFun p := ⟨p.1.castLE hTime, p.2.castLE (hCount p.1)⟩
  inj' := by
    rintro ⟨i, p⟩ ⟨j, q⟩ h
    have he : i = j := Fin.ext (congrArg (fun k : Fin cells × Fin ports => k.1.val) h)
    subst j
    have hePort : p = q := Fin.ext (congrArg (fun k : Fin cells × Fin ports => k.2.val) h)
    subst q
    rfl

variable {τ : Type}

def bankSources (key : Key D ↪ τ) (default : τ → PeriodicMovieClip M movie) :
    τ → PeriodicMovieClip M movie :=
  Function.extend key (fun p => (originalAt D p).outgoing) default

theorem bankSources_at (key : Key D ↪ τ) (default : τ → PeriodicMovieClip M movie) (p : Key D) :
    bankSources D key default (key p) = (originalAt D p).outgoing :=
  key.injective.extend_apply _ _ _

def activeBankKeys (key : Key D ↪ τ) (k : ℕ) : Finset τ :=
  ((Finset.univ : Finset (Key D)).filter (fun p => p.1.val < k)).map key

theorem priorFootprint_from_preselectedBank
    {κ : Type} {mesh : ℕ+} {phase : Site 3} {A : HalfOpenLatticeBox 3}
    {I : Finset τ} {J : Finset κ} {O : κ → HalfOpenLatticeBox 3} {side gap margin : ℕ}
    (L : PreselectedTransverseLanes mesh phase A I J O side gap margin)
    (key : Key D ↪ τ) (default : τ → PeriodicMovieClip M movie) (slack k : ℕ)
    (hRead : ∀ p : Key D, p.1.val < k →
      (parkedAt D p).outgoing.footprint =
        (((originalAt D p).outgoing).translateFootprint
          (L.sourceShift slack (bankSources D key default) (key p))).footprint) :
    priorFootprint D k = (activeBankKeys D key k).biUnion
      (fun q => ((bankSources D key default q).translateFootprint
        (L.sourceShift slack (bankSources D key default) q)).footprint.finsetCells) := by
  rw [priorFootprint_keys]
  ext u
  simp only [activeBankKeys, Finset.mem_biUnion, Finset.mem_map, Finset.mem_filter,
    Finset.mem_univ, true_and]
  constructor
  · rintro ⟨p, hp, hu⟩
    refine ⟨key p, ⟨p, hp, rfl⟩, ?_⟩
    rwa [bankSources_at, ← hRead p hp]
  · rintro ⟨q, ⟨p, hp, rfl⟩, hu⟩
    refine ⟨p, hp, ?_⟩
    rwa [bankSources_at, ← hRead p hp] at hu

end ContinuousRectangleTilings.ProjectedArray.OutsideCellBatch
