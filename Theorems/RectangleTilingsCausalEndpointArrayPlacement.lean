import Theorems.RectangleTilingsChronologyEndpointPlacement
import Theorems.RectangleTilingsCapInventoryPhases

/-! Retain endpoint placement during the actual causal array updates.
Each birth adds a new origin tag, while waiting preserves the inventory. -/

set_option autoImplicit false
set_option maxHeartbeats 5400000
noncomputable section

namespace ContinuousRectangleTilings.ProjectedArray.EndpointArrayPlacement

open scoped Classical

variable {P : Finset (Box 4)} {movie : Fin 4} {scale : ℕ}
  {M : ℕ+} {events : ℕ} {room : MovieEndpointTag M events → HalfOpenLatticeBox 3}
  {reverse : Bool} {gap : ℕ} {stored born next : ArrayBoundary P movie scale}

theorem exists_preserved_after_birth
    (L : EndpointArrayPlacement room reverse gap stored) (R : EndpointArrayPlacement room reverse gap born)
    (hDis : Disjoint stored.carriers born.carriers)
    (hFresh : ∀ p ∈ stored.carriers, ∀ q ∈ born.carriers, (L.tag p).1 ≠ (R.tag q).1)
    (hKeys : next.carriers = stored.carriers ∪ born.carriers)
    (hOld : ∀ p ∈ stored.carriers, Nat.ModEq M (next.height p) (stored.height p))
    (hNew : ∀ p ∈ born.carriers, next.height p = born.height p) :
    ∃ X : EndpointArrayPlacement room reverse gap next,
      (∀ p ∈ stored.carriers, X.tag p = L.tag p) ∧ (∀ p ∈ born.carriers, X.tag p = R.tag p) := by
  let tag (p : ArrayCarrier P) := if p ∈ stored.carriers then L.tag p else R.tag p
  have hTagL (p : ArrayCarrier P) (hp : p ∈ stored.carriers) : tag p = L.tag p := if_pos hp
  have hTagR (p : ArrayCarrier P) (hp : p ∈ born.carriers) : tag p = R.tag p :=
    if_neg (fun hs => Finset.disjoint_left.mp hDis hs hp)
  have hMember (p : ArrayCarrier P) (hp : p ∈ next.carriers) :
      p ∈ stored.carriers ∨ p ∈ born.carriers := Finset.mem_union.mp (hKeys ▸ hp)
  let X : EndpointArrayPlacement room reverse gap next := {
    tag := tag
    side := by
      intro p hp
      rcases hMember p hp with hp | hp
      · rw [hTagL p hp]
        exact L.side p hp
      · rw [hTagR p hp]
        exact R.side p hp
    residue := by
      intro p hp
      rcases hMember p hp with hp | hp
      · rw [hTagL p hp]
        exact (L.residue p hp).trans (hOld p hp).symm
      · rw [hTagR p hp, hNew p hp]
        exact R.residue p hp
    nested := by
      intro p hp
      rcases hMember p hp with hp | hp
      · rw [hTagL p hp]
        exact L.nested p hp
      · rw [hTagR p hp]
        exact R.nested p hp
    sameRoomSeparated := by
      intro p hp q hq hne hSame
      change tag p = tag q at hSame
      rcases hMember p hp with hp | hp <;> rcases hMember q hq with hq | hq
      · rw [hTagL p hp, hTagL q hq] at hSame
        exact L.sameRoomSeparated hp hq hne hSame
      · rw [hTagL p hp, hTagR q hq] at hSame
        exact (hFresh p hp q hq (congrArg Prod.fst hSame)).elim
      · rw [hTagR p hp, hTagL q hq] at hSame
        exact (hFresh q hq p hp (congrArg Prod.fst hSame.symm)).elim
      · rw [hTagR p hp, hTagR q hq] at hSame
        exact R.sameRoomSeparated hp hq hne hSame
  }
  exact ⟨X, hTagL, hTagR⟩

/-- Only a cap tag or a strictly earlier tagged birth may be present
when the next actual cell begins. -/
def BeforeCell (room : MovieEndpointTag M events → HalfOpenLatticeBox 3)
    (reverse : Bool) (gap k : ℕ) (A : ArrayBoundary P movie scale) : Prop :=
  ∃ X : EndpointArrayPlacement room reverse gap A,
    ∀ p ∈ A.carriers, ∀ event : Fin events, (X.tag p).1 = some event → event.val < k

theorem beforeCell_wait {k : ℕ} (h : BeforeCell room reverse gap k stored) :
    BeforeCell room reverse gap (k + 1) stored := by
  obtain ⟨X, hAt⟩ := h
  exact ⟨X, fun p hp event he => (hAt p hp event he).trans_le (Nat.le_succ k)⟩

theorem beforeCell_of_cap (X : EndpointArrayPlacement room reverse gap stored)
    (hCap : ∀ p ∈ stored.carriers, (X.tag p).1 = none) :
    BeforeCell room reverse gap 0 stored := by
  refine ⟨X, fun p hp e he => ?_⟩
  rw [hCap p hp] at he
  cases he

theorem beforeCell_after_birth (event : Fin events)
    (hStored : BeforeCell room reverse gap event.val stored)
    (R : EndpointArrayPlacement room reverse gap born)
    (hOrigin : ∀ p ∈ born.carriers, (R.tag p).1 = some event)
    (hDis : Disjoint stored.carriers born.carriers)
    (hKeys : next.carriers = stored.carriers ∪ born.carriers)
    (hOld : ∀ p ∈ stored.carriers, Nat.ModEq M (next.height p) (stored.height p))
    (hNew : ∀ p ∈ born.carriers, next.height p = born.height p) :
    BeforeCell room reverse gap (event.val + 1) next := by
  obtain ⟨L, hEarlier⟩ := hStored
  have hFresh (p : ArrayCarrier P) (hp : p ∈ stored.carriers) (q : ArrayCarrier P) (hq : q ∈ born.carriers) :
      (L.tag p).1 ≠ (R.tag q).1 := by
    rw [hOrigin q hq]
    exact fun he => (Nat.lt_irrefl event.val) (hEarlier p hp event he)
  obtain ⟨X, hKeep, hBirth⟩ := exists_preserved_after_birth L R hDis hFresh hKeys hOld hNew
  refine ⟨X, ?_⟩
  intro p hp e he
  rw [hKeys] at hp
  rcases Finset.mem_union.mp hp with hp | hp
  · rw [hKeep p hp] at he
    exact (hEarlier p hp e he).trans_le (Nat.le_succ _)
  · rw [hBirth p hp, hOrigin p hp] at he
    rw [← Option.some.inj he]
    exact Nat.lt_succ_self _

theorem beforeCell_after_reflected_birth (event : Fin events)
    (hStored : BeforeCell room reverse gap event.val (stored.waitingDual M))
    (R : EndpointArrayPlacement room reverse gap (born.waitingDual M))
    (hOrigin : ∀ p ∈ born.carriers, (R.tag p).1 = some event)
    (hDis : Disjoint stored.carriers born.carriers)
    (hKeys : next.carriers = stored.carriers ∪ born.carriers)
    (hOld : ∀ p ∈ stored.carriers, Nat.ModEq M (next.height p) (stored.height p))
    (hNew : ∀ p ∈ born.carriers, next.height p = born.height p) :
    BeforeCell room reverse gap (event.val + 1) (next.waitingDual M) := by
  refine beforeCell_after_birth event hStored R hOrigin hDis hKeys ?_ ?_
  · intro p hp
    have h := hOld p hp
    change next.height p % (M : ℕ) = stored.height p % (M : ℕ) at h
    change Nat.ModEq M ((M : ℕ) - next.height p % (M : ℕ)) ((M : ℕ) - stored.height p % (M : ℕ))
    rw [h]
  · intro p hp
    change (M : ℕ) - next.height p % (M : ℕ) = (M : ℕ) - born.height p % (M : ℕ)
    rw [hNew p hp]

theorem beforeCell_reflected_of_cap (X : EndpointArrayPlacement room reverse gap stored)
    (hCap : ∀ p ∈ stored.carriers, (X.tag p).1 = none) :
    BeforeCell room reverse gap 0 ((stored.waitingDual M).waitingDual M) :=
  beforeCell_of_cap (X.transfer (ArrayBoundary.phaseMatched_symm (stored.waitingDual_twice_phase M))) hCap

end ContinuousRectangleTilings.ProjectedArray.EndpointArrayPlacement
