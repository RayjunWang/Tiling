import Theorems.RectangleTilingsArrayBirthCellOrder
import Theorems.RectangleTilingsLiteralMovieChronology

/-! Derive the birth-slot order from the actual retained event bands. -/

set_option autoImplicit false
noncomputable section

namespace ContinuousRectangleTilings.ProjectedArray

open scoped Classical

/-- Actual ordered physical bands determine an order embedding into
the literal chronology cells. No separate event-count schedule or
unverified birth-slot injection is required. -/
theorem exists_actualArrayBirthSlots {start finish : ℤ} {M : ℕ+} {n : ℕ}
    (C : LiteralMovieChronology start finish M) (band : Fin n → EventInterval)
    (hOrder : StrictMono fun e => (band e).lower)
    (hEvent : ∀ e, ∃ k < C.count, C.cell k = band e) :
    ∃ slot : Fin n ↪o Fin C.count, ∀ e, C.cell (slot e).val = band e := by
  choose index hIndex hCell using hEvent
  let f (e : Fin n) : Fin C.count := ⟨index e, hIndex e⟩
  have hf : StrictMono f := by
    intro e g heg
    have hLess := hOrder heg
    change (band e).lower < (band g).lower at hLess
    have he := congrArg EventInterval.lower (hCell e)
    have hg := congrArg EventInterval.lower (hCell g)
    rw [C.cell_lower (hIndex e)] at he
    rw [C.cell_lower (hIndex g)] at hg
    change index e < index g
    by_contra hn
    have hLe : index g ≤ index e := by omega
    have hm := C.cut_mono hLe (Nat.le_of_lt (hIndex e))
    omega
  exact ⟨OrderEmbedding.ofStrictMono f hf, hCell⟩

/-- Pairwise ordered actual event intervals supply the lower-endpoint
ordering used by the birth-slot selector. -/
theorem exists_actualArrayBirthSlots_of_apart {start finish : ℤ} {M : ℕ+} {n : ℕ}
    (C : LiteralMovieChronology start finish M) (band : Fin n → EventInterval)
    (hOrder : ∀ e f, e < f → (band e).upper < (band f).lower)
    (hEvent : ∀ e, ∃ k < C.count, C.cell k = band e) :
    ∃ slot : Fin n ↪o Fin C.count, ∀ e, C.cell (slot e).val = band e := by
  exact exists_actualArrayBirthSlots C band (fun e f hef => (band e).ordered.trans_lt (hOrder e f hef)) hEvent

/-- Direct source-labelled version for the ordered event list returned
by the physical schedule. Original event labels remain in `List.get`. -/
theorem exists_actualArrayBirthSlots_of_eventList {start finish : ℤ} {M : ℕ+} {β : Type}
    (C : LiteralMovieChronology start finish M) (ordered : List β) (band : β → EventInterval)
    (hOrdered : ordered.Pairwise fun e f => (band e).upper < (band f).lower)
    (hEvent : ∀ e ∈ ordered, ∃ k < C.count, C.cell k = band e) :
    ∃ slot : Fin ordered.length ↪o Fin C.count,
      ∀ e, C.cell (slot e).val = band (ordered.get e) := by
  exact exists_actualArrayBirthSlots_of_apart C (fun e => band (ordered.get e))
    (fun _ _ hef => hOrdered.rel_get_of_lt hef)
    (fun e => hEvent (ordered.get e) (List.get_mem ordered e))

end ContinuousRectangleTilings.ProjectedArray
