import Theorems.RectangleTilingsScheduledMovieRealization
import Theorems.RectangleTilingsReflectedStationaryCollars

/-! Fragments of one run fall into one or two groups. Members of a
group keep the same literal normal interval. Split groups use two
separated transverse windows. -/

set_option autoImplicit false
noncomputable section

namespace ContinuousRectangleTilings

structure RunPortSupportGroups {n : ℕ} (port : Fin n → HalfOpenLatticeBox 4)
    (movie normal : Fin 4) (guard : ℕ) where
  side : Fin n → Bool
  common : ∀ p q, side p = side q →
    (port p).lower normal = (port q).lower normal ∧
    (port p).upper normal = (port q).upper normal
  tangent : Fin 4
  tangent_ne_normal : tangent ≠ normal
  tangent_ne_movie : tangent ≠ movie
  separate : ∀ p q, side p = false → side q = true →
    (port p).upper tangent + (guard : ℤ) ≤ (port q).lower tangent

namespace RunPortSupportGroups

def HasBoundedFootprints {n : ℕ} {port : Fin n → HalfOpenLatticeBox 4}
    {movie normal : Fin 4} {guard : ℕ} (S : RunPortSupportGroups port movie normal guard) (bound : ℕ) : Prop :=
  ∀ p q, S.side p = S.side q → ∀ j ≠ normal, j ≠ movie →
    (port p).upper j - (port q).lower j ≤ (bound : ℤ)

theorem HasBoundedFootprints.weaken {n : ℕ} {port : Fin n → HalfOpenLatticeBox 4}
    {movie normal : Fin 4} {guard bound bound' : ℕ} {S : RunPortSupportGroups port movie normal guard}
    (h : S.HasBoundedFootprints bound) (hle : bound ≤ bound') : S.HasBoundedFootprints bound' :=
  fun p q hs j hn hm => (h p q hs j hn hm).trans (Int.ofNat_le.mpr hle)

def of_common {n : ℕ} (port : Fin n → HalfOpenLatticeBox 4) (movie normal : Fin 4) (guard : ℕ)
    (a b : ℤ) (h : ∀ p, (port p).lower normal = a ∧ (port p).upper normal = b) :
    RunPortSupportGroups port movie normal guard := by
  have hAxes : ∀ i j : Fin 4, ∃ k : Fin 4, k ≠ i ∧ k ≠ j := by decide
  let tangent := (hAxes normal movie).choose
  exact ⟨fun _ => false, fun p q _ => ⟨(h p).1.trans (h q).1.symm, (h p).2.trans (h q).2.symm⟩,
    tangent, (hAxes normal movie).choose_spec.1, (hAxes normal movie).choose_spec.2,
    fun _ _ _ h => Bool.noConfusion h⟩

def of_split {n left right : ℕ} (port : Fin n → HalfOpenLatticeBox 4)
    (movie normal tangent : Fin 4) (guard : ℕ) (hN : tangent ≠ normal) (hM : tangent ≠ movie)
    (L : Fin left → HalfOpenLatticeBox 4) (R : Fin right → HalfOpenLatticeBox 4)
    (e : Fin n ≃ Fin left ⊕ Fin right)
    (hPort : ∀ p, port p = Sum.elim L R (e p))
    (a cut b : ℤ)
    (hL : ∀ p, (L p).lower normal = a ∧ (L p).upper normal = cut)
    (hR : ∀ p, (R p).lower normal = cut ∧ (R p).upper normal = b)
    (hGuard : ∀ l r, (L l).upper tangent + (guard : ℤ) ≤ (R r).lower tangent) :
    RunPortSupportGroups port movie normal guard where
  side := fun p => Sum.elim (fun _ => false) (fun _ => true) (e p)
  common := by
    intro p q
    rw [hPort p, hPort q]
    rcases e p with p | p <;> rcases e q with q | q
    · intro _
      exact ⟨(hL p).1.trans (hL q).1.symm, (hL p).2.trans (hL q).2.symm⟩
    · intro h
      cases h
    · intro h
      cases h
    · intro _
      exact ⟨(hR p).1.trans (hR q).1.symm, (hR p).2.trans (hR q).2.symm⟩
  tangent := tangent
  tangent_ne_normal := hN
  tangent_ne_movie := hM
  separate := by
    intro p q
    rw [hPort p, hPort q]
    rcases e p with p | p <;> rcases e q with q | q
    · intro _ h
      exact Bool.noConfusion h
    · intro _ _
      exact hGuard p q
    · intro h _
      exact Bool.noConfusion h
    · intro h _
      exact Bool.noConfusion h

def reflectMovie {n : ℕ} {port : Fin n → HalfOpenLatticeBox 4}
    {movie normal : Fin 4} {guard : ℕ} (S : RunPortSupportGroups port movie normal guard)
    (h : normal ≠ movie) (c : ℤ) :
    RunPortSupportGroups (fun p => (port p).reflect movie c) movie normal guard where
  side := S.side
  common := by
    intro p q he
    simpa only [HalfOpenLatticeBox.reflect, Function.update_of_ne h] using S.common p q he
  tangent := S.tangent
  tangent_ne_normal := S.tangent_ne_normal
  tangent_ne_movie := S.tangent_ne_movie
  separate := by
    intro p q hp hq
    simpa only [HalfOpenLatticeBox.reflect, Function.update_of_ne S.tangent_ne_movie] using S.separate p q hp hq

theorem HasBoundedFootprints.reflectMovie {n : ℕ} {port : Fin n → HalfOpenLatticeBox 4}
    {movie normal : Fin 4} {guard bound : ℕ} {S : RunPortSupportGroups port movie normal guard}
    (h : S.HasBoundedFootprints bound) (hn : normal ≠ movie) (c : ℤ) :
    (S.reflectMovie hn c).HasBoundedFootprints bound := by
  intro p q hs j hj hm
  simpa only [HalfOpenLatticeBox.reflect, Function.update_of_ne hm] using h p q hs j hj hm

end RunPortSupportGroups
end ContinuousRectangleTilings

