import Theorems.RectangleTilingsLocalRules
import Theorems.RectangleTilingsTorusGluing
import Theorems.RectangleTilingsVolumeObstruction

set_option autoImplicit false

namespace ContinuousRectangleTilings

theorem exists_torusTiling_of_periodicOffZero {d q : ℕ} {P : Finset (Box d)}
    (hq : 1 < q) (h : HasContinuousTiling P) (x : Site d → Bool)
    (hfree : binaryOrbitClosure x ⊆ {y | IsFree y})
    (hperiod : ∀ (k : ℕ) (a b : Site d),
      torusQuotient d (q ^ k) a = torusQuotient d (q ^ k) b →
      torusQuotient d (q ^ k) a ≠ 0 → x a = x b) :
    ∃ k : ℕ, ∃ t : TorusSite d (q ^ k) → TileLabel P, IsTorusTiling t := by
  obtain ⟨f, hf, hequiv⟩ := h
  obtain ⟨W, hW⟩ := origin_label_finitely_determined_on_orbitClosure x hfree f hf
  let orbit (g : Site d) : binaryOrbitClosure x :=
    ⟨shift g x, subset_closure (Set.mem_range_self g)⟩
  have hx : IsFree x := by
    apply hfree
    have he : shift (0 : Site d) x = x := by
      funext u
      simp [shift]
    have ho : shift (0 : Site d) x ∈ binaryOrbitClosure x := (orbit 0).property
    rwa [he] at ho
  let xf : FreeBinaryShift d := ⟨x, hx⟩
  let y := (f xf).val
  have hy : IsTiling y := (f xf).property
  have horigin (u : Site d) :
      (f ⟨(orbit (-u)).val, hfree (orbit (-u)).property⟩).val 0 = y u := by
    change (f (shiftFree (-u) xf)).val 0 = y u
    rw [hequiv]
    change y (0 - -u) = y u
    simp
  have hlocal (u v : Site d) (huv : ∀ w ∈ W, x (w + u) = x (w + v)) : y u = y v := by
    rw [← horigin u, ← horigin v]
    apply hW
    intro w hw
    change x (w - -u) = x (w - -v)
    simpa using huv w hw
  let B := W.sup (fun w => (Finset.univ : Finset (Fin d)).sup (fun i => (w i).natAbs))
  have hB (w : Site d) (hw : w ∈ W) (i : Fin d) :
      -(B : ℤ) ≤ w i ∧ w i ≤ (B : ℤ) := by
    have ha : (w i).natAbs ≤ B :=
      (Finset.le_sup (f := fun j : Fin d => (w j).natAbs) (Finset.mem_univ i)).trans
        (Finset.le_sup (f := fun z : Site d => Finset.univ.sup (fun j => (z j).natAbs)) hw)
    omega
  let L := P.sup (fun R => (Finset.univ : Finset (Fin d)).sup (fun i => (R i : ℕ)))
  have hL (R : Box d) (hR : R ∈ P) (i : Fin d) : (R i : ℕ) ≤ L :=
    (Finset.le_sup (f := fun j : Fin d => (R j : ℕ)) (Finset.mem_univ i)).trans
      (Finset.le_sup (f := fun S : Box d => Finset.univ.sup (fun j => (S j : ℕ))) hR)
  obtain ⟨k, hk⟩ := pow_unbounded_of_one_lt (2 * (L + B + 1)) hq
  letI : NeZero (q ^ k) := ⟨pow_ne_zero k (by omega)⟩
  exact ⟨k, exists_torusTiling_of_finite_rule x y hy hL W hB hk hlocal (hperiod k)⟩

end ContinuousRectangleTilings
