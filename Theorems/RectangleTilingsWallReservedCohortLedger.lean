import Theorems.RectangleTilingsWallReserveCapCharge

/-! The ordinary event's full upper residual is a literal charge-preserving shortening. -/
set_option autoImplicit false
set_option maxHeartbeats 6500000
noncomputable section

namespace ContinuousRectangleTilings.EarlyWallReserve

theorem heterogeneous_shortens_exactly {Q : Finset (Box 3)} (hQ : TwoAxisCondition Q)
    (period : ℕ+) (hPeriod : ∀ R ∈ Q, ∀ j, (R j : ℕ) ∣ (period : ℕ))
    (A : HalfOpenLatticeBox 3) (reserve : ℤ) (hReserve : 0 ≤ reserve) (hDvd : (period : ℤ) ∣ reserve)
    (hRoom : ∀ j, A.lower j + 2 * reserve < A.upper j)
    {κ τ : Type} [Fintype κ] [Fintype τ]
    {regFat natFat : ℤ} {region : Finset (Site 3)} (G : ExteriorFatChart regFat region)
    (input path : κ → Finset (Site 3)) (C : ∀ i, ExteriorFatChart natFat (path i))
    (first : ∀ i, Fin (C i).count)
    (F : ∀ i, CohortInputBoxChart natFat (input i) ((C i).cell (first i)))
    (oldCount : τ → ℕ) (old : ∀ t, Fin (oldCount t) → HalfOpenLatticeBox 3)
    (hReg : 0 ≤ regFat) (hNat : 0 ≤ natFat)
    (hGCut : ∀ p, EligibleBox A (G.cell p) reserve)
    (hCCut : ∀ i p, EligibleBox A ((C i).cell p) reserve)
    (hFCut : ∀ i p, EligibleBox A ((F i).box p) reserve)
    (hOldCut : ∀ t p, EligibleBox A (old t p) reserve)
    (hOldOrd : ∀ t p j, (old t p).lower j ≤ (old t p).upper j)
    (hOldPair : Pairwise fun p q : Σ t, Fin (oldCount t) => Disjoint (old p.1 p.2).finsetCells (old q.1 q.2).finsetCells)
    (hOldSub : ∀ t p, (old t p).finsetCells ⊆ region)
    (hDis : ∀ i, Disjoint (input i) (path i))
    (hPair : Pairwise fun i j => Disjoint (input i ∪ path i) (input j ∪ path j))
    (hOutside : ∀ i, Disjoint region (input i ∪ path i)) :
    let base := Finset.univ.biUnion fun v => (shortenBox A reserve (G.cell v)).finsetCells
    let inp (i : κ) := Finset.univ.biUnion fun v => (shortenBox A reserve ((F i).box v)).finsetCells
    let run (i : κ) := Finset.univ.biUnion fun v => (shortenBox A reserve ((C i).cell v)).finsetCells
    let arrays := Finset.univ.biUnion fun t => Finset.univ.biUnion fun p => (old t p).finsetCells
    let holes := Finset.univ.biUnion fun t => Finset.univ.biUnion fun p => (shortenBox A reserve (old t p)).finsetCells
    let large := (region \ arrays) ∪ Finset.univ.biUnion fun i => input i ∪ path i
    let small := (base \ holes) ∪ Finset.univ.biUnion fun i => inp i ∪ run i
    stretchRegion (fun j => restore (A.lower j) (A.upper j) reserve) small = large ∧
      finiteRegionCharge Q small = finiteRegionCharge Q large := by
  classical
  intro base inp run arrays holes large small
  let New (D B : Finset (Site 3)) := stretchRegion (fun j => restore (A.lower j) (A.upper j) reserve) D = B ∧
    finiteRegionCharge Q D = finiteRegionCharge Q B
  let φ (j : Fin 3) := restore (A.lower j) (A.upper j) reserve
  have hm (j : Fin 3) : StrictMono (φ j) := restore_strictMono hReserve
  have hData {ι : Type} (I : Finset ι) (B : ι → HalfOpenLatticeBox 3)
      (hCut : ∀ a ∈ I, EligibleBox A (B a) reserve)
      (hOrd : ∀ a ∈ I, ∀ j, (B a).lower j ≤ (B a).upper j)
      (hApart : (I : Set ι).PairwiseDisjoint fun p => (B p).finsetCells) :
      New (I.biUnion fun p => (shortenBox A reserve (B p)).finsetCells) (I.biUnion fun p => (B p).finsetCells) :=
    ⟨stretch_shortenBoxes I B hReserve hRoom hCut,
      finiteRegionCharge_shortenBoxes_eq hQ period hPeriod I B hReserve hDvd hRoom hCut hOrd hApart⟩
  have hChart {fat : ℤ} {U : Finset (Site 3)} (G : ExteriorFatChart fat U) (hf : 0 ≤ fat)
      (hCut : ∀ p, EligibleBox A (G.cell p) reserve) :
      New (Finset.univ.biUnion fun p => (shortenBox A reserve (G.cell p)).finsetCells) U := by
    have hOrd (p : Fin G.count) (j : Fin 3) : (G.cell p).lower j ≤ (G.cell p).upper j := by
      have h := G.width p j
      omega
    have hPair : ((Finset.univ : Finset (Fin G.count)) : Set (Fin G.count)).PairwiseDisjoint (fun p => (G.cell p).finsetCells) := by
      intro p _ q _ hn
      exact Finset.disjoint_left.mpr fun x hx hy => Set.disjoint_left.mp (G.disjoint hn)
        (((G.cell p).mem_finsetCells_iff x).mp hx) (((G.cell q).mem_finsetCells_iff x).mp hy)
    have h := hData Finset.univ G.cell (fun p _ => hCut p) (fun p _ j => hOrd p j)
      (fun p hp q hq hn => hPair hp hq hn)
    exact ⟨h.1.trans G.cover, h.2.trans (congrArg (finiteRegionCharge Q) G.cover)⟩
  have hb : New base region := hChart G hReg hGCut
  have hi (z : κ) : New (inp z) (input z) := hChart (F z).asExteriorChart hNat (hFCut z)
  have hc (z : κ) : New (run z) (path z) := hChart (C z) hNat (hCCut z)
  have hh : New holes arrays := by
    let I : Finset (Σ t, Fin (oldCount t)) := Finset.univ
    let B (p : Σ t, Fin (oldCount t)) := old p.1 p.2
    have hRead (f : HalfOpenLatticeBox 3 → Finset (Site 3)) :
        I.biUnion (fun t => f (B t)) = Finset.univ.biUnion fun t => Finset.univ.biUnion fun p => f (old t p) := by
      ext x
      simp only [Finset.mem_biUnion, Finset.mem_univ, true_and, B, I]
      exact ⟨fun ⟨⟨t, p⟩, h⟩ => ⟨t, p, h⟩, fun ⟨t, p, h⟩ => ⟨⟨t, p⟩, h⟩⟩
    change New (Finset.univ.biUnion fun t => Finset.univ.biUnion fun p => (shortenBox A reserve (old t p)).finsetCells)
      (Finset.univ.biUnion fun t => Finset.univ.biUnion fun p => (old t p).finsetCells)
    rw [← hRead (fun B => (shortenBox A reserve B).finsetCells), ← hRead HalfOpenLatticeBox.finsetCells]
    exact hData I B (fun t _ => hOldCut t.1 t.2) (fun t _ => hOldOrd t.1 t.2) (fun _ _ _ _ hn => hOldPair hn)
  have hs : arrays ⊆ region := Finset.biUnion_subset.mpr fun t _ => Finset.biUnion_subset.mpr fun p _ => hOldSub t p
  have hNewSub : holes ⊆ base := by
    apply (stretchRegion_subset_iff φ hm _ _).mp
    change stretchRegion φ holes ⊆ stretchRegion φ base
    rw [hh.1, hb.1]
    exact hs
  have hS : New (base \ holes) (region \ arrays) := by
    constructor
    · change stretchRegion φ (base \ holes) = _
      rw [stretchRegion_sdiff φ hm, hb.1, hh.1]
    · rw [finiteRegionCharge_sdiff_of_subset _ _ _ hNewSub, finiteRegionCharge_sdiff_of_subset _ _ _ hs, hb.2, hh.2]
  have hUnion {D E X Y : Finset (Site 3)} (hd : New D X) (he : New E Y) (hOld : Disjoint X Y) :
      New (D ∪ E) (X ∪ Y) := by
    have hNew : Disjoint D E := by
      apply (stretchRegion_disjoint_iff φ hm _ _).mp
      change Disjoint (stretchRegion φ D) (stretchRegion φ E)
      rw [hd.1, he.1]
      exact hOld
    constructor
    · change stretchRegion φ (D ∪ E) = _
      rw [stretchRegion_union, hd.1, he.1]
    · rw [finiteRegionCharge_union _ _ _ hNew, finiteRegionCharge_union _ _ _ hOld, hd.2, he.2]
  have hB (i : κ) : New (inp i ∪ run i) (input i ∪ path i) := hUnion (hi i) (hc i) (hDis i)
  have hAll : New (Finset.univ.biUnion fun i => inp i ∪ run i) (Finset.univ.biUnion fun i => input i ∪ path i) := by
    have hp : Pairwise fun p q => Disjoint (inp p ∪ run p) (inp q ∪ run q) := by
      intro p q hn
      apply (stretchRegion_disjoint_iff φ hm _ _).mp
      change Disjoint (stretchRegion φ (inp p ∪ run p)) (stretchRegion φ (inp q ∪ run q))
      rw [(hB p).1, (hB q).1]
      exact hPair hn
    constructor
    · change stretchRegion φ (Finset.univ.biUnion _) = _
      rw [stretchRegion_biUnion]
      exact Finset.biUnion_congr rfl (fun i _ => (hB i).1)
    · unfold finiteRegionCharge
      rw [Finset.sum_biUnion (fun _ _ _ _ hn => hp hn), Finset.sum_biUnion (fun _ _ _ _ hn => hPair hn)]
      exact Finset.sum_congr rfl (fun i _ => (hB i).2)
  apply hUnion hS hAll
  exact Finset.disjoint_left.mpr fun x hx hy => by
    obtain ⟨i, _, hi⟩ := Finset.mem_biUnion.mp hy
    exact Finset.disjoint_left.mp (hOutside i) (Finset.mem_sdiff.mp hx).1 hi

end ContinuousRectangleTilings.EarlyWallReserve
