import Theorems.RectangleTilingsForeignEnclosureGeometry
import Theorems.RectangleTilingsNativeCapAnnulus
import Theorems.RectangleTilingsProducerWindowGeometry
import Theorems.RectangleTilingsSelectedCutReadback

/-! A genuine small outlet window is enclosed by regular cells even at an
ambient wall. No late margin is imposed on the old window itself. -/

set_option autoImplicit false
set_option maxHeartbeats 950000
noncomputable section

namespace ContinuousRectangleTilings

theorem exists_boundaryProducerWindow (mesh : ℕ+) (B W : HalfOpenLatticeBox 2)
    (hB : ∀ j, (mesh : ℤ) ≤ B.upper j - B.lower j)
    (hW : W.IsNestedIn B) (hWPos : ∀ j, W.lower j < W.upper j) :
    ∃ T : HalfOpenLatticeBox 2, T.IsNestedIn B ∧ HasRegularEndpoints B mesh T ∧
      W.IsNestedIn T ∧
      ∀ j, (mesh : ℤ) ≤ T.upper j - T.lower j ∧
        T.upper j - T.lower j ≤ W.upper j - W.lower j + 4 * (mesh : ℤ) ∧
        W.lower j - T.lower j ≤ 2 * (mesh : ℤ) ∧
        T.upper j - W.upper j ≤ 2 * (mesh : ℤ) := by
  classical
  let n := fun j => regularBoxWidth B j
  let cut := fun j => regularIntervalCut (B.lower j) (n j) mesh
  have hEnd (j : Fin 2) : B.lower j + (n j : ℤ) = B.upper j := by
    dsimp [n]
    rw [regularBoxWidth_cast B mesh hB j]
    omega
  have hN (j : Fin 2) : (mesh : ℕ) ≤ n j := regularBoxWidth_ge B mesh hB j
  have hLo (j : Fin 2) : ∃ k : Fin (n j / mesh), cut j k.val ≤ W.lower j ∧ W.lower j < cut j (k.val + 1) := by
    apply (existsUnique_regularIntervalCell (B.lower j) (n j) mesh mesh.pos (hN j) (W.lower j) ?_).exists
    rw [hEnd]
    exact ⟨(hW j).1, (hWPos j).trans_le (hW j).2.2⟩
  have hHi (j : Fin 2) : ∃ k : Fin (n j / mesh), cut j k.val ≤ W.upper j - 1 ∧ W.upper j - 1 < cut j (k.val + 1) := by
    apply (existsUnique_regularIntervalCell (B.lower j) (n j) mesh mesh.pos (hN j) (W.upper j - 1) ?_).exists
    rw [hEnd]
    have hn := hW j
    have hp := hWPos j
    constructor <;> omega
  choose lo hlo using hLo
  choose hi hhi using hHi
  let T := regularBoxEnclosure B mesh (fun j => (lo j).val) (fun j => (hi j).val + 1)
  have hLoBound (j : Fin 2) : (lo j).val ≤ regularBoxWidth B j / mesh := (lo j).isLt.le
  have hHiBound (j : Fin 2) : (hi j).val + 1 ≤ regularBoxWidth B j / mesh := (hi j).isLt
  have hNest (j : Fin 2) : T.lower j ≤ W.lower j ∧ W.lower j ≤ W.upper j ∧ W.upper j ≤ T.upper j := by
    have hl := hlo j
    have hh := hhi j
    change cut j (lo j).val ≤ W.lower j ∧ W.lower j ≤ W.upper j ∧ W.upper j ≤ cut j ((hi j).val + 1)
    exact ⟨hl.1, (hWPos j).le, by omega⟩
  have hRegular : HasRegularEndpoints B mesh T :=
    regularBoxEnclosure_hasRegularEndpoints B mesh _ _ hLoBound hHiBound
  refine ⟨T, regularBoxEnclosure_nested_of_ordered mesh.pos B _ _ hB hLoBound hHiBound
    (fun j => (hNest j).1.trans ((hNest j).2.1.trans (hNest j).2.2)), hRegular,
    (fun j => ⟨(hNest j).1, (hWPos j).le, (hNest j).2.2⟩), ?_⟩
  intro j
  have hn := hNest j
  have hp : T.lower j < T.upper j := hn.1.trans_lt ((hWPos j).trans_le hn.2.2)
  have hl := hlo j
  have hh := hhi j
  have hLoWidth := (regularIntervalCut_width (B.lower j) (n j) mesh (lo j).val mesh.pos (lo j).isLt).2
  have hHiWidth := (regularIntervalCut_width (B.lower j) (n j) mesh (hi j).val mesh.pos (hi j).isLt).2
  change cut j ((lo j).val + 1) - cut j (lo j).val ≤ 2 * (mesh : ℤ) at hLoWidth
  change cut j ((hi j).val + 1) - cut j (hi j).val ≤ 2 * (mesh : ℤ) at hHiWidth
  have hEL : T.lower j = cut j (lo j).val := rfl
  have hEU : T.upper j = cut j ((hi j).val + 1) := rfl
  have hL : W.lower j - T.lower j ≤ 2 * (mesh : ℤ) := by rw [hEL]; omega
  have hU : T.upper j - W.upper j ≤ 2 * (mesh : ℤ) := by rw [hEU]; omega
  obtain ⟨l, hll, r, hrr, hLower, hUpper⟩ := hRegular j
  have hFat : (mesh : ℤ) ≤ T.upper j - T.lower j :=
    RegularCutAt.gap mesh.pos ⟨l, hll, hLower⟩ ⟨r, hrr, hUpper⟩ hp
  exact ⟨hFat, by omega, hL, hU⟩

theorem producerBoundarySource_expansion {P : Finset (Box 3)} {M a K gap : ℕ} {R : HalfOpenLatticeBox 3}
    (X : ExteriorReceiver P M a K gap R) (W T : HalfOpenLatticeBox 2) (mesh height : ℕ)
    (hExpansion : ∀ j, W.lower j - T.lower j ≤ 2 * (mesh : ℤ) ∧ T.upper j - W.upper j ≤ 2 * (mesh : ℤ)) :
    ∀ j, (tailPrismBox (X.sourceCollarStart height) height T).upper j ≤
        (producerWindowSeed X W).upper j + ((height + 2 * mesh : ℕ) : ℤ) ∧
      (producerWindowSeed X W).lower j - ((height + 2 * mesh : ℕ) : ℤ) ≤
        (tailPrismBox (X.sourceCollarStart height) height T).lower j := by
  have hAM : (0 : ℤ) ≤ (a : ℤ) * M := mul_nonneg (Int.natCast_nonneg _) (Int.natCast_nonneg _)
  intro j
  refine Fin.cases ?_ (fun k => ?_) j
  · simp only [producerWindowSeed, tailPrismBox, Fin.cons_zero]
    unfold ExteriorReceiver.sourceCollarStart
    by_cases hr : X.reflected = true
    · simp only [if_pos hr]
      push_cast
      omega
    · simp only [if_neg hr]
      push_cast
      omega
  · have hh := hExpansion k
    simp only [producerWindowSeed, tailPrismBox, Fin.cons_succ]
    push_cast
    omega

theorem PrivateWrapper.SelectedPlacement.live_fat_of_regular_windows {κ ι : Type} [Fintype κ]
    {J : Finset ι} {T : κ → HalfOpenLatticeBox 2} {R : ι → HalfOpenLatticeBox 3}
    {normal : ι → Fin 3} {own : κ → ι} {start : κ → ℤ} {height : κ → ℕ}
    {B : HalfOpenLatticeBox 2} {lower upper phase : ℤ} {N K M width a gap margin length : ℕ}
    {q : κ → Site 2} {y : κ → ℤ} {level spineY : ℤ}
    (S : PrivateWrapper.SelectedPlacement J T R normal own start height B lower upper phase
      N K M width a gap margin length q y level spineY)
    (hM : 0 < M) (ha : a = M) (hMargin : M ≤ margin)
    (hRegular : ∀ i, HasRegularEndpoints B M (T i)) (hUpper : ∀ i, y i + 2 * (M : ℤ) ≤ B.upper 1) :
    ∀ i v, v ∈ TerminalEscapePartition.live a (T i) (q i) (y i) → ∀ j,
      (M : ℤ) ≤ (TerminalEscapePartition.primitive a (T i) (q i) (y i) v).upper j -
        (TerminalEscapePartition.primitive a (T i) (q i) (y i) v).lower j := by
  subst a
  intro i v hv j
  have hReg := S.native_primitives_regularEndpoints hRegular hMargin hUpper i v j
  obtain ⟨l, hl, r, hr, hLower, hUpper⟩ := hReg
  exact RegularCutAt.gap hM ⟨l, hl, hLower⟩ ⟨r, hr, hUpper⟩
    ((TerminalEscapePartition.mem_live _ _ _ _ _).mp hv j)

end ContinuousRectangleTilings
