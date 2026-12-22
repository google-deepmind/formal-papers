module

public import PaperLib.Optimization.Control.Controllability.Basic
public import Mathlib.Analysis.InnerProductSpace.PiL2

import Mathlib.LinearAlgebra.BilinearForm.Orthogonal
import Mathlib.LinearAlgebra.Dual.Lemmas

/-!
# Weakly Unobservable, Strongly Reachable, and Strongly Controllable Subspaces

This module develops the geometric control theory of linear quadruples $(A, B, C, D)$ in
discrete time, covering output-nulling controlled invariance, conditioned invariance, the
weakly unobservable and strongly controllable subspaces, exact transpose duality via the standard
dot-product annihilator over arbitrary fields, Euclidean realization, and concrete `Fin 2`
witnesses:

1. **Output-nulling controlled invariance and the weakly unobservable subspace**: the preimage
   operator `Matrix.outputNullingPreimage`, state-feedback friend characterization
   `Matrix.isOutputNullingControlledInvariant_iff_exists_friend`, decreasing subspace iteration
   `Matrix.weaklyUnobservableStep`, its limit `Matrix.weaklyUnobservableSubspace`, finite-horizon
   stabilization at `Fintype.card n`, fixed-point invariance, and `IsGreatest` maximality.
2. **Conditioned invariance and the strongly controllable subspace**: the one-step conditioned
   reachability operator `Matrix.stronglyReachableStepOp`, increasing subspace iteration
   `Matrix.stronglyReachableStep`, its limit `Matrix.stronglyControllableSubspace`, finite-horizon
   stabilization at `Fintype.card n`, fixed-point invariance, `IsLeast` minimality, and exact
   reduction to `Matrix.reachableSubmodule` when $C = 0$ and $D = 0$.
3. **Output-nulling controllability subspace**: `Matrix.outputNullingControllabilitySubspace` as
   the intersection of the weakly unobservable and strongly controllable subspaces, its
   output-nulling invariance, and its zero-output reduction to `Matrix.reachableSubmodule`.
4. **Dot-product annihilator, exact duality, and output-injection friends**: `Matrix.dotAnnihilator`
   over arbitrary fields, dimension complementarity `Matrix.finrank_dotAnnihilator`, involution
   `Matrix.dotAnnihilator_dotAnnihilator`, exact operator and subspace duality with
   `(Aᵀ, Cᵀ, Bᵀ, Dᵀ)`, and `Matrix.isConditionedInvariant_iff_exists_outputInjection`.
5. **Euclidean realization**: `Matrix.stronglyControllableSubspaceEuclidean` in `EuclideanSpace ℝ n`
   via `WithLp.linearEquiv 2 ℝ (n → ℝ)`.
6. **Concrete `Fin 2` witnesses**: positive, negative, and proper intermediate feedback-friend
   witnesses over $\mathbb{R}$.

## Main declarations

- `Matrix.outputNullingPreimage`, `Matrix.outputNullingPreimage_mono`,
  `Matrix.isOutputNullingControlledInvariant_iff_exists_friend`,
  `Matrix.weaklyUnobservableStep`, `Matrix.weaklyUnobservableSubspace`,
  `Matrix.weaklyUnobservableStep_antitone`, `Matrix.weaklyUnobservableStep_eq_of_card_le`,
  `Matrix.weaklyUnobservableStep_card`, `Matrix.outputNullingPreimage_weaklyUnobservableSubspace`,
  `Matrix.isGreatest_weaklyUnobservableSubspace`.
- `Matrix.stronglyReachableStepOp`, `Matrix.stronglyReachableStepOp_mono`,
  `Matrix.stronglyReachableStep`, `Matrix.stronglyControllableSubspace`,
  `Matrix.stronglyReachableStep_mono`, `Matrix.stronglyReachableStep_eq_of_card_le`,
  `Matrix.stronglyReachableStep_card`,
  `Matrix.stronglyReachableStepOp_stronglyControllableSubspace`,
  `Matrix.isLeast_stronglyControllableSubspace`, `Matrix.stronglyControllableSubspace_zero_output`.
- `Matrix.outputNullingControllabilitySubspace`,
  `Matrix.outputNullingControllabilitySubspace_zero_output`,
  `Matrix.outputNullingControllabilitySubspace_le_outputNullingPreimage`.
- `Matrix.dotAnnihilator`, `Matrix.finrank_dotAnnihilator`,
  `Matrix.dotAnnihilator_dotAnnihilator`, `Matrix.stronglyReachableStepOp_dotAnnihilator`,
  `Matrix.stronglyControllableSubspace_eq_dotAnnihilator_weaklyUnobservableSubspace`,
  `Matrix.isConditionedInvariant_iff_exists_outputInjection`.
- `Matrix.stronglyControllableSubspaceEuclidean`,
  `Matrix.mem_stronglyControllableSubspaceEuclidean_iff`.
- `Matrix.stronglyControllableSubspace_shift_zero_fin_two`,
  `Matrix.stronglyControllableSubspace_shift_unit_fin_two`,
  `Matrix.stronglyControllableSubspace_feedbackFriend_fin_two`.

## References

* Vaibhav Upadhyay, Siddhartha Ganguly, Debasish Chatterjee, *Exact Solutions to a Class of
  Constrained Optimal Control Problems via Lossless Convexification for Digital Control*,
  arXiv:2607.12109 (2026) (source licensed under CC BY 4.0).
-/

@[expose] public section

namespace Matrix

/-! ### 1. Output-nulling controlled invariance and the weakly unobservable subspace -/

section OutputNullingPreimage
variable {R n m p : Type*} [CommRing R] [Fintype n] [Fintype m]

/-- Output-nulling controlled-invariant preimage operator
$\mathcal{V}(A, B, C, D; V) = \{ x \in R^n \mid \exists u \in R^m,\, A x + B u \in V \land
C x + D u = 0 \}$, built via `Submodule.comap` and `Submodule.map`. -/
def outputNullingPreimage (A : Matrix n n R) (B : Matrix n m R) (C : Matrix p n R)
    (D : Matrix p m R) (V : Submodule R (n → R)) : Submodule R (n → R) :=
  Submodule.map (LinearMap.fst R (n → R) (m → R))
    (Submodule.comap (LinearMap.coprod A.mulVecLin B.mulVecLin) V ⊓
      LinearMap.ker (LinearMap.coprod C.mulVecLin D.mulVecLin))

/-- Defining `Submodule.map`/`Submodule.comap` formula for `Matrix.outputNullingPreimage`. -/
theorem outputNullingPreimage_def (A : Matrix n n R) (B : Matrix n m R) (C : Matrix p n R)
    (D : Matrix p m R) (V : Submodule R (n → R)) :
    outputNullingPreimage A B C D V =
      Submodule.map (LinearMap.fst R (n → R) (m → R))
        (Submodule.comap (LinearMap.coprod A.mulVecLin B.mulVecLin) V ⊓
          LinearMap.ker (LinearMap.coprod C.mulVecLin D.mulVecLin)) := rfl

/-- Membership characterization of `Matrix.outputNullingPreimage`. -/
@[simp, grind =]
lemma mem_outputNullingPreimage_iff {A : Matrix n n R} {B : Matrix n m R} {C : Matrix p n R}
    {D : Matrix p m R} {V : Submodule R (n → R)} {x : n → R} :
    x ∈ outputNullingPreimage A B C D V ↔
      ∃ u : m → R, A *ᵥ x + B *ᵥ u ∈ V ∧ C *ᵥ x + D *ᵥ u = 0 := by
  simp only [outputNullingPreimage_def, Submodule.mem_map, Submodule.mem_inf,
    Submodule.mem_comap, LinearMap.mem_ker, LinearMap.coprod_apply, mulVecLin_apply,
    LinearMap.fst_apply]
  exact ⟨fun ⟨⟨_, u⟩, h, hx⟩ ↦ ⟨u, hx ▸ h⟩, fun ⟨u, h⟩ ↦ ⟨(x, u), h, rfl⟩⟩

/-- Monotonicity of `Matrix.outputNullingPreimage` in the target submodule `V`. -/
theorem outputNullingPreimage_mono {A : Matrix n n R} {B : Matrix n m R} {C : Matrix p n R}
    {D : Matrix p m R} {V₁ V₂ : Submodule R (n → R)} (hV : V₁ ≤ V₂) :
    outputNullingPreimage A B C D V₁ ≤ outputNullingPreimage A B C D V₂ :=
  Submodule.map_mono (inf_le_inf_right _ (Submodule.comap_mono hV))

/-- Decreasing subspace iteration $\mathscr{V}_k(A, B, C, D)$ starting from $\mathscr{V}_0 = \top$
and iterating `Matrix.outputNullingPreimage`. -/
def weaklyUnobservableStep (A : Matrix n n R) (B : Matrix n m R) (C : Matrix p n R)
    (D : Matrix p m R) : ℕ → Submodule R (n → R)
  | 0 => ⊤
  | k + 1 => outputNullingPreimage A B C D (weaklyUnobservableStep A B C D k)

/-- Structural `Nat.rec` characterization of `Matrix.weaklyUnobservableStep`. -/
theorem weaklyUnobservableStep_def (A : Matrix n n R) (B : Matrix n m R) (C : Matrix p n R)
    (D : Matrix p m R) :
    weaklyUnobservableStep A B C D =
      Nat.rec ⊤ (fun _ V ↦ outputNullingPreimage A B C D V) := by
  funext k
  induction k with
  | zero => rfl
  | succ k ih => simp only [weaklyUnobservableStep, ih]

/-- At step $0$, `Matrix.weaklyUnobservableStep` equals `⊤`. -/
@[simp, grind =]
lemma weaklyUnobservableStep_zero (A : Matrix n n R) (B : Matrix n m R) (C : Matrix p n R)
    (D : Matrix p m R) :
    weaklyUnobservableStep A B C D 0 = ⊤ := rfl

/-- One-step recursion for `Matrix.weaklyUnobservableStep`. -/
@[simp, grind =]
lemma weaklyUnobservableStep_succ (A : Matrix n n R) (B : Matrix n m R) (C : Matrix p n R)
    (D : Matrix p m R) (k : ℕ) :
    weaklyUnobservableStep A B C D (k + 1) =
      outputNullingPreimage A B C D (weaklyUnobservableStep A B C D k) := rfl

/-- The weakly unobservable subspace $\mathscr{V}^*(A, B, C, D) =
\bigcap_{k \in \mathbb{N}} \mathscr{V}_k(A, B, C, D)$ of $(A, B, C, D)$. -/
def weaklyUnobservableSubspace (A : Matrix n n R) (B : Matrix n m R) (C : Matrix p n R)
    (D : Matrix p m R) : Submodule R (n → R) :=
  ⨅ k : ℕ, weaklyUnobservableStep A B C D k

/-- Defining infimum formula for `Matrix.weaklyUnobservableSubspace`. -/
theorem weaklyUnobservableSubspace_def (A : Matrix n n R) (B : Matrix n m R) (C : Matrix p n R)
    (D : Matrix p m R) :
    weaklyUnobservableSubspace A B C D = ⨅ k : ℕ, weaklyUnobservableStep A B C D k := rfl

/-- Antitonicity of `Matrix.weaklyUnobservableStep` in the iteration index $k$. -/
theorem weaklyUnobservableStep_antitone (A : Matrix n n R) (B : Matrix n m R) (C : Matrix p n R)
    (D : Matrix p m R) :
    Antitone (weaklyUnobservableStep A B C D) := by
  refine antitone_nat_of_succ_le fun k ↦ ?_
  induction k with
  | zero => exact le_top
  | succ k ih => exact outputNullingPreimage_mono ih

/-- Once `Matrix.weaklyUnobservableStep` stabilizes at step $k$, all later steps $N \ge k$ equal
step $k$. -/
theorem weaklyUnobservableStep_eq_of_succ_eq {A : Matrix n n R} {B : Matrix n m R}
    {C : Matrix p n R} {D : Matrix p m R} {k : ℕ}
    (hfix : weaklyUnobservableStep A B C D (k + 1) = weaklyUnobservableStep A B C D k)
    {N : ℕ} (hN : k ≤ N) :
    weaklyUnobservableStep A B C D N = weaklyUnobservableStep A B C D k := by
  obtain ⟨r, rfl⟩ := Nat.exists_eq_add_of_le hN
  clear hN
  induction r with
  | zero => simp
  | succ r ih =>
    rw [← Nat.add_assoc, weaklyUnobservableStep_succ, ih, ← weaklyUnobservableStep_succ, hfix]

/-- When $C = 0$ and $D = 0$, every iterate `Matrix.weaklyUnobservableStep` equals `⊤`. -/
theorem weaklyUnobservableStep_zero_output (A : Matrix n n R) (B : Matrix n m R) (k : ℕ) :
    weaklyUnobservableStep A B (0 : Matrix p n R) (0 : Matrix p m R) k = ⊤ := by
  induction k with
  | zero => rfl
  | succ k ih =>
    rw [weaklyUnobservableStep_succ, ih, eq_top_iff]
    intro x _
    rw [mem_outputNullingPreimage_iff]
    exact ⟨0, trivial, by simp⟩

/-- When $C = 0$ and $D = 0$, the weakly unobservable subspace equals `⊤`. -/
theorem weaklyUnobservableSubspace_zero_output (A : Matrix n n R) (B : Matrix n m R) :
    weaklyUnobservableSubspace A B (0 : Matrix p n R) (0 : Matrix p m R) = ⊤ := by
  simp [weaklyUnobservableSubspace_def, weaklyUnobservableStep_zero_output]

end OutputNullingPreimage

section WeaklyUnobservableField
variable {K n m p : Type*} [Field K] [Fintype n] [Fintype m]

/-- Friend feedback characterization of output-nulling controlled invariance over a field:
$V \subseteq \mathcal{V}(A, B, C, D; V)$ if and only if there exists a state-feedback matrix
$F \in M_{m \times n}(K)$ satisfying $(A + B F)(V) \subseteq V$ and $(C + D F)|_V = 0$. -/
theorem isOutputNullingControlledInvariant_iff_exists_friend
    {A : Matrix n n K} {B : Matrix n m K} {C : Matrix p n K} {D : Matrix p m K}
    {V : Submodule K (n → K)} :
    V ≤ outputNullingPreimage A B C D V ↔
      ∃ F : Matrix m n K, ∀ x ∈ V, (A + B * F) *ᵥ x ∈ V ∧ (C + D * F) *ᵥ x = 0 := by
  refine ⟨fun hV ↦ ?_, fun ⟨F, hF⟩ x hx ↦ ?_⟩
  · classical
    let b := Module.finBasis K V
    have hex : ∀ i, ∃ u : m → K,
        A *ᵥ (b i : n → K) + B *ᵥ u ∈ V ∧ C *ᵥ (b i : n → K) + D *ᵥ u = 0 :=
      fun i ↦ mem_outputNullingPreimage_iff.mp (hV (b i).property)
    choose u huV hu0 using hex
    let f₀ : V →ₗ[K] (m → K) := b.constr K u
    obtain ⟨W, hVW⟩ := Submodule.exists_isCompl V
    let f : (n → K) →ₗ[K] (m → K) := f₀.comp (V.projectionOnto W hVW)
    let F : Matrix m n K := LinearMap.toMatrix' f
    refine ⟨F, fun x hx ↦ ?_⟩
    let v : V := ⟨x, hx⟩
    have hf : F *ᵥ x = f₀ v := by
      rw [LinearMap.toMatrix'_mulVec]
      change f₀ (V.projectionOnto W hVW (v : n → K)) = f₀ v
      rw [Submodule.projectionOnto_apply_left hVW v]
    have hrepr : ∑ i, b.repr v i • b i = v := b.sum_repr v
    have hv_sum : x = ∑ i, b.repr v i • (b i : n → K) := by
      simpa only [Submodule.coe_sum, SetLike.val_smul] using (congrArg Subtype.val hrepr).symm
    have hf₀_sum : f₀ v = ∑ i, b.repr v i • u i := by
      conv_lhs => rw [← hrepr]
      rw [map_sum]
      refine Finset.sum_congr rfl fun i _ ↦ ?_
      rw [map_smul]
      simp [f₀]
    rw [Matrix.add_mulVec, ← mulVec_mulVec, hf, Matrix.add_mulVec, ← mulVec_mulVec, hf]
    have h1 : A *ᵥ x + B *ᵥ f₀ v =
        ∑ i, b.repr v i • (A *ᵥ (b i : n → K) + B *ᵥ u i) := by
      conv_lhs => rw [hv_sum, hf₀_sum]
      simp [mulVec_sum, mulVec_smul, Finset.sum_add_distrib, smul_add]
    have h2 : C *ᵥ x + D *ᵥ f₀ v =
        ∑ i, b.repr v i • (C *ᵥ (b i : n → K) + D *ᵥ u i) := by
      conv_lhs => rw [hv_sum, hf₀_sum]
      simp [mulVec_sum, mulVec_smul, Finset.sum_add_distrib, smul_add]
    refine ⟨?_, ?_⟩
    · rw [h1]
      exact Submodule.sum_mem _ fun i _ ↦ Submodule.smul_mem _ _ (huV i)
    · rw [h2]
      exact Finset.sum_eq_zero fun i _ ↦ by rw [hu0 i, smul_zero]
  · rw [mem_outputNullingPreimage_iff]
    refine ⟨F *ᵥ x, ?_, ?_⟩
    · simpa [Matrix.add_mulVec, mulVec_mulVec] using (hF x hx).1
    · simpa [Matrix.add_mulVec, mulVec_mulVec] using (hF x hx).2

private lemma weaklyUnobservableStep_card_add_one (A : Matrix n n K) (B : Matrix n m K)
    (C : Matrix p n K) (D : Matrix p m K) :
    weaklyUnobservableStep A B C D (Fintype.card n + 1) =
      weaklyUnobservableStep A B C D (Fintype.card n) := by
  let V := weaklyUnobservableStep A B C D
  let d := Fintype.card n
  by_contra hne
  have hstrict : ∀ j ≤ d, V (j + 1) < V j := by
    intro j hj
    refine lt_of_le_of_ne (weaklyUnobservableStep_antitone A B C D (Nat.le_succ j)) fun heq ↦ ?_
    exact hne ((weaklyUnobservableStep_eq_of_succ_eq heq (by omega)).trans
      (weaklyUnobservableStep_eq_of_succ_eq heq hj).symm)
  have hfin : ∀ j ≤ d + 1, Module.finrank K (V j) + j ≤ d := by
    intro j
    induction j with
    | zero =>
      intro _
      have hle : Module.finrank K (V 0) ≤ d :=
        (Submodule.finrank_le (V 0)).trans_eq (Module.finrank_fintype_fun_eq_card K)
      omega
    | succ j ih =>
      intro hj
      have hj' : j ≤ d := by omega
      have hlt : Module.finrank K (V (j + 1)) < Module.finrank K (V j) :=
        Submodule.finrank_lt_finrank_of_lt (hstrict j hj')
      have ihj := ih (by omega)
      omega
  have hcontra := hfin (d + 1) le_rfl
  omega

/-- For every step $N \ge |n|$, `Matrix.weaklyUnobservableStep A B C D N` stabilizes at step
`|n|`. -/
theorem weaklyUnobservableStep_eq_of_card_le {A : Matrix n n K} {B : Matrix n m K}
    {C : Matrix p n K} {D : Matrix p m K} {N : ℕ} (hN : Fintype.card n ≤ N) :
    weaklyUnobservableStep A B C D N = weaklyUnobservableStep A B C D (Fintype.card n) :=
  weaklyUnobservableStep_eq_of_succ_eq (weaklyUnobservableStep_card_add_one A B C D) hN

/-- Over a field, the weakly unobservable subspace is already reached at step `Fintype.card n`. -/
theorem weaklyUnobservableStep_card (A : Matrix n n K) (B : Matrix n m K) (C : Matrix p n K)
    (D : Matrix p m K) :
    weaklyUnobservableStep A B C D (Fintype.card n) = weaklyUnobservableSubspace A B C D := by
  refine le_antisymm (le_iInf fun k ↦ ?_) (iInf_le _ (Fintype.card n))
  rcases le_or_gt k (Fintype.card n) with hk | hk
  · exact weaklyUnobservableStep_antitone A B C D hk
  · rw [weaklyUnobservableStep_eq_of_card_le hk.le]

/-- Fixed-point property of `Matrix.weaklyUnobservableSubspace` under
`Matrix.outputNullingPreimage`. -/
theorem outputNullingPreimage_weaklyUnobservableSubspace (A : Matrix n n K) (B : Matrix n m K)
    (C : Matrix p n K) (D : Matrix p m K) :
    outputNullingPreimage A B C D (weaklyUnobservableSubspace A B C D) =
      weaklyUnobservableSubspace A B C D := by
  rw [← weaklyUnobservableStep_card, ← weaklyUnobservableStep_succ,
    weaklyUnobservableStep_eq_of_card_le (Nat.le_succ _)]

/-- Maximality: `Matrix.weaklyUnobservableSubspace A B C D` is the greatest output-nulling
controlled-invariant subspace in $K^n$. -/
theorem isGreatest_weaklyUnobservableSubspace (A : Matrix n n K) (B : Matrix n m K)
    (C : Matrix p n K) (D : Matrix p m K) :
    IsGreatest { V : Submodule K (n → K) | V ≤ outputNullingPreimage A B C D V }
      (weaklyUnobservableSubspace A B C D) := by
  refine ⟨(outputNullingPreimage_weaklyUnobservableSubspace A B C D).symm.le, fun V hV ↦ ?_⟩
  refine le_iInf fun k ↦ ?_
  induction k with
  | zero => exact le_top
  | succ k ih => exact hV.trans (outputNullingPreimage_mono ih)

end WeaklyUnobservableField

/-! ### 2. Conditioned invariance and the strongly controllable subspace -/

section StronglyReachableStepOp
variable {R n m p : Type*} [CommRing R] [Fintype n] [Fintype m]

/-- Conditioned-invariant one-step reachability operator
$\mathcal{S}(A, B, C, D; T) = \{ A x + B u \mid x \in T,\, u \in R^m,\, C x + D u = 0 \}$,
built via `Submodule.map` and `LinearMap.ker`. -/
def stronglyReachableStepOp (A : Matrix n n R) (B : Matrix n m R) (C : Matrix p n R)
    (D : Matrix p m R) (T : Submodule R (n → R)) : Submodule R (n → R) :=
  Submodule.map (LinearMap.coprod A.mulVecLin B.mulVecLin)
    (T.prod (⊤ : Submodule R (m → R)) ⊓
      LinearMap.ker (LinearMap.coprod C.mulVecLin D.mulVecLin))

/-- Defining `Submodule.map`/`LinearMap.ker` formula for `Matrix.stronglyReachableStepOp`. -/
theorem stronglyReachableStepOp_def (A : Matrix n n R) (B : Matrix n m R) (C : Matrix p n R)
    (D : Matrix p m R) (T : Submodule R (n → R)) :
    stronglyReachableStepOp A B C D T =
      Submodule.map (LinearMap.coprod A.mulVecLin B.mulVecLin)
        (T.prod (⊤ : Submodule R (m → R)) ⊓
          LinearMap.ker (LinearMap.coprod C.mulVecLin D.mulVecLin)) := rfl

/-- Membership characterization of `Matrix.stronglyReachableStepOp`. -/
@[simp, grind =]
lemma mem_stronglyReachableStepOp_iff {A : Matrix n n R} {B : Matrix n m R} {C : Matrix p n R}
    {D : Matrix p m R} {T : Submodule R (n → R)} {y : n → R} :
    y ∈ stronglyReachableStepOp A B C D T ↔
      ∃ x ∈ T, ∃ u : m → R, C *ᵥ x + D *ᵥ u = 0 ∧ A *ᵥ x + B *ᵥ u = y := by
  simp only [stronglyReachableStepOp_def, Submodule.mem_map, Submodule.mem_inf,
    Submodule.mem_prod, Submodule.mem_top, and_true, LinearMap.mem_ker, LinearMap.coprod_apply,
    mulVecLin_apply]
  exact ⟨fun ⟨⟨x, u⟩, ⟨hx, hCD⟩, hAB⟩ ↦ ⟨x, hx, u, hCD, hAB⟩,
    fun ⟨x, hx, u, hCD, hAB⟩ ↦ ⟨(x, u), ⟨hx, hCD⟩, hAB⟩⟩

/-- Monotonicity of `Matrix.stronglyReachableStepOp` in `T`. -/
theorem stronglyReachableStepOp_mono {A : Matrix n n R} {B : Matrix n m R} {C : Matrix p n R}
    {D : Matrix p m R} {T₁ T₂ : Submodule R (n → R)} (hT : T₁ ≤ T₂) :
    stronglyReachableStepOp A B C D T₁ ≤ stronglyReachableStepOp A B C D T₂ := by
  intro y hy
  rw [mem_stronglyReachableStepOp_iff] at hy ⊢
  rcases hy with ⟨x, hx, u, hCD, rfl⟩
  exact ⟨x, hT hx, u, hCD, rfl⟩

/-- Increasing subspace iteration $\mathscr{S}_k(A, B, C, D)$ starting from $\mathscr{S}_0 = \bot$
and iterating `Matrix.stronglyReachableStepOp`. -/
def stronglyReachableStep (A : Matrix n n R) (B : Matrix n m R) (C : Matrix p n R)
    (D : Matrix p m R) : ℕ → Submodule R (n → R)
  | 0 => ⊥
  | k + 1 => stronglyReachableStepOp A B C D (stronglyReachableStep A B C D k)

/-- Structural `Nat.rec` characterization of `Matrix.stronglyReachableStep`. -/
theorem stronglyReachableStep_def (A : Matrix n n R) (B : Matrix n m R) (C : Matrix p n R)
    (D : Matrix p m R) :
    stronglyReachableStep A B C D =
      Nat.rec ⊥ (fun _ T ↦ stronglyReachableStepOp A B C D T) := by
  funext k
  induction k with
  | zero => rfl
  | succ k ih => simp only [stronglyReachableStep, ih]

/-- At step $0$, `Matrix.stronglyReachableStep` equals `⊥`. -/
@[simp, grind =]
lemma stronglyReachableStep_zero (A : Matrix n n R) (B : Matrix n m R) (C : Matrix p n R)
    (D : Matrix p m R) :
    stronglyReachableStep A B C D 0 = ⊥ := rfl

/-- One-step recursion for `Matrix.stronglyReachableStep`. -/
@[simp, grind =]
lemma stronglyReachableStep_succ (A : Matrix n n R) (B : Matrix n m R) (C : Matrix p n R)
    (D : Matrix p m R) (k : ℕ) :
    stronglyReachableStep A B C D (k + 1) =
      stronglyReachableStepOp A B C D (stronglyReachableStep A B C D k) := rfl

/-- The strongly controllable subspace $\mathscr{S}^*(A, B, C, D) =
\sum_{k \in \mathbb{N}} \mathscr{S}_k(A, B, C, D)$ of $(A, B, C, D)$. -/
def stronglyControllableSubspace (A : Matrix n n R) (B : Matrix n m R) (C : Matrix p n R)
    (D : Matrix p m R) : Submodule R (n → R) :=
  ⨆ k : ℕ, stronglyReachableStep A B C D k

/-- Defining supremum formula for `Matrix.stronglyControllableSubspace`. -/
theorem stronglyControllableSubspace_def (A : Matrix n n R) (B : Matrix n m R) (C : Matrix p n R)
    (D : Matrix p m R) :
    stronglyControllableSubspace A B C D = ⨆ k : ℕ, stronglyReachableStep A B C D k := rfl

/-- Monotonicity of `Matrix.stronglyReachableStep` in the iteration index $k$. -/
theorem stronglyReachableStep_mono (A : Matrix n n R) (B : Matrix n m R) (C : Matrix p n R)
    (D : Matrix p m R) :
    Monotone (stronglyReachableStep A B C D) := by
  refine monotone_nat_of_le_succ fun k ↦ ?_
  induction k with
  | zero => exact bot_le
  | succ k ih => exact stronglyReachableStepOp_mono ih

/-- Once `Matrix.stronglyReachableStep` stabilizes at step $k$, all later steps $N \ge k$ equal
step $k$. -/
theorem stronglyReachableStep_eq_of_succ_eq {A : Matrix n n R} {B : Matrix n m R}
    {C : Matrix p n R} {D : Matrix p m R} {k : ℕ}
    (hfix : stronglyReachableStep A B C D (k + 1) = stronglyReachableStep A B C D k)
    {N : ℕ} (hN : k ≤ N) :
    stronglyReachableStep A B C D N = stronglyReachableStep A B C D k := by
  obtain ⟨r, rfl⟩ := Nat.exists_eq_add_of_le hN
  clear hN
  induction r with
  | zero => simp
  | succ r ih =>
    rw [← Nat.add_assoc, stronglyReachableStep_succ, ih, ← stronglyReachableStep_succ, hfix]

/-- When $C = 0$ and $D = 0$, `Matrix.stronglyReachableStepOp A B 0 0 T` reduces to
$A(T) + \mathrm{im}(B)$. -/
theorem stronglyReachableStepOp_zero_output (A : Matrix n n R) (B : Matrix n m R)
    (T : Submodule R (n → R)) :
    stronglyReachableStepOp A B (0 : Matrix p n R) (0 : Matrix p m R) T =
      Submodule.map A.mulVecLin T ⊔ LinearMap.range B.mulVecLin := by
  refine le_antisymm ?_ (sup_le ?_ ?_)
  · rintro y hy
    rcases mem_stronglyReachableStepOp_iff.mp hy with ⟨x, hx, u, -, rfl⟩
    exact Submodule.add_mem _ (Submodule.mem_sup_left ⟨x, hx, rfl⟩)
      (Submodule.mem_sup_right ⟨u, rfl⟩)
  · rintro y ⟨x, hx, rfl⟩
    rw [mem_stronglyReachableStepOp_iff]
    exact ⟨x, hx, 0, by simp, by simp⟩
  · rintro y ⟨u, rfl⟩
    rw [mem_stronglyReachableStepOp_iff]
    exact ⟨0, T.zero_mem, u, by simp, by simp⟩

/-- When $C = 0$ and $D = 0$, the $k$-th strongly reachable step equals the $k$-step Kalman
reachable submodule $\mathscr{R}_k(A, B)$. -/
theorem stronglyReachableStep_zero_output [DecidableEq n] (A : Matrix n n R) (B : Matrix n m R)
    (k : ℕ) :
    stronglyReachableStep A B (0 : Matrix p n R) (0 : Matrix p m R) k =
      reachableSubmoduleUpTo A B k := by
  classical
  induction k with
  | zero => simp
  | succ k ih =>
    rw [stronglyReachableStep_succ, ih]
    ext y
    rw [mem_stronglyReachableStepOp_iff, mem_reachableSubmoduleUpTo_iff_exists_control]
    refine ⟨?_, ?_⟩
    · rintro ⟨x, hx, u₀, -, rfl⟩
      rw [mem_reachableSubmoduleUpTo_iff_exists_control] at hx
      rcases hx with ⟨u, hux⟩
      let w : ℕ → m → R := fun j ↦ if j < k then u j else u₀
      refine ⟨w, ?_⟩
      rw [controlTrajectory_succ,
        controlTrajectory_congr (u := w) (v := u) (N := k) (fun j hj ↦ by simp [w, hj]), hux]
      simp [w]
    · rintro ⟨v, hvy⟩
      refine ⟨controlTrajectory A B 0 v k,
        mem_reachableSubmoduleUpTo_iff_exists_control.mpr ⟨v, rfl⟩, v k, by simp, ?_⟩
      simpa [controlTrajectory_succ] using hvy

/-- Exact zero-output reduction: when $C = 0$ and $D = 0$,
`Matrix.stronglyControllableSubspace A B 0 0` equals the Kalman reachable submodule
`Matrix.reachableSubmodule A B`. -/
theorem stronglyControllableSubspace_zero_output [DecidableEq n] (A : Matrix n n R)
    (B : Matrix n m R) :
    stronglyControllableSubspace A B (0 : Matrix p n R) (0 : Matrix p m R) =
      reachableSubmodule A B := by
  rw [stronglyControllableSubspace_def]
  simp_rw [stronglyReachableStep_zero_output]
  exact iSup_reachableSubmoduleUpTo A B

end StronglyReachableStepOp

section StronglyControllableField
variable {K n m p : Type*} [Field K] [Fintype n] [Fintype m]

private lemma stronglyReachableStep_card_add_one (A : Matrix n n K) (B : Matrix n m K)
    (C : Matrix p n K) (D : Matrix p m K) :
    stronglyReachableStep A B C D (Fintype.card n + 1) =
      stronglyReachableStep A B C D (Fintype.card n) := by
  let T := stronglyReachableStep A B C D
  let d := Fintype.card n
  by_contra hne
  have hstrict : ∀ j ≤ d, T j < T (j + 1) := by
    intro j hj
    refine lt_of_le_of_ne (stronglyReachableStep_mono A B C D (Nat.le_succ j)) fun heq ↦ ?_
    exact hne ((stronglyReachableStep_eq_of_succ_eq heq.symm (by omega)).trans
      (stronglyReachableStep_eq_of_succ_eq heq.symm hj).symm)
  have hfin : ∀ j ≤ d + 1, j ≤ Module.finrank K (T j) := by
    intro j
    induction j with
    | zero => intro _; simp
    | succ j ih =>
      intro hj
      have hj' : j ≤ d := by omega
      have hlt : Module.finrank K (T j) < Module.finrank K (T (j + 1)) :=
        Submodule.finrank_lt_finrank_of_lt (hstrict j hj')
      have ihj := ih (by omega)
      omega
  have hle : Module.finrank K (T (d + 1)) ≤ d := by
    simpa [Module.finrank_fintype_fun_eq_card, d] using Submodule.finrank_le (T (d + 1))
  have hcontra := hfin (d + 1) le_rfl
  omega

/-- For every step $N \ge |n|$, `Matrix.stronglyReachableStep A B C D N` stabilizes at step
`|n|`. -/
theorem stronglyReachableStep_eq_of_card_le {A : Matrix n n K} {B : Matrix n m K}
    {C : Matrix p n K} {D : Matrix p m K} {N : ℕ} (hN : Fintype.card n ≤ N) :
    stronglyReachableStep A B C D N = stronglyReachableStep A B C D (Fintype.card n) :=
  stronglyReachableStep_eq_of_succ_eq (stronglyReachableStep_card_add_one A B C D) hN

/-- Over a field, the strongly controllable subspace is already reached at step `Fintype.card n`. -/
theorem stronglyReachableStep_card (A : Matrix n n K) (B : Matrix n m K) (C : Matrix p n K)
    (D : Matrix p m K) :
    stronglyReachableStep A B C D (Fintype.card n) = stronglyControllableSubspace A B C D := by
  refine le_antisymm (le_iSup _ (Fintype.card n)) (iSup_le fun k ↦ ?_)
  rcases le_or_gt k (Fintype.card n) with hk | hk
  · exact stronglyReachableStep_mono A B C D hk
  · rw [stronglyReachableStep_eq_of_card_le hk.le]

/-- Fixed-point property of `Matrix.stronglyControllableSubspace` under
`Matrix.stronglyReachableStepOp`. -/
theorem stronglyReachableStepOp_stronglyControllableSubspace (A : Matrix n n K) (B : Matrix n m K)
    (C : Matrix p n K) (D : Matrix p m K) :
    stronglyReachableStepOp A B C D (stronglyControllableSubspace A B C D) =
      stronglyControllableSubspace A B C D := by
  rw [← stronglyReachableStep_card, ← stronglyReachableStep_succ,
    stronglyReachableStep_eq_of_card_le (Nat.le_succ _)]

/-- Minimality: `Matrix.stronglyControllableSubspace A B C D` is the least conditioned-invariant
subspace in $K^n$. -/
theorem isLeast_stronglyControllableSubspace (A : Matrix n n K) (B : Matrix n m K)
    (C : Matrix p n K) (D : Matrix p m K) :
    IsLeast { T : Submodule K (n → K) | stronglyReachableStepOp A B C D T ≤ T }
      (stronglyControllableSubspace A B C D) := by
  refine ⟨(stronglyReachableStepOp_stronglyControllableSubspace A B C D).le, fun T hT ↦ ?_⟩
  refine iSup_le fun k ↦ ?_
  induction k with
  | zero => exact bot_le
  | succ k ih => exact (stronglyReachableStepOp_mono ih).trans hT

end StronglyControllableField

/-! ### 3. The output-nulling controllability subspace -/

section ControllabilitySubspace
variable {R n m p : Type*} [CommRing R] [Fintype n] [Fintype m]

/-- The output-nulling controllability subspace $\mathscr{R}^*(A, B, C, D) =
\mathscr{V}^*(A, B, C, D) \cap \mathscr{S}^*(A, B, C, D)$. -/
def outputNullingControllabilitySubspace (A : Matrix n n R) (B : Matrix n m R) (C : Matrix p n R)
    (D : Matrix p m R) : Submodule R (n → R) :=
  weaklyUnobservableSubspace A B C D ⊓ stronglyControllableSubspace A B C D

/-- Defining intersection formula for `Matrix.outputNullingControllabilitySubspace`. -/
theorem outputNullingControllabilitySubspace_def (A : Matrix n n R) (B : Matrix n m R)
    (C : Matrix p n R) (D : Matrix p m R) :
    outputNullingControllabilitySubspace A B C D =
      weaklyUnobservableSubspace A B C D ⊓ stronglyControllableSubspace A B C D := rfl

/-- Membership characterization of `Matrix.outputNullingControllabilitySubspace`. -/
@[simp, grind =]
lemma mem_outputNullingControllabilitySubspace_iff {A : Matrix n n R} {B : Matrix n m R}
    {C : Matrix p n R} {D : Matrix p m R} {x : n → R} :
    x ∈ outputNullingControllabilitySubspace A B C D ↔
      x ∈ weaklyUnobservableSubspace A B C D ∧ x ∈ stronglyControllableSubspace A B C D :=
  Iff.rfl

/-- Exact zero-output reduction: when $C = 0$ and $D = 0$,
`Matrix.outputNullingControllabilitySubspace A B 0 0` reduces to `Matrix.reachableSubmodule A B`. -/
theorem outputNullingControllabilitySubspace_zero_output [DecidableEq n] (A : Matrix n n R)
    (B : Matrix n m R) :
    outputNullingControllabilitySubspace A B (0 : Matrix p n R) (0 : Matrix p m R) =
      reachableSubmodule A B := by
  rw [outputNullingControllabilitySubspace_def, weaklyUnobservableSubspace_zero_output,
    stronglyControllableSubspace_zero_output, top_inf_eq]

end ControllabilitySubspace

section ControllabilitySubspaceField
variable {K n m p : Type*} [Field K] [Fintype n] [Fintype m]

/-- Over a field, `Matrix.outputNullingControllabilitySubspace A B C D` is itself output-nulling
controlled invariant. -/
theorem outputNullingControllabilitySubspace_le_outputNullingPreimage (A : Matrix n n K)
    (B : Matrix n m K) (C : Matrix p n K) (D : Matrix p m K) :
    outputNullingControllabilitySubspace A B C D ≤
      outputNullingPreimage A B C D (outputNullingControllabilitySubspace A B C D) := by
  intro x hx
  rcases mem_outputNullingControllabilitySubspace_iff.mp hx with ⟨hxV, hxS⟩
  have hxV' : x ∈ outputNullingPreimage A B C D (weaklyUnobservableSubspace A B C D) := by
    rwa [outputNullingPreimage_weaklyUnobservableSubspace]
  rcases mem_outputNullingPreimage_iff.mp hxV' with ⟨u, huV, hCD⟩
  have huS : A *ᵥ x + B *ᵥ u ∈ stronglyControllableSubspace A B C D := by
    rw [← stronglyReachableStepOp_stronglyControllableSubspace A B C D,
      mem_stronglyReachableStepOp_iff]
    exact ⟨x, hxS, u, hCD, rfl⟩
  exact mem_outputNullingPreimage_iff.mpr
    ⟨u, mem_outputNullingControllabilitySubspace_iff.mpr ⟨huV, huS⟩, hCD⟩

end ControllabilitySubspaceField

/-! ### 4. Dot-product annihilator, exact duality, and output-injection friends -/

section DotAnnihilator
variable {R n : Type*} [CommRing R] [Fintype n]

/-- The standard dot-product annihilator $S^{\perp} = \{ y \in R^n \mid \forall x \in S,\,
y \cdot x = 0 \}$ of a submodule $S \le R^n$. -/
def dotAnnihilator (S : Submodule R (n → R)) : Submodule R (n → R) where
  carrier := { y | ∀ x ∈ S, y ⬝ᵥ x = 0 }
  zero_mem' x _ := zero_dotProduct x
  add_mem' hy₁ hy₂ x hx := by rw [add_dotProduct, hy₁ x hx, hy₂ x hx, add_zero]
  smul_mem' c y hy x hx := by rw [smul_dotProduct, hy x hx, smul_zero]

/-- Set-level characterization of `Matrix.dotAnnihilator`. -/
theorem dotAnnihilator_def (S : Submodule R (n → R)) :
    (dotAnnihilator S : Set (n → R)) = { y | ∀ x ∈ S, y ⬝ᵥ x = 0 } := rfl

/-- Membership characterization of `Matrix.dotAnnihilator`. -/
@[simp, grind =]
lemma mem_dotAnnihilator_iff {S : Submodule R (n → R)} {y : n → R} :
    y ∈ dotAnnihilator S ↔ ∀ x ∈ S, y ⬝ᵥ x = 0 := Iff.rfl

/-- Antitonicity of `Matrix.dotAnnihilator`. -/
theorem dotAnnihilator_anti {S₁ S₂ : Submodule R (n → R)} (h : S₁ ≤ S₂) :
    dotAnnihilator S₂ ≤ dotAnnihilator S₁ :=
  fun _ hy x hx ↦ hy x (h hx)

/-- The dot-product annihilator of `⊤` is `⊥`. -/
@[simp]
lemma dotAnnihilator_top : dotAnnihilator (⊤ : Submodule R (n → R)) = ⊥ := by
  rw [eq_bot_iff]
  intro y hy
  exact dotProduct_eq_zero y fun x ↦ hy x trivial

/-- The dot-product annihilator of `⊥` is `⊤`. -/
@[simp]
lemma dotAnnihilator_bot : dotAnnihilator (⊥ : Submodule R (n → R)) = ⊤ := by
  rw [eq_top_iff]
  intro y _ x hx
  simp only [Submodule.mem_bot] at hx
  rw [hx, dotProduct_zero]

end DotAnnihilator

section DotAnnihilatorField
variable {K n : Type*} [Field K] [Fintype n]

private lemma dotAnnihilator_eq_orthogonal (S : Submodule K (n → K)) :
    dotAnnihilator S =
      LinearMap.BilinForm.orthogonal (dotProductBilin K K : LinearMap.BilinForm K (n → K)) S := by
  ext y
  simp [LinearMap.BilinForm.orthogonal, dotProduct_comm]

private lemma dotProductBilin_isRefl :
    LinearMap.BilinForm.IsRefl (dotProductBilin K K : LinearMap.BilinForm K (n → K)) :=
  fun x y h ↦ by simpa [dotProduct_comm] using h

private lemma dotProductBilin_nondegenerate :
    LinearMap.BilinForm.Nondegenerate (dotProductBilin K K : LinearMap.BilinForm K (n → K)) :=
  ⟨fun x h ↦ dotProduct_eq_zero x h,
    fun y h ↦ dotProduct_eq_zero y fun x ↦ by simpa [dotProduct_comm] using h x⟩

/-- Dimension formula for the dot-product annihilator over an arbitrary field:
$\dim_K(S^{\perp}) = |n| - \dim_K(S)$. -/
theorem finrank_dotAnnihilator (S : Submodule K (n → K)) :
    Module.finrank K (dotAnnihilator S) = Fintype.card n - Module.finrank K S := by
  rw [dotAnnihilator_eq_orthogonal,
    LinearMap.BilinForm.finrank_orthogonal dotProductBilin_nondegenerate,
    Module.finrank_fintype_fun_eq_card]

/-- Double dot-product annihilator involution over an arbitrary field: $(S^{\perp})^{\perp} = S$. -/
@[simp]
theorem dotAnnihilator_dotAnnihilator (S : Submodule K (n → K)) :
    dotAnnihilator (dotAnnihilator S) = S := by
  simp_rw [dotAnnihilator_eq_orthogonal]
  exact LinearMap.BilinForm.orthogonal_orthogonal
    dotProductBilin_nondegenerate dotProductBilin_isRefl S

/-- Order-reversing equivalence for `Matrix.dotAnnihilator` over a field. -/
theorem dotAnnihilator_le_dotAnnihilator_iff {S₁ S₂ : Submodule K (n → K)} :
    dotAnnihilator S₁ ≤ dotAnnihilator S₂ ↔ S₂ ≤ S₁ :=
  ⟨fun h ↦ by simpa only [dotAnnihilator_dotAnnihilator] using dotAnnihilator_anti h,
    fun h ↦ dotAnnihilator_anti h⟩

end DotAnnihilatorField

private def dotProductDualEquiv (K ι : Type*) [Field K] [Fintype ι] [DecidableEq ι] :
    (ι → K) ≃ₗ[K] Module.Dual K (ι → K) where
  toFun := dotProductBilin K K
  invFun φ i := φ (Pi.single i 1)
  left_inv y := by ext i; simp
  right_inv φ := by
    refine LinearMap.ext fun x ↦ ?_
    calc
      (fun i ↦ φ (Pi.single i 1)) ⬝ᵥ x = ∑ i, φ (Pi.single i 1) * x i := rfl
      _ = ∑ i, φ (x i • Pi.single i 1) := by
        refine Finset.sum_congr rfl fun i _ ↦ ?_
        rw [map_smul, smul_eq_mul, mul_comm]
      _ = φ (∑ i, x i • Pi.single i 1) := (map_sum φ _ _).symm
      _ = φ x := by
        congr 1
        ext j
        simp [Finset.sum_apply, Pi.single_apply]
  map_add' := map_add _
  map_smul' := map_smul _

private lemma dotProduct_mulVec_eq {R ι κ : Type*} [CommSemiring R] [Fintype ι] [Fintype κ]
    (M : Matrix ι κ R) (y : ι → R) (x : κ → R) :
    y ⬝ᵥ (M *ᵥ x) = (Mᵀ *ᵥ y) ⬝ᵥ x := by
  rw [dotProduct_mulVec, mulVec_transpose]

section DualityAndOutputInjection
variable {K n m p : Type*} [Field K] [Fintype n] [Fintype m] [Fintype p]

/-- Exact one-step operator duality between `Matrix.stronglyReachableStepOp` and
`Matrix.outputNullingPreimage`:
$\mathcal{S}(A, B, C, D; V^{\perp}) = \mathcal{V}(A^\top, C^\top, B^\top, D^\top; V)^{\perp}$. -/
theorem stronglyReachableStepOp_dotAnnihilator (A : Matrix n n K) (B : Matrix n m K)
    (C : Matrix p n K) (D : Matrix p m K) (V : Submodule K (n → K)) :
    stronglyReachableStepOp A B C D (dotAnnihilator V) =
      dotAnnihilator (outputNullingPreimage Aᵀ Cᵀ Bᵀ Dᵀ V) := by
  classical
  rw [← dotAnnihilator_dotAnnihilator (stronglyReachableStepOp A B C D (dotAnnihilator V))]
  congr 1
  ext z
  rw [mem_dotAnnihilator_iff, mem_outputNullingPreimage_iff]
  refine ⟨fun hz ↦ ?_, fun ⟨u', hu'V, hu'0⟩ y hy ↦ ?_⟩
  · let L : (n → K) × (m → K) →ₗ[K] (p → K) := LinearMap.coprod C.mulVecLin D.mulVecLin
    let U₁ : Submodule K ((n → K) × (m → K)) := (dotAnnihilator V).prod ⊤
    let U₂ : Submodule K ((n → K) × (m → K)) := LinearMap.ker L
    let Φ : Module.Dual K ((n → K) × (m → K)) :=
      { toFun := fun xu ↦ (Aᵀ *ᵥ z) ⬝ᵥ xu.1 + (Bᵀ *ᵥ z) ⬝ᵥ xu.2
        map_add' := fun xu₁ xu₂ ↦ by simp [dotProduct_add]; ring
        map_smul' := fun c xu ↦ by simp [dotProduct_smul, smul_eq_mul]; ring }
    have hΦ_mem : Φ ∈ (U₁ ⊓ U₂).dualAnnihilator := by
      rw [Submodule.mem_dualAnnihilator]
      intro xu hxu
      have hxV : xu.1 ∈ dotAnnihilator V := hxu.1.1
      have hCD : C *ᵥ xu.1 + D *ᵥ xu.2 = 0 := by simpa [U₂, L] using hxu.2
      have hmem : A *ᵥ xu.1 + B *ᵥ xu.2 ∈ stronglyReachableStepOp A B C D (dotAnnihilator V) :=
        mem_stronglyReachableStepOp_iff.mpr ⟨xu.1, hxV, xu.2, hCD, rfl⟩
      have hdot := hz (A *ᵥ xu.1 + B *ᵥ xu.2) hmem
      rw [dotProduct_add, dotProduct_mulVec_eq A z xu.1, dotProduct_mulVec_eq B z xu.2] at hdot
      exact hdot
    rw [Subspace.dualAnnihilator_inf_eq, Submodule.mem_sup] at hΦ_mem
    rcases hΦ_mem with ⟨φ₁, hφ₁, φ₂, hφ₂, hsum⟩
    rw [← LinearMap.range_dualMap_eq_dualAnnihilator_ker, LinearMap.mem_range] at hφ₂
    rcases hφ₂ with ⟨ψ, rfl⟩
    let v_dual : Module.Dual K (n → K) := φ₁.comp (LinearMap.inl K (n → K) (m → K))
    have hv_dual_mem : v_dual ∈ (dotAnnihilator V).dualAnnihilator := by
      rw [Submodule.mem_dualAnnihilator]
      intro x hx
      exact (Submodule.mem_dualAnnihilator φ₁).mp hφ₁ (x, 0) ⟨hx, trivial⟩
    let v : n → K := (dotProductDualEquiv K n).symm v_dual
    have hv_mem : v ∈ V := by
      rw [← dotAnnihilator_dotAnnihilator V, mem_dotAnnihilator_iff]
      intro x hx
      have hvx := (dotProductDualEquiv K n).apply_symm_apply v_dual
      have h0 : v_dual x = 0 := (Submodule.mem_dualAnnihilator v_dual).mp hv_dual_mem x hx
      have heval : v ⬝ᵥ x = v_dual x := DFunLike.congr_fun hvx x
      exact heval.trans h0
    let w : p → K := (dotProductDualEquiv K p).symm ψ
    have hψ_dot : ∀ r : p → K, ψ r = w ⬝ᵥ r := fun r ↦ by
      have hwr := (dotProductDualEquiv K p).apply_symm_apply ψ
      exact (DFunLike.congr_fun hwr r).symm
    have hA_eq : Aᵀ *ᵥ z = v + Cᵀ *ᵥ w := by
      refine dotProduct_eq _ _ fun x ↦ ?_
      have hxeq := DFunLike.congr_fun hsum (x, 0)
      have hvx : v ⬝ᵥ x = φ₁ (x, 0) :=
        DFunLike.congr_fun ((dotProductDualEquiv K n).apply_symm_apply v_dual) x
      have hΦx : Φ (x, 0) = (Aᵀ *ᵥ z) ⬝ᵥ x := by simp [Φ]
      have hφ₂x : ((LinearMap.coprod C.mulVecLin D.mulVecLin).dualMap ψ) (x, 0) =
          (Cᵀ *ᵥ w) ⬝ᵥ x := by
        simp [LinearMap.dualMap_apply, hψ_dot, dotProduct_mulVec_eq]
      have hlhs : (Aᵀ *ᵥ z) ⬝ᵥ x = φ₁ (x, 0) + (Cᵀ *ᵥ w) ⬝ᵥ x := by
        calc
          (Aᵀ *ᵥ z) ⬝ᵥ x = Φ (x, 0) := hΦx.symm
          _ = φ₁ (x, 0) + ((LinearMap.coprod C.mulVecLin D.mulVecLin).dualMap ψ) (x, 0) :=
            (DFunLike.congr_fun hsum (x, 0)).symm
          _ = φ₁ (x, 0) + (Cᵀ *ᵥ w) ⬝ᵥ x := by rw [hφ₂x]
      rw [hlhs, ← hvx, add_dotProduct]
    have hB_eq : Bᵀ *ᵥ z = Dᵀ *ᵥ w := by
      refine dotProduct_eq _ _ fun u ↦ ?_
      have hueq := DFunLike.congr_fun hsum (0, u)
      have hφ₁0 : φ₁ (0, u) = 0 :=
        (Submodule.mem_dualAnnihilator φ₁).mp hφ₁ (0, u) ⟨Submodule.zero_mem _, trivial⟩
      have hΦu : Φ (0, u) = (Bᵀ *ᵥ z) ⬝ᵥ u := by simp [Φ]
      have hφ₂u : ((LinearMap.coprod C.mulVecLin D.mulVecLin).dualMap ψ) (0, u) =
          (Dᵀ *ᵥ w) ⬝ᵥ u := by
        simp [LinearMap.dualMap_apply, hψ_dot, dotProduct_mulVec_eq]
      calc
        (Bᵀ *ᵥ z) ⬝ᵥ u = Φ (0, u) := hΦu.symm
        _ = φ₁ (0, u) + ((LinearMap.coprod C.mulVecLin D.mulVecLin).dualMap ψ) (0, u) :=
          hueq.symm
        _ = (Dᵀ *ᵥ w) ⬝ᵥ u := by rw [hφ₁0, zero_add, hφ₂u]
    refine ⟨-w, ?_, ?_⟩
    · simpa [mulVec_neg, hA_eq, add_assoc] using hv_mem
    · simp [mulVec_neg, hB_eq]
  · rcases mem_stronglyReachableStepOp_iff.mp hy with ⟨x, hx, u, hCD, rfl⟩
    have h1 : (Aᵀ *ᵥ z + Cᵀ *ᵥ u') ⬝ᵥ x = 0 := by
      rw [dotProduct_comm]
      exact hx _ hu'V
    calc
      z ⬝ᵥ (A *ᵥ x + B *ᵥ u) = z ⬝ᵥ (A *ᵥ x) + z ⬝ᵥ (B *ᵥ u) + u' ⬝ᵥ (C *ᵥ x + D *ᵥ u) := by
        rw [dotProduct_add, hCD, dotProduct_zero, add_zero]
      _ = (Aᵀ *ᵥ z + Cᵀ *ᵥ u') ⬝ᵥ x + (Bᵀ *ᵥ z + Dᵀ *ᵥ u') ⬝ᵥ u := by
        rw [dotProduct_add, add_dotProduct, add_dotProduct, dotProduct_mulVec_eq A z x,
          dotProduct_mulVec_eq B z u, dotProduct_mulVec_eq C u' x, dotProduct_mulVec_eq D u' u]
        ring
      _ = 0 := by rw [h1, hu'0, zero_dotProduct, add_zero]

/-- Step-by-step duality between `Matrix.stronglyReachableStep` and
`Matrix.weaklyUnobservableStep`:
$\mathscr{S}_k(A, B, C, D) = \mathscr{V}_k(A^\top, C^\top, B^\top, D^\top)^{\perp}$. -/
theorem stronglyReachableStep_eq_dotAnnihilator_weaklyUnobservableStep (A : Matrix n n K)
    (B : Matrix n m K) (C : Matrix p n K) (D : Matrix p m K) (k : ℕ) :
    stronglyReachableStep A B C D k =
      dotAnnihilator (weaklyUnobservableStep Aᵀ Cᵀ Bᵀ Dᵀ k) := by
  induction k with
  | zero => simp
  | succ k ih =>
    rw [stronglyReachableStep_succ, ih, stronglyReachableStepOp_dotAnnihilator,
      weaklyUnobservableStep_succ]

/-- Exact subspace duality between the strongly controllable subspace and the weakly unobservable
subspace of the transposed system:
$\mathscr{S}^*(A, B, C, D) = \mathscr{V}^*(A^\top, C^\top, B^\top, D^\top)^{\perp}$. -/
theorem stronglyControllableSubspace_eq_dotAnnihilator_weaklyUnobservableSubspace
    (A : Matrix n n K) (B : Matrix n m K) (C : Matrix p n K) (D : Matrix p m K) :
    stronglyControllableSubspace A B C D =
      dotAnnihilator (weaklyUnobservableSubspace Aᵀ Cᵀ Bᵀ Dᵀ) := by
  rw [← stronglyReachableStep_card, ← weaklyUnobservableStep_card]
  exact stronglyReachableStep_eq_dotAnnihilator_weaklyUnobservableStep A B C D (Fintype.card n)

/-- Dual subspace identity between the weakly unobservable subspace and the strongly controllable
subspace of the transposed system:
$\mathscr{V}^*(A, B, C, D) = \mathscr{S}^*(A^\top, C^\top, B^\top, D^\top)^{\perp}$. -/
theorem weaklyUnobservableSubspace_eq_dotAnnihilator_stronglyControllableSubspace
    (A : Matrix n n K) (B : Matrix n m K) (C : Matrix p n K) (D : Matrix p m K) :
    weaklyUnobservableSubspace A B C D =
      dotAnnihilator (stronglyControllableSubspace Aᵀ Cᵀ Bᵀ Dᵀ) := by
  rw [stronglyControllableSubspace_eq_dotAnnihilator_weaklyUnobservableSubspace,
    Matrix.transpose_transpose, Matrix.transpose_transpose, Matrix.transpose_transpose,
    Matrix.transpose_transpose, dotAnnihilator_dotAnnihilator]

/-- Output-injection characterization of conditioned invariance over a field:
$\mathcal{S}(A, B, C, D; T) \subseteq T$ if and only if there exists an output-injection matrix
$K_{\mathrm{inj}} \in M_{n \times p}(K)$ such that $(A + K_{\mathrm{inj}} C)(T) \subseteq T$
and $\mathrm{im}(B + K_{\mathrm{inj}} D) \subseteq T$. -/
theorem isConditionedInvariant_iff_exists_outputInjection {A : Matrix n n K} {B : Matrix n m K}
    {C : Matrix p n K} {D : Matrix p m K} {T : Submodule K (n → K)} :
    stronglyReachableStepOp A B C D T ≤ T ↔
      ∃ K_inj : Matrix n p K,
        (∀ x ∈ T, (A + K_inj * C) *ᵥ x ∈ T) ∧ (∀ u : m → K, (B + K_inj * D) *ᵥ u ∈ T) := by
  let V := dotAnnihilator T
  have hTV : T = dotAnnihilator V := (dotAnnihilator_dotAnnihilator T).symm
  have h1 : stronglyReachableStepOp A B C D T ≤ T ↔
      V ≤ outputNullingPreimage Aᵀ Cᵀ Bᵀ Dᵀ V := by
    conv_lhs => rw [hTV, stronglyReachableStepOp_dotAnnihilator,
      dotAnnihilator_le_dotAnnihilator_iff]
  rw [h1, isOutputNullingControlledInvariant_iff_exists_friend]
  refine ⟨fun ⟨F, hF⟩ ↦ ⟨Fᵀ, ?_, ?_⟩, fun ⟨K_inj, hAC, hBD⟩ ↦ ⟨K_injᵀ, fun z hz ↦ ?_⟩⟩
  · intro x hx
    rw [hTV, mem_dotAnnihilator_iff]
    intro z hz
    rw [dotProduct_comm, dotProduct_mulVec_eq, Matrix.transpose_add, Matrix.transpose_mul,
      Matrix.transpose_transpose, dotProduct_comm]
    exact mem_dotAnnihilator_iff.mp (hTV ▸ hx) _ (hF z hz).1
  · intro u
    rw [hTV, mem_dotAnnihilator_iff]
    intro z hz
    rw [dotProduct_comm, dotProduct_mulVec_eq, Matrix.transpose_add, Matrix.transpose_mul,
      Matrix.transpose_transpose, (hF z hz).2, zero_dotProduct]
  · refine ⟨?_, ?_⟩
    · rw [← dotAnnihilator_dotAnnihilator V, ← hTV, mem_dotAnnihilator_iff]
      intro x hx
      rw [← Matrix.transpose_transpose K_inj, ← Matrix.transpose_mul,
        ← Matrix.transpose_add, ← dotProduct_mulVec_eq, Matrix.transpose_transpose, dotProduct_comm]
      exact mem_dotAnnihilator_iff.mp (hTV ▸ hAC x hx) z hz
    · refine dotProduct_eq_zero _ fun u ↦ ?_
      rw [← Matrix.transpose_transpose K_inj, ← Matrix.transpose_mul,
        ← Matrix.transpose_add, ← dotProduct_mulVec_eq, Matrix.transpose_transpose, dotProduct_comm]
      exact mem_dotAnnihilator_iff.mp (hTV ▸ hBD u) z hz

end DualityAndOutputInjection

/-! ### 5. Euclidean realization -/

section EuclideanRealization
variable {n m p : Type*} [Fintype n] [Fintype m]

/-- Euclidean realization of the strongly controllable subspace $\mathscr{S}^*(A, B, C, D)$ in
`EuclideanSpace ℝ n` via `(WithLp.linearEquiv 2 ℝ (n → ℝ)).symm`. -/
def stronglyControllableSubspaceEuclidean (A : Matrix n n ℝ) (B : Matrix n m ℝ)
    (C : Matrix p n ℝ) (D : Matrix p m ℝ) : Submodule ℝ (EuclideanSpace ℝ n) :=
  Submodule.map ((WithLp.linearEquiv 2 ℝ (n → ℝ)).symm : (n → ℝ) →ₗ[ℝ] EuclideanSpace ℝ n)
    (stronglyControllableSubspace A B C D)

/-- Defining `Submodule.map` characterization of `Matrix.stronglyControllableSubspaceEuclidean`. -/
theorem stronglyControllableSubspaceEuclidean_def (A : Matrix n n ℝ) (B : Matrix n m ℝ)
    (C : Matrix p n ℝ) (D : Matrix p m ℝ) :
    stronglyControllableSubspaceEuclidean A B C D =
      Submodule.map ((WithLp.linearEquiv 2 ℝ (n → ℝ)).symm : (n → ℝ) →ₗ[ℝ] EuclideanSpace ℝ n)
        (stronglyControllableSubspace A B C D) := rfl

/-- Membership characterization of `Matrix.stronglyControllableSubspaceEuclidean`. -/
@[simp, grind =]
lemma mem_stronglyControllableSubspaceEuclidean_iff {A : Matrix n n ℝ} {B : Matrix n m ℝ}
    {C : Matrix p n ℝ} {D : Matrix p m ℝ} {x : EuclideanSpace ℝ n} :
    x ∈ stronglyControllableSubspaceEuclidean A B C D ↔
      x.ofLp ∈ stronglyControllableSubspace A B C D := by
  rw [stronglyControllableSubspaceEuclidean_def, Submodule.mem_map]
  refine ⟨fun ⟨y, hy, hyx⟩ ↦ ?_, fun hx ↦ ⟨x.ofLp, hx, rfl⟩⟩
  rw [← hyx]
  exact hy

end EuclideanRealization

/-! ### 6. Concrete `Fin 2` witnesses -/

section FinTwoWitnesses

/-- Positive witness: for the two-dimensional shift integrator `(A_shift, B_shift)` with output
$C = (1 \; 0)$ and zero feedthrough $D = 0$, the strongly controllable subspace equals `⊤`. -/
theorem stronglyControllableSubspace_shift_zero_fin_two :
    stronglyControllableSubspace
        (Matrix.of fun (i j : Fin 2) ↦ if i = 0 ∧ j = 1 then (1 : ℝ) else 0)
        (Matrix.of fun (i : Fin 2) (_ : Fin 1) ↦ if i = 1 then (1 : ℝ) else 0)
        (Matrix.of fun (_ : Fin 1) (j : Fin 2) ↦ if j = 0 then (1 : ℝ) else 0)
        (0 : Matrix (Fin 1) (Fin 1) ℝ) = ⊤ := by
  let A : Matrix (Fin 2) (Fin 2) ℝ := Matrix.of fun i j ↦ if i = 0 ∧ j = 1 then 1 else 0
  let B : Matrix (Fin 2) (Fin 1) ℝ := Matrix.of fun i _ ↦ if i = 1 then 1 else 0
  let C : Matrix (Fin 1) (Fin 2) ℝ := Matrix.of fun _ j ↦ if j = 0 then 1 else 0
  let D : Matrix (Fin 1) (Fin 1) ℝ := 0
  rw [← stronglyReachableStep_card, Fintype.card_fin, eq_top_iff]
  intro y _
  rw [stronglyReachableStep_succ, mem_stronglyReachableStepOp_iff]
  let x : Fin 2 → ℝ := fun i ↦ if i = 0 then 0 else y 0
  let u : Fin 1 → ℝ := fun _ ↦ y 1
  have hx : x ∈ stronglyReachableStep A B C D 1 := by
    rw [stronglyReachableStep_succ, stronglyReachableStep_zero, mem_stronglyReachableStepOp_iff]
    refine ⟨0, Submodule.zero_mem _, fun _ ↦ y 0, by simp [C, D], ?_⟩
    ext i
    fin_cases i <;> simp [A, B, x, Matrix.mulVec, dotProduct]
  refine ⟨x, hx, u, ?_, ?_⟩
  · ext i
    fin_cases i
    simp [x, Matrix.mulVec, dotProduct, Fin.sum_univ_two]
  · ext i
    fin_cases i <;> simp [x, u, Matrix.mulVec, dotProduct, Fin.sum_univ_two]

/-- Negative witness: adding nonzero feedthrough $D = (1)$ to the shift integrator collapses the
strongly controllable subspace to `⊥` (and in particular `≠ ⊤`). -/
theorem stronglyControllableSubspace_shift_unit_fin_two :
    stronglyControllableSubspace
        (Matrix.of fun (i j : Fin 2) ↦ if i = 0 ∧ j = 1 then (1 : ℝ) else 0)
        (Matrix.of fun (i : Fin 2) (_ : Fin 1) ↦ if i = 1 then (1 : ℝ) else 0)
        (Matrix.of fun (_ : Fin 1) (j : Fin 2) ↦ if j = 0 then (1 : ℝ) else 0)
        (1 : Matrix (Fin 1) (Fin 1) ℝ) = ⊥ ∧
      stronglyControllableSubspace
          (Matrix.of fun (i j : Fin 2) ↦ if i = 0 ∧ j = 1 then (1 : ℝ) else 0)
          (Matrix.of fun (i : Fin 2) (_ : Fin 1) ↦ if i = 1 then (1 : ℝ) else 0)
          (Matrix.of fun (_ : Fin 1) (j : Fin 2) ↦ if j = 0 then (1 : ℝ) else 0)
          (1 : Matrix (Fin 1) (Fin 1) ℝ) ≠ ⊤ := by
  let A : Matrix (Fin 2) (Fin 2) ℝ := Matrix.of fun i j ↦ if i = 0 ∧ j = 1 then 1 else 0
  let B : Matrix (Fin 2) (Fin 1) ℝ := Matrix.of fun i _ ↦ if i = 1 then 1 else 0
  let C : Matrix (Fin 1) (Fin 2) ℝ := Matrix.of fun _ j ↦ if j = 0 then 1 else 0
  let D : Matrix (Fin 1) (Fin 1) ℝ := 1
  have h1 : stronglyReachableStep A B C D 1 = ⊥ := by
    rw [eq_bot_iff]
    intro y hy
    rw [stronglyReachableStep_succ, stronglyReachableStep_zero,
      mem_stronglyReachableStepOp_iff] at hy
    rcases hy with ⟨x, hx, u, hCD, rfl⟩
    rw [Submodule.mem_bot] at hx
    subst hx
    have hu : u = 0 := by
      ext i
      fin_cases i
      simpa [D] using congrFun hCD 0
    simp [hu]
  have hbot : stronglyControllableSubspace A B C D = ⊥ := by
    rw [← stronglyReachableStep_card, Fintype.card_fin]
    exact (stronglyReachableStep_eq_of_succ_eq (k := 0) h1 (Nat.le_add_left 0 2)).trans rfl
  refine ⟨hbot, ?_⟩
  rw [hbot]
  exact bot_ne_top

/-- Feedback-friend witness: with $(A, B, C) = (0, I_2, (1 \; 0))$, friend feedback $F = 0$, and
precompensator $G = \mathrm{diag}(0, 1)$, the closed-loop quadruple
$(A + B F, B G, C F, C G)$ has strongly controllable subspace equal to the proper line
$\mathrm{span}_{\mathbb{R}}\{(0, 1)^\top\}$. -/
theorem stronglyControllableSubspace_feedbackFriend_fin_two :
    stronglyControllableSubspace
        ((0 : Matrix (Fin 2) (Fin 2) ℝ) +
          (1 : Matrix (Fin 2) (Fin 2) ℝ) * (0 : Matrix (Fin 2) (Fin 2) ℝ))
        ((1 : Matrix (Fin 2) (Fin 2) ℝ) * Matrix.diagonal ![(0 : ℝ), 1])
        ((Matrix.of fun (_ : Fin 1) (j : Fin 2) ↦ if j = 0 then (1 : ℝ) else 0) *
          (0 : Matrix (Fin 2) (Fin 2) ℝ))
        ((Matrix.of fun (_ : Fin 1) (j : Fin 2) ↦ if j = 0 then (1 : ℝ) else 0) *
          Matrix.diagonal ![(0 : ℝ), 1]) =
      Submodule.span ℝ {![(0 : ℝ), 1]} := by
  let G : Matrix (Fin 2) (Fin 2) ℝ := Matrix.diagonal ![(0 : ℝ), 1]
  have hCG :
      (Matrix.of fun (_ : Fin 1) (j : Fin 2) ↦ if j = 0 then (1 : ℝ) else 0) * G = 0 := by
    ext i j
    fin_cases i
    fin_cases j <;> simp [G, Matrix.mul_apply]
  have hline : LinearMap.range G.mulVecLin = Submodule.span ℝ {![(0 : ℝ), 1]} := by
    refine le_antisymm ?_ ?_
    · rintro y ⟨u, rfl⟩
      rw [Submodule.mem_span_singleton]
      refine ⟨u 1, ?_⟩
      ext i
      fin_cases i <;> simp [G, Matrix.mulVec, dotProduct, Fin.sum_univ_two]
    · rw [Submodule.span_singleton_le_iff_mem]
      refine ⟨![(0 : ℝ), 1], ?_⟩
      ext i
      fin_cases i <;> simp [G, Matrix.mulVec, dotProduct, Fin.sum_univ_two]
  have hD :
      (Matrix.of fun (_ : Fin 1) (j : Fin 2) ↦ if j = 0 then (1 : ℝ) else 0) *
        Matrix.diagonal ![(0 : ℝ), 1] = 0 := hCG
  simp only [Matrix.mul_zero, add_zero, Matrix.one_mul]
  rw [hD, stronglyControllableSubspace_zero_output]
  refine le_antisymm (iSup_le fun k ↦ ?_) ?_
  · rcases k with _ | k
    · simpa using hline.le
    · simp [zero_pow (Nat.succ_ne_zero k)]
  · simpa [hline] using range_pow_mul_le_reachableSubmodule (0 : Matrix (Fin 2) (Fin 2) ℝ) G 0

end FinTwoWitnesses

end Matrix
