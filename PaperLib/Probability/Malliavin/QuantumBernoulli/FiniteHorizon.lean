module

public import PaperLib.Probability.Malliavin.QuantumBernoulli.Anticommutation

/-!
# Finite-Horizon Bernoulli Subspaces, Restricted CAR, and Orthogonal Projections

This module constructs the `2 ^ (n + 1)`-dimensional finite-horizon subspaces
`ProbabilityTheory.bernoulliSubspace` of `Lp ℂ 2 (bernoulliNoiseMeasure p hp)` spanned by
Walsh–Bernoulli chaos monomials supported in `{0, …, n}` together with their finite orthonormal
bases `ProbabilityTheory.bernoulliSubspaceBasis`. We establish joint invariance under the
annihilation, creation, number, and shift operators for `k ≤ n`, construct the restricted bounded
linear operators `ProbabilityTheory.bernoulliSubspaceAnnihil`,
`ProbabilityTheory.bernoulliSubspaceCreate`, and `ProbabilityTheory.bernoulliSubspaceShift`
satisfying the equal-time canonical anti-commutation relations on `bernoulliSubspace p hp n`, and
develop the orthogonal projections `ProbabilityTheory.bernoulliProj` along the strictly increasing
filtration `(bernoulliSubspace p hp n)_{n ∈ ℕ}` with strong convergence to the identity.

## Main declarations

* `ProbabilityTheory.bernoulliSubspace`, `ProbabilityTheory.bernoulliSubspaceBasis`,
  `ProbabilityTheory.finrank_bernoulliSubspace`, `ProbabilityTheory.isClosed_bernoulliSubspace`:
  the `2 ^ (n + 1)`-dimensional finite-horizon chaos subspace and its canonical finite orthonormal
  basis indexed by `↥((Finset.Iic n).powerset)`.
* `ProbabilityTheory.bernoulliAnnihil_mem_bernoulliSubspace`,
  `ProbabilityTheory.bernoulliCreate_mem_bernoulliSubspace`,
  `ProbabilityTheory.bernoulliNumber_mem_bernoulliSubspace`,
  `ProbabilityTheory.bernoulliShift_mem_bernoulliSubspace`: joint invariance of
  `bernoulliSubspace p hp n` under quantum Bernoulli operators at times `k ≤ n`.
* `ProbabilityTheory.bernoulliSubspaceAnnihil`, `ProbabilityTheory.bernoulliSubspaceCreate`,
  `ProbabilityTheory.bernoulliSubspaceShift`,
  `ProbabilityTheory.bernoulliSubspaceAnnihil_mul_bernoulliSubspaceCreate_add`,
  `ProbabilityTheory.bernoulliSubspaceShift_mem_unitary`: restricted QBN operators on
  `bernoulliSubspace p hp n`, unit norms, and restricted equal-time CAR.
* `ProbabilityTheory.bernoulliProj`, `ProbabilityTheory.bernoulliProj_apply`,
  `ProbabilityTheory.isStarProjection_bernoulliProj`,
  `ProbabilityTheory.strictMono_bernoulliSubspace`,
  `ProbabilityTheory.iSup_bernoulliSubspace_topologicalClosure`,
  `ProbabilityTheory.tendsto_bernoulliProj`: finite-horizon orthogonal projections, tower property,
  strictly increasing subspace filtration, and strong operator convergence `P_n f → f`.

## References

* Ce Wang, *The uniform measure for quantum walk on hypercube: A quantum Bernoulli noises
  approach*, arXiv:2211.07948 (2022) (source licensed under CC BY 4.0).
-/

public section

noncomputable section

open MeasureTheory Filter Set
open scoped Topology ENNReal symmDiff

namespace ProbabilityTheory

/-! ### Finite-horizon subsets and position subspaces -/

private lemma card_powerset_Iic (n : ℕ) : (Finset.Iic n).powerset.card = 2 ^ (n + 1) := by
  rw [Finset.card_powerset, Nat.card_Iic]

private lemma sdiff_singleton_mem_powerset_Iic {n k : ℕ} {σ : Finset ℕ}
    (hσ : σ ∈ (Finset.Iic n).powerset) : σ \ {k} ∈ (Finset.Iic n).powerset :=
  Finset.mem_powerset.mpr (Finset.sdiff_subset.trans (Finset.mem_powerset.mp hσ))

private lemma union_singleton_mem_powerset_Iic {n k : ℕ} (hk : k ≤ n) {σ : Finset ℕ}
    (hσ : σ ∈ (Finset.Iic n).powerset) : σ ∪ {k} ∈ (Finset.Iic n).powerset :=
  Finset.mem_powerset.mpr (Finset.union_subset (Finset.mem_powerset.mp hσ)
    (Finset.singleton_subset_iff.mpr (Finset.mem_Iic.mpr hk)))

section FiniteHorizonSubspaces

variable (p : ℕ → ℝ) (hp : ∀ n, p n ∈ Set.Ioo 0 1)

/-- The finite-horizon Bernoulli subspace `𝔥_n ⊂ Lp ℂ 2 (bernoulliNoiseMeasure p hp)`
spanned by Walsh–Bernoulli chaos monomials supported in `{0, …, n}`. -/
def bernoulliSubspace (n : ℕ) : Submodule ℂ (Lp ℂ 2 (bernoulliNoiseMeasure p hp)) :=
  Submodule.span ℂ (bernoulliChaosLp p hp '' ((Finset.Iic n).powerset : Set (Finset ℕ)))

theorem bernoulliSubspace_def (n : ℕ) :
    bernoulliSubspace p hp n =
      Submodule.span ℂ (bernoulliChaosLp p hp '' ((Finset.Iic n).powerset : Set (Finset ℕ))) := by
  rfl

/-- Every chaos monomial `Z_σ` with `σ ∈ (Finset.Iic n).powerset` belongs to
`bernoulliSubspace p hp n`. -/
theorem bernoulliChaosLp_mem_bernoulliSubspace {n : ℕ} {σ : Finset ℕ}
    (hσ : σ ∈ (Finset.Iic n).powerset) : bernoulliChaosLp p hp σ ∈ bernoulliSubspace p hp n :=
  Submodule.subset_span ⟨σ, hσ, rfl⟩

/-- Every chaos monomial `Z_σ` with `σ ⊆ Finset.Iic n` belongs to `bernoulliSubspace p hp n`. -/
theorem bernoulliChaosLp_mem_bernoulliSubspace_of_subset {n : ℕ} {σ : Finset ℕ}
    (hσ : σ ⊆ Finset.Iic n) : bernoulliChaosLp p hp σ ∈ bernoulliSubspace p hp n :=
  bernoulliChaosLp_mem_bernoulliSubspace p hp (Finset.mem_powerset.mpr hσ)

@[simp, grind =]
theorem bernoulliChaosLp_mem_bernoulliSubspace_iff {n : ℕ} {σ : Finset ℕ} :
    bernoulliChaosLp p hp σ ∈ bernoulliSubspace p hp n ↔ σ ⊆ Finset.Iic n := by
  refine ⟨fun hmem ↦ ?_, bernoulliChaosLp_mem_bernoulliSubspace_of_subset p hp⟩
  by_contra hnot
  have horth : ∀ u ∈ bernoulliSubspace p hp n, inner ℂ (bernoulliChaosLp p hp σ) u = 0 := by
    intro u hu
    refine Submodule.span_induction ?_ (by simp)
      (fun x y _ _ hx hy ↦ by rw [inner_add_right, hx, hy, add_zero])
      (fun c x _ hx ↦ by rw [inner_smul_right, hx, mul_zero]) hu
    rintro _ ⟨τ, hτ, rfl⟩
    have hne : σ ≠ τ := fun hEq ↦ hnot (hEq ▸ Finset.mem_powerset.mp hτ)
    rw [inner_bernoulliChaosLp]; simp [hne]
  have hself := horth (bernoulliChaosLp p hp σ) hmem
  rw [inner_bernoulliChaosLp] at hself; simp at hself

private lemma orthonormal_bernoulliSubspace_family (n : ℕ) :
    Orthonormal ℂ (fun σ : ↥((Finset.Iic n).powerset) ↦
      (⟨bernoulliChaosLp p hp σ.val,
        bernoulliChaosLp_mem_bernoulliSubspace p hp σ.property⟩ :
        ↥(bernoulliSubspace p hp n))) := by
  rw [orthonormal_iff_ite]; intro σ τ
  change inner ℂ (bernoulliChaosLp p hp σ.val) (bernoulliChaosLp p hp τ.val) =
    if σ = τ then 1 else 0
  rw [inner_bernoulliChaosLp]
  by_cases h : σ = τ
  · subst h; simp
  · have hval : σ.val ≠ τ.val := fun hv ↦ h (Subtype.ext hv)
    simp [h, hval]

private lemma top_le_span_bernoulliSubspace_family (n : ℕ) :
    (⊤ : Submodule ℂ ↥(bernoulliSubspace p hp n)) ≤ Submodule.span ℂ
      (Set.range fun σ : ↥((Finset.Iic n).powerset) ↦
        (⟨bernoulliChaosLp p hp σ.val,
          bernoulliChaosLp_mem_bernoulliSubspace p hp σ.property⟩ :
          ↥(bernoulliSubspace p hp n))) := by
  rintro ⟨u, hu⟩ -
  refine Submodule.span_induction
    (p := fun v hv ↦ (⟨v, hv⟩ : ↥(bernoulliSubspace p hp n)) ∈ Submodule.span ℂ
      (Set.range fun σ : ↥((Finset.Iic n).powerset) ↦
        (⟨bernoulliChaosLp p hp σ.val,
          bernoulliChaosLp_mem_bernoulliSubspace p hp σ.property⟩ :
          ↥(bernoulliSubspace p hp n))))
    (by rintro _ ⟨σ, hσ, rfl⟩; exact Submodule.subset_span ⟨⟨σ, hσ⟩, rfl⟩)
    (Submodule.zero_mem _) (fun _ _ _ _ ↦ Submodule.add_mem _)
    (fun c _ _ ↦ Submodule.smul_mem _ c) hu

/-- Canonical finite `OrthonormalBasis` of `bernoulliSubspace p hp n` indexed by
`↥((Finset.Iic n).powerset)`. -/
def bernoulliSubspaceBasis (n : ℕ) :
    OrthonormalBasis ↥((Finset.Iic n).powerset) ℂ ↥(bernoulliSubspace p hp n) :=
  OrthonormalBasis.mk (orthonormal_bernoulliSubspace_family p hp n)
    (top_le_span_bernoulliSubspace_family p hp n)

theorem bernoulliSubspaceBasis_def (n : ℕ) (σ : ↥((Finset.Iic n).powerset)) :
    bernoulliSubspaceBasis p hp n σ =
      ⟨bernoulliChaosLp p hp (σ : Finset ℕ),
        bernoulliChaosLp_mem_bernoulliSubspace p hp σ.property⟩ := by
  change (OrthonormalBasis.mk (orthonormal_bernoulliSubspace_family p hp n)
    (top_le_span_bernoulliSubspace_family p hp n)) σ = _
  rw [OrthonormalBasis.coe_mk]

@[simp, grind =]
theorem coe_bernoulliSubspaceBasis_apply (n : ℕ) (σ : ↥((Finset.Iic n).powerset)) :
    ((bernoulliSubspaceBasis p hp n σ : ↥(bernoulliSubspace p hp n)) :
        Lp ℂ 2 (bernoulliNoiseMeasure p hp)) = bernoulliChaosLp p hp (σ : Finset ℕ) := by
  rw [bernoulliSubspaceBasis_def]

/-- Each finite-horizon subspace `bernoulliSubspace p hp n` is finite-dimensional over `ℂ`. -/
instance instFiniteDimensionalBernoulliSubspace (n : ℕ) :
    FiniteDimensional ℂ ↥(bernoulliSubspace p hp n) :=
  Module.Finite.of_basis (bernoulliSubspaceBasis p hp n).toBasis

/-- The finite-horizon subspace `bernoulliSubspace p hp n` has complex dimension `2 ^ (n + 1)`. -/
@[simp]
theorem finrank_bernoulliSubspace (n : ℕ) :
    Module.finrank ℂ ↥(bernoulliSubspace p hp n) = 2 ^ (n + 1) := by
  rw [Module.finrank_eq_card_basis (bernoulliSubspaceBasis p hp n).toBasis, Fintype.card_coe,
    card_powerset_Iic]

/-- Each finite-horizon subspace `bernoulliSubspace p hp n` is norm-closed in
`Lp ℂ 2 (bernoulliNoiseMeasure p hp)`. -/
theorem isClosed_bernoulliSubspace (n : ℕ) :
    IsClosed (bernoulliSubspace p hp n : Set (Lp ℂ 2 (bernoulliNoiseMeasure p hp))) :=
  Submodule.isClosed_of_finiteDimensional (bernoulliSubspace p hp n)

/-- Each finite-horizon subspace `bernoulliSubspace p hp n` admits an orthogonal projection in
`Lp ℂ 2 (bernoulliNoiseMeasure p hp)`. -/
instance instHasOrthogonalProjectionBernoulliSubspace (n : ℕ) :
    (bernoulliSubspace p hp n).HasOrthogonalProjection := inferInstance

/-! ### Joint invariance and restricted equal-time CAR on `bernoulliSubspace` -/

/-- For `k ≤ n`, `bernoulliSubspace p hp n` is invariant under `bernoulliAnnihil p hp k`. -/
theorem bernoulliAnnihil_mem_bernoulliSubspace {n k : ℕ} (_hk : k ≤ n)
    {u : Lp ℂ 2 (bernoulliNoiseMeasure p hp)} (hu : u ∈ bernoulliSubspace p hp n) :
    bernoulliAnnihil p hp k u ∈ bernoulliSubspace p hp n := by
  refine Submodule.span_induction ?_ (by simp)
    (fun x y _ _ hx hy ↦ by rw [map_add]; exact add_mem hx hy)
    (fun c x _ hx ↦ by rw [map_smul]; exact Submodule.smul_mem _ c hx) hu
  rintro _ ⟨σ, hσ, rfl⟩; rw [bernoulliAnnihil_bernoulliChaosLp]
  exact Submodule.smul_mem _ _
    (bernoulliChaosLp_mem_bernoulliSubspace p hp (sdiff_singleton_mem_powerset_Iic hσ))

/-- For `k ≤ n`, `bernoulliSubspace p hp n` is invariant under `bernoulliCreate p hp k`. -/
theorem bernoulliCreate_mem_bernoulliSubspace {n k : ℕ} (hk : k ≤ n)
    {u : Lp ℂ 2 (bernoulliNoiseMeasure p hp)} (hu : u ∈ bernoulliSubspace p hp n) :
    bernoulliCreate p hp k u ∈ bernoulliSubspace p hp n := by
  refine Submodule.span_induction ?_ (by simp)
    (fun x y _ _ hx hy ↦ by rw [map_add]; exact add_mem hx hy)
    (fun c x _ hx ↦ by rw [map_smul]; exact Submodule.smul_mem _ c hx) hu
  rintro _ ⟨σ, hσ, rfl⟩; rw [bernoulliCreate_bernoulliChaosLp]
  exact Submodule.smul_mem _ _
    (bernoulliChaosLp_mem_bernoulliSubspace p hp (union_singleton_mem_powerset_Iic hk hσ))

/-- For `k ≤ n`, `bernoulliSubspace p hp n` is invariant under `bernoulliNumber p hp k`. -/
theorem bernoulliNumber_mem_bernoulliSubspace {n k : ℕ} (hk : k ≤ n)
    {u : Lp ℂ 2 (bernoulliNoiseMeasure p hp)} (hu : u ∈ bernoulliSubspace p hp n) :
    bernoulliNumber p hp k u ∈ bernoulliSubspace p hp n := by
  rw [bernoulliNumber_def, mul_apply_eq_comp]
  exact bernoulliCreate_mem_bernoulliSubspace p hp hk
    (bernoulliAnnihil_mem_bernoulliSubspace p hp hk hu)

/-- For `k ≤ n`, `bernoulliSubspace p hp n` is invariant under `bernoulliShift p hp k`. -/
theorem bernoulliShift_mem_bernoulliSubspace {n k : ℕ} (hk : k ≤ n)
    {u : Lp ℂ 2 (bernoulliNoiseMeasure p hp)} (hu : u ∈ bernoulliSubspace p hp n) :
    bernoulliShift p hp k u ∈ bernoulliSubspace p hp n := by
  rw [bernoulliShift_def, add_apply]
  exact add_mem (bernoulliCreate_mem_bernoulliSubspace p hp hk hu)
    (bernoulliAnnihil_mem_bernoulliSubspace p hp hk hu)

/-- Restricted annihilation operator `d_k = ∂_k|_{𝔥_n}` on `bernoulliSubspace p hp n` for
`k : Fin (n + 1)`. -/
def bernoulliSubspaceAnnihil (n : ℕ) (k : Fin (n + 1)) :
    ↥(bernoulliSubspace p hp n) →L[ℂ] ↥(bernoulliSubspace p hp n) :=
  (bernoulliAnnihil p hp k).restrict fun _ hu ↦
    bernoulliAnnihil_mem_bernoulliSubspace p hp (Nat.le_of_lt_succ k.isLt) hu

theorem bernoulliSubspaceAnnihil_def (n : ℕ) (k : Fin (n + 1)) :
    bernoulliSubspaceAnnihil p hp n k = (bernoulliAnnihil p hp k).restrict fun _ hu ↦
      bernoulliAnnihil_mem_bernoulliSubspace p hp (Nat.le_of_lt_succ k.isLt) hu := by rfl

/-- Restricted creation operator `d_k^† = ∂_k^*|_{𝔥_n}` on `bernoulliSubspace p hp n` for
`k : Fin (n + 1)`. -/
def bernoulliSubspaceCreate (n : ℕ) (k : Fin (n + 1)) :
    ↥(bernoulliSubspace p hp n) →L[ℂ] ↥(bernoulliSubspace p hp n) :=
  (bernoulliCreate p hp k).restrict fun _ hu ↦
    bernoulliCreate_mem_bernoulliSubspace p hp (Nat.le_of_lt_succ k.isLt) hu

theorem bernoulliSubspaceCreate_def (n : ℕ) (k : Fin (n + 1)) :
    bernoulliSubspaceCreate p hp n k = (bernoulliCreate p hp k).restrict fun _ hu ↦
      bernoulliCreate_mem_bernoulliSubspace p hp (Nat.le_of_lt_succ k.isLt) hu := by rfl

/-- Restricted shift operator `s_k = S_k|_{𝔥_n}` on `bernoulliSubspace p hp n` for
`k : Fin (n + 1)`. -/
def bernoulliSubspaceShift (n : ℕ) (k : Fin (n + 1)) :
    ↥(bernoulliSubspace p hp n) →L[ℂ] ↥(bernoulliSubspace p hp n) :=
  (bernoulliShift p hp k).restrict fun _ hu ↦
    bernoulliShift_mem_bernoulliSubspace p hp (Nat.le_of_lt_succ k.isLt) hu

theorem bernoulliSubspaceShift_def (n : ℕ) (k : Fin (n + 1)) :
    bernoulliSubspaceShift p hp n k = (bernoulliShift p hp k).restrict fun _ hu ↦
      bernoulliShift_mem_bernoulliSubspace p hp (Nat.le_of_lt_succ k.isLt) hu := by rfl

@[simp, grind =]
theorem coe_bernoulliSubspaceAnnihil_apply (n : ℕ) (k : Fin (n + 1))
    (u : ↥(bernoulliSubspace p hp n)) :
    ((bernoulliSubspaceAnnihil p hp n k u : ↥(bernoulliSubspace p hp n)) :
        Lp ℂ 2 (bernoulliNoiseMeasure p hp)) = bernoulliAnnihil p hp k u := by rfl

@[simp, grind =]
theorem coe_bernoulliSubspaceCreate_apply (n : ℕ) (k : Fin (n + 1))
    (u : ↥(bernoulliSubspace p hp n)) :
    ((bernoulliSubspaceCreate p hp n k u : ↥(bernoulliSubspace p hp n)) :
        Lp ℂ 2 (bernoulliNoiseMeasure p hp)) = bernoulliCreate p hp k u := by rfl

@[simp, grind =]
theorem coe_bernoulliSubspaceShift_apply (n : ℕ) (k : Fin (n + 1))
    (u : ↥(bernoulliSubspace p hp n)) :
    ((bernoulliSubspaceShift p hp n k u : ↥(bernoulliSubspace p hp n)) :
        Lp ℂ 2 (bernoulliNoiseMeasure p hp)) = bernoulliShift p hp k u := by rfl

private lemma bernoulliSubspace_clm_ext {n : ℕ}
    {A B : ↥(bernoulliSubspace p hp n) →L[ℂ] ↥(bernoulliSubspace p hp n)}
    (h : ∀ u : ↥(bernoulliSubspace p hp n),
      ((A u : ↥(bernoulliSubspace p hp n)) : Lp ℂ 2 (bernoulliNoiseMeasure p hp)) =
        ((B u : ↥(bernoulliSubspace p hp n)) : Lp ℂ 2 (bernoulliNoiseMeasure p hp))) : A = B :=
  ContinuousLinearMap.ext fun u ↦ Subtype.ext (h u)

/-- Decomposition `s_k = d_k^† + d_k` of the restricted Bernoulli shift on
`bernoulliSubspace p hp n`. -/
theorem bernoulliSubspaceShift_eq_add (n : ℕ) (k : Fin (n + 1)) :
    bernoulliSubspaceShift p hp n k =
      bernoulliSubspaceCreate p hp n k + bernoulliSubspaceAnnihil p hp n k :=
  bernoulliSubspace_clm_ext p hp fun _ ↦ by simp [bernoulliShift_def]

/-- The Hilbert-space adjoint of `bernoulliSubspaceAnnihil p hp n k` on `bernoulliSubspace p hp n`
is `bernoulliSubspaceCreate p hp n k`. -/
@[simp] theorem adjoint_bernoulliSubspaceAnnihil (n : ℕ) (k : Fin (n + 1)) :
    (bernoulliSubspaceAnnihil p hp n k).adjoint = bernoulliSubspaceCreate p hp n k := by
  symm; rw [ContinuousLinearMap.eq_adjoint_iff]; intro u v
  exact inner_bernoulliCreate_left p hp k u.val v.val

@[simp] theorem star_bernoulliSubspaceAnnihil (n : ℕ) (k : Fin (n + 1)) :
    star (bernoulliSubspaceAnnihil p hp n k) = bernoulliSubspaceCreate p hp n k :=
  adjoint_bernoulliSubspaceAnnihil p hp n k

@[simp] theorem adjoint_bernoulliSubspaceCreate (n : ℕ) (k : Fin (n + 1)) :
    (bernoulliSubspaceCreate p hp n k).adjoint = bernoulliSubspaceAnnihil p hp n k := by
  rw [← adjoint_bernoulliSubspaceAnnihil, ContinuousLinearMap.adjoint_adjoint]

@[simp] theorem star_bernoulliSubspaceCreate (n : ℕ) (k : Fin (n + 1)) :
    star (bernoulliSubspaceCreate p hp n k) = bernoulliSubspaceAnnihil p hp n k := by
  rw [← star_bernoulliSubspaceAnnihil, star_star]

@[simp] theorem adjoint_bernoulliSubspaceShift (n : ℕ) (k : Fin (n + 1)) :
    (bernoulliSubspaceShift p hp n k).adjoint = bernoulliSubspaceShift p hp n k := by
  rw [bernoulliSubspaceShift_eq_add, map_add, adjoint_bernoulliSubspaceCreate,
    adjoint_bernoulliSubspaceAnnihil, add_comm]

@[simp] theorem star_bernoulliSubspaceShift (n : ℕ) (k : Fin (n + 1)) :
    star (bernoulliSubspaceShift p hp n k) = bernoulliSubspaceShift p hp n k :=
  adjoint_bernoulliSubspaceShift p hp n k

/-- Action of `bernoulliSubspaceAnnihil p hp n k` on `bernoulliSubspaceBasis p hp n σ`. -/
@[simp, grind =]
theorem bernoulliSubspaceAnnihil_bernoulliSubspaceBasis (n : ℕ) (k : Fin (n + 1))
    (σ : ↥((Finset.Iic n).powerset)) :
    bernoulliSubspaceAnnihil p hp n k (bernoulliSubspaceBasis p hp n σ) =
      (if (k : ℕ) ∈ (σ : Finset ℕ) then (1 : ℂ) else 0) • bernoulliSubspaceBasis p hp n
        ⟨(σ : Finset ℕ) \ {(k : ℕ)},
          Finset.mem_powerset.mpr
            (Finset.sdiff_subset.trans (Finset.mem_powerset.mp σ.property))⟩ := by
  apply Subtype.ext; by_cases hk : (k : ℕ) ∈ (σ : Finset ℕ) <;> simp [hk]

/-- Action of `bernoulliSubspaceCreate p hp n k` on `bernoulliSubspaceBasis p hp n σ`. -/
@[simp, grind =]
theorem bernoulliSubspaceCreate_bernoulliSubspaceBasis (n : ℕ) (k : Fin (n + 1))
    (σ : ↥((Finset.Iic n).powerset)) :
    bernoulliSubspaceCreate p hp n k (bernoulliSubspaceBasis p hp n σ) =
      (if (k : ℕ) ∈ (σ : Finset ℕ) then (0 : ℂ) else 1) • bernoulliSubspaceBasis p hp n
        ⟨(σ : Finset ℕ) ∪ {(k : ℕ)},
          Finset.mem_powerset.mpr (Finset.union_subset (Finset.mem_powerset.mp σ.property)
            (Finset.singleton_subset_iff.mpr
              (Finset.mem_Iic.mpr (Nat.le_of_lt_succ k.isLt))))⟩ := by
  apply Subtype.ext; by_cases hk : (k : ℕ) ∈ (σ : Finset ℕ) <;> simp [hk]

/-- Action of `bernoulliSubspaceShift p hp n k` on `bernoulliSubspaceBasis p hp n σ`. -/
@[simp, grind =]
theorem bernoulliSubspaceShift_bernoulliSubspaceBasis (n : ℕ) (k : Fin (n + 1))
    (σ : ↥((Finset.Iic n).powerset)) :
    bernoulliSubspaceShift p hp n k (bernoulliSubspaceBasis p hp n σ) =
      bernoulliSubspaceBasis p hp n
        ⟨symmDiff (σ : Finset ℕ) {(k : ℕ)},
          Finset.mem_powerset.mpr (Finset.symmDiff_subset_union.trans
            (Finset.union_subset (Finset.mem_powerset.mp σ.property)
              (Finset.singleton_subset_iff.mpr
                (Finset.mem_Iic.mpr (Nat.le_of_lt_succ k.isLt)))))⟩ := by
  apply Subtype.ext; simp

/-- The restricted annihilation operator `bernoulliSubspaceAnnihil p hp n k` has unit operator
norm. -/
@[simp]
theorem norm_bernoulliSubspaceAnnihil (n : ℕ) (k : Fin (n + 1)) :
    ‖bernoulliSubspaceAnnihil p hp n k‖ = 1 := by
  refine le_antisymm (ContinuousLinearMap.opNorm_le_bound _ zero_le_one fun u ↦ by
      simpa using norm_bernoulliAnnihil_apply_le p hp k u.val) ?_
  let σk : ↥((Finset.Iic n).powerset) := ⟨{(k : ℕ)}, Finset.mem_powerset.mpr
    (Finset.singleton_subset_iff.mpr (Finset.mem_Iic.mpr (Nat.le_of_lt_succ k.isLt)))⟩
  have hle := ContinuousLinearMap.le_opNorm
    (bernoulliSubspaceAnnihil p hp n k) (bernoulliSubspaceBasis p hp n σk)
  have hnorm_out : ‖bernoulliSubspaceAnnihil p hp n k (bernoulliSubspaceBasis p hp n σk)‖ = 1 := by
    rw [← Submodule.norm_coe, coe_bernoulliSubspaceAnnihil_apply, coe_bernoulliSubspaceBasis_apply]
    simp [σk]
  rwa [(bernoulliSubspaceBasis p hp n).orthonormal.1 σk, hnorm_out, mul_one] at hle

/-- The restricted creation operator `bernoulliSubspaceCreate p hp n k` has unit operator norm. -/
@[simp]
theorem norm_bernoulliSubspaceCreate (n : ℕ) (k : Fin (n + 1)) :
    ‖bernoulliSubspaceCreate p hp n k‖ = 1 := by
  rw [← adjoint_bernoulliSubspaceAnnihil, LinearIsometryEquiv.norm_map,
    norm_bernoulliSubspaceAnnihil]

/-- The restricted shift operator `bernoulliSubspaceShift p hp n k` has unit operator norm. -/
@[simp]
theorem norm_bernoulliSubspaceShift (n : ℕ) (k : Fin (n + 1)) :
    ‖bernoulliSubspaceShift p hp n k‖ = 1 := by
  refine le_antisymm (ContinuousLinearMap.opNorm_le_bound _ zero_le_one fun u ↦ by
      rw [← Submodule.norm_coe, coe_bernoulliSubspaceShift_apply, norm_bernoulliShift_apply,
        one_mul, Submodule.norm_coe]) ?_
  let σ0 : ↥((Finset.Iic n).powerset) := ⟨∅, by simp⟩
  have hle := ContinuousLinearMap.le_opNorm
    (bernoulliSubspaceShift p hp n k) (bernoulliSubspaceBasis p hp n σ0)
  have hnorm_out : ‖bernoulliSubspaceShift p hp n k (bernoulliSubspaceBasis p hp n σ0)‖ = 1 := by
    rw [← Submodule.norm_coe, coe_bernoulliSubspaceShift_apply, coe_bernoulliSubspaceBasis_apply]
    simp [σ0]
  rwa [(bernoulliSubspaceBasis p hp n).orthonormal.1 σ0, hnorm_out, mul_one] at hle

/-- Restricted annihilation operators commute across all indices `j, k : Fin (n + 1)`. -/
theorem bernoulliSubspaceAnnihil_mul_comm (n : ℕ) (j k : Fin (n + 1)) :
    bernoulliSubspaceAnnihil p hp n j * bernoulliSubspaceAnnihil p hp n k =
      bernoulliSubspaceAnnihil p hp n k * bernoulliSubspaceAnnihil p hp n j :=
  bernoulliSubspace_clm_ext p hp fun u ↦ by
    simpa [mul_apply_eq_comp] using
      DFunLike.congr_fun (bernoulliAnnihil_mul_comm p hp j k) u.val

/-- Restricted creation operators commute across all indices `j, k : Fin (n + 1)`. -/
theorem bernoulliSubspaceCreate_mul_comm (n : ℕ) (j k : Fin (n + 1)) :
    bernoulliSubspaceCreate p hp n j * bernoulliSubspaceCreate p hp n k =
      bernoulliSubspaceCreate p hp n k * bernoulliSubspaceCreate p hp n j :=
  bernoulliSubspace_clm_ext p hp fun u ↦ by
    simpa [mul_apply_eq_comp] using
      DFunLike.congr_fun (bernoulliCreate_mul_comm p hp j k) u.val

/-- Restricted creation and annihilation operators commute at distinct indices `j ≠ k`. -/
theorem bernoulliSubspaceCreate_mul_bernoulliSubspaceAnnihil_comm (n : ℕ)
    {j k : Fin (n + 1)} (hjk : j ≠ k) :
    bernoulliSubspaceCreate p hp n j * bernoulliSubspaceAnnihil p hp n k =
      bernoulliSubspaceAnnihil p hp n k * bernoulliSubspaceCreate p hp n j :=
  bernoulliSubspace_clm_ext p hp fun u ↦ by
    simpa [mul_apply_eq_comp] using
      DFunLike.congr_fun
        (bernoulliCreate_mul_bernoulliAnnihil_comm p hp (Fin.val_ne_of_ne hjk)) u.val

@[simp] theorem bernoulliSubspaceAnnihil_mul_self (n : ℕ) (k : Fin (n + 1)) :
    bernoulliSubspaceAnnihil p hp n k * bernoulliSubspaceAnnihil p hp n k = 0 :=
  bernoulliSubspace_clm_ext p hp fun _ ↦ by simp [mul_apply_eq_comp]

@[simp] theorem bernoulliSubspaceAnnihil_sq (n : ℕ) (k : Fin (n + 1)) :
    bernoulliSubspaceAnnihil p hp n k ^ 2 = 0 := by rw [sq, bernoulliSubspaceAnnihil_mul_self]

@[simp] theorem bernoulliSubspaceCreate_mul_self (n : ℕ) (k : Fin (n + 1)) :
    bernoulliSubspaceCreate p hp n k * bernoulliSubspaceCreate p hp n k = 0 :=
  bernoulliSubspace_clm_ext p hp fun _ ↦ by simp [mul_apply_eq_comp]

@[simp] theorem bernoulliSubspaceCreate_sq (n : ℕ) (k : Fin (n + 1)) :
    bernoulliSubspaceCreate p hp n k ^ 2 = 0 := by rw [sq, bernoulliSubspaceCreate_mul_self]

/-- Restricted equal-time CAR `d_k d_k^† + d_k^† d_k = 1` on `bernoulliSubspace p hp n`. -/
theorem bernoulliSubspaceAnnihil_mul_bernoulliSubspaceCreate_add (n : ℕ) (k : Fin (n + 1)) :
    bernoulliSubspaceAnnihil p hp n k * bernoulliSubspaceCreate p hp n k +
        bernoulliSubspaceCreate p hp n k * bernoulliSubspaceAnnihil p hp n k = 1 :=
  bernoulliSubspace_clm_ext p hp fun u ↦ by
    simpa [mul_apply_eq_comp] using
      DFunLike.congr_fun (bernoulliAnnihil_mul_bernoulliCreate_add p hp k) u.val

@[simp] theorem bernoulliSubspaceShift_mul_self (n : ℕ) (k : Fin (n + 1)) :
    bernoulliSubspaceShift p hp n k * bernoulliSubspaceShift p hp n k = 1 :=
  bernoulliSubspace_clm_ext p hp fun _ ↦ by simp [mul_apply_eq_comp]

@[simp] theorem bernoulliSubspaceShift_sq (n : ℕ) (k : Fin (n + 1)) :
    bernoulliSubspaceShift p hp n k ^ 2 = 1 := by rw [sq, bernoulliSubspaceShift_mul_self]

/-- Each restricted shift operator `bernoulliSubspaceShift p hp n k` is unitary on
`bernoulliSubspace p hp n`. -/
theorem bernoulliSubspaceShift_mem_unitary (n : ℕ) (k : Fin (n + 1)) :
    bernoulliSubspaceShift p hp n k ∈
      unitary (↥(bernoulliSubspace p hp n) →L[ℂ] ↥(bernoulliSubspace p hp n)) := by
  rw [Unitary.mem_iff]; simp

/-- Restricted shift operators commute across all indices `j, k : Fin (n + 1)`. -/
theorem bernoulliSubspaceShift_mul_comm (n : ℕ) (j k : Fin (n + 1)) :
    bernoulliSubspaceShift p hp n j * bernoulliSubspaceShift p hp n k =
      bernoulliSubspaceShift p hp n k * bernoulliSubspaceShift p hp n j :=
  bernoulliSubspace_clm_ext p hp fun u ↦ by
    simpa [mul_apply_eq_comp] using
      DFunLike.congr_fun (bernoulliShift_mul_comm p hp j k) u.val

/-! ### Orthogonal projections and filtration exhaustion -/

/-- Orthogonal projection `P_n` of `Lp ℂ 2 (bernoulliNoiseMeasure p hp)` onto the finite-horizon
subspace `bernoulliSubspace p hp n`. -/
def bernoulliProj (n : ℕ) :
    Lp ℂ 2 (bernoulliNoiseMeasure p hp) →L[ℂ] Lp ℂ 2 (bernoulliNoiseMeasure p hp) :=
  (bernoulliSubspace p hp n).starProjection

theorem bernoulliProj_def (n : ℕ) :
    bernoulliProj p hp n = (bernoulliSubspace p hp n).starProjection := by rfl

@[simp]
theorem starProjection_bernoulliSubspace (n : ℕ) :
    (bernoulliSubspace p hp n).starProjection = bernoulliProj p hp n := by rfl

@[simp]
theorem bernoulliProj_mem_bernoulliSubspace (n : ℕ)
    (f : Lp ℂ 2 (bernoulliNoiseMeasure p hp)) :
    bernoulliProj p hp n f ∈ bernoulliSubspace p hp n :=
  Submodule.starProjection_apply_mem _ f

/-- Fixed-point characterization `P_n f = f ↔ f ∈ bernoulliSubspace p hp n` of `bernoulliProj`. -/
theorem bernoulliProj_eq_self_iff (n : ℕ) {f : Lp ℂ 2 (bernoulliNoiseMeasure p hp)} :
    bernoulliProj p hp n f = f ↔ f ∈ bernoulliSubspace p hp n :=
  Submodule.starProjection_eq_self_iff

/-- Explicit finite chaotic expansion
`P_n f = ∑ σ ∈ (Finset.Iic n).powerset, ⟪Z_σ, f⟫ • Z_σ` of `bernoulliProj p hp n`. -/
theorem bernoulliProj_apply (n : ℕ) (f : Lp ℂ 2 (bernoulliNoiseMeasure p hp)) :
    bernoulliProj p hp n f = ∑ σ ∈ (Finset.Iic n).powerset,
      inner ℂ (bernoulliChaosLp p hp σ) f • bernoulliChaosLp p hp σ := by
  rw [bernoulliProj_def, Submodule.starProjection_apply,
    (bernoulliSubspaceBasis p hp n).orthogonalProjectionOnto_apply_eq_sum]
  change (bernoulliSubspace p hp n).subtype _ = _
  rw [map_sum]
  simp_rw [Submodule.coe_subtype, SetLike.val_smul, coe_bernoulliSubspaceBasis_apply]
  exact Finset.sum_coe_sort ((Finset.Iic n).powerset)
    (fun σ ↦ inner ℂ (bernoulliChaosLp p hp σ) f • bernoulliChaosLp p hp σ)

@[simp, grind =]
theorem bernoulliProj_bernoulliChaosLp (n : ℕ) (σ : Finset ℕ) :
    bernoulliProj p hp n (bernoulliChaosLp p hp σ) =
      if σ ⊆ Finset.Iic n then bernoulliChaosLp p hp σ else 0 := by
  classical
  rw [bernoulliProj_apply]
  simp_rw [inner_bernoulliChaosLp]
  by_cases hσ : σ ⊆ Finset.Iic n
  · have hmem : σ ∈ (Finset.Iic n).powerset := Finset.mem_powerset.mpr hσ
    rw [Finset.sum_eq_single σ]
    · simp [hσ]
    · intro τ _ hne; simp [hne]
    · intro hnot; exact (hnot hmem).elim
  · simp only [hσ, ↓reduceIte]
    refine Finset.sum_eq_zero fun τ hτ ↦ ?_
    have hne : τ ≠ σ := fun hEq ↦ hσ (hEq ▸ Finset.mem_powerset.mp hτ)
    simp [hne]

/-- Monotonicity of the finite-horizon subspaces `(bernoulliSubspace p hp n)_{n ∈ ℕ}`. -/
theorem monotone_bernoulliSubspace : Monotone (bernoulliSubspace p hp) := fun _ _ hmn ↦
  Submodule.span_mono <| Set.image_mono fun _ hσ ↦
    Finset.mem_powerset.mpr ((Finset.mem_powerset.mp hσ).trans (Finset.Iic_subset_Iic.mpr hmn))

/-- Strict monotonicity `𝔥_0 ⊊ 𝔥_1 ⊊ ⋯` of the finite-horizon subspaces. -/
theorem strictMono_bernoulliSubspace : StrictMono (bernoulliSubspace p hp) :=
  strictMono_nat_of_lt_succ fun n ↦ by
    refine lt_of_le_of_ne (monotone_bernoulliSubspace p hp (Nat.le_succ n)) fun hEq ↦ ?_
    have hmem : bernoulliChaosLp p hp {n + 1} ∈ bernoulliSubspace p hp (n + 1) :=
      bernoulliChaosLp_mem_bernoulliSubspace_of_subset p hp (by simp)
    rw [← hEq, bernoulliChaosLp_mem_bernoulliSubspace_iff, Finset.singleton_subset_iff,
      Finset.mem_Iic] at hmem
    omega

/-- Tower property `P_m (P_n f) = P_{min m n} f` of the finite-horizon orthogonal projections. -/
@[simp]
theorem bernoulliProj_bernoulliProj_apply (m n : ℕ)
    (f : Lp ℂ 2 (bernoulliNoiseMeasure p hp)) :
    bernoulliProj p hp m (bernoulliProj p hp n f) = bernoulliProj p hp (min m n) f := by
  rcases le_total m n with hmn | hnm
  · rw [min_eq_left hmn, bernoulliProj_def, bernoulliProj_def, ← ContinuousLinearMap.comp_apply,
      Submodule.starProjection_comp_starProjection_of_le (monotone_bernoulliSubspace p hp hmn)]
  · rw [min_eq_right hnm, bernoulliProj_eq_self_iff]
    exact monotone_bernoulliSubspace p hp hnm (bernoulliProj_mem_bernoulliSubspace p hp n f)

@[simp]
theorem bernoulliProj_mul_bernoulliProj (m n : ℕ) :
    bernoulliProj p hp m * bernoulliProj p hp n = bernoulliProj p hp (min m n) :=
  ContinuousLinearMap.ext fun f ↦ bernoulliProj_bernoulliProj_apply p hp m n f

@[simp]
theorem adjoint_bernoulliProj (n : ℕ) :
    (bernoulliProj p hp n).adjoint = bernoulliProj p hp n := by
  rw [bernoulliProj_def]
  exact (bernoulliSubspace p hp n).starProjection_isSymmetric.clm_adjoint_eq

@[simp]
theorem star_bernoulliProj (n : ℕ) : star (bernoulliProj p hp n) = bernoulliProj p hp n :=
  adjoint_bernoulliProj p hp n

/-- Each finite-horizon projection `bernoulliProj p hp n` is a self-adjoint idempotent
projection. -/
theorem isStarProjection_bernoulliProj (n : ℕ) : IsStarProjection (bernoulliProj p hp n) :=
  ⟨by rw [IsIdempotentElem, bernoulliProj_mul_bernoulliProj, min_self],
    star_bernoulliProj p hp n⟩

/-- The increasing union `⨆ n, bernoulliSubspace p hp n` equals the algebraic span of all chaos
monomials `bernoulliChaosLp p hp`. -/
theorem iSup_bernoulliSubspace_eq_span :
    (⨆ n : ℕ, bernoulliSubspace p hp n) =
      Submodule.span ℂ (Set.range (bernoulliChaosLp p hp)) := by
  refine le_antisymm (iSup_le fun n ↦ Submodule.span_mono (Set.image_subset_range _ _)) ?_
  refine Submodule.span_le.mpr ?_
  rintro _ ⟨σ, rfl⟩
  let N : ℕ := σ.sup id
  have hσN : σ ⊆ Finset.Iic N := fun k hk ↦ Finset.mem_Iic.mpr (Finset.le_sup (f := id) hk)
  exact Submodule.mem_iSup_of_mem N (bernoulliChaosLp_mem_bernoulliSubspace_of_subset p hp hσN)

/-- Filtration exhaustion: the union of the finite-horizon subspaces `bernoulliSubspace p hp n` is
norm-dense in `Lp ℂ 2 (bernoulliNoiseMeasure p hp)`. -/
theorem iSup_bernoulliSubspace_topologicalClosure :
    (⨆ n : ℕ, bernoulliSubspace p hp n).topologicalClosure = ⊤ := by
  rw [iSup_bernoulliSubspace_eq_span, span_bernoulliChaosLp_topologicalClosure]

/-- Strong operator convergence `P_n f → f` as `n → ∞` for every
`f : Lp ℂ 2 (bernoulliNoiseMeasure p hp)`. -/
theorem tendsto_bernoulliProj (f : Lp ℂ 2 (bernoulliNoiseMeasure p hp)) :
    Tendsto (fun n ↦ bernoulliProj p hp n f) atTop (𝓝 f) := by
  simp_rw [bernoulliProj_def]
  exact Submodule.starProjection_tendsto_self (bernoulliSubspace p hp)
    (monotone_bernoulliSubspace p hp) f (iSup_bernoulliSubspace_topologicalClosure p hp).ge

end FiniteHorizonSubspaces

end ProbabilityTheory

end
