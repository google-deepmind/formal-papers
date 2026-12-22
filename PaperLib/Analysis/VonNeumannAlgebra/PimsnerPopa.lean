module

public import PaperLib.Analysis.VonNeumannAlgebra.BasicConstruction

/-!
# Pimsner–Popa Quasi-Bases, Dual Quasi-Bases, and the Pimsner–Popa Inequality

This module develops right Pimsner–Popa quasi-bases for $*$-preserving conditional expectations,
proves basis-independence and centrality of the Watatani–Jones algebraic index element
$\mathrm{ind}(u) = \sum_j u_j u_j^*$ together with tower composition and index multiplicativity,
establishes the Markov trace lower bound $1 \le \beta$, constructs scaled dual quasi-bases
$v_j = \beta^{1/2} u_j e_1$ on Jones basic constructions with completeness criteria and sharpness
counterexample on $\mathbb{C} \times \mathbb{C}$, proves the $C^*$-algebraic Pimsner–Popa
inequality $\beta^{-1} z^* z \le \|E_N(z z^*)\|\,1_M$, and exhibits matrix-unit and diagonal
quasi-bases on $M_n(\mathbb{C})$ and $M_2(\mathbb{C})$.

## Main declarations

* `StarSubalgebra.IsMarkovTrace.one_le_of_re_map_star_mul_self_nonneg`: positivity of a Markov
  trace on $(M, e_1)$ forces $1 \le \beta$.
* `StarSubalgebra.IsRightQuasiBasis`, `StarSubalgebra.quasiBasisIndex`,
  `StarSubalgebra.IsRightQuasiBasis.quasiBasisIndex_eq`,
  `StarSubalgebra.IsRightQuasiBasis.quasiBasisIndex_mem_center`: right Pimsner–Popa quasi-bases and
  basis-independence and centrality of the Watatani–Jones index element.
* `StarSubalgebra.IsRightQuasiBasis.comp`, `StarSubalgebra.quasiBasisIndex_prod_mul`: composition
  of right quasi-bases along subfactor towers and multiplicativity of scalar index elements.
* `StarSubalgebra.dualQuasiBasis`,
  `StarSubalgebra.IsBasicConstruction.basicConstructionSpan_eq_adjoin_of_sum_eq_one`,
  `StarSubalgebra.IsBasicConstruction.basicConstructionSpan_eq_top_iff_adjoin_eq_top`,
  `StarSubalgebra.IsBasicConstruction.basicConstructionSpan_eq_top`,
  `StarSubalgebra.IsBasicConstruction.quasiBasisIndex_dualQuasiBasis`,
  `StarSubalgebra.IsBasicConstruction.sum_dualQuasiBasis_mul_expectation`,
  `StarSubalgebra.IsBasicConstruction.isRightQuasiBasis_dualQuasiBasis`,
  `StarSubalgebra.exists_basicConstructionSpan_ne_top_and_not_isRightQuasiBasis`: dual quasi-bases
  in the basic construction, span-vs-adjoin completeness, and sharpness on $\mathbb{C} \times
  \mathbb{C}$.
* `TauCeti.CStarConditionalExpectation.star_mul_self_le_mul_norm_smul_one`,
  `TauCeti.CStarConditionalExpectation.inv_smul_star_mul_self_le_norm_smul_one`: multiplicative and
  inverse-scaled forms of the $C^*$-algebraic Pimsner–Popa inequality.
* `Matrix.scaledMatrixUnit`, `Matrix.isRightQuasiBasis_scaledMatrixUnit`,
  `Matrix.quasiBasisIndex_scaledMatrixUnit`, `Matrix.diagonalQuasiBasis`,
  `Matrix.isRightQuasiBasis_diagonalQuasiBasis_and_span_eq_top`: scaled matrix-unit quasi-bases of
  index $n^2$ on $M_n(\mathbb{C})$ and index-$2$ diagonal quasi-basis on $D_2(\mathbb{C}) \subseteq
  M_2(\mathbb{C})$.

## References

* Indrajit Ghosh, Sumit Kumar, *Kadison-Kastler Distance and Interior Angle for Masas:
  Connections with Entropy and Probabilistic Index*, arXiv:2609.38206 (2026) (source licensed
  under CC BY 4.0).
-/

@[expose] public section

open scoped ComplexOrder MatrixOrder Matrix.Norms.L2Operator

/-! ### Markov trace index lower bound -/

namespace StarSubalgebra.IsMarkovTrace

variable {M₁ : Type*} [Ring M₁] [StarRing M₁] [Algebra ℂ M₁] [StarModule ℂ M₁]
  {M : StarSubalgebra ℂ M₁} {e₁ : M₁} {β : ℝ} {τ₁ : M₁ →ₗ[ℂ] ℂ}

/-- Positivity of a Markov trace ($\mathrm{Re}\,\tau_1(w^* w) \ge 0$ for all $w \in M_1$) on a
$*$-projection $e_1$ forces the index lower bound $1 \le \beta$. -/
theorem one_le_of_re_map_star_mul_self_nonneg (htr : M.IsMarkovTrace e₁ β τ₁)
    (he₁ : IsStarProjection e₁) (hpos : ∀ w : M₁, 0 ≤ (τ₁ (star w * w)).re) :
    1 ≤ β := by
  have hcomp : star (1 - e₁) * (1 - e₁) = 1 - e₁ := by
    rw [star_sub, star_one, he₁.isSelfAdjoint.star_eq, sub_mul, one_mul, mul_sub, mul_one,
      he₁.isIdempotentElem.eq, sub_self, sub_zero]
  have h0 := hpos (1 - e₁)
  rw [hcomp, map_sub, htr.map_one, htr.map_proj, ← Complex.ofReal_inv] at h0
  have hmul := mul_le_mul_of_nonneg_left (sub_nonneg.mp (by simpa using h0)) htr.pos.le
  rwa [mul_inv_cancel₀ htr.pos.ne', mul_one] at hmul

end StarSubalgebra.IsMarkovTrace

/-! ### Pimsner–Popa quasi-bases, basis-independence, centrality, and tower composition -/

namespace StarSubalgebra

section QuasiBasisDefs

variable {M : Type*} [Semiring M] [StarRing M]

/-- A finite family $u : \iota \to M$ is a *right Pimsner–Popa quasi-basis* for $E : M \to M$ if
$\sum_{j \in \iota} u_j E(u_j^* x) = x$ for every $x \in M$. -/
def IsRightQuasiBasis [Module ℂ M] (E : M →ₗ[ℂ] M) {ι : Type*} [Fintype ι] (u : ι → M) : Prop :=
  ∀ x : M, ∑ j : ι, u j * E (star (u j) * x) = x

/-- Definitional unfolding of `IsRightQuasiBasis`. -/
lemma isRightQuasiBasis_def [Module ℂ M] (E : M →ₗ[ℂ] M) {ι : Type*} [Fintype ι] (u : ι → M) :
    IsRightQuasiBasis E u = ∀ x : M, ∑ j : ι, u j * E (star (u j) * x) = x := (rfl)

/-- A finite family `u` is a right quasi-basis for `E` iff every `x` equals
`∑ j, u j * E (star (u j) * x)`. -/
@[simp, grind =]
lemma isRightQuasiBasis_iff [Module ℂ M] (E : M →ₗ[ℂ] M) {ι : Type*} [Fintype ι] (u : ι → M) :
    IsRightQuasiBasis E u ↔ ∀ x : M, ∑ j : ι, u j * E (star (u j) * x) = x := Iff.rfl

/-- The *Watatani–Jones algebraic index element* $\mathrm{ind}(u) = \sum_{j \in \iota} u_j u_j^*$.
-/
def quasiBasisIndex {ι : Type*} [Fintype ι] (u : ι → M) : M :=
  ∑ j : ι, u j * star (u j)

/-- Definitional unfolding of `quasiBasisIndex`. -/
lemma quasiBasisIndex_def {ι : Type*} [Fintype ι] (u : ι → M) :
    quasiBasisIndex u = ∑ j : ι, u j * star (u j) := (rfl)

/-- The index element of the zero family vanishes. -/
@[simp, grind =]
lemma quasiBasisIndex_zero (ι : Type*) [Fintype ι] :
    quasiBasisIndex (0 : ι → M) = 0 := by simp [quasiBasisIndex]

/-- On any nontrivial unital $*$-semiring, the zero family is never a right quasi-basis. -/
theorem not_isRightQuasiBasis_zero [Module ℂ M] [Nontrivial M] (E : M →ₗ[ℂ] M) (ι : Type*)
    [Fintype ι] :
    ¬ IsRightQuasiBasis E (0 : ι → M) := fun h ↦ by simpa using h 1

end QuasiBasisDefs

section QuasiBasisProperties

variable {M : Type*} [Semiring M] [StarRing M] [Algebra ℂ M]

namespace IsRightQuasiBasis

/-- **Basis-independence of the Watatani–Jones index element**: any two finite right quasi-bases
$u$ and $v$ for a $*$-preserving conditional expectation $E$ satisfy $\sum_j u_j u_j^* = \sum_r v_r
v_r^*$. -/
theorem quasiBasisIndex_eq [StarModule ℂ M] {N : StarSubalgebra ℂ M} {E : M →ₗ[ℂ] M}
    (hE : N.IsConditionalExpectation E) {ι κ : Type*} [Fintype ι] [Fintype κ]
    {u : ι → M} {v : κ → M} (hu : IsRightQuasiBasis E u) (hv : IsRightQuasiBasis E v) :
    quasiBasisIndex u = quasiBasisIndex v := by
  have hstar_u (j : ι) : star (u j) = ∑ r : κ, E (star (u j) * v r) * star (v r) := by
    conv_lhs => rw [← hv (u j)]
    rw [star_sum]
    exact Finset.sum_congr rfl fun r _ ↦ by rw [star_mul, ← hE.map_star, star_mul, star_star]
  calc
    quasiBasisIndex u = ∑ j : ι, ∑ r : κ, u j * E (star (u j) * v r) * star (v r) := by
      rw [quasiBasisIndex_def]
      refine Finset.sum_congr rfl fun j _ ↦ ?_
      nth_rw 1 [hstar_u j]
      rw [Finset.mul_sum]
      exact Finset.sum_congr rfl fun r _ ↦ (mul_assoc (u j) _ _).symm
    _ = ∑ r : κ, (∑ j : ι, u j * E (star (u j) * v r)) * star (v r) := by
      rw [Finset.sum_comm]
      exact Finset.sum_congr rfl fun r _ ↦ (Finset.sum_mul _ _ _).symm
    _ = quasiBasisIndex v := by
      rw [quasiBasisIndex_def]
      exact Finset.sum_congr rfl fun r _ ↦ by rw [hu (v r)]

/-- **Centrality of the Watatani–Jones index element**: for any finite right quasi-basis $u$ of a
$*$-preserving conditional expectation $E$, $\sum_j u_j u_j^*$ lies in $Z(M)$. -/
theorem quasiBasisIndex_mem_center [StarModule ℂ M] {N : StarSubalgebra ℂ M} {E : M →ₗ[ℂ] M}
    (hE : N.IsConditionalExpectation E) {ι : Type*} [Fintype ι] {u : ι → M}
    (hu : IsRightQuasiBasis E u) :
    quasiBasisIndex u ∈ Subalgebra.center ℂ M := by
  rw [Subalgebra.mem_center_iff]
  intro x
  have hstar_mul (l : ι) : star (u l) * x = ∑ j : ι, E (star (u l) * (x * u j)) * star (u j) := by
    have hexp := congrArg star (hu (star x * u l))
    rw [star_mul, star_star, star_sum] at hexp
    rw [← hexp]
    refine Finset.sum_congr rfl fun j _ ↦ ?_
    rw [star_mul, ← hE.map_star, star_mul, star_mul, star_star, star_star, mul_assoc]
  calc
    x * quasiBasisIndex u = ∑ j : ι, (∑ l : ι, u l * E (star (u l) * (x * u j))) * star (u j) := by
      rw [quasiBasisIndex_def, Finset.mul_sum]
      exact Finset.sum_congr rfl fun j _ ↦ by rw [← mul_assoc, hu (x * u j)]
    _ = ∑ l : ι, u l * (∑ j : ι, E (star (u l) * (x * u j)) * star (u j)) := by
      simp_rw [Finset.sum_mul]
      rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun l _ ↦ ?_
      rw [Finset.mul_sum]
      exact Finset.sum_congr rfl fun j _ ↦ mul_assoc (u l) _ _
    _ = quasiBasisIndex u * x := by
      simp_rw [← hstar_mul, ← mul_assoc]
      rw [← Finset.sum_mul, ← quasiBasisIndex_def]

/-- **Tower composition of right quasi-bases**: if $E_N$ is a conditional expectation onto $N$,
$E_P \circ E_N = E_P$, $u$ is a right quasi-basis for $E_N$, and $w : \kappa \to M$ has entries in
$N$ forming a right quasi-basis for $E_P$ on $N$, then $(j, r) \mapsto u_j w_r$ is a right
quasi-basis for $E_P$. -/
theorem comp [StarModule ℂ M] {N : StarSubalgebra ℂ M} {E_N E_P : M →ₗ[ℂ] M}
    (hE_N : N.IsConditionalExpectation E_N) (htower : ∀ x : M, E_P (E_N x) = E_P x)
    {ι κ : Type*} [Fintype ι] [Fintype κ] {u : ι → M} {w : κ → M}
    (hu : IsRightQuasiBasis E_N u) (hwN : ∀ r : κ, w r ∈ N)
    (hw : ∀ y ∈ N, ∑ r : κ, w r * E_P (star (w r) * y) = y) :
    IsRightQuasiBasis E_P (fun p : ι × κ ↦ u p.1 * w p.2) := by
  intro x
  rw [Fintype.sum_prod_type]
  calc
    ∑ j : ι, ∑ r : κ, (u j * w r) * E_P (star (u j * w r) * x) =
        ∑ j : ι, u j * ∑ r : κ, w r * E_P (star (w r) * E_N (star (u j) * x)) := by
      refine Finset.sum_congr rfl fun j _ ↦ ?_
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun r _ ↦ ?_
      rw [star_mul, mul_assoc (star (w r)), ← htower,
        hE_N.map_mul_left (star_mem (hwN r)), mul_assoc (u j) (w r)]
    _ = ∑ j : ι, u j * E_N (star (u j) * x) :=
      Finset.sum_congr rfl fun j _ ↦ by rw [hw _ (hE_N.map_mem _)]
    _ = x := hu x

end IsRightQuasiBasis

/-- **Multiplicativity of scalar Watatani–Jones index elements** along $(j, r) \mapsto u_j w_r$. -/
theorem quasiBasisIndex_prod_mul {ι κ : Type*} [Fintype ι] [Fintype κ] {u : ι → M} {w : κ → M}
    {β₁ β₂ : ℂ} (hu : quasiBasisIndex u = β₁ • (1 : M))
    (hw : quasiBasisIndex w = β₂ • (1 : M)) :
    quasiBasisIndex (fun p : ι × κ ↦ u p.1 * w p.2) = (β₁ * β₂) • (1 : M) := by
  rw [quasiBasisIndex_def, Fintype.sum_prod_type]
  calc
    ∑ j : ι, ∑ r : κ, u j * w r * star (u j * w r) =
        ∑ j : ι, u j * quasiBasisIndex w * star (u j) := by
      refine Finset.sum_congr rfl fun j _ ↦ ?_
      rw [quasiBasisIndex_def, Finset.mul_sum, Finset.sum_mul]
      exact Finset.sum_congr rfl fun r _ ↦ by simp only [star_mul, mul_assoc]
    _ = (β₁ * β₂) • (1 : M) := by
      rw [hw]
      simp only [mul_smul_comm, mul_one, smul_mul_assoc, ← Finset.smul_sum, ← quasiBasisIndex_def,
        hu, smul_smul, mul_comm]

end QuasiBasisProperties

/-! ### Dual quasi-bases, completeness, and sharpness on $\mathbb{C} \times \mathbb{C}$ -/

section DualQuasiBasis

variable {M₁ : Type*} [Ring M₁] [StarRing M₁] [Algebra ℂ M₁] [StarModule ℂ M₁]

/-- The scaled dual family $v_j = \beta^{1/2} u_j e_1 \in M_1$ constructed from $u : \iota \to M$.
-/
noncomputable def dualQuasiBasis {M : StarSubalgebra ℂ M₁} (e₁ : M₁) (β : ℝ) {ι : Type*}
    (u : ι → M) (j : ι) : M₁ :=
  ((Real.sqrt β : ℝ) : ℂ) • ((u j : M₁) * e₁)

/-- Evaluation of `dualQuasiBasis e₁ β u` at index `j`. -/
@[simp, grind =]
lemma dualQuasiBasis_apply {M : StarSubalgebra ℂ M₁} (e₁ : M₁) (β : ℝ) {ι : Type*}
    (u : ι → M) (j : ι) :
    dualQuasiBasis e₁ β u j = ((Real.sqrt β : ℝ) : ℂ) • ((u j : M₁) * e₁) := (rfl)

namespace IsBasicConstruction

variable {N M : StarSubalgebra ℂ M₁} {E : M →ₗ[ℂ] M} {e₁ : M₁}

/-- When $\sum_j u_j e_1 u_j^* = 1_{M_1}$, $\mathrm{span}_{\mathbb{C}}(M e_1 M)$ equals the unital
$*$-subalgebra $\langle M, e_1 \rangle$ generated by $M$ and $e_1$ inside $M_1$. -/
theorem basicConstructionSpan_eq_adjoin_of_sum_eq_one (hbc : N.IsBasicConstruction M E e₁)
    {ι : Type*} [Fintype ι] {u : ι → M}
    (hsum : ∑ j : ι, (u j : M₁) * e₁ * star (u j : M₁) = 1) :
    M.basicConstructionSpan e₁ =
      (StarAlgebra.adjoin ℂ ((M : Set M₁) ∪ {e₁})).toSubmodule := by
  have hone : (1 : M₁) ∈ M.basicConstructionSpan e₁ := by
    rw [← hsum]
    exact sum_mem fun j _ ↦ mul_proj_mul_mem_basicConstructionSpan (u j) (star (u j))
  let S : StarSubalgebra ℂ M₁ :=
    { hbc.basicConstructionNonUnitalStarSubalgebra with
      one_mem' := hone
      algebraMap_mem' := fun c ↦ (Algebra.algebraMap_eq_smul_one (A := M₁) c).symm ▸
        Submodule.smul_mem (M.basicConstructionSpan e₁) c hone }
  have hS_mem (z : M₁) : z ∈ S ↔ z ∈ M.basicConstructionSpan e₁ := Iff.rfl
  change (S : StarSubalgebra ℂ M₁).toSubmodule =
    (StarAlgebra.adjoin ℂ ((M : Set M₁) ∪ {e₁})).toSubmodule
  congr 1
  apply le_antisymm
  · change M.basicConstructionSpan e₁ ≤ (StarAlgebra.adjoin ℂ ((M : Set M₁) ∪ {e₁})).toSubmodule
    rw [StarSubalgebra.basicConstructionSpan_def, Submodule.span_le]
    rintro _ ⟨x, y, rfl⟩
    exact (StarAlgebra.adjoin ℂ ((M : Set M₁) ∪ {e₁})).mul_mem
      ((StarAlgebra.adjoin ℂ ((M : Set M₁) ∪ {e₁})).mul_mem
        (StarAlgebra.subset_adjoin ℂ _ (Or.inl x.property))
        (StarAlgebra.subset_adjoin ℂ _ (Or.inr rfl)))
      (StarAlgebra.subset_adjoin ℂ _ (Or.inl y.property))
  · refine StarAlgebra.adjoin_le ?_
    rintro z (hzM | rfl)
    · rw [SetLike.mem_coe, hS_mem]
      have hz_eq : z = ∑ j : ι, ((⟨z, hzM⟩ * u j : M) : M₁) * e₁ * ((star (u j) : M) : M₁) := by
        calc
          z = z * ∑ j : ι, (u j : M₁) * e₁ * star (u j : M₁) := by rw [hsum, mul_one]
          _ = ∑ j : ι, ((⟨z, hzM⟩ * u j : M) : M₁) * e₁ * ((star (u j) : M) : M₁) := by
            rw [Finset.mul_sum]
            exact Finset.sum_congr rfl fun j _ ↦ by
              simp only [MulMemClass.coe_mul, StarMemClass.coe_star, mul_assoc]
      rw [hz_eq]
      exact sum_mem fun j _ ↦ mul_proj_mul_mem_basicConstructionSpan (⟨z, hzM⟩ * u j) (star (u j))
    · rw [SetLike.mem_coe, hS_mem]
      simpa only [OneMemClass.coe_one, one_mul, mul_one] using
        mul_proj_mul_mem_basicConstructionSpan (e₁ := z) (1 : M) (1 : M)

/-- Under $\sum_j u_j e_1 u_j^* = 1_{M_1}$, $\mathrm{span}_{\mathbb{C}}(M e_1 M) = M_1$ iff $M_1$
is generated as a unital $*$-algebra by $M$ and $e_1$. -/
theorem basicConstructionSpan_eq_top_iff_adjoin_eq_top (hbc : N.IsBasicConstruction M E e₁)
    {ι : Type*} [Fintype ι] {u : ι → M}
    (hsum : ∑ j : ι, (u j : M₁) * e₁ * star (u j : M₁) = 1) :
    M.basicConstructionSpan e₁ = ⊤ ↔ StarAlgebra.adjoin ℂ ((M : Set M₁) ∪ {e₁}) = ⊤ := by
  simp only [SetLike.ext_iff, Submodule.mem_top, StarSubalgebra.mem_top, iff_true]
  exact forall_congr' fun z ↦ SetLike.ext_iff.mp
    (hbc.basicConstructionSpan_eq_adjoin_of_sum_eq_one hsum) z

/-- Completeness $\mathrm{span}_{\mathbb{C}}(M e_1 M) = M_1$ when $M_1 = \langle M, e_1 \rangle$
and $\sum_j u_j e_1 u_j^* = 1_{M_1}$. -/
theorem basicConstructionSpan_eq_top (hbc : N.IsBasicConstruction M E e₁) {ι : Type*} [Fintype ι]
    {u : ι → M} (hsum : ∑ j : ι, (u j : M₁) * e₁ * star (u j : M₁) = 1)
    (hadj : StarAlgebra.adjoin ℂ ((M : Set M₁) ∪ {e₁}) = ⊤) :
    M.basicConstructionSpan e₁ = ⊤ :=
  (hbc.basicConstructionSpan_eq_top_iff_adjoin_eq_top hsum).mpr hadj

/-- The dual family $v_j = \beta^{1/2} u_j e_1$ has Watatani–Jones index element $\beta 1_{M_1}$.
-/
theorem quasiBasisIndex_dualQuasiBasis (hbc : N.IsBasicConstruction M E e₁) {β : ℝ} (hβ : 0 < β)
    {ι : Type*} [Fintype ι] {u : ι → M}
    (hsum : ∑ j : ι, (u j : M₁) * e₁ * star (u j : M₁) = 1) :
    quasiBasisIndex (dualQuasiBasis e₁ β u) = (β : ℂ) • (1 : M₁) := by
  have hsq : ((Real.sqrt β : ℝ) : ℂ) * ((Real.sqrt β : ℝ) : ℂ) = (β : ℂ) := by
    rw [← Complex.ofReal_mul, Real.mul_self_sqrt hβ.le]
  rw [quasiBasisIndex_def]
  calc
    ∑ j : ι, dualQuasiBasis e₁ β u j * star (dualQuasiBasis e₁ β u j) =
        ∑ j : ι, (β : ℂ) • ((u j : M₁) * e₁ * star (u j : M₁)) := by
      refine Finset.sum_congr rfl fun j _ ↦ ?_
      rw [dualQuasiBasis_apply, star_smul, Complex.star_def, Complex.conj_ofReal, star_mul,
        hbc.star_proj, smul_mul_assoc, mul_smul_comm, smul_smul, hsq, mul_assoc (u j : M₁),
        ← mul_assoc e₁ e₁, hbc.mul_proj_self, mul_assoc]
    _ = (β : ℂ) • (1 : M₁) := by rw [← Finset.smul_sum, hsum]

/-- Reconstruction $\sum_j v_j E_M(v_j^* z) = z$ for every $z \in \mathrm{span}_{\mathbb{C}}(M e_1
M)$. -/
theorem sum_dualQuasiBasis_mul_expectation (hbc : N.IsBasicConstruction M E e₁)
    {β : ℝ} {E_M : M₁ →ₗ[ℂ] M₁} (hEM : M.IsMarkovPullDown e₁ β E_M)
    {ι : Type*} [Fintype ι] {u : ι → M} (hu : IsRightQuasiBasis E u)
    {z : M₁} (hz : z ∈ M.basicConstructionSpan e₁) :
    ∑ j : ι, dualQuasiBasis e₁ β u j * E_M (star (dualQuasiBasis e₁ β u j) * z) = z := by
  have hβne : (β : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hEM.pos.ne'
  have hsq_inv : ((Real.sqrt β : ℝ) : ℂ) * (((Real.sqrt β : ℝ) : ℂ) * (β : ℂ)⁻¹) = 1 := by
    rw [← mul_assoc, ← Complex.ofReal_mul, Real.mul_self_sqrt hEM.pos.le, mul_inv_cancel₀ hβne]
  induction hz using Submodule.span_induction with
  | mem w hw =>
    rcases hw with ⟨a, b, rfl⟩
    calc
      ∑ j : ι, dualQuasiBasis e₁ β u j *
          E_M (star (dualQuasiBasis e₁ β u j) * ((a : M₁) * e₁ * (b : M₁))) =
          ∑ j : ι, ((u j * E (star (u j) * a) : M) : M₁) * e₁ * (b : M₁) := by
        refine Finset.sum_congr rfl fun j _ ↦ ?_
        have harg : star ((u j : M₁) * e₁) * ((a : M₁) * e₁ * (b : M₁)) =
            (E (star (u j) * a) : M₁) * e₁ * (b : M₁) := by
          calc
            star ((u j : M₁) * e₁) * ((a : M₁) * e₁ * (b : M₁)) =
                (e₁ * ((star (u j) * a : M) : M₁) * e₁) * (b : M₁) := by
              rw [star_mul, hbc.star_proj]
              simp only [MulMemClass.coe_mul, StarMemClass.coe_star, mul_assoc]
            _ = (E (star (u j) * a) : M₁) * e₁ * (b : M₁) := by
              rw [hbc.covariance_left (star (u j) * a)]
        rw [dualQuasiBasis_apply, star_smul, Complex.star_def, Complex.conj_ofReal,
          smul_mul_assoc ((Real.sqrt β : ℝ) : ℂ) (star ((u j : M₁) * e₁)), map_smul, harg,
          hEM.map_mul_proj_mul (E (star (u j) * a)).property b.property, smul_smul, smul_mul_assoc,
          mul_smul_comm, smul_smul, hsq_inv, one_smul]
        rw [mul_assoc (u j : M₁) e₁, ← mul_assoc e₁, ← hbc.covariance_right (star (u j) * a)]
        simp only [MulMemClass.coe_mul, mul_assoc]
      _ = (a : M₁) * e₁ * (b : M₁) := by
        simp_rw [← Finset.sum_mul]
        have hsum_a := congrArg (M.subtype : M → M₁) (hu a)
        rw [map_sum] at hsum_a
        exact congrArg (fun t ↦ t * e₁ * (b : M₁)) hsum_a
  | zero => simp
  | add _ _ _ _ ih₁ ih₂ =>
    simp_rw [mul_add, map_add, mul_add]
    rw [Finset.sum_add_distrib, ih₁, ih₂]
  | smul c _ _ ih =>
    simp_rw [mul_smul_comm, map_smul, mul_smul_comm, ← Finset.smul_sum, ih]

/-- **Dual Quasi-Basis Theorem**: when $M_1 = \langle M, e_1 \rangle$, $\sum_j u_j e_1 u_j^* = 1$,
and $E_M$ is a Markov pull-down of parameter $\beta > 0$, $(\beta^{1/2} u_j e_1)_j$ is a right
quasi-basis for $E_M$ on $M_1$. -/
theorem isRightQuasiBasis_dualQuasiBasis (hbc : N.IsBasicConstruction M E e₁)
    {β : ℝ} {E_M : M₁ →ₗ[ℂ] M₁} (hEM : M.IsMarkovPullDown e₁ β E_M)
    {ι : Type*} [Fintype ι] {u : ι → M} (hu : IsRightQuasiBasis E u)
    (hsum : ∑ j : ι, (u j : M₁) * e₁ * star (u j : M₁) = 1)
    (hadj : StarAlgebra.adjoin ℂ ((M : Set M₁) ∪ {e₁}) = ⊤) :
    IsRightQuasiBasis E_M (dualQuasiBasis e₁ β u) := by
  have htop := hbc.basicConstructionSpan_eq_top hsum hadj
  exact fun z ↦ hbc.sum_dualQuasiBasis_mul_expectation hEM hu (htop.symm ▸ Submodule.mem_top)

end IsBasicConstruction

/-- Sharpness witness on $M_1 = \mathbb{C} \times \mathbb{C}$ showing that without
`StarAlgebra.adjoin ℂ ((M : Set M₁) ∪ {e₁}) = ⊤`, all remaining hypotheses of
`isRightQuasiBasis_dualQuasiBasis` hold while $\mathrm{span}(M e_1 M) \ne \top$ and the dual family
fails to be a right quasi-basis on $M_1$. -/
theorem exists_basicConstructionSpan_ne_top_and_not_isRightQuasiBasis :
    ∃ (N M : StarSubalgebra ℂ (ℂ × ℂ)) (E : M →ₗ[ℂ] M) (e₁ : ℂ × ℂ)
      (E_M : (ℂ × ℂ) →ₗ[ℂ] (ℂ × ℂ)) (u : Fin 1 → M),
      N.IsBasicConstruction M E e₁ ∧ M.IsMarkovPullDown e₁ 1 E_M ∧ IsRightQuasiBasis E u ∧
      (∑ j : Fin 1, (u j : ℂ × ℂ) * e₁ * star (u j : ℂ × ℂ) = 1) ∧
      M.basicConstructionSpan e₁ ≠ ⊤ ∧ ¬ IsRightQuasiBasis E_M (dualQuasiBasis e₁ 1 u) := by
  let B : StarSubalgebra ℂ (ℂ × ℂ) := ⊥
  let E_M : (ℂ × ℂ) →ₗ[ℂ] (ℂ × ℂ) :=
    { toFun := fun p ↦ ((2 : ℂ)⁻¹ * (p.1 + p.2)) • (1 : ℂ × ℂ)
      map_add' := fun p q ↦ by ext <;> simp <;> ring
      map_smul' := fun c p ↦ by ext <;> simp <;> ring }
  let u : Fin 1 → B := fun _ ↦ 1
  refine ⟨B, B, LinearMap.id, 1, E_M, u, ?_, ?_, fun x ↦ by simp [u], by simp [u], ?_, ?_⟩
  · exact ⟨le_rfl, StarSubalgebra.isConditionalExpectation_iff _ _ |>.mpr
      ⟨rfl, fun x ↦ x.property, fun _ ↦ rfl, fun _ _ _ _ _ ↦ rfl⟩,
      ⟨mul_one 1, star_one _⟩, fun a _ ↦ by simp, fun x ↦ by simp,
      fun x hx ↦ Subtype.ext (by simpa using hx)⟩
  · refine StarSubalgebra.isMarkovPullDown_iff _ _ _ _ |>.mpr
      ⟨zero_lt_one, StarSubalgebra.isConditionalExpectation_iff _ _ |>.mpr
        ⟨by ext <;> simp [E_M] <;> norm_num, ?_, ?_, ?_⟩,
      by ext <;> simp [E_M] <;> norm_num⟩
    · exact fun p ↦ StarSubalgebra.mem_bot.mpr ⟨(2 : ℂ)⁻¹ * (p.1 + p.2),
        by simp [E_M, Algebra.algebraMap_eq_smul_one]⟩
    · intro p; ext <;> simp [E_M]
    · intro a ha p b hb
      rcases StarSubalgebra.mem_bot.mp ha with ⟨c₁, rfl⟩
      rcases StarSubalgebra.mem_bot.mp hb with ⟨c₂, rfl⟩
      ext <;> simp only [E_M, LinearMap.coe_mk, AddHom.coe_mk, Algebra.algebraMap_eq_smul_one,
        Prod.smul_fst, Prod.smul_snd, Prod.fst_one, Prod.snd_one, Prod.fst_mul, Prod.snd_mul,
        smul_eq_mul] <;> ring
  · intro htop
    have hle : B.basicConstructionSpan 1 ≤ B.toSubmodule := by
      rw [StarSubalgebra.basicConstructionSpan_def, Submodule.span_le]
      rintro _ ⟨x, y, rfl⟩
      simpa using mul_mem x.property y.property
    rcases StarSubalgebra.mem_bot.mp (hle (htop ▸ Submodule.mem_top : ((1 : ℂ), (0 : ℂ)) ∈ _)) with
      ⟨c, hc⟩
    exact one_ne_zero ((by simpa using congrArg Prod.fst hc : c = 1).symm.trans
      (by simpa using congrArg Prod.snd hc))
  · intro hv
    have hval := congrArg Prod.snd (hv (1, 0))
    simp [dualQuasiBasis, u, E_M] at hval

end DualQuasiBasis

end StarSubalgebra

/-! ### The $C^*$-algebraic Pimsner–Popa inequality -/

namespace TauCeti.CStarConditionalExpectation

section PimsnerPopaInequality

variable {N M M₁ : Type*}
  [CStarAlgebra N] [PartialOrder N] [StarOrderedRing N]
  [CStarAlgebra M] [PartialOrder M] [StarOrderedRing M]
  [CStarAlgebra M₁] [PartialOrder M₁] [StarOrderedRing M₁]

/-- Multiplicative form of the **$C^*$-algebraic Pimsner–Popa inequality**:
$z^* z \le (\beta \|E_N(z z^*)\|)\,1_M$ for every $z \in M$ when $\beta > 0$. -/
theorem star_mul_self_le_mul_norm_smul_one
    {ι_N : N →⋆ₐ[ℂ] M} {ι_M : M →⋆ₐ[ℂ] M₁}
    (E_N : CStarConditionalExpectation ι_N) (E_M : CStarConditionalExpectation ι_M)
    {e₁ : M₁} (he₁ : IsStarProjection e₁)
    (hcov : ∀ x : M, e₁ * ι_M x * e₁ = ι_M (ι_N (E_N x)) * e₁)
    {β : ℝ} (hβ : 0 < β) (hEM : E_M e₁ = (β : ℂ)⁻¹ • (1 : M)) (z : M) :
    star z * z ≤ (β * ‖E_N (z * star z)‖) • (1 : M) := by
  let b : N := E_N (z * star z)
  have hb_le : b ≤ ‖b‖ • (1 : N) := by
    rw [← Algebra.algebraMap_eq_smul_one]
    exact (map_nonneg E_N (mul_star_self_nonneg z)).isSelfAdjoint.le_algebraMap_norm_self
  have hιb_le : ι_M (ι_N b) ≤ ‖b‖ • (1 : M₁) := by
    have h2 : ι_M (ι_N b) ≤ ι_M (ι_N (‖b‖ • (1 : N))) :=
      OrderHomClass.mono ι_M (OrderHomClass.mono ι_N hb_le)
    rwa [← Complex.coe_smul, map_smul, map_smul, map_one, map_one, Complex.coe_smul] at h2
  have he₁_mul : (e₁ * ι_M z) * star (e₁ * ι_M z) = star e₁ * ι_M (ι_N b) * e₁ := by
    calc
      (e₁ * ι_M z) * star (e₁ * ι_M z) = (e₁ * e₁) * (ι_M z * ι_M (star z)) * e₁ := by
        rw [star_mul, he₁.isSelfAdjoint.star_eq, he₁.isIdempotentElem.eq, ← map_star ι_M]
        simp only [mul_assoc]
      _ = e₁ * (e₁ * ι_M (z * star z) * e₁) := by rw [← map_mul ι_M]; simp only [mul_assoc]
      _ = star e₁ * ι_M (ι_N b) * e₁ := by
        rw [hcov (z * star z), he₁.isSelfAdjoint.star_eq, mul_assoc]
  have hprod_le : (e₁ * ι_M z) * star (e₁ * ι_M z) ≤ ‖b‖ • (1 : M₁) := by
    rw [he₁_mul]
    calc
      star e₁ * ι_M (ι_N b) * e₁ ≤ star e₁ * (‖b‖ • (1 : M₁)) * e₁ :=
        star_left_conjugate_le_conjugate hιb_le e₁
      _ = ‖b‖ • e₁ := by
        rw [mul_smul_comm, smul_mul_assoc, mul_one, he₁.isSelfAdjoint.star_eq,
          he₁.isIdempotentElem.eq]
      _ ≤ ‖b‖ • (1 : M₁) := smul_le_smul_of_nonneg_left he₁.le_one (norm_nonneg b)
  have hnorm_le : ‖star (e₁ * ι_M z) * (e₁ * ι_M z)‖ ≤ ‖b‖ := by
    rw [CStarRing.norm_star_mul_self, ← CStarRing.norm_self_mul_star]
    have hnorm := CStarAlgebra.norm_le_norm_of_le_of_nonneg hprod_le
      (mul_star_self_nonneg (e₁ * ι_M z))
    have h1 : ‖(1 : M₁)‖ ≤ 1 := by
      by_cases hM₁ : Nontrivial M₁
      · simp
      · have := not_nontrivial_iff_subsingleton.mp hM₁
        simp [Subsingleton.elim (1 : M₁) 0]
    rw [norm_smul, Real.norm_of_nonneg (norm_nonneg b)] at hnorm
    exact hnorm.trans (mul_le_of_le_one_right (norm_nonneg b) h1)
  have ha_le : star (ι_M z) * e₁ * ι_M z ≤ ‖b‖ • (1 : M₁) := by
    have ha_eq : star (ι_M z) * e₁ * ι_M z = star (e₁ * ι_M z) * (e₁ * ι_M z) := by
      rw [star_mul, he₁.isSelfAdjoint.star_eq]
      conv_lhs => rw [← he₁.isIdempotentElem.eq]
      simp only [mul_assoc]
    rw [ha_eq]
    calc
      star (e₁ * ι_M z) * (e₁ * ι_M z) ≤
          ‖star (e₁ * ι_M z) * (e₁ * ι_M z)‖ • (1 : M₁) := by
        rw [← Algebra.algebraMap_eq_smul_one]
        exact (star_mul_self_nonneg _).isSelfAdjoint.le_algebraMap_norm_self
      _ ≤ ‖b‖ • (1 : M₁) := smul_le_smul_of_nonneg_right hnorm_le zero_le_one
  have happly := smul_le_smul_of_nonneg_left (OrderHomClass.mono E_M ha_le) hβ.le
  have hlhs : β • E_M (star (ι_M z) * e₁ * ι_M z) = star z * z := by
    rw [← map_star ι_M, E_M.map_mul_right, E_M.map_mul_left, hEM, mul_smul_comm, mul_one,
      smul_mul_assoc, ← Complex.coe_smul, smul_smul,
      mul_inv_cancel₀ (Complex.ofReal_ne_zero.mpr hβ.ne'), one_smul]
  have hrhs : β • E_M (‖b‖ • (1 : M₁)) = (β * ‖b‖) • (1 : M) := by
    rw [← Complex.coe_smul ‖b‖ (1 : M₁), map_smul, map_one, Complex.coe_smul, smul_smul]
  rwa [hlhs, hrhs] at happly

/-- **$C^*$-algebraic Pimsner–Popa inequality**: $\beta^{-1} z^* z \le \|E_N(z z^*)\|\,1_M$ for
every $z \in M$ when $\beta > 0$. -/
theorem inv_smul_star_mul_self_le_norm_smul_one
    {ι_N : N →⋆ₐ[ℂ] M} {ι_M : M →⋆ₐ[ℂ] M₁}
    (E_N : CStarConditionalExpectation ι_N) (E_M : CStarConditionalExpectation ι_M)
    {e₁ : M₁} (he₁ : IsStarProjection e₁)
    (hcov : ∀ x : M, e₁ * ι_M x * e₁ = ι_M (ι_N (E_N x)) * e₁)
    {β : ℝ} (hβ : 0 < β) (hEM : E_M e₁ = (β : ℂ)⁻¹ • (1 : M)) (z : M) :
    (β⁻¹ : ℝ) • (star z * z) ≤ ‖E_N (z * star z)‖ • (1 : M) := by
  have h := smul_le_smul_of_nonneg_left
    (star_mul_self_le_mul_norm_smul_one E_N E_M he₁ hcov hβ hEM z) (inv_nonneg.mpr hβ.le)
  rwa [smul_smul, ← mul_assoc, inv_mul_cancel₀ hβ.ne', one_mul] at h

end PimsnerPopaInequality

end TauCeti.CStarConditionalExpectation

/-! ### Matrix-unit quasi-bases of index $n^2$ and index-$2$ diagonal quasi-basis -/

namespace Matrix

section GeneralMatrixQuasiBasis

/-- Scaled elementary matrix units $\sqrt{n}\,E_{a,b} \in M_n(\mathbb{C})$. -/
noncomputable def scaledMatrixUnit (n : ℕ) (p : Fin n × Fin n) : Matrix (Fin n) (Fin n) ℂ :=
  ((Real.sqrt n : ℝ) : ℂ) • Matrix.single p.1 p.2 (1 : ℂ)

/-- Definitional unfolding of `scaledMatrixUnit`. -/
lemma scaledMatrixUnit_def (n : ℕ) (p : Fin n × Fin n) :
    scaledMatrixUnit n p = ((Real.sqrt n : ℝ) : ℂ) • Matrix.single p.1 p.2 (1 : ℂ) := (rfl)

/-- Entrywise evaluation of `scaledMatrixUnit n p`. -/
@[simp, grind =]
lemma scaledMatrixUnit_apply (n : ℕ) (p : Fin n × Fin n) (i j : Fin n) :
    scaledMatrixUnit n p i j =
      ((Real.sqrt n : ℝ) : ℂ) * (if p.1 = i ∧ p.2 = j then 1 else 0) := by
  simp [scaledMatrixUnit, Matrix.single_apply]

/-- For every $n \ge 1$, $(\sqrt{n}\,E_{a,b})_{a,b}$ is a right Pimsner–Popa quasi-basis for
`scalarExpectation n` on $M_n(\mathbb{C})$. -/
theorem isRightQuasiBasis_scaledMatrixUnit (n : ℕ) [NeZero n] :
    StarSubalgebra.IsRightQuasiBasis (scalarExpectation n) (scaledMatrixUnit n) := by
  have hn : (n : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (NeZero.ne n)
  have hsq : ((Real.sqrt n : ℝ) : ℂ) * ((Real.sqrt n : ℝ) : ℂ) = (n : ℂ) := by
    rw [← Complex.ofReal_mul, Real.mul_self_sqrt (Nat.cast_nonneg n), Complex.ofReal_natCast]
  intro X
  have htr (a b : Fin n) : Matrix.trace (star (Matrix.single a b (1 : ℂ)) * X) = X a b := by
    rw [Matrix.star_eq_conjTranspose, Matrix.conjTranspose_single, star_one, Matrix.trace,
      Finset.sum_eq_single b]
    · simp [Matrix.mul_apply, Matrix.single_apply]
    · intro i _ hib
      rw [Matrix.diag_apply, Matrix.mul_apply]
      exact Finset.sum_eq_zero fun k _ ↦ by rw [Matrix.single_apply]; simp [hib.symm]
    · exact fun hb ↦ absurd (Finset.mem_univ b) hb
  rw [Fintype.sum_prod_type]
  calc
    ∑ a : Fin n, ∑ b : Fin n,
        scaledMatrixUnit n (a, b) * scalarExpectation n (star (scaledMatrixUnit n (a, b)) * X) =
        ∑ a : Fin n, ∑ b : Fin n, X a b • Matrix.single a b (1 : ℂ) := by
      refine Finset.sum_congr rfl fun a _ ↦ Finset.sum_congr rfl fun b _ ↦ ?_
      rw [scaledMatrixUnit_def]
      dsimp only
      rw [star_smul, Complex.star_def, Complex.conj_ofReal,
        smul_mul_assoc ((Real.sqrt n : ℝ) : ℂ) (star (Matrix.single a b (1 : ℂ))), map_smul,
        scalarExpectation_apply, normalizedTrace_apply, htr a b, smul_smul,
        smul_mul_assoc, mul_smul_comm, mul_one, smul_smul]
      have hcoeff :
          ((Real.sqrt n : ℝ) : ℂ) * (((Real.sqrt n : ℝ) : ℂ) * ((n : ℂ)⁻¹ * X a b)) = X a b := by
        rw [← mul_assoc, hsq, ← mul_assoc, mul_inv_cancel₀ hn, one_mul]
      rw [hcoeff]
    _ = X := by
      ext i j
      simp only [Matrix.sum_apply, Matrix.smul_apply, Matrix.single_apply, smul_eq_mul, mul_ite,
        mul_one, mul_zero]
      rw [Finset.sum_eq_single i]
      · rw [Finset.sum_eq_single j]
        · simp
        · exact fun b _ hbj ↦ by simp [hbj]
        · exact fun hj ↦ absurd (Finset.mem_univ j) hj
      · exact fun a _ hai ↦ Finset.sum_eq_zero fun b _ ↦ by simp [hai]
      · exact fun hi ↦ absurd (Finset.mem_univ i) hi

/-- The Watatani–Jones index element of `scaledMatrixUnit n` on $M_n(\mathbb{C})$ is $n^2 I_n$. -/
theorem quasiBasisIndex_scaledMatrixUnit (n : ℕ) :
    StarSubalgebra.quasiBasisIndex (scaledMatrixUnit n) =
      ((n ^ 2 : ℕ) : ℂ) • (1 : Matrix (Fin n) (Fin n) ℂ) := by
  have hsq : ((Real.sqrt n : ℝ) : ℂ) * ((Real.sqrt n : ℝ) : ℂ) = (n : ℂ) := by
    rw [← Complex.ofReal_mul, Real.mul_self_sqrt (Nat.cast_nonneg n), Complex.ofReal_natCast]
  have hdiag : (∑ a : Fin n, Matrix.single a a (1 : ℂ)) = (1 : Matrix (Fin n) (Fin n) ℂ) := by
    ext i j
    simp only [Matrix.sum_apply, Matrix.single_apply, Matrix.one_apply]
    rw [Finset.sum_eq_single i]
    · by_cases hij : i = j
      · subst hij; simp
      · simp [hij]
    · exact fun a _ hai ↦ by simp [hai]
    · exact fun hi ↦ absurd (Finset.mem_univ i) hi
  rw [StarSubalgebra.quasiBasisIndex_def, Fintype.sum_prod_type]
  calc
    ∑ a : Fin n, ∑ b : Fin n, scaledMatrixUnit n (a, b) * star (scaledMatrixUnit n (a, b)) =
        ∑ a : Fin n, ∑ _b : Fin n, (n : ℂ) • Matrix.single a a (1 : ℂ) := by
      refine Finset.sum_congr rfl fun a _ ↦ Finset.sum_congr rfl fun b _ ↦ ?_
      rw [scaledMatrixUnit_def]
      dsimp only
      rw [star_smul, Complex.star_def, Complex.conj_ofReal, Matrix.star_eq_conjTranspose,
        Matrix.conjTranspose_single, star_one, smul_mul_assoc, mul_smul_comm,
        Matrix.single_mul_single_same, mul_one, smul_smul, hsq]
    _ = ((n ^ 2 : ℕ) : ℂ) • (1 : Matrix (Fin n) (Fin n) ℂ) := by
      simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin,
        ← Nat.cast_smul_eq_nsmul ℂ, smul_smul, ← Finset.smul_sum, hdiag]
      congr 1
      push_cast
      ring

end GeneralMatrixQuasiBasis

section FinTwoQuasiBasis

/-- Scaled diagonal quasi-basis $(\sqrt{2}\,E_{0,0}, \sqrt{2}\,E_{1,1})$ for
`diagonalScalarExpectation` on $D_2(\mathbb{C})$. -/
noncomputable def diagonalQuasiBasis (i : Fin 2) : diagonalStarSubalgebra :=
  ⟨((Real.sqrt 2 : ℝ) : ℂ) • Matrix.single i i 1, by fin_cases i <;> simp⟩

/-- Underlying matrix of the `i`-th element of `diagonalQuasiBasis`. -/
@[simp, grind =]
lemma coe_diagonalQuasiBasis_apply (i : Fin 2) :
    (diagonalQuasiBasis i : Matrix (Fin 2) (Fin 2) ℂ) =
      ((Real.sqrt 2 : ℝ) : ℂ) • Matrix.single i i 1 := (rfl)

/-- `diagonalQuasiBasis` is a right quasi-basis of index $2$ for `diagonalScalarExpectation`
satisfying $\mathrm{span}(D_2 e_1 D_2) = M_2(\mathbb{C})$. -/
theorem isRightQuasiBasis_diagonalQuasiBasis_and_span_eq_top :
    StarSubalgebra.IsRightQuasiBasis diagonalScalarExpectation diagonalQuasiBasis ∧
      StarSubalgebra.quasiBasisIndex diagonalQuasiBasis = (2 : ℂ) • 1 ∧
      diagonalStarSubalgebra.basicConstructionSpan jonesProjectionFinTwo = ⊤ := by
  have hsq : ((Real.sqrt 2 : ℝ) : ℂ) * ((Real.sqrt 2 : ℝ) : ℂ) = 2 := by
    rw [← Complex.ofReal_mul, Real.mul_self_sqrt zero_le_two]; norm_num
  refine ⟨?_, ?_, ?_⟩
  · rintro ⟨X, hX⟩
    apply Subtype.ext
    change (diagonalStarSubalgebra.subtype
      (∑ j : Fin 2, diagonalQuasiBasis j *
        diagonalScalarExpectation (star (diagonalQuasiBasis j) * ⟨X, hX⟩))) = X
    rw [map_sum, Fin.sum_univ_two]
    ext i j
    fin_cases i <;> fin_cases j
    · simp [Matrix.trace, Matrix.mul_apply, Matrix.star_eq_conjTranspose,
        Matrix.conjTranspose_single, hX.1, hX.2]
      linear_combination (2 : ℂ)⁻¹ * X 0 0 * hsq
    · simp [Matrix.trace, Matrix.mul_apply, Matrix.star_eq_conjTranspose,
        Matrix.conjTranspose_single, hX.1, hX.2]
    · simp [Matrix.trace, Matrix.mul_apply, Matrix.star_eq_conjTranspose,
        Matrix.conjTranspose_single, hX.1, hX.2]
    · simp [Matrix.trace, Matrix.mul_apply, Matrix.star_eq_conjTranspose,
        Matrix.conjTranspose_single, hX.1, hX.2]
      linear_combination (2 : ℂ)⁻¹ * X 1 1 * hsq
  · apply Subtype.ext
    change (diagonalStarSubalgebra.subtype (StarSubalgebra.quasiBasisIndex diagonalQuasiBasis)) =
      ((2 : ℂ) • (1 : Matrix (Fin 2) (Fin 2) ℂ))
    rw [StarSubalgebra.quasiBasisIndex_def, map_sum, Fin.sum_univ_two]
    ext i j
    fin_cases i <;> fin_cases j <;>
      simp [Matrix.star_eq_conjTranspose, Matrix.conjTranspose_single,
        Matrix.single_mul_single_same, hsq]
  · rw [eq_top_iff]
    intro X _
    let d₀ : diagonalStarSubalgebra := ⟨Matrix.single 0 0 1, by simp⟩
    let d₁ : diagonalStarSubalgebra := ⟨Matrix.single 1 1 1, by simp⟩
    let u₀ : diagonalStarSubalgebra := (2 * X 0 0) • d₀ + (2 * X 1 0) • d₁
    let u₁ : diagonalStarSubalgebra := (2 * X 0 1) • d₀ + (2 * X 1 1) • d₁
    have hX : X = (u₀ : Matrix (Fin 2) (Fin 2) ℂ) * jonesProjectionFinTwo * d₀ +
        (u₁ : Matrix (Fin 2) (Fin 2) ℂ) * jonesProjectionFinTwo * d₁ := by
      ext i j
      fin_cases i <;> fin_cases j <;>
        · simp [u₀, u₁, d₀, d₁, Matrix.mul_apply, Matrix.single_apply]
          ring
    rw [hX]
    exact add_mem (StarSubalgebra.mul_proj_mul_mem_basicConstructionSpan u₀ d₀)
      (StarSubalgebra.mul_proj_mul_mem_basicConstructionSpan u₁ d₁)

end FinTwoQuasiBasis

end Matrix
