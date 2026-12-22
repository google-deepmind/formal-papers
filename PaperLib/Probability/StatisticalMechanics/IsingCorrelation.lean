module

public import PaperLib.Probability.StatisticalMechanics.IsingModel

/-!
# Griffiths–Kelly–Sherman and Lebowitz Correlation Inequalities for Ferromagnetic Ising Models

Correlation inequalities, multigraph coupling representations, and spin-conditioning limits for
finite-volume ferromagnetic Ising models on `V → Bool`:

- Weighted multigraph coupling matrix `edgeCouplingMatrix` and unordered-pair spin product
  `edgeSpinProd`, with the exact Hamiltonian bridge `isingHamiltonian_edgeCouplingMatrix` and
  multi-spin multiplication law `isingSpinProd_mul`.
- First Griffiths inequality (`sum_isingSpinProd_mul_isingBoltzmannWeight_nonneg`,
  `isingExpect_isingSpinProd_nonneg`) via nonnegative spin-product polynomial cones and exponential
  series limits.
- Second Griffiths inequality (`isingSpinCov_isingSpinProd_nonneg`) and Griffiths–Kelly–Sherman
  (GKS) monotonicity in couplings and external fields (`isingExpect_isingSpinProd_mono`,
  `isingExpect_isingSpinProd_edgeCouplingMatrix_mono`) via Ginibre's duplicate-variable change of
  variables.
- Lebowitz inequality (`lebowitz_inequality`), conditional Ising expectation `isingCondExpect`,
  pinning-field limit `tendsto_isingExpect_update_field_atTop`, conditional Lebowitz inequality
  (`lebowitz_inequality_cond_spin_true`), and the three-spin algebraic consequence
  (`lebowitz_inequality_three_spin`).
- Concrete nontrivial `Fin 2` witnesses establishing strict positivity of Griffiths I/II in the
  ferromagnetic regime and failure of both inequalities for antiferromagnetic couplings.

## Main declarations
- `ProbabilityTheory.edgeSpinProd`, `ProbabilityTheory.edgeCouplingMatrix`,
  `ProbabilityTheory.isingHamiltonian_edgeCouplingMatrix`,
  `ProbabilityTheory.isingSpinProd_mul`, `ProbabilityTheory.isingSpinProd_sq`,
  `ProbabilityTheory.abs_isingSpinProd`.
- `ProbabilityTheory.sum_isingSpinProd_mul_isingBoltzmannWeight_nonneg`,
  `ProbabilityTheory.isingExpect_isingSpinProd_nonneg`.
- `ProbabilityTheory.isingSpinCov_isingSpinProd_nonneg`,
  `ProbabilityTheory.isingExpect_isingSpinProd_mono`,
  `ProbabilityTheory.isingExpect_isingSpinProd_edgeCouplingMatrix_mono`.
- `ProbabilityTheory.lebowitz_inequality`,
  `ProbabilityTheory.isingCondPartition`, `ProbabilityTheory.isingCondExpect`,
  `ProbabilityTheory.tendsto_isingExpect_update_field_atTop`,
  `ProbabilityTheory.lebowitz_inequality_cond_spin_true`,
  `ProbabilityTheory.lebowitz_inequality_three_spin`.
- `ProbabilityTheory.exists_nontrivial_griffiths_strict_pos`,
  `ProbabilityTheory.exists_nontrivial_griffiths_neg_of_not_isFerromagnetic`.

## References

* Pavel V. Khrapov, *Disorder solutions for the free energy of the Ising-like models*,
  arXiv:2103.08425 (2021) (source licensed under CC BY 4.0).
-/

@[expose] public section

namespace ProbabilityTheory

open Finset Filter Matrix

section MultigraphCoupling

/-- Spin product $\sigma_e = s(\sigma_x) s(\sigma_y)$ associated to an unordered vertex pair
$e = \{x, y\} \in \mathrm{Sym}^2(V)$. -/
def edgeSpinProd {V : Type*} (σ : V → Bool) (e : Sym2 V) : ℝ :=
  Sym2.lift ⟨fun x y ↦ isingSpin (σ x) * isingSpin (σ y), fun _ _ ↦ mul_comm _ _⟩ e

/-- Definitional unfolding of `edgeSpinProd`. -/
theorem edgeSpinProd_def {V : Type*} (σ : V → Bool) (e : Sym2 V) :
    edgeSpinProd σ e =
      Sym2.lift ⟨fun x y ↦ isingSpin (σ x) * isingSpin (σ y), fun _ _ ↦ mul_comm _ _⟩ e := rfl

/-- Evaluation of `edgeSpinProd` on an unordered pair `s(x, y)`. -/
@[simp, grind =] theorem edgeSpinProd_mk {V : Type*} (σ : V → Bool) (x y : V) :
    edgeSpinProd σ s(x, y) = isingSpin (σ x) * isingSpin (σ y) := rfl

/-- Every edge spin product squares to $1$. -/
@[simp, grind =] theorem edgeSpinProd_sq {V : Type*} (σ : V → Bool) (e : Sym2 V) :
    edgeSpinProd σ e ^ 2 = 1 := by
  induction e using Sym2.ind with
  | _ x y => simp only [edgeSpinProd_mk, mul_pow, isingSpin_sq, one_mul]

/-- Every edge spin product has unit absolute value $|\sigma_e| = 1$. -/
theorem abs_edgeSpinProd {V : Type*} (σ : V → Bool) (e : Sym2 V) :
    |edgeSpinProd σ e| = 1 := by
  induction e using Sym2.ind with
  | _ x y => simp only [edgeSpinProd_mk, abs_mul, abs_isingSpin, one_mul]

/-- The edge spin product of any diagonal (self-loop) pair equals $1$. -/
theorem edgeSpinProd_diag {V : Type*} (σ : V → Bool) {e : Sym2 V} (he : e.IsDiag) :
    edgeSpinProd σ e = 1 := by
  induction e using Sym2.ind with
  | _ x y =>
    have hxy : x = y := Sym2.mk_isDiag_iff.mp he
    subst hxy; rw [edgeSpinProd_mk, ← sq, isingSpin_sq]

/-- Symmetric off-diagonal coupling matrix induced by a finite weighted multigraph
`(ends : E → Sym2 V, J : E → ℝ)`, summing edge weights over all edges with endpoints `s(x, y)`
for $x \ne y$ and placing $0$ on the diagonal. -/
noncomputable def edgeCouplingMatrix {V E : Type*} [Fintype E]
    (ends : E → Sym2 V) (J : E → ℝ) : Matrix V V ℝ := by
  classical
  exact Matrix.of fun x y ↦ if x = y then 0 else ∑ e : E, if ends e = s(x, y) then J e else 0

/-- Entrywise definitional formula for `edgeCouplingMatrix`. -/
theorem edgeCouplingMatrix_def {V E : Type*} [DecidableEq V] [Fintype E]
    (ends : E → Sym2 V) (J : E → ℝ) (x y : V) :
    edgeCouplingMatrix ends J x y =
      if x = y then 0 else ∑ e : E, if ends e = s(x, y) then J e else 0 := by
  classical
  simp only [edgeCouplingMatrix, Matrix.of_apply]
  split_ifs with hxy
  · rfl
  · exact Finset.sum_congr rfl fun _ _ ↦ by split_ifs <;> rfl

/-- All diagonal entries of `edgeCouplingMatrix` vanish. -/
@[simp, grind =] theorem edgeCouplingMatrix_diag {V E : Type*} [Fintype E]
    (ends : E → Sym2 V) (J : E → ℝ) (x : V) :
    edgeCouplingMatrix ends J x x = 0 := by
  classical rw [edgeCouplingMatrix_def, ite_eq_left rfl]

/-- `edgeCouplingMatrix` is symmetric in its two vertex indices. -/
theorem edgeCouplingMatrix_symm {V E : Type*} [Fintype E]
    (ends : E → Sym2 V) (J : E → ℝ) (x y : V) :
    edgeCouplingMatrix ends J x y = edgeCouplingMatrix ends J y x := by
  classical
  simp only [edgeCouplingMatrix_def, Sym2.eq_swap (a := x) (b := y)]
  by_cases hxy : x = y <;> simp [hxy, Ne.symm]

/-- A weighted multigraph with nonnegative edge weights induces a ferromagnetic coupling matrix. -/
theorem isFerromagnetic_edgeCouplingMatrix {V E : Type*} [Fintype E]
    (ends : E → Sym2 V) {J : E → ℝ} (hJ : ∀ e, 0 ≤ J e) :
    IsFerromagnetic (edgeCouplingMatrix ends J) := by
  classical
  intro x y hxy
  rw [edgeCouplingMatrix_def, ite_eq_right hxy]
  exact Finset.sum_nonneg fun e _ ↦ by split_ifs; exacts [hJ e, le_rfl]

/-- Exact Hamiltonian identity for a weighted multigraph coupling matrix:
$H_{J_{\mathrm{edge}}, h}(\sigma) = -\sum_{e : \neg \mathrm{IsDiag}(\mathrm{ends}(e))}
J_e \sigma_{\mathrm{ends}(e)} - \sum_{x \in V} h_x s(\sigma_x)$. -/
theorem isingHamiltonian_edgeCouplingMatrix {V E : Type*} [Fintype V] [DecidableEq V] [Fintype E]
    (ends : E → Sym2 V) (J : E → ℝ) (h : V → ℝ) (σ : V → Bool) :
    isingHamiltonian (edgeCouplingMatrix ends J) h σ =
      -(∑ e : E with ¬ (ends e).IsDiag, J e * edgeSpinProd σ (ends e)) -
        ∑ x : V, h x * isingSpin (σ x) := by
  rw [isingHamiltonian_def]
  congr 1
  have hstep1 :
      (∑ x : V, ∑ y : V, edgeCouplingMatrix ends J x y * isingSpin (σ x) * isingSpin (σ y)) =
        ∑ e : E, J e * ∑ x : V, ∑ y : V,
          if x ≠ y ∧ ends e = s(x, y) then isingSpin (σ x) * isingSpin (σ y) else 0 := by
    have hterm : ∀ x y : V,
        edgeCouplingMatrix ends J x y * isingSpin (σ x) * isingSpin (σ y) =
          ∑ e : E, J e *
            (if x ≠ y ∧ ends e = s(x, y) then isingSpin (σ x) * isingSpin (σ y) else 0) := by
      intro x y; rw [edgeCouplingMatrix_def]
      by_cases hxy : x = y
      · simp [hxy]
      · rw [ite_eq_right hxy, Finset.sum_mul, Finset.sum_mul]
        refine Finset.sum_congr rfl fun e _ ↦ ?_
        by_cases he : ends e = s(x, y) <;> simp [hxy, he, mul_assoc]
    simp_rw [hterm]
    trans (∑ x : V, ∑ e : E, ∑ y : V,
        J e * (if x ≠ y ∧ ends e = s(x, y) then isingSpin (σ x) * isingSpin (σ y) else 0))
    · exact Finset.sum_congr rfl fun _ _ ↦ Finset.sum_comm
    · rw [Finset.sum_comm]; exact Finset.sum_congr rfl fun _ _ ↦ by simp_rw [← Finset.mul_sum]
  have hinner : ∀ e : E,
      (∑ x : V, ∑ y : V,
          if x ≠ y ∧ ends e = s(x, y) then isingSpin (σ x) * isingSpin (σ y) else 0) =
        if ¬ (ends e).IsDiag then 2 * edgeSpinProd σ (ends e) else 0 := by
    intro e
    induction h_e : ends e using Sym2.ind with
    | _ a b =>
      by_cases hdiag : (s(a, b) : Sym2 V).IsDiag
      · rw [ite_eq_right (not_not.mpr hdiag)]
        have hab_eq : a = b := Sym2.mk_isDiag_iff.mp hdiag; subst hab_eq
        refine Finset.sum_eq_zero fun x _ ↦ Finset.sum_eq_zero fun y _ ↦ ite_eq_right ?_
        rintro ⟨hxy, heq⟩
        rcases Sym2.eq_iff.mp heq with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;> exact hxy rfl
      · rw [ite_eq_left hdiag]
        have hab_ne : a ≠ b := mt Sym2.mk_isDiag_iff.mpr hdiag
        have hpair : ∀ x y : V,
            (if x ≠ y ∧ s(a, b) = s(x, y) then isingSpin (σ x) * isingSpin (σ y) else 0) =
              (if x = a ∧ y = b then isingSpin (σ a) * isingSpin (σ b) else 0) +
              (if x = b ∧ y = a then isingSpin (σ a) * isingSpin (σ b) else 0) := by
          intro x y
          by_cases h1 : x = a ∧ y = b
          · rcases h1 with ⟨hx, hy⟩; subst hx; subst hy; simp [hab_ne]
          · by_cases h2 : x = b ∧ y = a
            · rcases h2 with ⟨hx, hy⟩; subst hx; subst hy
              have hswap : s(y, x) = s(x, y) := Sym2.eq_swap
              simp [hab_ne.symm, hswap, mul_comm]
            · have hne : ¬ (x ≠ y ∧ s(a, b) = s(x, y)) := by
                rintro ⟨_, heq⟩
                rcases Sym2.eq_iff.mp heq with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
                exacts [h1 ⟨rfl, rfl⟩, h2 ⟨rfl, rfl⟩]
              rw [ite_eq_right hne, ite_eq_right h1, ite_eq_right h2, add_zero]
        simp_rw [hpair, Finset.sum_add_distrib, ite_and]; simp [edgeSpinProd_mk, two_mul]
  have hdouble :
      (∑ x : V, ∑ y : V, edgeCouplingMatrix ends J x y * isingSpin (σ x) * isingSpin (σ y)) =
        2 * ∑ e : E with ¬ (ends e).IsDiag, J e * edgeSpinProd σ (ends e) := by
    rw [hstep1]; simp_rw [hinner]; rw [Finset.mul_sum, Finset.sum_filter]
    exact Finset.sum_congr rfl fun _ _ ↦ by split_ifs <;> ring
  rw [hdouble]; ring

/-- Multiplicative law for multi-spin observables: $\sigma_A \sigma_B = \sigma_{A \triangle B}$. -/
theorem isingSpinProd_mul {V : Type*} [DecidableEq V] (A B : Finset V) (σ : V → Bool) :
    isingSpinProd A σ * isingSpinProd B σ = isingSpinProd (symmDiff A B) σ := by
  simp only [isingSpinProd_def]
  have hA : Disjoint (A \ B) (A ∩ B) := disjoint_sdiff_inter A B
  have hB : Disjoint (B \ A) (A ∩ B) := by rw [Finset.inter_comm]; exact disjoint_sdiff_inter B A
  have hAB : Disjoint (A \ B) (B \ A) := Finset.disjoint_left.mpr fun _ hx hy ↦
    (Finset.mem_sdiff.mp hy).2 (Finset.mem_sdiff.mp hx).1
  have hA_eq : A = (A \ B) ∪ (A ∩ B) := (Finset.sdiff_union_inter A B).symm
  have hB_eq : B = (B \ A) ∪ (A ∩ B) := by
    rw [Finset.inter_comm]; exact (Finset.sdiff_union_inter B A).symm
  rw [Finset.symmDiff_def, Finset.prod_union hAB]
  conv_lhs => rw [hA_eq]; rw [Finset.prod_union hA]; rhs; rw [hB_eq]; rw [Finset.prod_union hB]
  have hsq : (∏ i ∈ A ∩ B, isingSpin (σ i)) * (∏ i ∈ A ∩ B, isingSpin (σ i)) = 1 := by
    rw [← Finset.prod_mul_distrib]
    exact Finset.prod_eq_one fun i _ ↦ by rw [← sq, isingSpin_sq]
  linear_combination (∏ i ∈ A \ B, isingSpin (σ i)) * (∏ i ∈ B \ A, isingSpin (σ i)) * hsq

/-- Every multi-spin observable squares to $1$. -/
@[simp, grind =] theorem isingSpinProd_sq {V : Type*} (A : Finset V) (σ : V → Bool) :
    isingSpinProd A σ ^ 2 = 1 := by
  simp only [isingSpinProd_def, ← Finset.prod_pow, isingSpin_sq, Finset.prod_const_one]

/-- Every multi-spin observable has unit absolute value $|\sigma_A(\sigma)| = 1$. -/
theorem abs_isingSpinProd {V : Type*} (A : Finset V) (σ : V → Bool) :
    |isingSpinProd A σ| = 1 := by
  simp only [isingSpinProd_def, Finset.abs_prod, abs_isingSpin, Finset.prod_const_one]

end MultigraphCoupling

section GriffithsInequalities

private def spinMul (a b : Bool) : Bool := a == b

private lemma isingSpin_spinMul (a b : Bool) :
    isingSpin (spinMul a b) = isingSpin a * isingSpin b := by
  cases a <;> cases b <;> norm_num [spinMul]

private def spinMulPerm {V : Type*} (σ : V → Bool) : (V → Bool) ≃ (V → Bool) where
  toFun u x := spinMul (σ x) (u x)
  invFun u x := spinMul (σ x) (u x)
  left_inv u := funext fun x ↦ by dsimp only [spinMul]; cases σ x <;> cases u x <;> rfl
  right_inv u := funext fun x ↦ by dsimp only [spinMul]; cases σ x <;> cases u x <;> rfl

private lemma isingSpinProd_spinMul {V : Type*} (A : Finset V) (σ u : V → Bool) :
    isingSpinProd A (fun x ↦ spinMul (σ x) (u x)) = isingSpinProd A σ * isingSpinProd A u := by
  simp only [isingSpinProd_def, isingSpin_spinMul, Finset.prod_mul_distrib]

private def IsSpinNonneg {V : Type*} [Fintype V] (f : (V → Bool) → ℝ) : Prop :=
  ∃ c : Finset V → ℝ, (∀ S, 0 ≤ c S) ∧ ∀ σ, f σ = ∑ S : Finset V, c S * isingSpinProd S σ

private lemma isSpinNonneg_const {V : Type*} [Fintype V] {r : ℝ} (hr : 0 ≤ r) :
    IsSpinNonneg (fun _ : V → Bool ↦ r) := by
  classical
  exact ⟨fun S ↦ if S = ∅ then r else 0, fun _ ↦ by dsimp only; split_ifs; exacts [hr, le_rfl],
    fun _ ↦ by simp [isingSpinProd_empty]⟩

private lemma isSpinNonneg_isingSpinProd {V : Type*} [Fintype V] (A : Finset V) :
    IsSpinNonneg (isingSpinProd A) := by
  classical
  exact ⟨fun S ↦ if S = A then 1 else 0, fun _ ↦ by dsimp only; split_ifs <;> norm_num,
    fun _ ↦ by simp⟩

private lemma isSpinNonneg_add {V : Type*} [Fintype V]
    {f g : (V → Bool) → ℝ} (hf : IsSpinNonneg f) (hg : IsSpinNonneg g) :
    IsSpinNonneg (fun σ ↦ f σ + g σ) := by
  rcases hf with ⟨c₁, hc₁, hf⟩; rcases hg with ⟨c₂, hc₂, hg⟩
  exact ⟨fun S ↦ c₁ S + c₂ S, fun S ↦ add_nonneg (hc₁ S) (hc₂ S),
    fun σ ↦ by simp only [hf σ, hg σ, add_mul, Finset.sum_add_distrib]⟩

private lemma isSpinNonneg_smul {V : Type*} [Fintype V]
    {r : ℝ} (hr : 0 ≤ r) {f : (V → Bool) → ℝ} (hf : IsSpinNonneg f) :
    IsSpinNonneg (fun σ ↦ r * f σ) := by
  rcases hf with ⟨c, hc, hf⟩
  exact ⟨fun S ↦ r * c S, fun S ↦ mul_nonneg hr (hc S),
    fun σ ↦ by simp only [hf σ, Finset.mul_sum, mul_assoc]⟩

private lemma isSpinNonneg_mul {V : Type*} [Fintype V]
    {f g : (V → Bool) → ℝ} (hf : IsSpinNonneg f) (hg : IsSpinNonneg g) :
    IsSpinNonneg (fun σ ↦ f σ * g σ) := by
  classical
  rcases hf with ⟨c₁, hc₁, hf⟩; rcases hg with ⟨c₂, hc₂, hg⟩
  refine ⟨fun U ↦ ∑ S : Finset V, ∑ T : Finset V, if symmDiff S T = U then c₁ S * c₂ T else 0,
    fun U ↦ Finset.sum_nonneg fun S _ ↦ Finset.sum_nonneg fun T _ ↦ by
      split_ifs; exacts [mul_nonneg (hc₁ S) (hc₂ T), le_rfl], fun σ ↦ ?_⟩
  dsimp only; rw [hf σ, hg σ, Finset.sum_mul]; simp_rw [Finset.mul_sum]
  calc
    (∑ S : Finset V, ∑ T : Finset V, c₁ S * isingSpinProd S σ * (c₂ T * isingSpinProd T σ))
      = ∑ S : Finset V, ∑ T : Finset V,
          ∑ U : Finset V, (if symmDiff S T = U then c₁ S * c₂ T else 0) * isingSpinProd U σ :=
        Finset.sum_congr rfl fun _ _ ↦ Finset.sum_congr rfl fun _ _ ↦ by
          simp only [ite_mul, zero_mul, Finset.sum_ite_eq, Finset.mem_univ, ↓reduceIte,
            ← isingSpinProd_mul]; ring
    _ = ∑ U : Finset V,
          (∑ S : Finset V, ∑ T : Finset V, if symmDiff S T = U then c₁ S * c₂ T else 0) *
            isingSpinProd U σ := by
        trans (∑ S : Finset V, ∑ U : Finset V, ∑ T : Finset V,
            (if symmDiff S T = U then c₁ S * c₂ T else 0) * isingSpinProd U σ)
        · exact Finset.sum_congr rfl fun _ _ ↦ Finset.sum_comm
        · rw [Finset.sum_comm]; exact Finset.sum_congr rfl fun _ _ ↦ by simp_rw [Finset.sum_mul]

private lemma isSpinNonneg_sum {V ι : Type*} [Fintype V]
    (s : Finset ι) {f : ι → (V → Bool) → ℝ} (hf : ∀ i ∈ s, IsSpinNonneg (f i)) :
    IsSpinNonneg (fun σ ↦ ∑ i ∈ s, f i σ) := by
  classical
  induction s using Finset.induction_on with
  | empty => simpa only [Finset.sum_empty] using isSpinNonneg_const (V := V) le_rfl
  | insert a t ha ih =>
    simpa only [Finset.sum_insert ha] using
      isSpinNonneg_add (hf a (Finset.mem_insert_self a t))
        (ih fun i hi ↦ hf i (Finset.mem_insert_of_mem hi))

private lemma isSpinNonneg_pow {V : Type*} [Fintype V]
    {f : (V → Bool) → ℝ} (hf : IsSpinNonneg f) : ∀ n : ℕ, IsSpinNonneg (fun σ ↦ f σ ^ n)
  | 0 => by simpa only [pow_zero] using isSpinNonneg_const (V := V) zero_le_one
  | n + 1 => by simpa only [pow_succ] using isSpinNonneg_mul (isSpinNonneg_pow hf n) hf

private lemma sum_isingSpinProd_eq {V : Type*} [Fintype V] [DecidableEq V] (S : Finset V) :
    (∑ σ : V → Bool, isingSpinProd S σ) = if S = ∅ then (2 : ℝ) ^ Fintype.card V else 0 := by
  by_cases hS : S = ∅
  · subst hS
    simp only [isingSpinProd_empty, ↓reduceIte, Finset.sum_const, Finset.card_univ,
      Fintype.card_fun, Fintype.card_bool, nsmul_eq_mul, mul_one, Nat.cast_pow, Nat.cast_ofNat]
  · rw [ite_eq_right hS]
    obtain ⟨v, hv⟩ := Finset.ne_empty_iff_nonempty.mp hS
    let τ : (V → Bool) → (V → Bool) := fun σ ↦ Function.update σ v (!σ v)
    have hτ_inv : Function.Involutive τ := fun σ ↦ by ext x; by_cases hx : x = v <;> simp [τ, hx]
    have hflip : ∀ σ : V → Bool, isingSpinProd S (τ σ) = -isingSpinProd S σ := fun σ ↦ by
      simp only [isingSpinProd_def]
      rw [← Finset.mul_prod_erase _ _ hv, ← Finset.mul_prod_erase _ _ hv]
      have hrest : (∏ x ∈ S.erase v, isingSpin (τ σ x)) = ∏ x ∈ S.erase v, isingSpin (σ x) :=
        Finset.prod_congr rfl fun x hx ↦ by simp [τ, (Finset.mem_erase.mp hx).1]
      rw [hrest]; simp [τ]
    have hsum : (∑ σ : V → Bool, isingSpinProd S (τ σ)) = ∑ σ : V → Bool, isingSpinProd S σ :=
      Equiv.sum_comp hτ_inv.toPerm (isingSpinProd S)
    simp_rw [hflip, Finset.sum_neg_distrib] at hsum; linarith

private lemma sum_mul_exp_nonneg_of_isSpinNonneg {V : Type*} [Fintype V] [DecidableEq V]
    {f g : (V → Bool) → ℝ} (hf : IsSpinNonneg f) (hg : IsSpinNonneg g) :
    0 ≤ ∑ σ : V → Bool, f σ * Real.exp (g σ) := by
  have hpart : ∀ N : ℕ,
      0 ≤ ∑ σ : V → Bool, f σ * ∑ n ∈ Finset.range N, g σ ^ n / (n.factorial : ℝ) := by
    intro N
    rcases isSpinNonneg_mul hf (isSpinNonneg_sum (Finset.range N) fun n _ ↦ by
      have hinv : (0 : ℝ) ≤ ((n.factorial : ℝ))⁻¹ := by positivity
      simpa only [div_eq_inv_mul] using isSpinNonneg_smul hinv (isSpinNonneg_pow hg n))
      with ⟨c, hc, hrepr⟩
    simp_rw [div_eq_inv_mul]
    rw [Finset.sum_congr rfl fun σ _ ↦ hrepr σ, Finset.sum_comm]
    refine Finset.sum_nonneg fun S _ ↦ ?_
    rw [← Finset.mul_sum, sum_isingSpinProd_eq]
    refine mul_nonneg (hc S) ?_; split_ifs; exacts [by positivity, le_rfl]
  have htend :
      Tendsto (fun N : ℕ ↦
          ∑ σ : V → Bool, f σ * ∑ n ∈ Finset.range N, g σ ^ n / (n.factorial : ℝ))
        atTop (nhds (∑ σ : V → Bool, f σ * Real.exp (g σ))) :=
    tendsto_finsetSum Finset.univ fun σ _ ↦ by
      have hexp : HasSum (fun n : ℕ ↦ g σ ^ n / (n.factorial : ℝ)) (Real.exp (g σ)) := by
        rw [Real.exp_eq_exp_ℝ]; exact NormedSpace.expSeries_div_hasSum_exp (g σ)
      exact hexp.tendsto_sum_nat.const_mul (f σ)
  exact ge_of_tendsto htend (Eventually.of_forall hpart)

/-- **First Griffiths inequality (unnormalized)**: for $\beta \ge 0$, ferromagnetic $J$, and
nonnegative external field $h \ge 0$, the Boltzmann-weighted sum of every multi-spin product
$\sigma_A$ is nonnegative. -/
theorem sum_isingSpinProd_mul_isingBoltzmannWeight_nonneg {V : Type*} [Fintype V] [DecidableEq V]
    {β : ℝ} (hβ : 0 ≤ β) {J : Matrix V V ℝ} (hJ : IsFerromagnetic J)
    {h : V → ℝ} (hh : ∀ x, 0 ≤ h x) (A : Finset V) :
    0 ≤ ∑ σ : V → Bool, isingSpinProd A σ * isingBoltzmannWeight β J h σ := by
  let C : ℝ := (β / 2) * ∑ i : V, J i i
  let g : (V → Bool) → ℝ := fun σ ↦
    (∑ i : V, ∑ j : V,
      if i = j then 0 else ((β / 2) * J i j) * isingSpinProd ({i, j} : Finset V) σ) +
    ∑ i : V, (β * h i) * isingSpinProd ({i} : Finset V) σ
  have hweight : ∀ σ : V → Bool,
      isingBoltzmannWeight β J h σ = Real.exp C * Real.exp (g σ) := by
    intro σ; rw [isingBoltzmannWeight_def, isingHamiltonian_def, ← Real.exp_add]; congr 1
    have hsplit :
        (∑ i : V, ∑ j : V, J i j * isingSpin (σ i) * isingSpin (σ j)) =
          (∑ i : V, J i i) +
            ∑ i : V, ∑ j : V,
              if i = j then 0 else J i j * isingSpinProd ({i, j} : Finset V) σ := by
      rw [← Finset.sum_add_distrib]
      refine Finset.sum_congr rfl fun i _ ↦ ?_
      have hrow :
          (∑ j : V, J i j * isingSpin (σ i) * isingSpin (σ j)) =
            (∑ j : V, if i = j then J i j * isingSpin (σ i) * isingSpin (σ j) else 0) +
              ∑ j : V, if i = j then 0 else J i j * isingSpin (σ i) * isingSpin (σ j) := by
        rw [← Finset.sum_add_distrib]; exact Finset.sum_congr rfl fun _ _ ↦ by split_ifs <;> ring
      rw [hrow]; congr 1
      · simp only [Finset.sum_ite_eq, Finset.mem_univ, ↓reduceIte, mul_assoc]
        rw [← sq, isingSpin_sq, mul_one]
      · refine Finset.sum_congr rfl fun j _ ↦ ?_
        split_ifs with hij
        · rfl
        · rw [isingSpinProd_def, Finset.prod_pair hij, mul_assoc]
    have hg_eq : g σ =
        (β / 2) * (∑ i : V, ∑ j : V,
            if i = j then 0 else J i j * isingSpinProd ({i, j} : Finset V) σ) +
          β * ∑ i : V, h i * isingSpin (σ i) := by
      dsimp only [g]; simp_rw [isingSpinProd_singleton]; congr 1
      · rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun _ _ ↦ ?_
        rw [Finset.mul_sum]; exact Finset.sum_congr rfl fun _ _ ↦ by split_ifs <;> ring
      · rw [Finset.mul_sum]; exact Finset.sum_congr rfl fun _ _ ↦ by ring
    rw [hsplit, hg_eq]; dsimp only [C]; ring
  have hg : IsSpinNonneg g :=
    isSpinNonneg_add
      (isSpinNonneg_sum Finset.univ fun i _ ↦ isSpinNonneg_sum Finset.univ fun j _ ↦ by
        by_cases hij : i = j
        · simpa only [hij, ↓reduceIte] using isSpinNonneg_const (V := V) le_rfl
        · simp only [hij, ↓reduceIte]
          exact isSpinNonneg_smul (mul_nonneg (by linarith) (hJ i j hij))
            (isSpinNonneg_isingSpinProd {i, j}))
      (isSpinNonneg_sum Finset.univ fun i _ ↦
        isSpinNonneg_smul (mul_nonneg hβ (hh i)) (isSpinNonneg_isingSpinProd {i}))
  rw [show (∑ σ : V → Bool, isingSpinProd A σ * isingBoltzmannWeight β J h σ) =
      Real.exp C * ∑ σ : V → Bool, isingSpinProd A σ * Real.exp (g σ) by
    rw [Finset.mul_sum]; exact Finset.sum_congr rfl fun σ _ ↦ by rw [hweight σ]; ring]
  exact mul_nonneg (Real.exp_pos C).le
    (sum_mul_exp_nonneg_of_isSpinNonneg (isSpinNonneg_isingSpinProd A) hg)

/-- **First Griffiths inequality**: for $\beta \ge 0$, ferromagnetic $J$, and nonnegative external
field $h \ge 0$, every multi-spin expectation $\langle \sigma_A \rangle_{\beta, J, h}$ is
nonnegative. -/
theorem isingExpect_isingSpinProd_nonneg {V : Type*} [Fintype V]
    {β : ℝ} (hβ : 0 ≤ β) {J : Matrix V V ℝ} (hJ : IsFerromagnetic J)
    {h : V → ℝ} (hh : ∀ x, 0 ≤ h x) (A : Finset V) :
    0 ≤ isingExpect β J h (isingSpinProd A) := by
  classical
  rw [isingExpect_eq_tsum, tsum_fintype]
  refine div_nonneg ?_ (isingPartition_pos β J h).le
  simpa only [mul_comm] using sum_isingSpinProd_mul_isingBoltzmannWeight_nonneg hβ hJ hh A

private lemma isingBoltzmannWeight_mul_spinMul {V : Type*} [Fintype V] (β : ℝ)
    (J₁ J₂ : Matrix V V ℝ) (h₁ h₂ : V → ℝ) (σ u : V → Bool) :
    isingBoltzmannWeight β J₁ h₁ σ *
        isingBoltzmannWeight β J₂ h₂ (fun x ↦ spinMul (σ x) (u x)) =
      isingBoltzmannWeight β
        (Matrix.of fun i j ↦ J₁ i j + J₂ i j * (isingSpin (u i) * isingSpin (u j)))
        (fun i ↦ h₁ i + h₂ i * isingSpin (u i)) σ := by
  simp only [isingBoltzmannWeight_def, isingHamiltonian_def, ← Real.exp_add, Matrix.of_apply,
    isingSpin_spinMul]; congr 1
  have hquad :
      (∑ i : V, ∑ j : V,
          (J₁ i j + J₂ i j * (isingSpin (u i) * isingSpin (u j))) *
            isingSpin (σ i) * isingSpin (σ j)) =
        (∑ i : V, ∑ j : V, J₁ i j * isingSpin (σ i) * isingSpin (σ j)) +
          ∑ i : V, ∑ j : V,
            J₂ i j * (isingSpin (σ i) * isingSpin (u i)) *
              (isingSpin (σ j) * isingSpin (u j)) := by
    simp_rw [← Finset.sum_add_distrib]
    exact Finset.sum_congr rfl fun _ _ ↦ Finset.sum_congr rfl fun _ _ ↦ by ring
  have hlin :
      (∑ i : V, (h₁ i + h₂ i * isingSpin (u i)) * isingSpin (σ i)) =
        (∑ i : V, h₁ i * isingSpin (σ i)) +
          ∑ i : V, h₂ i * (isingSpin (σ i) * isingSpin (u i)) := by
    rw [← Finset.sum_add_distrib]; exact Finset.sum_congr rfl fun _ _ ↦ by ring
  rw [hquad, hlin]; ring

/-- Bilinear product of two Ising expectations as a normalized double Boltzmann sum. -/
private lemma isingExpect_mul_isingExpect_eq_div {V : Type*} [Fintype V] [DecidableEq V]
    (β : ℝ) (J₁ J₂ : Matrix V V ℝ) (h₁ h₂ : V → ℝ) (f g : (V → Bool) → ℝ) :
    isingExpect β J₁ h₁ f * isingExpect β J₂ h₂ g =
      (∑ σ : V → Bool, ∑ τ : V → Bool,
          isingBoltzmannWeight β J₁ h₁ σ * isingBoltzmannWeight β J₂ h₂ τ * (f σ * g τ)) /
        (isingPartition β J₁ h₁ * isingPartition β J₂ h₂) := by
  simp only [isingExpect_eq_tsum, tsum_fintype, div_mul_div_comm]
  congr 1; rw [Finset.sum_mul]; simp_rw [Finset.mul_sum]
  exact Finset.sum_congr rfl fun _ _ ↦ Finset.sum_congr rfl fun _ _ ↦ by ring

private lemma isingExpect_one_eq_one {V : Type*} [Fintype V] (β : ℝ) (J : Matrix V V ℝ)
    (h : V → ℝ) : isingExpect β J h (fun _ ↦ 1) = 1 := by
  rw [isingExpect_eq_tsum]; simp_rw [mul_one]
  rw [← isingPartition_eq_tsum]; exact div_self (isingPartition_pos β J h).ne'

/-- Unified Ginibre duplicate-variable positivity principle. -/
private lemma dup_sum_nonneg_of_factor {V : Type*} [Fintype V] [DecidableEq V]
    {β : ℝ} (hβ : 0 ≤ β) {J₁ J₂ : Matrix V V ℝ} (hJ : ∀ i j, i ≠ j → |J₂ i j| ≤ J₁ i j)
    {h₁ h₂ : V → ℝ} (hh : ∀ x, |h₂ x| ≤ h₁ x)
    (S : Finset V) (c : (V → Bool) → ℝ) (hc : ∀ u, 0 ≤ c u)
    (F : (V → Bool) → (V → Bool) → ℝ)
    (hF : ∀ σ u, F σ (fun x ↦ spinMul (σ x) (u x)) = c u * isingSpinProd S σ) :
    0 ≤ ∑ σ : V → Bool, ∑ τ : V → Bool,
      isingBoltzmannWeight β J₁ h₁ σ * isingBoltzmannWeight β J₂ h₂ τ * F σ τ := by
  have hrew :
      (∑ σ : V → Bool, ∑ τ : V → Bool,
          isingBoltzmannWeight β J₁ h₁ σ * isingBoltzmannWeight β J₂ h₂ τ * F σ τ) =
        ∑ u : V → Bool, c u * ∑ σ : V → Bool, isingSpinProd S σ *
          isingBoltzmannWeight β
            (Matrix.of fun i j ↦ J₁ i j + J₂ i j * (isingSpin (u i) * isingSpin (u j)))
            (fun i ↦ h₁ i + h₂ i * isingSpin (u i)) σ := by
    trans (∑ σ : V → Bool, ∑ u : V → Bool, c u * (isingSpinProd S σ *
        isingBoltzmannWeight β
          (Matrix.of fun i j ↦ J₁ i j + J₂ i j * (isingSpin (u i) * isingSpin (u j)))
          (fun i ↦ h₁ i + h₂ i * isingSpin (u i)) σ))
    · refine Finset.sum_congr rfl fun σ _ ↦ ?_
      rw [← Equiv.sum_comp (spinMulPerm σ)]
      refine Finset.sum_congr rfl fun u _ ↦ ?_
      change isingBoltzmannWeight β J₁ h₁ σ *
          isingBoltzmannWeight β J₂ h₂ (fun x ↦ spinMul (σ x) (u x)) *
          F σ (fun x ↦ spinMul (σ x) (u x)) = _
      rw [isingBoltzmannWeight_mul_spinMul, hF σ u]; ring
    · rw [Finset.sum_comm]; exact Finset.sum_congr rfl fun _ _ ↦ by rw [Finset.mul_sum]
  rw [hrew]
  refine Finset.sum_nonneg fun u _ ↦ mul_nonneg (hc u) ?_
  refine sum_isingSpinProd_mul_isingBoltzmannWeight_nonneg hβ ?_ ?_ S
  · intro i j hij; simp only [Matrix.of_apply]
    have hle := hJ i j hij
    have habs : |J₂ i j * (isingSpin (u i) * isingSpin (u j))| = |J₂ i j| := by
      rw [abs_mul, abs_mul, abs_isingSpin, abs_isingSpin, mul_one, mul_one]
    linarith [neg_abs_le (J₂ i j * (isingSpin (u i) * isingSpin (u j)))]
  · intro x
    have hle := hh x
    have habs : |h₂ x * isingSpin (u x)| = |h₂ x| := by rw [abs_mul, abs_isingSpin, mul_one]
    linarith [neg_abs_le (h₂ x * isingSpin (u x))]

/-- **Second Griffiths inequality**: for $\beta \ge 0$, ferromagnetic $J$, and nonnegative external
field $h \ge 0$, any two multi-spin observables $\sigma_A$ and $\sigma_B$ are nonnegatively
correlated. -/
theorem isingSpinCov_isingSpinProd_nonneg {V : Type*} [Fintype V]
    {β : ℝ} (hβ : 0 ≤ β) {J : Matrix V V ℝ} (hJ : IsFerromagnetic J)
    {h : V → ℝ} (hh : ∀ x, 0 ≤ h x) (A B : Finset V) :
    0 ≤ isingExpect β J h (fun σ ↦ isingSpinProd A σ * isingSpinProd B σ) -
      isingExpect β J h (isingSpinProd A) * isingExpect β J h (isingSpinProd B) := by
  classical
  have h1 := isingExpect_mul_isingExpect_eq_div β J J h h
    (fun σ ↦ isingSpinProd A σ * isingSpinProd B σ) (fun _ ↦ 1)
  have h2 := isingExpect_mul_isingExpect_eq_div β J J h h (isingSpinProd A) (isingSpinProd B)
  rw [isingExpect_one_eq_one, mul_one] at h1
  rw [h1, h2, ← sub_div, ← Finset.sum_sub_distrib]
  simp_rw [← Finset.sum_sub_distrib, mul_one, ← mul_sub]
  refine div_nonneg (dup_sum_nonneg_of_factor hβ
    (fun i j hij ↦ by rw [abs_of_nonneg (hJ i j hij)])
    (fun x ↦ by rw [abs_of_nonneg (hh x)]) (symmDiff A B) (fun u ↦ 1 - isingSpinProd B u)
    (fun u ↦ by have := abs_isingSpinProd B u; linarith [le_abs_self (isingSpinProd B u)]) _
    fun σ u ↦ by rw [isingSpinProd_spinMul, ← isingSpinProd_mul]; ring)
    (mul_pos (isingPartition_pos β J h) (isingPartition_pos β J h)).le

/-- **Griffiths–Kelly–Sherman (GKS) coupling and field monotonicity**: increasing off-diagonal
couplings $0 \le J_1 \le J_2$ and nonnegative external fields $0 \le h_1 \le h_2$ increases every
multi-spin expectation $\langle \sigma_A \rangle_{\beta, J, h}$ for $\beta \ge 0$. -/
theorem isingExpect_isingSpinProd_mono {V : Type*} [Fintype V]
    {β : ℝ} (hβ : 0 ≤ β) {J₁ J₂ : Matrix V V ℝ} (hJ₁ : IsFerromagnetic J₁)
    (hJle : ∀ i j, i ≠ j → J₁ i j ≤ J₂ i j)
    {h₁ h₂ : V → ℝ} (hh₁ : ∀ x, 0 ≤ h₁ x) (hhle : ∀ x, h₁ x ≤ h₂ x) (A : Finset V) :
    isingExpect β J₁ h₁ (isingSpinProd A) ≤ isingExpect β J₂ h₂ (isingSpinProd A) := by
  classical
  have h1 := isingExpect_mul_isingExpect_eq_div β J₂ J₁ h₂ h₁ (isingSpinProd A) (fun _ ↦ 1)
  have h2 := isingExpect_mul_isingExpect_eq_div β J₂ J₁ h₂ h₁ (fun _ ↦ 1) (isingSpinProd A)
  rw [isingExpect_one_eq_one, mul_one] at h1
  rw [isingExpect_one_eq_one, one_mul] at h2
  rw [← sub_nonneg, h1, h2, ← sub_div, ← Finset.sum_sub_distrib]
  simp_rw [← Finset.sum_sub_distrib, mul_one, one_mul, ← mul_sub]
  refine div_nonneg (dup_sum_nonneg_of_factor hβ
    (fun i j hij ↦ by rw [abs_of_nonneg (hJ₁ i j hij)]; exact hJle i j hij)
    (fun x ↦ by rw [abs_of_nonneg (hh₁ x)]; exact hhle x) A (fun u ↦ 1 - isingSpinProd A u)
    (fun u ↦ by have := abs_isingSpinProd A u; linarith [le_abs_self (isingSpinProd A u)]) _
    fun σ u ↦ by rw [isingSpinProd_spinMul]; ring)
    (mul_pos (isingPartition_pos β J₂ h₂) (isingPartition_pos β J₁ h₁)).le

/-- GKS monotonicity specialized to weighted multigraph coupling matrices: increasing nonnegative
edge weights $0 \le J_1 \le J_2$ and nonnegative external fields $0 \le h_1 \le h_2$ increases
every multi-spin expectation $\langle \sigma_A \rangle$. -/
theorem isingExpect_isingSpinProd_edgeCouplingMatrix_mono {V E : Type*} [Fintype V] [Fintype E]
    (ends : E → Sym2 V) {β : ℝ} (hβ : 0 ≤ β)
    {J₁ J₂ : E → ℝ} (hJ₁ : ∀ e, 0 ≤ J₁ e) (hJle : ∀ e, J₁ e ≤ J₂ e)
    {h₁ h₂ : V → ℝ} (hh₁ : ∀ x, 0 ≤ h₁ x) (hhle : ∀ x, h₁ x ≤ h₂ x) (A : Finset V) :
    isingExpect β (edgeCouplingMatrix ends J₁) h₁ (isingSpinProd A) ≤
      isingExpect β (edgeCouplingMatrix ends J₂) h₂ (isingSpinProd A) := by
  classical
  refine isingExpect_isingSpinProd_mono hβ (isFerromagnetic_edgeCouplingMatrix ends hJ₁)
    (fun i j hij ↦ ?_) hh₁ hhle A
  rw [edgeCouplingMatrix_def, edgeCouplingMatrix_def, ite_eq_right hij, ite_eq_right hij]
  exact Finset.sum_le_sum fun e _ ↦ by split_ifs; exacts [hJle e, le_rfl]

end GriffithsInequalities

section LebowitzAndConditioning

/-- **Lebowitz inequality**: for $\beta \ge 0$, ferromagnetic $J$, external fields satisfying
$|h'_x| \le h_x$ for all $x \in V$, and any $A, B \subseteq V$,
$|\langle \sigma_A \rangle_h \langle \sigma_B \rangle_{h'} -
\langle \sigma_A \rangle_{h'} \langle \sigma_B \rangle_h| \le
\langle \sigma_{A \triangle B} \rangle_h - \langle \sigma_{A \triangle B} \rangle_{h'}$. -/
theorem lebowitz_inequality {V : Type*} [Fintype V] [DecidableEq V]
    {β : ℝ} (hβ : 0 ≤ β) {J : Matrix V V ℝ} (hJ : IsFerromagnetic J)
    {h h' : V → ℝ} (hh : ∀ x, |h' x| ≤ h x) (A B : Finset V) :
    |isingExpect β J h (isingSpinProd A) * isingExpect β J h' (isingSpinProd B) -
        isingExpect β J h' (isingSpinProd A) * isingExpect β J h (isingSpinProd B)| ≤
      isingExpect β J h (isingSpinProd (symmDiff A B)) -
        isingExpect β J h' (isingSpinProd (symmDiff A B)) := by
  have hdup : ∀ (s : ℝ), s = 1 ∨ s = -1 →
      0 ≤ (isingExpect β J h (isingSpinProd (symmDiff A B)) -
            isingExpect β J h' (isingSpinProd (symmDiff A B))) +
          s * (isingExpect β J h (isingSpinProd A) * isingExpect β J h' (isingSpinProd B) -
            isingExpect β J h' (isingSpinProd A) * isingExpect β J h (isingSpinProd B)) := by
    intro s hs
    have h1 := isingExpect_mul_isingExpect_eq_div β J J h h'
      (isingSpinProd (symmDiff A B)) (fun _ ↦ 1)
    have h2 := isingExpect_mul_isingExpect_eq_div β J J h h'
      (fun _ ↦ 1) (isingSpinProd (symmDiff A B))
    have h3 := isingExpect_mul_isingExpect_eq_div β J J h h' (isingSpinProd A) (isingSpinProd B)
    have h4 := isingExpect_mul_isingExpect_eq_div β J J h h' (isingSpinProd B) (isingSpinProd A)
    rw [isingExpect_one_eq_one, mul_one] at h1
    rw [isingExpect_one_eq_one, one_mul] at h2
    rw [h1, h2, h3, mul_comm (isingExpect β J h' (isingSpinProd A)), h4,
      ← sub_div, ← sub_div, mul_div_assoc', ← add_div]
    have hnum_eq :
        ((∑ σ : V → Bool, ∑ τ : V → Bool, isingBoltzmannWeight β J h σ *
              isingBoltzmannWeight β J h' τ * (isingSpinProd (symmDiff A B) σ * 1)) -
            ∑ σ : V → Bool, ∑ τ : V → Bool, isingBoltzmannWeight β J h σ *
              isingBoltzmannWeight β J h' τ * (1 * isingSpinProd (symmDiff A B) τ)) +
          s * ((∑ σ : V → Bool, ∑ τ : V → Bool, isingBoltzmannWeight β J h σ *
                isingBoltzmannWeight β J h' τ * (isingSpinProd A σ * isingSpinProd B τ)) -
              ∑ σ : V → Bool, ∑ τ : V → Bool, isingBoltzmannWeight β J h σ *
                isingBoltzmannWeight β J h' τ * (isingSpinProd B σ * isingSpinProd A τ)) =
          ∑ σ : V → Bool, ∑ τ : V → Bool,
            isingBoltzmannWeight β J h σ * isingBoltzmannWeight β J h' τ *
              ((isingSpinProd (symmDiff A B) σ - isingSpinProd (symmDiff A B) τ) +
                s * (isingSpinProd A σ * isingSpinProd B τ -
                  isingSpinProd B σ * isingSpinProd A τ)) := by
      simp_rw [← Finset.sum_sub_distrib, Finset.mul_sum, ← Finset.sum_add_distrib]
      exact Finset.sum_congr rfl fun _ _ ↦ Finset.sum_congr rfl fun _ _ ↦ by ring
    rw [hnum_eq]
    refine div_nonneg (dup_sum_nonneg_of_factor hβ
      (fun i j hij ↦ by rw [abs_of_nonneg (hJ i j hij)]) hh (symmDiff A B)
      (fun u ↦ (1 - s * isingSpinProd A u) * (1 + s * isingSpinProd B u))
      (fun u ↦ mul_nonneg
        (by have habs : |s * isingSpinProd A u| = 1 := by
              rw [abs_mul, abs_isingSpinProd, mul_one]; rcases hs with rfl | rfl <;> norm_num
            linarith [le_abs_self (s * isingSpinProd A u)])
        (by have habs : |s * isingSpinProd B u| = 1 := by
              rw [abs_mul, abs_isingSpinProd, mul_one]; rcases hs with rfl | rfl <;> norm_num
            linarith [neg_abs_le (s * isingSpinProd B u)])) _
      fun σ u ↦ by
        have hs2 : s ^ 2 = 1 := by rcases hs with rfl | rfl <;> norm_num
        rw [isingSpinProd_spinMul, isingSpinProd_spinMul, isingSpinProd_spinMul,
          ← isingSpinProd_mul A B σ, ← isingSpinProd_mul A B u]
        linear_combination isingSpinProd A σ * isingSpinProd B σ *
          isingSpinProd A u * isingSpinProd B u * hs2)
      (mul_pos (isingPartition_pos β J h) (isingPartition_pos β J h')).le
  rw [abs_le]
  exact ⟨by linarith [hdup 1 (Or.inl rfl)], by linarith [hdup (-1) (Or.inr rfl)]⟩

/-- Conditional Ising partition function $Z_V(\beta, J, h \mid \sigma_x = \mathrm{val}) =
\sum_{\sigma : \sigma_x = \mathrm{val}} w_{\beta, J, h}(\sigma)$. -/
noncomputable def isingCondPartition {V : Type*} [Fintype V] (β : ℝ) (J : Matrix V V ℝ)
    (h : V → ℝ) (x : V) (val : Bool) : ℝ :=
  @Finset.sum (V → Bool) ℝ _ (@Finset.univ (V → Bool) (Fintype.ofFinite (V → Bool)))
    (fun σ ↦ if σ x = val then isingBoltzmannWeight β J h σ else 0)

/-- Definitional unfolding of `isingCondPartition`. -/
theorem isingCondPartition_def {V : Type*} [Fintype V] (β : ℝ) (J : Matrix V V ℝ)
    (h : V → ℝ) (x : V) (val : Bool) :
    isingCondPartition β J h x val =
      @Finset.sum (V → Bool) ℝ _ (@Finset.univ (V → Bool) (Fintype.ofFinite (V → Bool)))
        (fun σ ↦ if σ x = val then isingBoltzmannWeight β J h σ else 0) := rfl

/-- The conditional Ising partition function is strictly positive for all parameters. -/
theorem isingCondPartition_pos {V : Type*} [Fintype V] (β : ℝ) (J : Matrix V V ℝ)
    (h : V → ℝ) (x : V) (val : Bool) :
    0 < isingCondPartition β J h x val := by
  let _ : Fintype (V → Bool) := Fintype.ofFinite (V → Bool)
  rw [isingCondPartition_def]
  refine Finset.sum_pos' (fun σ _ ↦ by split_ifs; exacts [(isingBoltzmannWeight_pos β J h σ).le,
    le_rfl]) ⟨fun _ ↦ val, Finset.mem_univ _, by simp [isingBoltzmannWeight_pos]⟩

/-- Conditional Ising Gibbs expectation
$\langle f \rangle_{\beta, J, h \mid \sigma_x = \mathrm{val}}$ given that the spin at site $x$
takes value `val`. -/
noncomputable def isingCondExpect {V : Type*} [Fintype V] (β : ℝ) (J : Matrix V V ℝ)
    (h : V → ℝ) (x : V) (val : Bool) (f : (V → Bool) → ℝ) : ℝ :=
  (@Finset.sum (V → Bool) ℝ _ (@Finset.univ (V → Bool) (Fintype.ofFinite (V → Bool)))
    (fun σ ↦ if σ x = val then isingBoltzmannWeight β J h σ * f σ else 0)) /
    isingCondPartition β J h x val

/-- Definitional unfolding of `isingCondExpect`. -/
theorem isingCondExpect_def {V : Type*} [Fintype V] (β : ℝ) (J : Matrix V V ℝ)
    (h : V → ℝ) (x : V) (val : Bool) (f : (V → Bool) → ℝ) :
    isingCondExpect β J h x val f =
      (@Finset.sum (V → Bool) ℝ _ (@Finset.univ (V → Bool) (Fintype.ofFinite (V → Bool)))
        (fun σ ↦ if σ x = val then isingBoltzmannWeight β J h σ * f σ else 0)) /
        isingCondPartition β J h x val := rfl

/-- Algebraic ratio formula for the expectation conditioned on $\sigma_x = \mathrm{true}$:
$\langle f \rangle_{\beta, J, h \mid \sigma_x = \mathrm{true}} =
(\langle f \rangle_{\beta, J, h} + \langle f \sigma_x \rangle_{\beta, J, h}) /
(1 + \langle \sigma_x \rangle_{\beta, J, h})$. -/
theorem isingCondExpect_true_eq_div {V : Type*} [Fintype V] (β : ℝ) (J : Matrix V V ℝ)
    (h : V → ℝ) (x : V) (f : (V → Bool) → ℝ) :
    isingCondExpect β J h x true f =
      (isingExpect β J h f + isingExpect β J h (fun σ ↦ f σ * isingSpin (σ x))) /
        (1 + isingExpect β J h (isingSpinProd {x})) := by
  let _ : Fintype (V → Bool) := Fintype.ofFinite (V → Bool)
  have hZpos : 0 < isingPartition β J h := isingPartition_pos β J h
  have hZcondpos : 0 < isingCondPartition β J h x true := isingCondPartition_pos β J h x true
  have hnum :
      (∑ σ : V → Bool, if σ x = true then isingBoltzmannWeight β J h σ * f σ else 0) =
        (1 / 2 : ℝ) *
          ((∑ σ : V → Bool, isingBoltzmannWeight β J h σ * f σ) +
            ∑ σ : V → Bool, isingBoltzmannWeight β J h σ * (f σ * isingSpin (σ x))) := by
    rw [← Finset.sum_add_distrib, Finset.mul_sum]
    refine Finset.sum_congr rfl fun σ _ ↦ ?_
    cases hσ : σ x
    · simp
    · simp; ring
  have hden :
      isingCondPartition β J h x true =
        (1 / 2 : ℝ) *
          (isingPartition β J h +
            ∑ σ : V → Bool, isingBoltzmannWeight β J h σ * isingSpinProd {x} σ) := by
    rw [isingCondPartition_def, isingPartition_def, ← Finset.sum_add_distrib, Finset.mul_sum]
    refine Finset.sum_congr rfl fun σ _ ↦ ?_
    cases hσ : σ x
    · simp [isingSpinProd_singleton, hσ]
    · simp [isingSpinProd_singleton, hσ]; ring
  have hsum_ne :
      isingPartition β J h +
        ∑ σ : V → Bool, isingBoltzmannWeight β J h σ * isingSpinProd {x} σ ≠ 0 := by linarith
  rw [isingCondExpect_def, hnum, hden, isingExpect_eq_sum, isingExpect_eq_sum, isingExpect_eq_sum]
  field_simp [hZpos.ne', hsum_ne]

/-- **Pinning-field limit**: for $\beta > 0$, sending the local external field at site $x$ to
$+\infty$ converges to the conditional Ising expectation given $\sigma_x = \mathrm{true}$. -/
theorem tendsto_isingExpect_update_field_atTop {V : Type*} [Fintype V] [DecidableEq V]
    {β : ℝ} (hβ : 0 < β) (J : Matrix V V ℝ) (h : V → ℝ) (x : V) (f : (V → Bool) → ℝ) :
    Tendsto (fun t : ℝ ↦ isingExpect β J (Function.update h x (h x + t)) f)
      atTop (nhds (isingCondExpect β J h x true f)) := by
  let _ : Fintype (V → Bool) := Fintype.ofFinite (V → Bool)
  have hweight : ∀ (t : ℝ) (σ : V → Bool),
      isingBoltzmannWeight β J (Function.update h x (h x + t)) σ =
        isingBoltzmannWeight β J h σ * Real.exp (β * t * isingSpin (σ x)) := fun t σ ↦ by
    rw [isingBoltzmannWeight_def, isingBoltzmannWeight_def, ← Real.exp_add,
      isingHamiltonian_def, isingHamiltonian_def]; congr 1
    have hfield :
        (∑ y : V, Function.update h x (h x + t) y * isingSpin (σ y)) =
          (∑ y : V, h y * isingSpin (σ y)) + t * isingSpin (σ x) := by
      rw [← Finset.add_sum_erase _ _ (Finset.mem_univ x),
        ← Finset.add_sum_erase _ _ (Finset.mem_univ x)]
      have hrest :
          (∑ y ∈ Finset.univ.erase x, Function.update h x (h x + t) y * isingSpin (σ y)) =
            ∑ y ∈ Finset.univ.erase x, h y * isingSpin (σ y) :=
        Finset.sum_congr rfl fun y hy ↦ by
          rw [Function.update_of_ne (Finset.mem_erase.mp hy).1]
      rw [hrest, Function.update_self]; ring
    rw [hfield]; ring
  let N_t : ℝ := ∑ σ : V → Bool, if σ x = true then isingBoltzmannWeight β J h σ * f σ else 0
  let N_f : ℝ := ∑ σ : V → Bool, if σ x = false then isingBoltzmannWeight β J h σ * f σ else 0
  let D_t : ℝ := ∑ σ : V → Bool, if σ x = true then isingBoltzmannWeight β J h σ else 0
  let D_f : ℝ := ∑ σ : V → Bool, if σ x = false then isingBoltzmannWeight β J h σ else 0
  have hsplit : ∀ (t : ℝ) (g : (V → Bool) → ℝ),
      (∑ σ : V → Bool, isingBoltzmannWeight β J (Function.update h x (h x + t)) σ * g σ) =
        Real.exp (β * t) *
          ((∑ σ : V → Bool, if σ x = true then isingBoltzmannWeight β J h σ * g σ else 0) +
            Real.exp (-2 * β * t) *
              ∑ σ : V → Bool, if σ x = false then isingBoltzmannWeight β J h σ * g σ else 0) := by
    intro t g
    rw [mul_add, Finset.mul_sum, ← mul_assoc, Finset.mul_sum, ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun σ _ ↦ ?_; rw [hweight t σ]
    cases hσ : σ x
    · simp only [Bool.false_eq_true, ↓reduceIte, isingSpin_false, mul_neg, mul_one, ← Real.exp_add]
      have hexp : Real.exp (β * t + -2 * β * t) = Real.exp (-(β * t)) := by congr 1; ring
      rw [hexp]; ring
    · simp only [↓reduceIte, Bool.true_eq_false, mul_zero, add_zero, isingSpin_true, mul_one]; ring
  have hratio : ∀ t : ℝ,
      isingExpect β J (Function.update h x (h x + t)) f =
        (N_t + Real.exp (-2 * β * t) * N_f) / (D_t + Real.exp (-2 * β * t) * D_f) := fun t ↦ by
    rw [isingExpect_eq_sum, isingPartition_def]
    have hnum := hsplit t f; have hden := hsplit t (fun _ ↦ 1); simp only [mul_one] at hden
    rw [hnum, hden, mul_div_mul_left _ _ (Real.exp_pos (β * t)).ne']
  simp_rw [hratio]
  have hexp_zero : Tendsto (fun t : ℝ ↦ Real.exp (-2 * β * t)) atTop (nhds 0) :=
    Real.tendsto_exp_atBot.comp (Tendsto.const_mul_atTop_of_neg (by linarith) tendsto_id)
  have htnum : Tendsto (fun t : ℝ ↦ N_t + Real.exp (-2 * β * t) * N_f) atTop (nhds N_t) := by
    simpa only [zero_mul, add_zero] using
      tendsto_const_nhds.add (hexp_zero.mul tendsto_const_nhds)
  have htden : Tendsto (fun t : ℝ ↦ D_t + Real.exp (-2 * β * t) * D_f) atTop (nhds D_t) := by
    simpa only [zero_mul, add_zero] using
      tendsto_const_nhds.add (hexp_zero.mul tendsto_const_nhds)
  exact htnum.div htden (isingCondPartition_pos β J h x true).ne'

/-- **Conditional Lebowitz inequality**: conditioning a ferromagnetic Ising model with $\beta \ge 0$
and $h \ge 0$ on $\sigma_x = \mathrm{true}$ satisfies the Lebowitz inequality relative to the
unconditioned measure. -/
theorem lebowitz_inequality_cond_spin_true {V : Type*} [Fintype V] [DecidableEq V]
    {β : ℝ} (hβ : 0 ≤ β) {J : Matrix V V ℝ} (hJ : IsFerromagnetic J)
    {h : V → ℝ} (hh : ∀ y, 0 ≤ h y) (x : V) (A B : Finset V) :
    |isingCondExpect β J h x true (isingSpinProd A) * isingExpect β J h (isingSpinProd B) -
        isingExpect β J h (isingSpinProd A) * isingCondExpect β J h x true (isingSpinProd B)| ≤
      isingCondExpect β J h x true (isingSpinProd (symmDiff A B)) -
        isingExpect β J h (isingSpinProd (symmDiff A B)) := by
  have hpos : ∀ {β' : ℝ} (hβ' : 0 < β') {J' : Matrix V V ℝ} (_ : IsFerromagnetic J')
      {h' : V → ℝ} (_ : ∀ y, 0 ≤ h' y),
      |isingCondExpect β' J' h' x true (isingSpinProd A) * isingExpect β' J' h' (isingSpinProd B) -
          isingExpect β' J' h' (isingSpinProd A) *
            isingCondExpect β' J' h' x true (isingSpinProd B)| ≤
        isingCondExpect β' J' h' x true (isingSpinProd (symmDiff A B)) -
          isingExpect β' J' h' (isingSpinProd (symmDiff A B)) := by
    intro β' hβ' J' hJ' h' hh'
    have hstep : ∀ t : ℝ, 0 ≤ t →
        |isingExpect β' J' (Function.update h' x (h' x + t)) (isingSpinProd A) *
              isingExpect β' J' h' (isingSpinProd B) -
            isingExpect β' J' h' (isingSpinProd A) *
              isingExpect β' J' (Function.update h' x (h' x + t)) (isingSpinProd B)| ≤
          isingExpect β' J' (Function.update h' x (h' x + t)) (isingSpinProd (symmDiff A B)) -
            isingExpect β' J' h' (isingSpinProd (symmDiff A B)) := fun t ht ↦
      lebowitz_inequality hβ'.le hJ' (fun y ↦ by
        by_cases hy : y = x
        · subst hy; rw [Function.update_self, abs_of_nonneg (hh' y)]; linarith
        · rw [Function.update_of_ne hy, abs_of_nonneg (hh' y)]) A B
    have htA := tendsto_isingExpect_update_field_atTop hβ' J' h' x (isingSpinProd A)
    have htB := tendsto_isingExpect_update_field_atTop hβ' J' h' x (isingSpinProd B)
    have htAB :=
      tendsto_isingExpect_update_field_atTop hβ' J' h' x (isingSpinProd (symmDiff A B))
    exact le_of_tendsto_of_tendsto
      (((htA.mul_const (isingExpect β' J' h' (isingSpinProd B))).sub
        (htB.const_mul (isingExpect β' J' h' (isingSpinProd A)))).abs)
      (htAB.sub (tendsto_const_nhds (x := isingExpect β' J' h' (isingSpinProd (symmDiff A B)))))
      (eventually_atTop.mpr ⟨0, hstep⟩)
  rcases hβ.eq_or_lt with rfl | hβpos
  · have hw : isingBoltzmannWeight 0 J h = isingBoltzmannWeight 1 (0 : Matrix V V ℝ) 0 := by
      ext σ; simp [isingBoltzmannWeight_def, isingHamiltonian_def]
    have hE : ∀ f, isingExpect 0 J h f = isingExpect 1 (0 : Matrix V V ℝ) 0 f := fun f ↦ by
      simp only [isingExpect_eq_sum, isingPartition_def, hw]
    have hC : ∀ f, isingCondExpect 0 J h x true f =
        isingCondExpect 1 (0 : Matrix V V ℝ) 0 x true f := fun f ↦ by
      simp only [isingCondExpect_def, isingCondPartition_def, hw]
    simp only [hE, hC]
    exact hpos zero_lt_one (fun _ _ _ ↦ le_rfl) (fun _ ↦ le_rfl)
  · exact hpos hβpos hJ hh

/-- **Three-spin Lebowitz inequality**: algebraic consequence of
`lebowitz_inequality_cond_spin_true` clearing the denominator
$1 + \langle \sigma_x \rangle_{\beta, J, h} > 0$. -/
theorem lebowitz_inequality_three_spin {V : Type*} [Fintype V] [DecidableEq V]
    {β : ℝ} (hβ : 0 ≤ β) {J : Matrix V V ℝ} (hJ : IsFerromagnetic J)
    {h : V → ℝ} (hh : ∀ y, 0 ≤ h y) (x : V) (A B : Finset V) :
    |isingExpect β J h (isingSpinProd (symmDiff A {x})) * isingExpect β J h (isingSpinProd B) -
        isingExpect β J h (isingSpinProd (symmDiff B {x})) *
          isingExpect β J h (isingSpinProd A)| ≤
      isingExpect β J h (isingSpinProd (symmDiff (symmDiff A B) {x})) -
        isingExpect β J h (isingSpinProd (symmDiff A B)) *
          isingExpect β J h (isingSpinProd {x}) := by
  have hcpos : 0 < 1 + isingExpect β J h (isingSpinProd {x}) := by
    linarith [isingExpect_isingSpinProd_nonneg hβ hJ hh ({x} : Finset V)]
  have hmul := mul_le_mul_of_nonneg_left
    (lebowitz_inequality_cond_spin_true hβ hJ hh x A B) hcpos.le
  rw [← abs_of_pos hcpos, ← abs_mul] at hmul
  have hcond_spin : ∀ S : Finset V,
      (1 + isingExpect β J h (isingSpinProd {x})) *
          isingCondExpect β J h x true (isingSpinProd S) =
        isingExpect β J h (isingSpinProd S) +
          isingExpect β J h (isingSpinProd (symmDiff S {x})) := fun S ↦ by
    rw [isingCondExpect_true_eq_div]
    have hprod : (fun σ : V → Bool ↦ isingSpinProd S σ * isingSpin (σ x)) =
        isingSpinProd (symmDiff S {x}) := by
      ext σ; rw [← isingSpinProd_singleton x σ, isingSpinProd_mul]
    rw [hprod, mul_div_cancel₀ _ hcpos.ne']
  have hL :
      (1 + isingExpect β J h (isingSpinProd {x})) *
          (isingCondExpect β J h x true (isingSpinProd A) * isingExpect β J h (isingSpinProd B) -
            isingExpect β J h (isingSpinProd A) *
              isingCondExpect β J h x true (isingSpinProd B)) =
        isingExpect β J h (isingSpinProd (symmDiff A {x})) * isingExpect β J h (isingSpinProd B) -
          isingExpect β J h (isingSpinProd (symmDiff B {x})) *
            isingExpect β J h (isingSpinProd A) := by
    linear_combination isingExpect β J h (isingSpinProd B) * hcond_spin A -
      isingExpect β J h (isingSpinProd A) * hcond_spin B
  have hR :
      |1 + isingExpect β J h (isingSpinProd {x})| *
          (isingCondExpect β J h x true (isingSpinProd (symmDiff A B)) -
            isingExpect β J h (isingSpinProd (symmDiff A B))) =
        isingExpect β J h (isingSpinProd (symmDiff (symmDiff A B) {x})) -
          isingExpect β J h (isingSpinProd (symmDiff A B)) *
            isingExpect β J h (isingSpinProd {x}) := by
    rw [abs_of_pos hcpos]; linear_combination hcond_spin (symmDiff A B)
  rw [hL, hR] at hmul; exact hmul

end LebowitzAndConditioning

section Witnesses

private lemma isingExpect_fin2_pair_eq (c : ℝ) :
    isingExpect 1 (Matrix.of fun i j : Fin 2 ↦ if i = j then 0 else c) 0
        (isingSpinProd ({0, 1} : Finset (Fin 2))) =
      (Real.exp c - Real.exp (-c)) / (Real.exp c + Real.exp (-c)) := by
  let J : Matrix (Fin 2) (Fin 2) ℝ := Matrix.of fun i j ↦ if i = j then 0 else c
  rw [isingExpect_eq_tsum, isingPartition_eq_tsum, tsum_fintype, tsum_fintype]
  have hW : ∀ σ : Fin 2 → Bool,
      isingBoltzmannWeight 1 J 0 σ = Real.exp (c * (isingSpin (σ 0) * isingSpin (σ 1))) := by
    intro σ; rw [isingBoltzmannWeight_def, isingHamiltonian_def]; congr 1
    simp only [J, Fin.sum_univ_two, Matrix.of_apply, ↓reduceIte, zero_mul, Pi.zero_apply,
      add_zero, sub_zero]
    have h01 : (0 : Fin 2) ≠ 1 := by decide
    have h10 : (1 : Fin 2) ≠ 0 := by decide
    simp only [h01, h10, ↓reduceIte]; ring
  have hP : ∀ σ : Fin 2 → Bool,
      isingSpinProd ({0, 1} : Finset (Fin 2)) σ = isingSpin (σ 0) * isingSpin (σ 1) := fun σ ↦ by
    rw [isingSpinProd_def, Finset.prod_pair (by decide)]
  rw [Finset.sum_congr rfl fun σ _ ↦ by rw [hW σ, hP σ], Finset.sum_congr rfl fun σ _ ↦ hW σ]
  have hsum_eq : ∀ g : Bool → Bool → ℝ,
      (∑ σ : Fin 2 → Bool, g (σ 0) (σ 1)) =
        g true true + g true false + g false true + g false false := fun g ↦ by
    let e : (Fin 2 → Bool) ≃ Bool × Bool :=
      ⟨fun σ ↦ (σ 0, σ 1), fun p i ↦ if i = 0 then p.1 else p.2,
        fun σ ↦ by ext i; fin_cases i <;> rfl, fun _ ↦ rfl⟩
    rw [← Equiv.sum_comp e.symm]; simp [e, Fintype.sum_prod_type, add_assoc]
  rw [hsum_eq (fun a b ↦ Real.exp (c * (isingSpin a * isingSpin b)) *
        (isingSpin a * isingSpin b)),
    hsum_eq (fun a b ↦ Real.exp (c * (isingSpin a * isingSpin b)))]
  simp only [isingSpin_true, isingSpin_false, mul_one, mul_neg, neg_neg]
  field_simp [(add_pos (Real.exp_pos c) (Real.exp_pos (-c))).ne']; ring

private lemma isingSpinCov_fin2_pair_eq (c : ℝ) :
    isingSpinCov 1 (Matrix.of fun i j : Fin 2 ↦ if i = j then 0 else c) 0 {0} {1} =
      (Real.exp c - Real.exp (-c)) / (Real.exp c + Real.exp (-c)) := by
  let J : Matrix (Fin 2) (Fin 2) ℝ := Matrix.of fun i j ↦ if i = j then 0 else c
  rw [isingSpinCov_def]
  have hodd0 := isingExpect_isingSpinProd_zero_eq_zero_of_odd 1 J (A := ({0} : Finset (Fin 2)))
    (by simp)
  have hprod : (fun σ : Fin 2 → Bool ↦
      isingSpinProd ({0} : Finset (Fin 2)) σ * isingSpinProd ({1} : Finset (Fin 2)) σ) =
      isingSpinProd ({0, 1} : Finset (Fin 2)) := by
    ext σ; rw [isingSpinProd_mul]; congr 1
  rw [hprod, hodd0, zero_mul, sub_zero, isingExpect_fin2_pair_eq c]

/-- Nontrivial `Fin 2` witness establishing strict positivity in both Griffiths I and Griffiths II
for a ferromagnetic Ising model. -/
theorem exists_nontrivial_griffiths_strict_pos :
    ∃ (V : Type) (_ : Fintype V) (_ : DecidableEq V) (_ : Nontrivial V)
      (β : ℝ) (J : Matrix V V ℝ) (h : V → ℝ) (A B : Finset V),
      0 < β ∧ IsFerromagnetic J ∧ (∀ x, 0 ≤ h x) ∧
        0 < isingExpect β J h (isingSpinProd (symmDiff A B)) ∧
        0 < isingSpinCov β J h A B := by
  let J : Matrix (Fin 2) (Fin 2) ℝ := Matrix.of fun i j ↦ if i = j then 0 else 1
  have hpos : 0 < (Real.exp 1 - Real.exp (-1)) / (Real.exp 1 + Real.exp (-1)) :=
    div_pos (sub_pos.mpr (Real.exp_lt_exp.mpr (by norm_num)))
      (add_pos (Real.exp_pos 1) (Real.exp_pos (-1)))
  have hsymm : symmDiff ({0} : Finset (Fin 2)) {1} = {0, 1} := by decide
  refine ⟨Fin 2, inferInstance, inferInstance, inferInstance, 1, J, 0, {0}, {1},
    zero_lt_one, fun i j hij ↦ by simp [J, hij], fun _ ↦ le_rfl, ?_, ?_⟩
  · rwa [hsymm, isingExpect_fin2_pair_eq 1]
  · rwa [isingSpinCov_fin2_pair_eq 1]

/-- Nontrivial `Fin 2` sharpness witness showing that both Griffiths I and Griffiths II fail when
the ferromagnetic hypothesis $J_{0,1} \ge 0$ is violated ($J_{0,1} = -1 < 0$). -/
theorem exists_nontrivial_griffiths_neg_of_not_isFerromagnetic :
    ∃ (V : Type) (_ : Fintype V) (_ : DecidableEq V) (_ : Nontrivial V)
      (β : ℝ) (J : Matrix V V ℝ) (h : V → ℝ) (A B : Finset V),
      0 < β ∧ ¬ IsFerromagnetic J ∧ (∀ x, 0 ≤ h x) ∧
        isingExpect β J h (isingSpinProd (symmDiff A B)) < 0 ∧
        isingSpinCov β J h A B < 0 := by
  let J : Matrix (Fin 2) (Fin 2) ℝ := Matrix.of fun i j ↦ if i = j then 0 else -1
  have hneg : (Real.exp (-1) - Real.exp (- -1)) / (Real.exp (-1) + Real.exp (- -1)) < 0 := by
    rw [neg_neg]
    exact div_neg_of_neg_of_pos (sub_neg.mpr (Real.exp_lt_exp.mpr (by norm_num)))
      (add_pos (Real.exp_pos (-1)) (Real.exp_pos 1))
  have hsymm : symmDiff ({0} : Finset (Fin 2)) {1} = {0, 1} := by decide
  refine ⟨Fin 2, inferInstance, inferInstance, inferInstance, 1, J, 0, {0}, {1},
    zero_lt_one, ?_, fun _ ↦ le_rfl, ?_, ?_⟩
  · intro hJ; have h01 := hJ 0 1 (by decide); simp [J] at h01; norm_num at h01
  · rwa [hsymm, isingExpect_fin2_pair_eq (-1)]
  · rwa [isingSpinCov_fin2_pair_eq (-1)]

end Witnesses

end ProbabilityTheory
