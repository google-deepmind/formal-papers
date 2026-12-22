module

public import PaperLib.Analysis.Spectral.JacobiOperator.Transfer
public import PaperLib.Analysis.Spectral.JacobiPurity

import PaperLib.Analysis.Spectral.JacobiOperator.Cyclicity
import PaperLib.Analysis.Spectral.LebesgueDecomposition.Decomposition
import TauCeti.Analysis.InnerProductSpace.ContinuousFunctionalCalculus

/-!
# Periodic Floquet Discriminants, Eigenvalue Absence, and Monodromy

Foundational Floquet–Bloch theory for $p$-periodic ($1 \le p$) whole-line discrete Schrödinger
operators $H_V = \text{`JacobiOperator.discreteSchrodinger`} \; V$ on
$\ell^2(\mathbb{Z}; \mathbb{C})$:

- Period-$p$ bounded real potentials (`IsPeriodicPotential`), lattice translations
  (`translatePotential`), unitary shift covariance, and period-$p$ bilateral shift commutation.
- Absence of eigenvalues (`ker_discreteSchrodinger_sub_eq_bot_of_periodic`), atomless scalar
  spectral measures, and vanishing pure-point subspace
  (`purePointSubspace_schrodingerSpectralPVM_eq_bot_of_periodic`).
- Monic degree-$p$ Floquet discriminant polynomial (`floquetDiscriminant`), shift invariance of
  the discriminant, finiteness of the band edges $\{E \in \mathbb{R} : \Delta_p(E)^2 - 4 = 0\}$,
  and zero spectral measure of band edges.
- Two-sided $\mathrm{SL}(2, \mathbb{C})$ Floquet–Bloch cocycle (`transferZSL`) and existence and
  uniqueness of the contracting Floquet eigenvalue off the real axis
  (`exists_contracting_floquet_eigenvalue`).

## Main declarations

- `JacobiOperator.IsPeriodicPotential`, `JacobiOperator.translatePotential`,
  `JacobiOperator.commute_bilateralShift_zpow_discreteSchrodinger`
- `JacobiOperator.ker_discreteSchrodinger_sub_eq_bot_of_periodic`,
  `JacobiOperator.schrodingerScalarMeasure_singleton_eq_zero_of_periodic`,
  `JacobiOperator.purePointSubspace_schrodingerSpectralPVM_eq_bot_of_periodic`
- `JacobiOperator.transferStepPoly`, `JacobiOperator.transferProdPoly`,
  `JacobiOperator.floquetDiscriminant`, `JacobiOperator.floquetDiscriminant_translatePotential_one`,
  `JacobiOperator.natDegree_floquetDiscriminant`, `JacobiOperator.monic_floquetDiscriminant`,
  `JacobiOperator.finite_floquetDiscriminant_sq_sub_four_eq_zero`
- `JacobiOperator.exists_contracting_floquet_eigenvalue`,
  `JacobiOperator.inner_single_zero_resolvent_discreteSchrodinger_of_periodic`

## References

* Moacir Aloisio, Silas L. Carvalho, César R. de Oliveira, Genilson Santana, *Slow dynamics for
  self-adjoint semigroups and unitary evolution groups*, arXiv:2105.07534 (2021) (source
  licensed under CC BY 4.0).
-/

@[expose] public section

noncomputable section

open Complex Filter MeasureTheory Polynomial Set Topology
open scoped ENNReal InnerProductSpace

namespace JacobiOperator

open PaperLib.JacobiOperator

local notation "SL2ℂ" => Matrix.SpecialLinearGroup (Fin 2) ℂ
local notation "Mat2ℂ" => Matrix (Fin 2) (Fin 2) ℂ
local notation "ℓ²ℤ" => lp (fun _ : ℤ ↦ ℂ) 2
local notation "ℓ∞ℤ" => lp (fun _ : ℤ ↦ ℝ) ⊤

/-- Instance recording that every diagonal scalar spectral measure `schrodingerScalarMeasure V ψ`
is a finite Borel measure on $\mathbb{R}$. -/
instance instIsFiniteMeasureSchrodingerScalarMeasure (V : ℓ∞ℤ) (ψ : ℓ²ℤ) :
    IsFiniteMeasure (schrodingerScalarMeasure V ψ) := by
  rw [schrodingerScalarMeasure_def]; infer_instance

/-! ### 1. Periodic Potentials, Lattice Translations, and Shift Commutation -/

/-- A bounded real potential $V \in \ell^\infty(\mathbb{Z}; \mathbb{R})$ is $p$-periodic if
$1 \le p$ and $V(n + p) = V(n)$ for all $n \in \mathbb{Z}$. -/
def IsPeriodicPotential (p : ℕ) (V : ℓ∞ℤ) : Prop :=
  1 ≤ p ∧ ∀ n : ℤ, V (n + (p : ℤ)) = V n

lemma isPeriodicPotential_def (p : ℕ) (V : ℓ∞ℤ) :
    IsPeriodicPotential p V = (1 ≤ p ∧ ∀ n : ℤ, V (n + (p : ℤ)) = V n) := rfl

@[simp, grind =]
lemma isPeriodicPotential_iff {p : ℕ} {V : ℓ∞ℤ} :
    IsPeriodicPotential p V ↔ 1 ≤ p ∧ ∀ n : ℤ, V (n + (p : ℤ)) = V n := Iff.rfl

lemma IsPeriodicPotential.one_le {p : ℕ} {V : ℓ∞ℤ} (hV : IsPeriodicPotential p V) : 1 ≤ p := hV.1

lemma IsPeriodicPotential.pos {p : ℕ} {V : ℓ∞ℤ} (hV : IsPeriodicPotential p V) : 0 < p := hV.1

lemma IsPeriodicPotential.add_period {p : ℕ} {V : ℓ∞ℤ} (hV : IsPeriodicPotential p V)
    (n : ℤ) : V (n + (p : ℤ)) = V n := hV.2 n

lemma IsPeriodicPotential.add_int_mul {p : ℕ} {V : ℓ∞ℤ} (hV : IsPeriodicPotential p V)
    (n m : ℤ) : V (n + m * (p : ℤ)) = V n := by
  induction m using Int.induction_on with
  | zero => simp
  | succ k ih =>
    rw [show n + ((k : ℤ) + 1) * (p : ℤ) = (n + (k : ℤ) * (p : ℤ)) + (p : ℤ) by ring,
      hV.add_period, ih]
  | pred k ih =>
    have hstep := hV.add_period (n + (-(k : ℤ) - 1) * (p : ℤ))
    rw [show (n + (-(k : ℤ) - 1) * (p : ℤ)) + (p : ℤ) = n + (-(k : ℤ)) * (p : ℤ) by ring,
      ih] at hstep
    exact hstep.symm

/-- Lattice translation of a bounded real potential $V \in \ell^\infty(\mathbb{Z}; \mathbb{R})$ by
$k \in \mathbb{Z}$, acting coordinatewise by $(\tau_k V)(n) = V(n + k)$. -/
def translatePotential (k : ℤ) (V : ℓ∞ℤ) : ℓ∞ℤ :=
  ⟨fun n ↦ V (n + k), memℓp_infty ⟨‖V‖, by
    rintro _ ⟨n, rfl⟩; exact lp.norm_apply_le_norm ENNReal.top_ne_zero V (n + k)⟩⟩

lemma translatePotential_def (k : ℤ) (V : ℓ∞ℤ) :
    (translatePotential k V : ℤ → ℝ) = fun n ↦ V (n + k) := rfl

@[simp, grind =]
lemma translatePotential_apply (k : ℤ) (V : ℓ∞ℤ) (n : ℤ) :
    translatePotential k V n = V (n + k) := rfl

/-- Shift invariance of $p$-periodicity: if $V$ is $p$-periodic, so is $\tau_k V$. -/
theorem IsPeriodicPotential.shift {p : ℕ} {V : ℓ∞ℤ} (hV : IsPeriodicPotential p V) (k : ℤ) :
    IsPeriodicPotential p (translatePotential k V) :=
  ⟨hV.1, fun n ↦ by
    rw [translatePotential_apply, translatePotential_apply,
      show n + (p : ℤ) + k = (n + k) + (p : ℤ) by ring, hV.add_period]⟩

/-- Any constant potential $c \cdot \mathbf{1}$ is $p$-periodic for every $1 \le p$. -/
theorem isPeriodicPotential_const {p : ℕ} (hp : 1 ≤ p) (c : ℝ) :
    IsPeriodicPotential p (c • (1 : ℓ∞ℤ)) := ⟨hp, fun _ ↦ by simp⟩

/-- The zero potential is $p$-periodic for every $1 \le p$. -/
theorem isPeriodicPotential_zero {p : ℕ} (hp : 1 ≤ p) : IsPeriodicPotential p 0 := by
  simpa using isPeriodicPotential_const hp 0

@[simp, grind =]
theorem bilateralShift_pow_apply (k : ℕ) (ψ : ℓ²ℤ) (n : ℤ) :
    (bilateralShift ^ k) ψ n = ψ (n + (k : ℤ)) := by
  induction k generalizing n with
  | zero => simp
  | succ k ih =>
    rw [pow_succ', LinearIsometryEquiv.coe_mul, Function.comp_apply, bilateralShift_apply, ih,
      show n + 1 + (k : ℤ) = n + ((k + 1 : ℕ) : ℤ) by push_cast; ring]

@[simp, grind =]
theorem bilateralShift_zpow_apply (k : ℤ) (ψ : ℓ²ℤ) (n : ℤ) :
    (bilateralShift ^ k) ψ n = ψ (n + k) := by
  induction k using Int.induction_on generalizing ψ n with
  | zero => simp
  | succ j ih =>
    rw [zpow_add_one, LinearIsometryEquiv.coe_mul, Function.comp_apply, ih, bilateralShift_apply,
      show n + (j : ℤ) + 1 = n + ((j : ℤ) + 1) by ring]
  | pred j ih =>
    rw [sub_eq_add_neg, zpow_add, zpow_neg_one, LinearIsometryEquiv.coe_mul, Function.comp_apply,
      ih, LinearIsometryEquiv.coe_inv, bilateralShift_symm_apply,
      show n + -(j : ℤ) - 1 = n + (-(j : ℤ) + -1) by ring]

/-- Unitary shift covariance $H_{\tau_k V} S^k = S^k H_V$ on $\ell^2(\mathbb{Z}; \mathbb{C})$. -/
theorem discreteSchrodinger_translatePotential_comp_shift (k : ℤ) (V : ℓ∞ℤ) :
    discreteSchrodinger (translatePotential k V) ∘L
        (bilateralShift ^ k).toLinearIsometry.toContinuousLinearMap =
      (bilateralShift ^ k).toLinearIsometry.toContinuousLinearMap ∘L discreteSchrodinger V := by
  ext ψ n
  simp only [ContinuousLinearMap.comp_apply, LinearIsometry.coe_toContinuousLinearMap,
    LinearIsometryEquiv.coe_toLinearIsometry, discreteSchrodinger_apply,
    translatePotential_apply, bilateralShift_zpow_apply]
  rw [show n + 1 + k = n + k + 1 by ring, show n - 1 + k = n + k - 1 by ring]

/-- Period-$p$ shift commutation: when $V$ is $p$-periodic, $S^p$ commutes with
`discreteSchrodinger V`. -/
theorem commute_bilateralShift_zpow_discreteSchrodinger {p : ℕ} {V : ℓ∞ℤ}
    (hV : IsPeriodicPotential p V) :
    Commute ((bilateralShift ^ (p : ℤ)).toLinearIsometry.toContinuousLinearMap)
      (discreteSchrodinger V) := by
  have htrans : translatePotential (p : ℤ) V = V := by ext n; exact hV.add_period n
  change (bilateralShift ^ (p : ℤ)).toLinearIsometry.toContinuousLinearMap ∘L
      discreteSchrodinger V =
    discreteSchrodinger V ∘L (bilateralShift ^ (p : ℤ)).toLinearIsometry.toContinuousLinearMap
  rw [← discreteSchrodinger_translatePotential_comp_shift (p : ℤ) V, htrans]

/-! ### 2. Absence of Eigenvalues and Vanishing Pure-Point Subspace -/

/-- Absence of $\ell^2$ eigenvalues for $p$-periodic discrete Schrödinger operators: for every
$E \in \mathbb{C}$, $\ker(H_V - E I) = \bot$. -/
theorem ker_discreteSchrodinger_sub_eq_bot_of_periodic_complex {p : ℕ} {V : ℓ∞ℤ}
    (hV : IsPeriodicPotential p V) (E : ℂ) :
    LinearMap.ker (discreteSchrodinger V - E • ContinuousLinearMap.id ℂ ℓ²ℤ).toLinearMap = ⊥ := by
  have hhop : ∀ n : ℤ, ((1 : ℓ∞ℤ) n) ≠ 0 := fun _ ↦ by change (1 : ℝ) ≠ 0; exact one_ne_zero
  obtain ⟨v, hv_ker⟩ := exists_ker_jacobiOperator_sub_eq_span V hhop E
  rw [← discreteSchrodinger_def] at hv_ker
  rw [hv_ker, Submodule.span_singleton_eq_bot]
  by_contra hv_ne
  have hv_mem : v ∈ LinearMap.ker
      (discreteSchrodinger V - E • ContinuousLinearMap.id ℂ ℓ²ℤ).toLinearMap := by
    rw [hv_ker]; exact Submodule.mem_span_singleton_self v
  have hcomm := commute_bilateralShift_zpow_discreteSchrodinger hV
  let Sp := bilateralShift ^ (p : ℤ)
  have hSp_ker : Sp v ∈ LinearMap.ker
      (discreteSchrodinger V - E • ContinuousLinearMap.id ℂ ℓ²ℤ).toLinearMap := by
    rw [LinearMap.mem_ker] at hv_mem ⊢
    have hv_eq : discreteSchrodinger V v = E • v :=
      sub_eq_zero.mp (by simpa [sub_apply] using hv_mem)
    have hcomm_v : discreteSchrodinger V (Sp v) = Sp (discreteSchrodinger V v) := by
      have hc := congrArg (fun T : ℓ²ℤ →L[ℂ] ℓ²ℤ ↦ T v) hcomm.symm
      simpa [ContinuousLinearMap.mul_def, Sp] using hc
    change discreteSchrodinger V (Sp v) - E • Sp v = 0
    rw [hcomm_v, hv_eq, map_smul, sub_self]
  rw [hv_ker, Submodule.mem_span_singleton] at hSp_ker
  obtain ⟨c, hc⟩ := hSp_ker
  have hnorm_c : ‖c‖ = 1 := by
    have hn : ‖c • v‖ = ‖Sp v‖ := congrArg norm hc
    rw [norm_smul, Sp.norm_map] at hn
    exact mul_right_cancel₀ (norm_ne_zero_iff.mpr hv_ne) (hn.trans (one_mul ‖v‖).symm)
  have hex_n0 : ∃ n₀ : ℤ, v n₀ ≠ 0 := by
    by_contra hall; push Not at hall; exact hv_ne (lp.ext (funext hall))
  obtain ⟨n₀, hn₀⟩ := hex_n0
  have hpow : ∀ k : ℕ, (Sp ^ k) v = c ^ k • v := fun k ↦ by
    induction k with
    | zero => simp
    | succ k ih =>
      rw [pow_succ', LinearIsometryEquiv.coe_mul, Function.comp_apply, ih, map_smul, ← hc,
        smul_smul, pow_succ]
  have hconst_norm : ∀ k : ℕ, ‖v (n₀ + (k : ℤ) * (p : ℤ))‖ = ‖v n₀‖ := fun k ↦ by
    have hk : (Sp ^ k) v n₀ = c ^ k * v n₀ := by
      simpa [FunLike.coe_smul, Pi.smul_apply, smul_eq_mul] using congr($(hpow k) n₀)
    have hidx : (Sp ^ k) v n₀ = v (n₀ + (k : ℤ) * (p : ℤ)) := by
      rw [show Sp ^ k = bilateralShift ^ ((k : ℤ) * (p : ℤ)) by
        dsimp only [Sp]; rw [← zpow_natCast, ← zpow_mul, mul_comm]]
      exact bilateralShift_zpow_apply _ v n₀
    rw [hidx.symm.trans hk, norm_mul, norm_pow, hnorm_c, one_pow, one_mul]
  have hinj : Function.Injective (fun k : ℕ ↦ n₀ + (k : ℤ) * (p : ℤ)) := fun k₁ k₂ h ↦
    Nat.cast_injective (mul_right_cancel₀ (Nat.cast_ne_zero.mpr hV.pos.ne') (add_left_cancel h))
  have hsum : Summable (fun n : ℤ ↦ ‖v n‖ ^ 2) := by
    simpa using (lp.memℓp v).summable (by norm_num : 0 < (2 : ℝ≥0∞).toReal)
  have htend := (hsum.comp_injective hinj).tendsto_atTop_zero
  simp only [Function.comp_def, hconst_norm, tendsto_const_nhds_iff, sq_eq_zero_iff,
    norm_eq_zero] at htend
  exact hn₀ htend

/-- Absence of real eigenvalues for $p$-periodic discrete Schrödinger operators: for every
$E \in \mathbb{R}$, $\ker(H_V - E I) = \bot$. -/
theorem ker_discreteSchrodinger_sub_eq_bot_of_periodic {p : ℕ} {V : ℓ∞ℤ}
    (hV : IsPeriodicPotential p V) (E : ℝ) :
    LinearMap.ker
      (discreteSchrodinger V - (E : ℂ) • ContinuousLinearMap.id ℂ ℓ²ℤ).toLinearMap = ⊥ :=
  ker_discreteSchrodinger_sub_eq_bot_of_periodic_complex hV (E : ℂ)

/-- Every diagonal scalar spectral measure $\mu_\psi$ of a $p$-periodic discrete Schrödinger
operator is atomless ($\mu_\psi(\{E\}) = 0$ for all $E \in \mathbb{R}$). -/
theorem schrodingerScalarMeasure_singleton_eq_zero_of_periodic {p : ℕ} {V : ℓ∞ℤ}
    (hV : IsPeriodicPotential p V) (ψ : ℓ²ℤ) (E : ℝ) :
    schrodingerScalarMeasure V ψ {E} = 0 := by
  rw [schrodingerScalarMeasure_def, jacobiScalarMeasure_def,
    (jacobiSpectralPVM 1 V).diag_apply_eq_zero_iff (measurableSet_singleton E)]
  have hker := ker_discreteSchrodinger_sub_eq_bot_of_periodic hV E
  rw [discreteSchrodinger_def] at hker
  have hrng := (jacobiOperator 1 V).ker_sub_smul_eq_range_realSpectralPVM_singleton
    (isSelfAdjoint_jacobiOperator 1 V) E
  rw [← jacobiSpectralPVM_def, hker] at hrng
  have hmem : (jacobiSpectralPVM 1 V).proj {E} (measurableSet_singleton E) ψ ∈
      (⊥ : Submodule ℂ ℓ²ℤ) := by rw [hrng]; exact ⟨ψ, rfl⟩
  rwa [Submodule.mem_bot] at hmem

/-- The pure-point spectral subspace of any $p$-periodic discrete Schrödinger operator is trivial
($\mathcal{H}_{\mathrm{pp}}(E_{H_V}) = \bot$). -/
theorem purePointSubspace_schrodingerSpectralPVM_eq_bot_of_periodic {p : ℕ} {V : ℓ∞ℤ}
    (hV : IsPeriodicPotential p V) :
    (schrodingerSpectralPVM V).purePointSubspace = ⊥ := by
  rw [schrodingerSpectralPVM_def, jacobiSpectralPVM_def,
    (jacobiOperator 1 V).purePointSubspace_realSpectralPVM (isSelfAdjoint_jacobiOperator 1 V)]
  have hsup : (⨆ μ : ℝ, LinearMap.ker
      (jacobiOperator 1 V - (μ : ℂ) • ContinuousLinearMap.id ℂ ℓ²ℤ).toLinearMap) = ⊥ := by
    refine iSup_eq_bot.mpr fun μ ↦ ?_
    rw [← discreteSchrodinger_def]; exact ker_discreteSchrodinger_sub_eq_bot_of_periodic hV μ
  change (⨆ μ : ℝ, LinearMap.ker
    (jacobiOperator 1 V - (μ : ℂ) • ContinuousLinearMap.id ℂ ℓ²ℤ).toLinearMap).topologicalClosure =
    ⊥
  rw [hsup]
  exact (isClosed_singleton (x := (0 : ℓ²ℤ))).submodule_topologicalClosure_eq

/-! ### 3. Floquet Discriminant Polynomial and Finiteness of Band Edges -/

/-- One-step polynomial Schrödinger transfer matrix $\begin{pmatrix} X - V_n & -1 \\ 1 & 0
\end{pmatrix} \in M_2(\mathbb{R}[X])$. -/
def transferStepPoly (V : ℤ → ℝ) (n : ℤ) : Matrix (Fin 2) (Fin 2) ℝ[X] :=
  Matrix.of ![![X - C (V n), -1], ![1, 0]]

/-- $N$-step polynomial Schrödinger transfer matrix product in $M_2(\mathbb{R}[X])$. -/
def transferProdPoly (V : ℤ → ℝ) : ℕ → Matrix (Fin 2) (Fin 2) ℝ[X]
  | 0 => 1
  | N + 1 => transferStepPoly V N * transferProdPoly V N

lemma aeval_transferProdPoly (V : ℤ → ℝ) (N : ℕ) (z : ℂ) (i j : Fin 2) :
    Polynomial.aeval z (transferProdPoly V N i j) = transferProd 1 V z N i j := by
  induction N generalizing i j with
  | zero => fin_cases i <;> fin_cases j <;> simp [transferProdPoly]
  | succ N ih =>
    simp only [transferProdPoly, transferProd_succ, Matrix.mul_apply, Fin.sum_univ_two,
      map_add, map_mul, ih]
    fin_cases i <;> fin_cases j <;> simp [transferStepPoly, Algebra.algebraMap_eq_smul_one]

lemma eval_transferProdPoly (V : ℤ → ℝ) (N : ℕ) (E : ℝ) (i j : Fin 2) :
    Complex.ofReal (Polynomial.eval E (transferProdPoly V N i j)) =
      transferProd 1 V (E : ℂ) N i j := by
  have h := aeval_transferProdPoly V N (E : ℂ) i j
  have hcast : Polynomial.aeval (algebraMap ℝ ℂ E) (transferProdPoly V N i j) =
      algebraMap ℝ ℂ (Polynomial.eval E (transferProdPoly V N i j)) :=
    Polynomial.aeval_algebraMap_apply_eq_algebraMap_eval E _
  exact hcast.symm.trans h

private lemma coeff_X_sub_C_mul {P : ℝ[X]} (c : ℝ) {d k : ℕ}
    (hP : ∀ m ≥ d, P.coeff m = 0) (hk : k ≥ d + 1) : ((X - C c) * P).coeff k = 0 := by
  rw [sub_mul, coeff_sub, coeff_C_mul, hP k (by omega)]
  cases k with
  | zero => omega
  | succ k => rw [coeff_X_mul, hP k (by omega), mul_zero, sub_zero]

private lemma transferProdPoly_degree_props (V : ℤ → ℝ) :
    ∀ N : ℕ, 1 ≤ N →
      (∀ k > N, (transferProdPoly V N 0 0).coeff k = 0) ∧
      (transferProdPoly V N 0 0).coeff N = 1 ∧
      (∀ k ≥ N, (transferProdPoly V N 0 1).coeff k = 0) ∧
      (∀ k ≥ N, (transferProdPoly V N 1 0).coeff k = 0) ∧
      (∀ k ≥ N, (transferProdPoly V N 1 1).coeff k = 0)
  | 0, h => by omega
  | 1, _ => by
    have h1 : transferProdPoly V 1 = transferStepPoly V 0 := by simp [transferProdPoly]
    refine ⟨fun k hk ↦ ?_, ?_, fun k hk ↦ ?_, fun k hk ↦ ?_, fun k _ ↦ ?_⟩
    · rw [h1]; simp only [transferStepPoly, Matrix.of_apply, Matrix.cons_val_zero, coeff_sub,
        coeff_X, coeff_C]
      simp [show k ≠ 1 by omega, show k ≠ 0 by omega]
    · rw [h1]; simp [transferStepPoly]
    · rw [h1]; simp only [transferStepPoly, Matrix.of_apply, Matrix.cons_val_zero,
        Matrix.cons_val_one, Matrix.cons_val_fin_one, coeff_neg, coeff_one]
      simp [show k ≠ 0 by omega]
    · rw [h1]; simp only [transferStepPoly, Matrix.of_apply, Matrix.cons_val_zero,
        Matrix.cons_val_one, coeff_one]
      simp [show k ≠ 0 by omega]
    · rw [h1]; simp [transferStepPoly]
  | N + 2, _ => by
    obtain ⟨h00_gt, h00_lead, h01, h10, h11⟩ := transferProdPoly_degree_props V (N + 1) (by omega)
    set M := transferProdPoly V (N + 1)
    have hstep00 : transferProdPoly V (N + 2) 0 0 = (X - C (V (N + 1 : ℕ))) * M 0 0 - M 1 0 := by
      simp only [transferProdPoly, transferStepPoly, Matrix.mul_apply, Fin.sum_univ_two,
        Matrix.of_apply, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_fin_one, M]
      ring
    have hstep01 : transferProdPoly V (N + 2) 0 1 = (X - C (V (N + 1 : ℕ))) * M 0 1 - M 1 1 := by
      simp only [transferProdPoly, transferStepPoly, Matrix.mul_apply, Fin.sum_univ_two,
        Matrix.of_apply, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_fin_one, M]
      ring
    have hstep10 : transferProdPoly V (N + 2) 1 0 = M 0 0 := by
      simp [transferProdPoly, transferStepPoly, Matrix.mul_apply, Fin.sum_univ_two, M]
    have hstep11 : transferProdPoly V (N + 2) 1 1 = M 0 1 := by
      simp [transferProdPoly, transferStepPoly, Matrix.mul_apply, Fin.sum_univ_two, M]
    refine ⟨fun k hk ↦ ?_, ?_, fun k hk ↦ ?_, fun k hk ↦ ?_, fun k hk ↦ ?_⟩
    · rw [hstep00, coeff_sub,
        coeff_X_sub_C_mul _ (d := N + 2) (fun m hm ↦ h00_gt m (by omega)) (by omega),
        h10 k (by omega), sub_zero]
    · rw [hstep00, coeff_sub, sub_mul, coeff_sub, coeff_X_mul, coeff_C_mul,
        h00_lead, h00_gt (N + 2) (by omega), h10 (N + 2) (by omega)]
      ring
    · rw [hstep01, coeff_sub, coeff_X_sub_C_mul _ h01 hk, h11 k (by omega), sub_zero]
    · rw [hstep10]; exact h00_gt k (by omega)
    · rw [hstep11]; exact h01 k (by omega)

/-- The Floquet discriminant polynomial $\Delta_p(X; V) \in \mathbb{R}[X]$, defined as the trace of
the $p$-step polynomial transfer matrix product. -/
def floquetDiscriminant (p : ℕ) (V : ℓ∞ℤ) : ℝ[X] := (transferProdPoly V p).trace

lemma floquetDiscriminant_def (p : ℕ) (V : ℓ∞ℤ) :
    floquetDiscriminant p V = transferProdPoly V p 0 0 + transferProdPoly V p 1 1 :=
  Matrix.trace_fin_two (transferProdPoly V p)

@[simp, grind =]
theorem aeval_floquetDiscriminant (p : ℕ) (V : ℓ∞ℤ) (z : ℂ) :
    Polynomial.aeval z (floquetDiscriminant p V) = (transferProd 1 V z p).trace := by
  rw [floquetDiscriminant_def, map_add, aeval_transferProdPoly, aeval_transferProdPoly,
    Matrix.trace_fin_two]

@[simp, grind =]
theorem coe_eval_floquetDiscriminant (p : ℕ) (V : ℓ∞ℤ) (E : ℝ) :
    Complex.ofReal (Polynomial.eval E (floquetDiscriminant p V)) =
      (transferProd 1 V (E : ℂ) p).trace := by
  rw [floquetDiscriminant_def, Polynomial.eval_add, Complex.ofReal_add, eval_transferProdPoly,
    eval_transferProdPoly, Matrix.trace_fin_two]

/-- Evaluation formula for the period-1 Floquet discriminant $\Delta_1(E; V) = E - V(0)$. -/
@[simp, grind =]
theorem eval_floquetDiscriminant_one (V : ℓ∞ℤ) (E : ℝ) :
    (floquetDiscriminant 1 V).eval E = E - V 0 := by
  simp [floquetDiscriminant_def, transferProdPoly, transferStepPoly]

/-- Evaluation formula for the period-2 Floquet discriminant
$\Delta_2(E; V) = (E - V(1))(E - V(0)) - 2$. -/
@[simp, grind =]
theorem eval_floquetDiscriminant_two (V : ℓ∞ℤ) (E : ℝ) :
    (floquetDiscriminant 2 V).eval E = (E - V 1) * (E - V 0) - 2 := by
  simp only [floquetDiscriminant_def, transferProdPoly, transferStepPoly, Matrix.mul_apply,
    Fin.sum_univ_two, Matrix.of_apply, Matrix.cons_val_zero, Matrix.cons_val_one,
    Matrix.cons_val_fin_one, Fin.isValue, mul_one, mul_zero, add_zero, Nat.cast_zero,
    Nat.cast_one, Polynomial.eval_add, Polynomial.eval_mul, Polynomial.eval_sub,
    Polynomial.eval_X, Polynomial.eval_C, Polynomial.eval_neg, Polynomial.eval_one]
  ring

/-- Shift invariance of the Floquet discriminant: $\Delta_p(X; \tau_1 V) = \Delta_p(X; V)$. -/
theorem floquetDiscriminant_translatePotential_one {p : ℕ} {V : ℓ∞ℤ}
    (hV : IsPeriodicPotential p V) :
    floquetDiscriminant p (translatePotential 1 V) = floquetDiscriminant p V := by
  have hshift_prod : ∀ k : ℕ,
      transferProdPoly (translatePotential 1 V) k * transferStepPoly V 0 =
        transferProdPoly V (k + 1) := fun k ↦ by
    induction k with
    | zero =>
      rw [transferProdPoly, one_mul, transferProdPoly, transferProdPoly, mul_one]
      simp
    | succ k ih =>
      have hstep : transferStepPoly (translatePotential 1 V) k =
          transferStepPoly V ((k + 1 : ℕ) : ℤ) := by
        ext i j; fin_cases i <;> fin_cases j <;>
          simp [transferStepPoly, translatePotential_apply]
      have hs : transferProdPoly (translatePotential 1 V) (k + 1) =
          transferStepPoly (translatePotential 1 V) k *
            transferProdPoly (translatePotential 1 V) k := rfl
      rw [hs, mul_assoc, ih, hstep]
      rfl
  have hp_step : transferStepPoly V p = transferStepPoly V 0 := by
    ext i j; fin_cases i <;> fin_cases j
    · dsimp only [transferStepPoly, Matrix.of_apply, Matrix.cons_val_zero]
      have hp0 : V (p : ℤ) = V 0 := by simpa using hV.add_period 0
      rw [hp0]
    all_goals rfl
  have heq_mul : transferProdPoly (translatePotential 1 V) p * transferStepPoly V 0 =
      transferStepPoly V 0 * transferProdPoly V p := by
    rw [hshift_prod p]
    have hs : transferProdPoly V (p + 1) =
        transferStepPoly V p * transferProdPoly V p := rfl
    rw [hs, hp_step]
  let S₀_inv : Matrix (Fin 2) (Fin 2) ℝ[X] := Matrix.of ![![0, 1], ![-1, X - C (V 0)]]
  have hS_inv : transferStepPoly V 0 * S₀_inv = 1 := by
    ext i j; fin_cases i <;> fin_cases j <;>
      simp [transferStepPoly, S₀_inv, Matrix.mul_apply, Fin.sum_univ_two]
  have hS_inv' : S₀_inv * transferStepPoly V 0 = 1 := by
    ext i j; fin_cases i <;> fin_cases j <;>
      simp [transferStepPoly, S₀_inv, Matrix.mul_apply, Fin.sum_univ_two]
  have hconj : transferProdPoly (translatePotential 1 V) p =
      (transferStepPoly V 0 * transferProdPoly V p) * S₀_inv := by
    calc transferProdPoly (translatePotential 1 V) p
        = transferProdPoly (translatePotential 1 V) p * (transferStepPoly V 0 * S₀_inv) := by
          rw [hS_inv, mul_one]
      _ = (transferProdPoly (translatePotential 1 V) p * transferStepPoly V 0) * S₀_inv :=
          (mul_assoc _ _ _).symm
      _ = (transferStepPoly V 0 * transferProdPoly V p) * S₀_inv := by rw [heq_mul]
  change (transferProdPoly (translatePotential 1 V) p).trace = (transferProdPoly V p).trace
  rw [hconj, Matrix.trace_mul_comm, ← mul_assoc, hS_inv', one_mul]

/-- For $1 \le p$, `floquetDiscriminant p V` has degree $p$. -/
theorem natDegree_floquetDiscriminant {p : ℕ} (hp : 1 ≤ p) (V : ℓ∞ℤ) :
    (floquetDiscriminant p V).natDegree = p := by
  obtain ⟨h00_gt, h00_lead, _, _, h11⟩ := transferProdPoly_degree_props V p hp
  refine Polynomial.natDegree_eq_of_le_of_coeff_ne_zero
    (Polynomial.natDegree_le_iff_coeff_eq_zero.mpr fun k hk ↦ ?_) ?_
  · rw [floquetDiscriminant_def, coeff_add, h00_gt k hk, h11 k (by omega), add_zero]
  · rw [floquetDiscriminant_def, coeff_add, h00_lead, h11 p le_rfl, add_zero]; exact one_ne_zero

/-- For $1 \le p$, `floquetDiscriminant p V` is monic. -/
theorem monic_floquetDiscriminant {p : ℕ} (hp : 1 ≤ p) (V : ℓ∞ℤ) :
    (floquetDiscriminant p V).Monic := by
  obtain ⟨_, h00_lead, _, _, h11⟩ := transferProdPoly_degree_props V p hp
  rw [Polynomial.Monic.def, Polynomial.leadingCoeff, natDegree_floquetDiscriminant hp V,
    floquetDiscriminant_def, coeff_add, h00_lead, h11 p le_rfl, add_zero]

/-- For $1 \le p$, the set of band-edge energies $\{E \in \mathbb{R} : \Delta_p(E)^2 - 4 = 0\}$ is
finite. -/
theorem finite_floquetDiscriminant_sq_sub_four_eq_zero {p : ℕ} (hp : 1 ≤ p) (V : ℓ∞ℤ) :
    {E : ℝ | (floquetDiscriminant p V).eval E ^ 2 - 4 = 0}.Finite := by
  let Q : ℝ[X] := floquetDiscriminant p V ^ 2 - 4
  have hdeg2 : (floquetDiscriminant p V ^ 2).natDegree = 2 * p := by
    rw [(monic_floquetDiscriminant hp V).natDegree_pow, natDegree_floquetDiscriminant hp V]
  have hmon2 : (floquetDiscriminant p V ^ 2).Monic := (monic_floquetDiscriminant hp V).pow 2
  have hQ_ne : Q ≠ 0 := fun h0 ↦ by
    have hc : Q.coeff (2 * p) = 0 := by rw [h0, coeff_zero]
    have hc4 : (4 : ℝ[X]).coeff (2 * p) = 0 := by
      rw [show (4 : ℝ[X]) = C 4 from map_ofNat C 4, coeff_C_of_ne_zero (by omega)]
    have hlead : (floquetDiscriminant p V ^ 2).coeff (2 * p) = 1 := by
      rw [← hdeg2]; exact hmon2.leadingCoeff
    rw [show Q.coeff (2 * p) = (floquetDiscriminant p V ^ 2).coeff (2 * p) -
        (4 : ℝ[X]).coeff (2 * p) from coeff_sub _ _ _, hlead, hc4, sub_zero] at hc
    exact one_ne_zero hc
  refine (Q.roots.toFinset.finite_toSet).subset fun E hE ↦ ?_
  rw [Finset.mem_coe, Multiset.mem_toFinset, Polynomial.mem_roots hQ_ne, Polynomial.IsRoot.def]
  simpa [Q] using hE

/-- For any $p$-periodic potential $V$, the band-edge set has zero `schrodingerScalarMeasure V ψ`
mass. -/
theorem schrodingerScalarMeasure_floquetDiscriminant_sq_sub_four_eq_zero {p : ℕ} {V : ℓ∞ℤ}
    (hV : IsPeriodicPotential p V) (ψ : ℓ²ℤ) :
    schrodingerScalarMeasure V ψ {E : ℝ | (floquetDiscriminant p V).eval E ^ 2 - 4 = 0} = 0 := by
  have hfin := finite_floquetDiscriminant_sq_sub_four_eq_zero hV.one_le V
  have : Countable ↥{E : ℝ | (floquetDiscriminant p V).eval E ^ 2 - 4 = 0} :=
    hfin.countable.to_subtype
  have hcov : {E : ℝ | (floquetDiscriminant p V).eval E ^ 2 - 4 = 0} =
      ⋃ x : ↥{E : ℝ | (floquetDiscriminant p V).eval E ^ 2 - 4 = 0}, ({(x : ℝ)} : Set ℝ) := by
    ext; simp
  rw [hcov]
  exact measure_iUnion_null fun x ↦ schrodingerScalarMeasure_singleton_eq_zero_of_periodic hV ψ
      x.val

/-! ### 4. Two-Sided $\mathrm{SL}(2, \mathbb{C})$ Floquet Cocycle and Contracting Eigenvalues -/

lemma transferStep_det_one (V : ℤ → ℝ) (z : ℂ) (n : ℤ) :
    (transferStep 1 V z n).det = 1 :=
  det_transferStep V (by simp : (1 : ℤ → ℝ) n ≠ 0) z

lemma transferProd_det_one (V : ℤ → ℝ) (z : ℂ) (N : ℕ) :
    (transferProd 1 V z N).det = 1 := by
  induction N with
  | zero => simp
  | succ N ih => rw [transferProd_succ, Matrix.det_mul, transferStep_det_one, ih, one_mul]

/-- The $N$-step transfer matrix in $\mathrm{SL}(2, \mathbb{C})$ for unit hopping. -/
def transferProdSL (V : ℤ → ℝ) (z : ℂ) (N : ℕ) : SL2ℂ :=
  ⟨transferProd 1 V z N, transferProd_det_one V z N⟩

/-- Single-step $\mathrm{SL}(2, \mathbb{C})$ transfer matrix at site $n$ for unit hopping. -/
def transferStepSL1 (V : ℤ → ℝ) (z : ℂ) (n : ℤ) : SL2ℂ :=
  ⟨transferStep 1 V z n, transferStep_det_one V z n⟩

private lemma transferStepSL1_eq_add_int_mul {p : ℕ} {V : ℓ∞ℤ} (hV : IsPeriodicPotential p V)
    (z : ℂ) (n m : ℤ) :
    transferStepSL1 V z (n + m * (p : ℤ)) = transferStepSL1 V z n := by
  ext i j
  fin_cases i <;> fin_cases j <;> simp [transferStepSL1, transferStep_def, hV.add_int_mul n m]

/-- Backward $k$-step $\mathrm{SL}(2, \mathbb{C})$ transfer matrix product along negative sites. -/
def transferBackSL (V : ℤ → ℝ) (z : ℂ) : ℕ → SL2ℂ
  | 0 => 1
  | k + 1 => (transferStepSL1 V z (-(k + 1 : ℤ)))⁻¹ * transferBackSL V z k

/-- Two-sided $\mathrm{SL}(2, \mathbb{C})$ transfer cocycle indexed by $\mathbb{Z}$. -/
def transferZSL (V : ℤ → ℝ) (z : ℂ) : ℤ → SL2ℂ
  | (k : ℕ) => transferProdSL V z k
  | Int.negSucc k => transferBackSL V z (k + 1)

lemma transferZSL_zero (V : ℤ → ℝ) (z : ℂ) : transferZSL V z 0 = 1 := by
  ext i j; simp [transferZSL, transferProdSL]

lemma transferZSL_add_one (V : ℤ → ℝ) (z : ℂ) (n : ℤ) :
    transferZSL V z (n + 1) = transferStepSL1 V z n * transferZSL V z n := by
  cases n with
  | ofNat k =>
    change transferProdSL V z (k + 1) = transferStepSL1 V z k * transferProdSL V z k
    ext i j; rw [Matrix.SpecialLinearGroup.coe_mul]
    simp [transferProdSL, transferStepSL1, transferProd_succ]
  | negSucc k =>
    cases k with
    | zero =>
      rw [show Int.negSucc 0 + 1 = 0 by omega, transferZSL_zero]
      change 1 = transferStepSL1 V z (-1) * ((transferStepSL1 V z (-1))⁻¹ * 1); simp
    | succ k =>
      rw [show Int.negSucc (k + 1) + 1 = Int.negSucc k by omega]
      change transferBackSL V z (k + 1) =
        transferStepSL1 V z (-(k + 2 : ℤ)) *
          ((transferStepSL1 V z (-(k + 2 : ℤ)))⁻¹ * transferBackSL V z (k + 1))
      rw [← mul_assoc, mul_inv_cancel, one_mul]

lemma transferZSL_add_period {p : ℕ} {V : ℓ∞ℤ} (hV : IsPeriodicPotential p V)
    (z : ℂ) (n : ℤ) :
    transferZSL V z (n + (p : ℤ)) = transferZSL V z n * transferProdSL V z p := by
  induction n using Int.induction_on with
  | zero => rw [zero_add, transferZSL_zero, one_mul]; rfl
  | succ k ih =>
    rw [show ((k : ℤ) + 1) + (p : ℤ) = ((k : ℤ) + (p : ℤ)) + 1 by ring,
      transferZSL_add_one, transferZSL_add_one, ih, ← mul_assoc]
    congr 1; simpa [one_mul] using transferStepSL1_eq_add_int_mul hV z (k : ℤ) 1
  | pred k ih =>
    set r : ℤ := -(k : ℤ)
    have hstep := transferZSL_add_one V z (r - 1 + (p : ℤ))
    have hstep' := transferZSL_add_one V z (r - 1)
    rw [show r - 1 + (p : ℤ) + 1 = r + (p : ℤ) by ring, ih] at hstep
    rw [show r - 1 + 1 = r by ring] at hstep'
    have hper : transferStepSL1 V z (r - 1 + (p : ℤ)) = transferStepSL1 V z (r - 1) := by
      simpa [one_mul] using transferStepSL1_eq_add_int_mul hV z (r - 1) 1
    rw [hper, hstep', mul_assoc] at hstep
    exact mul_left_cancel hstep.symm

lemma transferZSL_add_int_mul {p : ℕ} {V : ℓ∞ℤ} (hV : IsPeriodicPotential p V)
    (z : ℂ) (n m : ℤ) :
    transferZSL V z (n + m * (p : ℤ)) = transferZSL V z n * (transferProdSL V z p) ^ m := by
  induction m using Int.induction_on with
  | zero => simp
  | succ k ih =>
    rw [show n + ((k : ℤ) + 1) * (p : ℤ) = (n + (k : ℤ) * (p : ℤ)) + (p : ℤ) by ring,
      transferZSL_add_period hV z, ih, mul_assoc, ← zpow_add_one]
  | pred k ih =>
    set r : ℤ := -(k : ℤ)
    have hstep := transferZSL_add_period hV z (n + (r - 1) * (p : ℤ))
    rw [show n + (r - 1) * (p : ℤ) + (p : ℤ) = n + r * (p : ℤ) by ring, ih] at hstep
    have hinv := congrArg (fun g : SL2ℂ ↦ g * (transferProdSL V z p)⁻¹) hstep.symm
    rw [mul_assoc, mul_inv_cancel, mul_one, mul_assoc, ← zpow_sub_one] at hinv
    exact hinv

private lemma exists_sl2_eigenvalues_local (M : SL2ℂ) :
    ∃ μ₁ μ₂ : ℂ, μ₁ + μ₂ = (M : Mat2ℂ).trace ∧ μ₁ * μ₂ = 1 := by
  have hsq : ∃ d : ℂ, d ^ 2 = (M : Mat2ℂ).trace ^ 2 - 4 := by
    by_cases hw : (M : Mat2ℂ).trace ^ 2 - 4 = 0
    · exact ⟨0, by simp [hw]⟩
    · refine ⟨Complex.exp (Complex.log ((M : Mat2ℂ).trace ^ 2 - 4) / 2), ?_⟩
      rw [sq, ← Complex.exp_add, add_halves, Complex.exp_log hw]
  obtain ⟨d, hd⟩ := hsq
  refine ⟨((M : Mat2ℂ).trace + d) / 2, ((M : Mat2ℂ).trace - d) / 2, by ring, ?_⟩
  calc (((M : Mat2ℂ).trace + d) / 2) * (((M : Mat2ℂ).trace - d) / 2)
      = ((M : Mat2ℂ).trace ^ 2 - d ^ 2) / 4 := by ring
    _ = 1 := by rw [hd]; ring

lemma exists_eigenvector_sl2 (M : SL2ℂ) (μ : ℂ)
    (hroot : μ ^ 2 - (M : Mat2ℂ).trace * μ + 1 = 0) :
    ∃ v : Fin 2 → ℂ, v ≠ 0 ∧ (M : Mat2ℂ).mulVec v = μ • v := by
  let N : Mat2ℂ := (M : Mat2ℂ) - μ • (1 : Mat2ℂ)
  have hNdet : N.det = 0 := by
    have hMdet : (M : Mat2ℂ).det = 1 := M.property
    rw [Matrix.det_fin_two] at hMdet ⊢; rw [Matrix.trace_fin_two] at hroot
    simp only [N, Matrix.sub_apply, Matrix.smul_apply, Matrix.one_apply_eq, smul_eq_mul, mul_one,
      Fin.isValue, ne_eq, zero_ne_one, not_false_eq_true, Matrix.one_apply_ne, mul_zero, sub_zero,
      one_ne_zero]
    linear_combination hroot + hMdet
  have hvec : ∃ w : Fin 2 → ℂ, w ≠ 0 ∧ N.mulVec w = 0 := by
    by_cases h0 : N 0 0 = 0 ∧ N 0 1 = 0
    · by_cases h1 : N 1 0 = 0 ∧ N 1 1 = 0
      · refine ⟨![1, 0], fun h ↦ one_ne_zero (congrFun h 0), ?_⟩
        ext i; fin_cases i <;>
          simp [Matrix.mulVec, dotProduct, Fin.sum_univ_two, h0.1, h0.2, h1.1, h1.2]
      · refine ⟨![N 1 1, -N 1 0], fun h ↦ h1 ⟨?_, ?_⟩, ?_⟩
        · have := congrFun h 1; simpa using this
        · have := congrFun h 0; simpa using this
        · ext i; fin_cases i
          · simp [Matrix.mulVec, dotProduct, Fin.sum_univ_two, h0.1, h0.2]
          · simp [Matrix.mulVec, dotProduct, Fin.sum_univ_two]; ring
    · refine ⟨![N 0 1, -N 0 0], fun h ↦ h0 ⟨?_, ?_⟩, ?_⟩
      · have := congrFun h 1; simpa using this
      · have := congrFun h 0; simpa using this
      · rw [Matrix.det_fin_two] at hNdet
        ext i; fin_cases i <;> simp [Matrix.mulVec, dotProduct, Fin.sum_univ_two]
        · ring
        · linear_combination -hNdet
  obtain ⟨w, hw_ne, hNw⟩ := hvec
  refine ⟨w, hw_ne, ?_⟩
  ext i; have hi := congrFun hNw i
  simp only [N, Matrix.sub_mulVec, Matrix.smul_mulVec, Matrix.one_mulVec,
    Pi.sub_apply, Pi.smul_apply, smul_eq_mul, Pi.zero_apply, sub_eq_zero] at hi
  exact hi

lemma sl2_zpow_mulVec_eigenvector (M : SL2ℂ) {μ : ℂ} (hμ : μ ≠ 0) {v : Fin 2 → ℂ}
    (hMv : (M : Mat2ℂ).mulVec v = μ • v) (k : ℤ) :
    ((M ^ k : SL2ℂ) : Mat2ℂ).mulVec v = (μ ^ k) • v := by
  have hinv_v : ((M⁻¹ : SL2ℂ) : Mat2ℂ).mulVec v = (μ⁻¹) • v := by
    have h1 := congrArg (fun w : Fin 2 → ℂ ↦ ((M⁻¹ : SL2ℂ) : Mat2ℂ).mulVec w) hMv.symm
    rw [Matrix.mulVec_mulVec, ← Matrix.SpecialLinearGroup.coe_mul, inv_mul_cancel,
      Matrix.SpecialLinearGroup.coe_one, Matrix.one_mulVec, Matrix.mulVec_smul] at h1
    have h2 := congrArg (fun w : Fin 2 → ℂ ↦ (μ⁻¹) • w) h1
    rwa [smul_smul, inv_mul_cancel₀ hμ, one_smul] at h2
  induction k using Int.induction_on with
  | zero => simp
  | succ j ih =>
    rw [zpow_add_one, Matrix.SpecialLinearGroup.coe_mul, ← Matrix.mulVec_mulVec, hMv,
      Matrix.mulVec_smul, ih, smul_smul, zpow_add_one₀ hμ, mul_comm]
  | pred j ih =>
    set r : ℤ := -(j : ℤ)
    have h1 : (M : Mat2ℂ).mulVec (((M ^ (r - 1) : SL2ℂ) : Mat2ℂ).mulVec v) = (μ ^ r) • v := by
      rw [Matrix.mulVec_mulVec, ← Matrix.SpecialLinearGroup.coe_mul,
        show M * M ^ (r - 1) = M ^ r by rw [← zpow_one_add, show 1 + (r - 1) = r by ring], ih]
    have h2 := congrArg (fun w : Fin 2 → ℂ ↦ ((M⁻¹ : SL2ℂ) : Mat2ℂ).mulVec w) h1
    rw [Matrix.mulVec_mulVec, ← Matrix.SpecialLinearGroup.coe_mul, inv_mul_cancel,
      Matrix.SpecialLinearGroup.coe_one, Matrix.one_mulVec] at h2
    rw [h2, Matrix.mulVec_smul, hinv_v, smul_smul, zpow_sub_one₀ hμ, mul_comm]

lemma transferZSL_mulVec_sol (V : ℤ → ℝ) (z : ℂ) (v : Fin 2 → ℂ) :
    let U : ℤ → Fin 2 → ℂ := fun n ↦ (transferZSL V z n : Mat2ℂ).mulVec v
    (∀ n : ℤ, U (n + 1) 1 = U n 0) ∧
    (∀ n : ℤ, U (n + 1) 0 + U (n - 1) 0 + (V n : ℂ) * U n 0 = z * U n 0) := by
  intro U
  have hnext : ∀ n : ℤ, U (n + 1) = (transferStep 1 V z n).mulVec (U n) := fun n ↦ by
    dsimp only [U]
    rw [transferZSL_add_one, Matrix.SpecialLinearGroup.coe_mul, ← Matrix.mulVec_mulVec]; rfl
  have hsec : ∀ n : ℤ, U (n + 1) 1 = U n 0 := fun n ↦ by
    have h := congrFun (hnext n) 1
    simpa [transferStep_def, Matrix.mulVec, dotProduct, Fin.sum_univ_two] using h
  refine ⟨hsec, fun n ↦ ?_⟩
  have h0 := congrFun (hnext n) 0
  simp only [transferStep_def, Matrix.mulVec, dotProduct, Fin.sum_univ_two, Matrix.of_apply,
    Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_fin_one, Pi.one_apply,
    Complex.ofReal_one, div_one] at h0
  have hprev : U n 1 = U (n - 1) 0 := by simpa [sub_add_cancel] using hsec (n - 1)
  rw [hprev] at h0; linear_combination h0

lemma u_zero_eq_zero_of_period_sum_sq_eq_zero {p : ℕ} {V : ℓ∞ℤ}
    (hV : IsPeriodicPotential p V) {z μ : ℂ} (v : Fin 2 → ℂ)
    (hMv : (transferProdSL V z p : Mat2ℂ).mulVec v = μ • v)
    (h0 : ∑ k ∈ Finset.range p, ‖(transferZSL V z (k : ℤ) : Mat2ℂ).mulVec v 0‖ ^ 2 = 0) :
    v = 0 := by
  let U : ℤ → Fin 2 → ℂ := fun n ↦ (transferZSL V z n : Mat2ℂ).mulVec v
  let u : ℤ → ℂ := fun n ↦ U n 0
  obtain ⟨hU_sec, hu_sol⟩ := transferZSL_mulVec_sol V z v
  have hterm : ∀ k ∈ Finset.range p, u (k : ℤ) = 0 := fun k hk ↦ by
    have hk0 := (Finset.sum_eq_zero_iff_of_nonneg
      (f := fun j : ℕ ↦ ‖u (j : ℤ)‖ ^ 2) fun _ _ ↦ sq_nonneg _).mp h0 k hk
    exact norm_eq_zero.mp (sq_eq_zero_iff.mp hk0)
  have h0' : u 0 = 0 := by simpa using hterm 0 (Finset.mem_range.mpr hV.pos)
  have h1' : u 1 = 0 := by
    rcases Nat.lt_or_eq_of_le hV.one_le with hlt | rfl
    · simpa using hterm 1 (Finset.mem_range.mpr hlt)
    · have h1_eq : (transferZSL V z (0 + ((1 : ℕ) : ℤ)) : Mat2ℂ).mulVec v 0 = 0 := by
        have hp1 : ((1 : ℕ) : ℤ) = (1 : ℕ) := rfl
        rw [hp1]
        rw [transferZSL_add_period hV z 0, Matrix.SpecialLinearGroup.coe_mul,
          ← Matrix.mulVec_mulVec, hMv, Matrix.mulVec_smul, Pi.smul_apply, smul_eq_mul]
        simpa [u, U] using congrArg (μ * ·) h0'
      simpa [u, U] using h1_eq
  have hU0 : U 0 = 0 := by
    ext i; fin_cases i
    · exact h0'
    · change U 0 1 = 0
      have hprev : U 0 1 = u (-1) := by simpa [u] using hU_sec (-1)
      rw [hprev]
      have hs0 := hu_sol 0
      change u 1 + u (-1) + (V 0 : ℂ) * u 0 = z * u 0 at hs0
      rw [h0', h1', mul_zero, zero_add, mul_zero, add_zero] at hs0; exact hs0
  exact (by simp [U, transferZSL_zero] : U 0 = v).symm.trans hU0

private lemma floquet_no_unit_eigenvalue_of_im_ne_zero {p : ℕ} {V : ℓ∞ℤ}
    (hV : IsPeriodicPotential p V) {z : ℂ} (hz : z.im ≠ 0) {μ : ℂ}
    (hroot : μ ^ 2 - (transferProd 1 V z p).trace * μ + 1 = 0) : ‖μ‖ ≠ 1 := by
  intro hnorm_μ
  let M : SL2ℂ := transferProdSL V z p
  obtain ⟨v, hv_ne, hMv⟩ := exists_eigenvector_sl2 M μ hroot
  let u : ℤ → ℂ := fun n ↦ (transferZSL V z n : Mat2ℂ).mulVec v 0
  obtain ⟨_, hu_sol⟩ := transferZSL_mulVec_sol V z v
  have hu_per : ∀ n : ℤ, u (n + (p : ℤ)) = μ * u n := fun n ↦ by
    change (transferZSL V z (n + (p : ℤ)) : Mat2ℂ).mulVec v 0 = _
    rw [transferZSL_add_period hV z n, Matrix.SpecialLinearGroup.coe_mul,
      ← Matrix.mulVec_mulVec, hMv, Matrix.mulVec_smul, Pi.smul_apply, smul_eq_mul]
  have hsum_nz : ∑ k ∈ Finset.range p, ‖u (k : ℤ)‖ ^ 2 ≠ 0 := fun h0 ↦
    hv_ne (u_zero_eq_zero_of_period_sum_sq_eq_zero hV v hMv h0)
  have hibp : (z - starRingEnd ℂ z) *
      ∑ k ∈ Finset.range p, (starRingEnd ℂ (u (k : ℤ)) * u (k : ℤ)) = 0 := by
    have hterm_eq : ∀ k : ℕ,
        (z - starRingEnd ℂ z) * (starRingEnd ℂ (u (k : ℤ)) * u (k : ℤ)) =
          (starRingEnd ℂ (u (k : ℤ)) * u ((k : ℤ) + 1) -
            starRingEnd ℂ (u ((k : ℤ) + 1)) * u (k : ℤ)) -
          (starRingEnd ℂ (u ((k : ℤ) - 1)) * u (k : ℤ) -
            starRingEnd ℂ (u (k : ℤ)) * u ((k : ℤ) - 1)) := fun k ↦ by
      have hk := hu_sol (k : ℤ)
      have hkc := congrArg (starRingEnd ℂ) hk
      simp only [map_add, map_mul, Complex.conj_ofReal] at hkc
      have hsub1 : z * u (k : ℤ) - (V (k : ℤ) : ℂ) * u (k : ℤ) =
          u ((k : ℤ) + 1) + u ((k : ℤ) - 1) := by linear_combination -hk
      have hsub2 : starRingEnd ℂ z * starRingEnd ℂ (u (k : ℤ)) -
          (V (k : ℤ) : ℂ) * starRingEnd ℂ (u (k : ℤ)) =
          starRingEnd ℂ (u ((k : ℤ) + 1)) + starRingEnd ℂ (u ((k : ℤ) - 1)) := by
        linear_combination -hkc
      linear_combination starRingEnd ℂ (u (k : ℤ)) * hsub1 - u (k : ℤ) * hsub2
    rw [Finset.mul_sum]; simp_rw [hterm_eq]
    have htel := Finset.sum_range_sub (fun k : ℕ ↦
      starRingEnd ℂ (u ((k : ℤ) - 1)) * u (k : ℤ) -
        starRingEnd ℂ (u (k : ℤ)) * u ((k : ℤ) - 1)) p
    have hshift_eq : ∑ k ∈ Finset.range p,
        ((starRingEnd ℂ (u (k : ℤ)) * u ((k : ℤ) + 1) -
            starRingEnd ℂ (u ((k : ℤ) + 1)) * u (k : ℤ)) -
          (starRingEnd ℂ (u ((k : ℤ) - 1)) * u (k : ℤ) -
            starRingEnd ℂ (u (k : ℤ)) * u ((k : ℤ) - 1))) =
        (starRingEnd ℂ (u ((p : ℤ) - 1)) * u (p : ℤ) -
          starRingEnd ℂ (u (p : ℤ)) * u ((p : ℤ) - 1)) -
        (starRingEnd ℂ (u (-1 : ℤ)) * u 0 - starRingEnd ℂ (u 0) * u (-1 : ℤ)) := by
      convert htel using 1
      · refine Finset.sum_congr rfl fun k _ ↦ ?_
        have hcast2 : ((k + 1 : ℕ) : ℤ) = (k : ℤ) + 1 := by push_cast; ring
        rw [hcast2, add_sub_cancel_right]
      · simp
    rw [hshift_eq, show u (p : ℤ) = μ * u 0 by simpa using hu_per 0,
      show u ((p : ℤ) - 1) = μ * u (-1) by simpa [sub_eq_add_neg, add_comm] using hu_per (-1)]
    have hμconj : starRingEnd ℂ μ * μ = 1 := by
      rw [Complex.conj_mul', hnorm_μ, Complex.ofReal_one, one_pow]
    calc (starRingEnd ℂ (μ * u (-1)) * (μ * u 0) -
            starRingEnd ℂ (μ * u 0) * (μ * u (-1))) -
          (starRingEnd ℂ (u (-1)) * u 0 - starRingEnd ℂ (u 0) * u (-1))
        = (starRingEnd ℂ μ * μ - 1) *
            (starRingEnd ℂ (u (-1)) * u 0 - starRingEnd ℂ (u 0) * u (-1)) := by
            simp only [map_mul]; ring
      _ = 0 := by rw [hμconj, sub_self, zero_mul]
  have hsum_eq : (∑ k ∈ Finset.range p, starRingEnd ℂ (u (k : ℤ)) * u (k : ℤ)) =
      Complex.ofReal (∑ k ∈ Finset.range p, ‖u (k : ℤ)‖ ^ 2) := by
    push_cast; exact Finset.sum_congr rfl fun k _ ↦ Complex.conj_mul' (u (k : ℤ))
  rw [hsum_eq] at hibp
  rcases mul_eq_zero.mp hibp with hzim | hsnz
  · have him := congrArg Complex.im hzim
    simp only [Complex.sub_im, Complex.conj_im, Complex.zero_im] at him
    exact hz (by linarith)
  · exact hsum_nz (Complex.ofReal_eq_zero.mp hsnz)

/-- Existence and uniqueness of the contracting Floquet eigenvalue: for any $p$-periodic potential
$V$ and any $z \in \mathbb{C}$ with $\mathrm{Im}\, z \ne 0$, the monodromy matrix
$M^{(p)}(z; \mathbf{1}, V) \in \mathrm{SL}(2, \mathbb{C})$ has a unique eigenvalue $\mu_+(z)$
with $\|\mu_+(z)\| < 1$. -/
theorem exists_contracting_floquet_eigenvalue {p : ℕ} {V : ℓ∞ℤ}
    (hV : IsPeriodicPotential p V) {z : ℂ} (hz : z.im ≠ 0) :
    ∃! μ : ℂ, ‖μ‖ < 1 ∧ μ ^ 2 - (transferProd 1 V z p).trace * μ + 1 = 0 := by
  let M : SL2ℂ := transferProdSL V z p
  obtain ⟨μ₁, μ₂, hsum, hprod⟩ := exists_sl2_eigenvalues_local M
  have hquad1 : μ₁ ^ 2 - (transferProd 1 V z p).trace * μ₁ + 1 = 0 := by
    change μ₁ ^ 2 - (M : Mat2ℂ).trace * μ₁ + 1 = 0; rw [← hsum]; linear_combination -hprod
  have hquad2 : μ₂ ^ 2 - (transferProd 1 V z p).trace * μ₂ + 1 = 0 := by
    change μ₂ ^ 2 - (M : Mat2ℂ).trace * μ₂ + 1 = 0; rw [← hsum]; linear_combination -hprod
  have hne1 : ‖μ₁‖ ≠ 1 := floquet_no_unit_eigenvalue_of_im_ne_zero hV hz hquad1
  have hnorm_prod : ‖μ₁‖ * ‖μ₂‖ = 1 := by rw [← norm_mul, hprod, norm_one]
  obtain ⟨μ₀, hμ₀_lt, hμ₀_root⟩ :
      ∃ μ₀ : ℂ, ‖μ₀‖ < 1 ∧ μ₀ ^ 2 - (transferProd 1 V z p).trace * μ₀ + 1 = 0 := by
    rcases lt_or_gt_of_ne hne1 with hlt | hgt
    · exact ⟨μ₁, hlt, hquad1⟩
    · exact ⟨μ₂, by nlinarith [norm_nonneg μ₂], hquad2⟩
  refine ⟨μ₀, ⟨hμ₀_lt, hμ₀_root⟩, fun μ ⟨hμ_lt, hμ_root⟩ ↦ ?_⟩
  have hμ₀_ne : μ₀ ≠ 0 := fun h0 ↦ by simp [h0] at hμ₀_root
  have htr : (transferProd 1 V z p).trace = μ₀ + μ₀⁻¹ := by
    have h1 : (transferProd 1 V z p).trace * μ₀ = μ₀ ^ 2 + 1 := by linear_combination -hμ₀_root
    calc (transferProd 1 V z p).trace = ((transferProd 1 V z p).trace * μ₀) * μ₀⁻¹ := by
          rw [mul_assoc, mul_inv_cancel₀ hμ₀_ne, mul_one]
      _ = (μ₀ ^ 2 + 1) * μ₀⁻¹ := by rw [h1]
      _ = μ₀ + μ₀⁻¹ := by field_simp [hμ₀_ne]
  have hfact : (μ - μ₀) * (μ - μ₀⁻¹) = 0 := by
    calc (μ - μ₀) * (μ - μ₀⁻¹) = μ ^ 2 - (μ₀ + μ₀⁻¹) * μ + μ₀ * μ₀⁻¹ := by ring
      _ = μ ^ 2 - (transferProd 1 V z p).trace * μ + 1 := by rw [htr, mul_inv_cancel₀ hμ₀_ne]
      _ = 0 := hμ_root
  rcases mul_eq_zero.mp hfact with h1 | h2
  · exact sub_eq_zero.mp h1
  · exfalso
    have hmul : ‖μ‖ * ‖μ₀‖ = 1 := by
      rw [sub_eq_zero.mp h2, norm_inv, inv_mul_cancel₀ (norm_ne_zero_iff.mpr hμ₀_ne)]
    nlinarith [norm_nonneg μ, norm_nonneg μ₀]

private lemma sl2_eigenvectors_wronskian_ne_zero (M : SL2ℂ) {μ₁ μ₂ : ℂ} (hμ_ne : μ₁ ≠ μ₂)
    {v₁ v₂ : Fin 2 → ℂ} (hv₁ : v₁ ≠ 0) (hv₂ : v₂ ≠ 0)
    (hMv₁ : (M : Mat2ℂ).mulVec v₁ = μ₁ • v₁) (hMv₂ : (M : Mat2ℂ).mulVec v₂ = μ₂ • v₂) :
    v₁ 0 * v₂ 1 - v₁ 1 * v₂ 0 ≠ 0 := by
  intro hW0
  have hcol_dep : ∃ c₁ c₂ : ℂ, (c₁ ≠ 0 ∨ c₂ ≠ 0) ∧ c₁ • v₁ + c₂ • v₂ = 0 := by
    by_cases h0 : v₁ 0 = 0
    · have h1 : v₁ 1 ≠ 0 := fun h1 ↦ hv₁ (funext fun i ↦ by fin_cases i <;> assumption)
      have hm0 : v₂ 0 = 0 := by
        have : -v₁ 1 * v₂ 0 = 0 := by linear_combination hW0 - h0 * v₂ 1
        exact (mul_eq_zero.mp this).resolve_left (neg_ne_zero.mpr h1)
      refine ⟨v₂ 1, -v₁ 1, Or.inr (neg_ne_zero.mpr h1), ?_⟩
      ext i; fin_cases i <;> simp [h0, hm0]; ring
    · refine ⟨v₂ 0, -v₁ 0, Or.inr (neg_ne_zero.mpr h0), ?_⟩
      ext i; fin_cases i <;> simp
      · ring
      · linear_combination -hW0
  obtain ⟨c₁, c₂, hne, hlin⟩ := hcol_dep
  have hMlin : (M : Mat2ℂ).mulVec (c₁ • v₁ + c₂ • v₂) = 0 := by rw [hlin, Matrix.mulVec_zero]
  rw [Matrix.mulVec_add, Matrix.mulVec_smul, Matrix.mulVec_smul, hMv₁, hMv₂,
    smul_smul, smul_smul] at hMlin
  have hsub1 : (c₁ * (μ₁ - μ₂)) • v₁ = 0 := by
    ext i; have hi1 := congrFun hlin i; have hi2 := congrFun hMlin i
    simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul, Pi.zero_apply] at hi1 hi2 ⊢
    linear_combination hi2 - μ₂ * hi1
  have hsub2 : (c₂ * (μ₂ - μ₁)) • v₂ = 0 := by
    ext i; have hi1 := congrFun hlin i; have hi2 := congrFun hMlin i
    simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul, Pi.zero_apply] at hi1 hi2 ⊢
    linear_combination hi2 - μ₁ * hi1
  rcases hne with hc1 | hc2
  · exact hv₁ ((smul_eq_zero.mp hsub1).resolve_left (mul_ne_zero hc1 (sub_ne_zero.mpr hμ_ne)))
  · exact hv₂ ((smul_eq_zero.mp hsub2).resolve_left
      (mul_ne_zero hc2 (sub_ne_zero.mpr hμ_ne.symm)))

/-- Explicit diagonal resolvent formula for $p$-periodic discrete Schrödinger operators: for any
$z \in \mathbb{C}$ with $\mathrm{Im}\, z \ne 0$ and the unique contracting eigenvalue $\mu_+(z)$
of $M^{(p)}(z; \mathbf{1}, V)$,
$\langle \delta_0, (H_V - z I)^{-1} \delta_0 \rangle =
M^{(p)}_{0,1}(z) / (\mu_+(z)^{-1} - \mu_+(z))$. -/
theorem inner_single_zero_resolvent_discreteSchrodinger_of_periodic {p : ℕ} {V : ℓ∞ℤ}
    (hV : IsPeriodicPotential p V) {z μ : ℂ} (hz : z.im ≠ 0) (hμ_lt : ‖μ‖ < 1)
    (hμ_root : μ ^ 2 - (transferProd 1 V z p).trace * μ + 1 = 0) :
    ⟪lp.single 2 (0 : ℤ) (1 : ℂ),
      (-resolvent (discreteSchrodinger V) z) (lp.single 2 (0 : ℤ) (1 : ℂ))⟫_ℂ =
      transferProd 1 V z p 0 1 / (μ⁻¹ - μ) := by
  let M : SL2ℂ := transferProdSL V z p
  have hμ_ne : μ ≠ 0 := fun h0 ↦ by simp [h0] at hμ_root
  have hμ_pos : 0 < ‖μ‖ := norm_pos_iff.mpr hμ_ne
  let μm : ℂ := μ⁻¹
  have hμm_ne : μm ≠ 0 := inv_ne_zero hμ_ne
  have hpm_prod : μ * μm = 1 := mul_inv_cancel₀ hμ_ne
  have hpm_sum : μ + μm = (M : Mat2ℂ).trace := by
    have h1 : (transferProd 1 V z p).trace * μ = μ ^ 2 + 1 := by linear_combination -hμ_root
    change μ + μ⁻¹ = (transferProd 1 V z p).trace
    calc μ + μ⁻¹ = (μ ^ 2 + 1) * μ⁻¹ := by field_simp [hμ_ne]
      _ = ((transferProd 1 V z p).trace * μ) * μ⁻¹ := by rw [h1]
      _ = (transferProd 1 V z p).trace := by rw [mul_assoc, mul_inv_cancel₀ hμ_ne, mul_one]
  have hμ_ne_m : μ ≠ μm := fun h ↦ by
    have hmul : μ * μ = 1 := by conv_rhs => rw [← hpm_prod, ← h]
    have h1 : ‖μ‖ * ‖μ‖ = 1 := by rw [← norm_mul, hmul, norm_one]
    nlinarith [norm_nonneg μ]
  have hroot_m : μm ^ 2 - (M : Mat2ℂ).trace * μm + 1 = 0 := by
    rw [← hpm_sum]; linear_combination -hpm_prod
  obtain ⟨vp, hvp_ne, hMvp⟩ := exists_eigenvector_sl2 M μ hμ_root
  obtain ⟨vm, hvm_ne, hMvm⟩ := exists_eigenvector_sl2 M μm hroot_m
  let Up : ℤ → Fin 2 → ℂ := fun n ↦ (transferZSL V z n : Mat2ℂ).mulVec vp
  let Um : ℤ → Fin 2 → ℂ := fun n ↦ (transferZSL V z n : Mat2ℂ).mulVec vm
  let up : ℤ → ℂ := fun n ↦ Up n 0
  let um : ℤ → ℂ := fun n ↦ Um n 0
  obtain ⟨hUp1, hup_eq⟩ := transferZSL_mulVec_sol V z vp
  obtain ⟨hUm1, hum_eq⟩ := transferZSL_mulVec_sol V z vm
  let W : ℂ := vp 0 * vm 1 - vp 1 * vm 0
  have hW_ne : W ≠ 0 := sl2_eigenvectors_wronskian_ne_zero M hμ_ne_m hvp_ne hvm_ne hMvp hMvm
  have hW_zero : up 0 * um (-1) - up (-1) * um 0 = W := by
    have hp1 : vp 1 = up (-1) := by
      have h1 : Up 0 1 = up (-1) := by simpa [up] using hUp1 (-1)
      have h2 : vp 1 = Up 0 1 := by simp [Up, transferZSL_zero]
      exact h2.trans h1
    have hm1 : vm 1 = um (-1) := by
      have h1 : Um 0 1 = um (-1) := by simpa [um] using hUm1 (-1)
      have h2 : vm 1 = Um 0 1 := by simp [Um, transferZSL_zero]
      exact h2.trans h1
    have hp0 : up 0 = vp 0 := by simp [up, Up, transferZSL_zero]
    have hm0 : um 0 = vm 0 := by simp [um, Um, transferZSL_zero]
    dsimp only [W]; rw [hp1, hm1, ← hp0, ← hm0]
  have hup_floq : ∀ n : ℤ, up n = μ ^ (n / (p : ℤ)) * up (n % (p : ℤ)) := fun n ↦ by
    have hsplit : n = n % (p : ℤ) + (n / (p : ℤ)) * (p : ℤ) := by
      rw [mul_comm, Int.emod_add_mul_ediv]
    change Up n 0 = _; conv_lhs => rw [hsplit]; dsimp only [Up]
    rw [transferZSL_add_int_mul hV z, Matrix.SpecialLinearGroup.coe_mul, ← Matrix.mulVec_mulVec,
      sl2_zpow_mulVec_eigenvector M hμ_ne hMvp, Matrix.mulVec_smul, Pi.smul_apply, smul_eq_mul]
  have hum_floq : ∀ n : ℤ, um n = μm ^ (n / (p : ℤ)) * um (n % (p : ℤ)) := fun n ↦ by
    have hsplit : n = n % (p : ℤ) + (n / (p : ℤ)) * (p : ℤ) := by
      rw [mul_comm, Int.emod_add_mul_ediv]
    change Um n 0 = _; conv_lhs => rw [hsplit]; dsimp only [Um]
    rw [transferZSL_add_int_mul hV z, Matrix.SpecialLinearGroup.coe_mul, ← Matrix.mulVec_mulVec,
      sl2_zpow_mulVec_eigenvector M hμm_ne hMvm, Matrix.mulVec_smul, Pi.smul_apply, smul_eq_mul]
  let C₀ : ℝ := 1 + ∑ r ∈ Finset.range p, (‖up (r : ℤ)‖ + ‖um (r : ℤ)‖)
  have hrem_bd : ∀ n : ℤ, ‖up (n % (p : ℤ))‖ ≤ C₀ ∧ ‖um (n % (p : ℤ))‖ ≤ C₀ := fun n ↦ by
    have hnn := Int.emod_nonneg n (by exact_mod_cast hV.pos.ne' : (p : ℤ) ≠ 0)
    have hlt := Int.emod_lt_of_pos n (by exact_mod_cast hV.pos : (0 : ℤ) < p)
    have htoNat : (n % (p : ℤ)).toNat < p := by omega
    have hle := Finset.single_le_sum (f := fun j : ℕ ↦ ‖up (j : ℤ)‖ + ‖um (j : ℤ)‖)
      (fun _ _ ↦ add_nonneg (norm_nonneg _) (norm_nonneg _)) (Finset.mem_range.mpr htoNat)
    rw [Int.toNat_of_nonneg hnn] at hle
    exact ⟨by linarith [norm_nonneg (um (n % (p : ℤ)))],
      by linarith [norm_nonneg (up (n % (p : ℤ)))]⟩
  let φ : ℤ → ℂ := fun n ↦ W⁻¹ * (if 0 ≤ n then up n * um 0 else um n * up 0)
  let γ : ℝ := -Real.log ‖μ‖ / (p : ℝ)
  have hpR_pos : 0 < (p : ℝ) := Nat.cast_pos.mpr hV.pos
  have hγ_pos : 0 < γ := div_pos (neg_pos.mpr (Real.log_neg hμ_pos hμ_lt)) hpR_pos
  have hμ_exp : ∀ m : ℤ, ‖μ‖ ^ m = Real.exp (-γ * (p : ℝ) * (m : ℝ)) := fun m ↦ by
    rw [← Real.rpow_intCast, Real.rpow_def_of_pos hμ_pos]; congr 1
    dsimp only [γ]; field_simp [hpR_pos.ne']
  let C_exp : ℝ := ‖W‖⁻¹ * C₀ * (‖up 0‖ + ‖um 0‖ + 1) * Real.exp (γ * (p : ℝ))
  have hφ_decay : ∀ n : ℤ, ‖φ n‖ ≤ C_exp * Real.exp (-γ * |(n : ℝ)|) := fun n ↦ by
    change ‖W⁻¹ * if 0 ≤ n then up n * um 0 else um n * up 0‖ ≤ _
    rw [norm_mul, norm_inv]
    have hdiv_mod : (p : ℤ) * (n / (p : ℤ)) + n % (p : ℤ) = n := Int.mul_ediv_add_emod n (p : ℤ)
    have hmod_nn : 0 ≤ n % (p : ℤ) := Int.emod_nonneg n (by exact_mod_cast hV.pos.ne')
    have hmod_lt : n % (p : ℤ) < (p : ℤ) := Int.emod_lt_of_pos n (by exact_mod_cast hV.pos)
    split_ifs with hn
    · rw [norm_mul, hup_floq n, norm_mul, norm_zpow, hμ_exp]
      have hp_mul : (n : ℝ) - (p : ℝ) ≤ (p : ℝ) * ((n / (p : ℤ) : ℤ) : ℝ) := by
        exact_mod_cast (show n - (p : ℤ) ≤ (p : ℤ) * (n / (p : ℤ)) by omega)
      have hexp_le : Real.exp (-γ * (p : ℝ) * ((n / (p : ℤ) : ℤ) : ℝ)) ≤
          Real.exp (γ * (p : ℝ)) * Real.exp (-γ * |(n : ℝ)|) := by
        rw [← Real.exp_add, abs_of_nonneg (by exact_mod_cast hn)]
        exact Real.exp_le_exp.mpr (by nlinarith)
      calc ‖W‖⁻¹ * (Real.exp (-γ * (p : ℝ) * ((n / (p : ℤ) : ℤ) : ℝ)) * ‖up (n % (p : ℤ))‖ *
            ‖um 0‖)
          ≤ ‖W‖⁻¹ * (Real.exp (γ * (p : ℝ)) * Real.exp (-γ * |(n : ℝ)|) * C₀ *
              (‖up 0‖ + ‖um 0‖ + 1)) := by
            gcongr
            · exact (hrem_bd n).1
            · linarith [norm_nonneg (up 0)]
        _ = C_exp * Real.exp (-γ * |(n : ℝ)|) := by dsimp only [C_exp]; ring
    · have hn_neg : n < 0 := not_le.mp hn
      rw [norm_mul, hum_floq n, norm_mul, norm_zpow, show ‖μm‖ = ‖μ‖⁻¹ from norm_inv μ,
        inv_zpow, ← zpow_neg, hμ_exp]
      have hneg_le : -n ≤ (p : ℤ) * (-(n / (p : ℤ))) := by
        have hsum := hdiv_mod
        have hmp : n % (p : ℤ) < (p : ℤ) := hmod_lt
        linarith
      have hp_mul : -(n : ℝ) ≤ (p : ℝ) * ((-(n / (p : ℤ)) : ℤ) : ℝ) := by
        exact_mod_cast hneg_le
      have hexp_le : Real.exp (-γ * (p : ℝ) * ((-(n / (p : ℤ)) : ℤ) : ℝ)) ≤
          Real.exp (γ * (p : ℝ)) * Real.exp (-γ * |(n : ℝ)|) := by
        rw [← Real.exp_add, abs_of_neg (by exact_mod_cast hn_neg)]
        exact Real.exp_le_exp.mpr (by nlinarith [mul_pos hγ_pos hpR_pos])
      calc ‖W‖⁻¹ * (Real.exp (-γ * (p : ℝ) * ((-(n / (p : ℤ)) : ℤ) : ℝ)) * ‖um (n % (p : ℤ))‖ *
            ‖up 0‖)
          ≤ ‖W‖⁻¹ * (Real.exp (γ * (p : ℝ)) * Real.exp (-γ * |(n : ℝ)|) * C₀ *
              (‖up 0‖ + ‖um 0‖ + 1)) := by
            gcongr
            · exact (hrem_bd n).2
            · linarith [norm_nonneg (um 0)]
        _ = C_exp * Real.exp (-γ * |(n : ℝ)|) := by dsimp only [C_exp]; ring
  let φL2 : ℓ²ℤ := ⟨φ, memℓp_two_of_exp_decay hγ_pos hφ_decay⟩
  have hφ_pos : ∀ m : ℤ, 0 ≤ m → φ m = W⁻¹ * (up m * um 0) := fun m hm ↦ by
    dsimp only [φ]; rw [ite_eq_left_iff.mpr fun h ↦ absurd hm h]
  have hφ_neg : ∀ m : ℤ, m ≤ 0 → φ m = W⁻¹ * (um m * up 0) := fun m hm ↦ by
    rcases hm.eq_or_lt with rfl | hlt
    · dsimp only [φ]; rw [ite_eq_left_iff.mpr fun h ↦ absurd le_rfl h]; ring
    · dsimp only [φ]; rw [ite_eq_right_iff.mpr fun h ↦ absurd h (not_le.mpr hlt)]
  have hsol_δ0 : (algebraMap ℂ (ℓ²ℤ →L[ℂ] ℓ²ℤ) z - discreteSchrodinger V) φL2 =
      -lp.single 2 (0 : ℤ) (1 : ℂ) := by
    ext n
    have hL : ((algebraMap ℂ (ℓ²ℤ →L[ℂ] ℓ²ℤ) z - discreteSchrodinger V) φL2) n =
        z * φ n - (φ (n + 1) + (V n : ℂ) * φ n + φ (n - 1)) := by
      change ((algebraMap ℂ (ℓ²ℤ →L[ℂ] ℓ²ℤ) z) φL2 - discreteSchrodinger V φL2) n = _
      rw [FunLike.coe_sub, Pi.sub_apply, discreteSchrodinger_apply]
      rfl
    rw [hL]
    change _ = -lp.single (E := fun _ : ℤ ↦ ℂ) 2 (0 : ℤ) (1 : ℂ) n
    rcases lt_trichotomy n 0 with hneg | rfl | hpos
    · rw [hφ_neg n hneg.le, hφ_neg (n + 1) (by omega), hφ_neg (n - 1) (by omega),
        lp.single_apply_ne _ _ _ hneg.ne, neg_zero]
      linear_combination (-W⁻¹ * up 0) * hum_eq n
    · simp only [lp.single_apply_self]
      have h1 : φ 1 = W⁻¹ * (up 1 * um 0) := hφ_pos 1 (by omega)
      have h0 : φ 0 = W⁻¹ * (up 0 * um 0) := hφ_pos 0 le_rfl
      have hm1 : φ (-1) = W⁻¹ * (um (-1) * up 0) := hφ_neg (-1) (by omega)
      rw [show (0 : ℤ) + 1 = 1 by rfl, show (0 : ℤ) - 1 = -1 by rfl, h1, h0, hm1]
      have hup0 := hup_eq 0
      change up (0 + 1) + up (0 - 1) + (V 0 : ℂ) * up 0 = z * up 0 at hup0
      rw [show (0 : ℤ) + 1 = 1 by rfl, show (0 : ℤ) - 1 = -1 by rfl] at hup0
      have hcalc : (z - (V 0 : ℂ)) * (up 0 * um 0) - up 1 * um 0 - um (-1) * up 0 = -W := by
        linear_combination um 0 * (-hup0) - hW_zero
      calc z * (W⁻¹ * (up 0 * um 0)) -
            (W⁻¹ * (up 1 * um 0) + (V 0 : ℂ) * (W⁻¹ * (up 0 * um 0)) + W⁻¹ * (um (-1) * up 0))
          = W⁻¹ * ((z - (V 0 : ℂ)) * (up 0 * um 0) - up 1 * um 0 - um (-1) * up 0) := by ring
        _ = W⁻¹ * (-W) := by rw [hcalc]
        _ = -1 := by rw [mul_neg, inv_mul_cancel₀ hW_ne]
    · rw [hφ_pos (n + 1) (by omega), hφ_pos n hpos.le, hφ_pos (n - 1) (by omega),
        lp.single_apply_ne _ _ _ hpos.ne', neg_zero]
      linear_combination (-W⁻¹ * um 0) * hup_eq n
  have hnotMem : z ∉ spectrum ℂ (discreteSchrodinger V) := fun hm ↦ by
    have hT : IsSelfAdjoint (discreteSchrodinger V) := by
      rw [discreteSchrodinger_def]; exact isSelfAdjoint_jacobiOperator 1 V
    exact hz (by simpa using congrArg Complex.im (hT.mem_spectrum_eq_re hm))
  have hu : IsUnit (algebraMap ℂ (ℓ²ℤ →L[ℂ] ℓ²ℤ) z - discreteSchrodinger V) :=
    spectrum.notMem_iff.mp hnotMem
  let R_op : ℓ²ℤ →L[ℂ] ℓ²ℤ := resolvent (discreteSchrodinger V) z
  have hinv : R_op * (algebraMap ℂ (ℓ²ℤ →L[ℂ] ℓ²ℤ) z - discreteSchrodinger V) = 1 :=
    Ring.inverse_mul_cancel (algebraMap ℂ (ℓ²ℤ →L[ℂ] ℓ²ℤ) z - discreteSchrodinger V) hu
  have hres_δ0 : (-R_op) (lp.single 2 (0 : ℤ) (1 : ℂ)) = φL2 := by
    have hmul : R_op ((algebraMap ℂ (ℓ²ℤ →L[ℂ] ℓ²ℤ) z - discreteSchrodinger V) φL2) =
        R_op (-lp.single 2 (0 : ℤ) (1 : ℂ)) := congrArg R_op hsol_δ0
    have hmul1 : (R_op * (algebraMap ℂ (ℓ²ℤ →L[ℂ] ℓ²ℤ) z - discreteSchrodinger V)) φL2 =
      -(R_op (lp.single 2 (0 : ℤ) (1 : ℂ))) := hmul.trans (map_neg R_op _)
    rw [hinv] at hmul1
    change φL2 = -(R_op (lp.single 2 (0 : ℤ) (1 : ℂ))) at hmul1
    exact hmul1.symm
  rw [hres_δ0, lp.inner_single_left]
  have hφ0 : (φL2 0 : ℂ) = W⁻¹ * (vp 0 * vm 0) := by
    change φ 0 = _; simp [φ, up, um, Up, Um, transferZSL_zero]
  rw [hφ0]
  simp only [inner, star_one, mul_one]
  have hrow_p : (M : Mat2ℂ) 0 0 * vp 0 + (M : Mat2ℂ) 0 1 * vp 1 = μ * vp 0 := by
    simpa [Matrix.mulVec, dotProduct, Fin.sum_univ_two] using congrFun hMvp 0
  have hrow_m : (M : Mat2ℂ) 0 0 * vm 0 + (M : Mat2ℂ) 0 1 * vm 1 = μm * vm 0 := by
    simpa [Matrix.mulVec, dotProduct, Fin.sum_univ_two] using congrFun hMvm 0
  have hkey : (M : Mat2ℂ) 0 1 * W = (μ⁻¹ - μ) * (vp 0 * vm 0) := by
    dsimp only [W, μm]; linear_combination vp 0 * hrow_m - vm 0 * hrow_p
  have hM01 : transferProd 1 V z p 0 1 = (M : Mat2ℂ) 0 1 := rfl
  rw [hM01]
  have hdiff_ne : μ⁻¹ - μ ≠ 0 := by simpa [μm] using sub_ne_zero.mpr hμ_ne_m.symm
  rw [eq_div_iff hdiff_ne]
  calc W⁻¹ * (vp 0 * vm 0) * (μ⁻¹ - μ)
      = W⁻¹ * ((μ⁻¹ - μ) * (vp 0 * vm 0)) := by ring
    _ = W⁻¹ * ((M : Mat2ℂ) 0 1 * W) := by rw [hkey]
    _ = (M : Mat2ℂ) 0 1 := by rw [mul_comm _ W, inv_mul_cancel_left₀ hW_ne]

end JacobiOperator
