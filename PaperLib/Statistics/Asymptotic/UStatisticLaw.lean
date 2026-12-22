module

public import PaperLib.Statistics.Asymptotic.UStatistic
public import Mathlib.MeasureTheory.Function.ConditionalExpectation.Basic
public import Mathlib.Probability.Independence.InfinitePi
public import TauCeti.Probability.Exchangeability.PathSpace.Exchangeable.Sigma
public import TauCeti.Probability.HasLaw

import TauCeti.MeasureTheory.Function.ConditionalExpectation
import TauCeti.Probability.Exchangeability.PathSpace.HewittSavage
import TauCeti.Probability.Independence.InfinitePi
import TauCeti.Probability.Martingale.Convergence

/-!
# Korolyuk–Borovskich Strong Law of Large Numbers for $U$-Statistics

This module establishes the almost-sure strong law of large numbers for Hoeffding's complete
ordered $U$-statistics `ProbabilityTheory.orderedUStatistic` under sole first-moment
integrability $L^1(\alpha^{\otimes k})$, following Hoeffding (1961) and Korolyuk and Borovskich
(*Theory of $U$-Statistics*, Kluwer, 1994, Corollary 3.1.1):

1. **Kernel symmetrization**: `ProbabilityTheory.symmetrizeKernel` averages a real order-$k$
   kernel $\Phi : (\mathrm{Fin}\,k \to S) \to \mathbb{R}$ over $\mathfrak{S}_k$, preserving
   measurability, product-measure integrability and expectation, and `orderedUStatistic` for
   every sample index type.
2. **Prefix-permutation reverse filtration**: `ProbabilityTheory.prefixPermSigma` forms the
   antitone family $(\mathcal{G}_n)_{n \in \mathbb{N}}$ of path-space sub-$\sigma$-algebras
   invariant under coordinate permutations of $\mathbb{N}$ fixing $\{n, n + 1, \dots\}$, whose
   infimum equals the exchangeable $\sigma$-algebra `TauCeti.Probability.exchangeableSigma`.
   For $k \le n$, `orderedUStatistic` on the first $n$ path coordinates equals the conditional
   expectation of the symmetrized kernel evaluation given $\mathcal{G}_n$ almost surely under
   $\alpha^{\otimes \mathbb{N}}$.
3. **Strong law of large numbers**: combining Lévy's downward reverse-martingale convergence
   theorem with the Hewitt–Savage zero-one law yields almost-sure convergence of
   `orderedUStatistic` to $\int \Phi\,\mathrm{d}\alpha^{\otimes k}$ both on canonical path space
   $\alpha^{\otimes \mathbb{N}}$ and for general i.i.d. sequences on probability spaces.
4. **Concrete witnesses**: non-degenerate Gaussian multiplicative pair-kernel convergence on
   $\mathbb{R}$ and finite-sample $n < k$ boundary separation.

## Main declarations

- `ProbabilityTheory.symmetrizeKernel`, `ProbabilityTheory.symmetrizeKernel_def`,
  `ProbabilityTheory.symmetrizeKernel_apply`, `ProbabilityTheory.symmetrizeKernel_eq_self`,
  `ProbabilityTheory.isSymmetricKernel_symmetrizeKernel`,
  `ProbabilityTheory.measurable_symmetrizeKernel`,
  `ProbabilityTheory.integrable_symmetrizeKernel_pi`,
  `ProbabilityTheory.integral_symmetrizeKernel_pi`,
  `ProbabilityTheory.orderedUStatistic_symmetrizeKernel`: kernel symmetrization and invariance.
- `ProbabilityTheory.prefixPermSigma`, `ProbabilityTheory.prefixPermSigma_def`,
  `ProbabilityTheory.mem_prefixPermSigma_iff`, `ProbabilityTheory.prefixPermSigma_le`,
  `ProbabilityTheory.antitone_prefixPermSigma`,
  `ProbabilityTheory.iInf_prefixPermSigma_eq_exchangeableSigma`,
  `ProbabilityTheory.iInf_prefixPermSigma_le_exchangeableSigma`,
  `ProbabilityTheory.measurable_prefixPermSigma_orderedUStatistic`,
  `ProbabilityTheory.orderedUStatistic_ae_eq_condExp_prefixPermSigma`: reverse-martingale API.
- `ProbabilityTheory.ae_tendsto_orderedUStatistic_infinitePi`,
  `ProbabilityTheory.ae_tendsto_orderedUStatistic_of_iIndepFun`,
  `ProbabilityTheory.ae_tendsto_orderedUStatistic_of_identDistrib`: strong law of large numbers.
- `ProbabilityTheory.orderedUStatistic_fin_of_lt`,
  `ProbabilityTheory.ae_tendsto_orderedUStatistic_mul_gaussianReal`,
  `ProbabilityTheory.orderedUStatistic_lt_eq_zero_and_ae_tendsto_one`: concrete witnesses.

## References

* Wei Liu, Liming Wu, *Large deviations for empirical measures of mean field Gibbs measures*,
  arXiv:1804.02071 (2018) (source licensed under CC0 1.0).
-/

public section

open Filter MeasureTheory Set
open scoped ENNReal NNReal Topology

namespace ProbabilityTheory

private lemma integral_comp_mp {Ω₁ Ω₂ : Type*} [MeasurableSpace Ω₁] [MeasurableSpace Ω₂]
    {ν₁ : Measure Ω₁} {ν₂ : Measure Ω₂} {f : Ω₁ → Ω₂} (hf : MeasurePreserving f ν₁ ν₂)
    {g : Ω₂ → ℝ} (hg : AEStronglyMeasurable g ν₂) :
    ∫ x, g (f x) ∂ν₁ = ∫ y, g y ∂ν₂ := by
  rw [← hf.map_eq]
  exact (integral_map hf.measurable.aemeasurable (by rwa [hf.map_eq])).symm

/-! ### 1. Kernel Symmetrization -/

section Symmetrization

/-- The permutation symmetrization
$\widetilde{\Phi}(y) = (k!)^{-1} \sum_{\sigma \in \mathfrak{S}_k} \Phi(y \circ \sigma)$
of an order-$k$ real kernel $\Phi : (\mathrm{Fin}\,k \to S) \to \mathbb{R}$. -/
noncomputable def symmetrizeKernel {k : ℕ} {S : Type*} (Φ : (Fin k → S) → ℝ)
    (y : Fin k → S) : ℝ :=
  (k.factorial : ℝ)⁻¹ * ∑ σ : Equiv.Perm (Fin k), Φ (y ∘ σ)

/-- Defining formula for `ProbabilityTheory.symmetrizeKernel`. -/
lemma symmetrizeKernel_def {k : ℕ} {S : Type*} (Φ : (Fin k → S) → ℝ) :
    symmetrizeKernel Φ =
      fun y ↦ (k.factorial : ℝ)⁻¹ * ∑ σ : Equiv.Perm (Fin k), Φ (y ∘ σ) := by rfl

@[simp, grind =]
lemma symmetrizeKernel_apply {k : ℕ} {S : Type*} (Φ : (Fin k → S) → ℝ) (y : Fin k → S) :
    symmetrizeKernel Φ y = (k.factorial : ℝ)⁻¹ * ∑ σ : Equiv.Perm (Fin k), Φ (y ∘ σ) := by rfl

/-- If $\Phi$ is already a symmetric kernel, `symmetrizeKernel Φ` equals $\Phi$. -/
theorem symmetrizeKernel_eq_self {k : ℕ} {S : Type*} {Φ : (Fin k → S) → ℝ}
    (hΦ : IsSymmetricKernel Φ) :
    symmetrizeKernel Φ = Φ := by
  ext y
  have hne : (k.factorial : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr k.factorial_ne_zero
  simp only [symmetrizeKernel_apply, hΦ _ y, Finset.sum_const, Finset.card_univ,
    Fintype.card_perm, Fintype.card_fin, nsmul_eq_mul, ← mul_assoc, inv_mul_cancel₀ hne,
    one_mul]

/-- The permutation symmetrization `symmetrizeKernel Φ` is symmetric for every kernel $\Phi$. -/
theorem isSymmetricKernel_symmetrizeKernel {k : ℕ} {S : Type*} (Φ : (Fin k → S) → ℝ) :
    IsSymmetricKernel (symmetrizeKernel Φ) := by
  intro τ y
  simp only [symmetrizeKernel_apply]
  refine congrArg ((k.factorial : ℝ)⁻¹ * ·) ?_
  exact Fintype.sum_equiv (Equiv.mulLeft τ)
    (fun σ ↦ Φ ((y ∘ τ) ∘ σ)) (fun σ ↦ Φ (y ∘ σ)) fun _ ↦ rfl

/-- Measurability of `symmetrizeKernel Φ` from measurability of $\Phi$. -/
theorem measurable_symmetrizeKernel {k : ℕ} {S : Type*} [MeasurableSpace S]
    {Φ : (Fin k → S) → ℝ} (hΦ : Measurable Φ) :
    Measurable (symmetrizeKernel Φ) := by
  rw [symmetrizeKernel_def]
  refine Measurable.const_mul ?_ _
  refine Finset.measurable_sum Finset.univ fun σ _ ↦ ?_
  exact hΦ.comp (Measurable.of_eval fun i ↦ measurable_pi_apply (σ i))

private lemma measurePreserving_pi_perm {k : ℕ} {S : Type*} [MeasurableSpace S]
    (α : Measure S) [SigmaFinite α] (σ : Equiv.Perm (Fin k)) :
    MeasurePreserving (fun y : Fin k → S ↦ y ∘ σ)
      (Measure.pi fun _ : Fin k ↦ α) (Measure.pi fun _ : Fin k ↦ α) := by
  convert measurePreserving_piCongrLeft (α := fun _ : Fin k ↦ S)
    (μ := fun _ : Fin k ↦ α) σ.symm using 1
  ext y i
  simp [MeasurableEquiv.coe_piCongrLeft, Equiv.piCongrLeft]

/-- If $\Phi \in L^1(\alpha^{\otimes k})$ for a $\sigma$-finite measure $\alpha$, then
`symmetrizeKernel Φ` is integrable under $\alpha^{\otimes k}$. -/
theorem integrable_symmetrizeKernel_pi {k : ℕ} {S : Type*} [MeasurableSpace S]
    {α : Measure S} [SigmaFinite α] {Φ : (Fin k → S) → ℝ}
    (hΦ_int : Integrable Φ (Measure.pi fun _ : Fin k ↦ α)) :
    Integrable (symmetrizeKernel Φ) (Measure.pi fun _ : Fin k ↦ α) := by
  rw [symmetrizeKernel_def]
  exact (integrable_finsetSum Finset.univ fun σ _ ↦
    (measurePreserving_pi_perm α σ).integrable_comp_of_integrable hΦ_int).const_mul _

/-- Symmetrizing an integrable order-$k$ kernel $\Phi \in L^1(\alpha^{\otimes k})$ preserves its
expectation under any $\sigma$-finite product measure $\alpha^{\otimes k}$. -/
theorem integral_symmetrizeKernel_pi {k : ℕ} {S : Type*} [MeasurableSpace S]
    {α : Measure S} [SigmaFinite α] {Φ : (Fin k → S) → ℝ}
    (hΦ_int : Integrable Φ (Measure.pi fun _ : Fin k ↦ α)) :
    ∫ y, symmetrizeKernel Φ y ∂(Measure.pi fun _ : Fin k ↦ α) =
      ∫ y, Φ y ∂(Measure.pi fun _ : Fin k ↦ α) := by
  have hne : (k.factorial : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr k.factorial_ne_zero
  have hint_σ : ∀ σ : Equiv.Perm (Fin k),
      Integrable (fun y : Fin k → S ↦ Φ (y ∘ σ)) (Measure.pi fun _ : Fin k ↦ α) :=
    fun σ ↦ (measurePreserving_pi_perm α σ).integrable_comp_of_integrable hΦ_int
  have heval_σ : ∀ σ : Equiv.Perm (Fin k),
      ∫ y, Φ (y ∘ σ) ∂(Measure.pi fun _ : Fin k ↦ α) =
        ∫ y, Φ y ∂(Measure.pi fun _ : Fin k ↦ α) :=
    fun σ ↦ integral_comp_mp (measurePreserving_pi_perm α σ) hΦ_int.aestronglyMeasurable
  simp only [symmetrizeKernel_apply]
  rw [integral_const_mul, integral_finsetSum Finset.univ fun σ _ ↦ hint_σ σ]
  simp_rw [heval_σ, Finset.sum_const, Finset.card_univ, Fintype.card_perm, Fintype.card_fin,
    nsmul_eq_mul, ← mul_assoc, inv_mul_cancel₀ hne, one_mul]

/-- Replacing an order-$k$ kernel $\Phi$ by `symmetrizeKernel Φ` leaves `orderedUStatistic`
unchanged for every finite sample $x : \kappa \to S$. -/
@[simp]
theorem orderedUStatistic_symmetrizeKernel {k : ℕ} {κ S : Type*} [Fintype κ]
    (Φ : (Fin k → S) → ℝ) (x : κ → S) :
    orderedUStatistic (symmetrizeKernel Φ) x = orderedUStatistic Φ x := by
  have hne : (k.factorial : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr k.factorial_ne_zero
  have hsum : ∀ s : Finset (Equiv.Perm (Fin k)),
      orderedUStatistic (fun y ↦ ∑ σ ∈ s, Φ (y ∘ σ)) x =
        ∑ σ ∈ s, orderedUStatistic (fun y ↦ Φ (y ∘ σ)) x := by
    classical
    intro s
    induction s using Finset.induction_on with
    | empty => simp [orderedUStatistic_def]
    | @insert a s ha ih =>
      simp_rw [Finset.sum_insert ha]
      rw [orderedUStatistic_add, ih]
  rw [symmetrizeKernel_def]
  simp_rw [← smul_eq_mul]
  rw [orderedUStatistic_smul, hsum]
  simp only [orderedUStatistic_kernel_comp_equiv, Finset.sum_const, Finset.card_univ,
    Fintype.card_perm, Fintype.card_fin, nsmul_eq_mul, smul_eq_mul, ← mul_assoc,
    inv_mul_cancel₀ hne, one_mul]

end Symmetrization

/-! ### 2. Prefix-Permutation Reverse Filtration and Conditional Expectation Representation -/

section PrefixPermFiltration

/-- The sub-$\sigma$-algebra $\mathcal{G}_n$ of measurable events $B \subseteq S^\mathbb{N}$
invariant under every coordinate permutation $\pi \in \mathfrak{S}(\mathbb{N})$ that fixes all
indices $m \ge n$. -/
@[implicit_reducible]
def prefixPermSigma (S : Type*) [MeasurableSpace S] (n : ℕ) : MeasurableSpace (ℕ → S) :=
  ⨅ π : {π : Equiv.Perm ℕ // ∀ m, n ≤ m → π m = m},
    MeasurableSpace.invariants (fun ω i ↦ ω (π.val i))

/-- Defining formula for `ProbabilityTheory.prefixPermSigma`. -/
lemma prefixPermSigma_def (S : Type*) [MeasurableSpace S] (n : ℕ) :
    prefixPermSigma S n =
      ⨅ π : {π : Equiv.Perm ℕ // ∀ m, n ≤ m → π m = m},
        MeasurableSpace.invariants (fun ω i ↦ ω (π.val i)) := by rfl

/-- An event $B \subseteq S^\mathbb{N}$ is `prefixPermSigma S n`-measurable if and only if it is
ambiently measurable and fixed under preimage by every $\pi : \mathrm{Equiv.Perm}\,\mathbb{N}$
fixing $\{n, n + 1, \dots\}$. -/
@[simp]
theorem mem_prefixPermSigma_iff {S : Type*} [MeasurableSpace S] {n : ℕ} {B : Set (ℕ → S)} :
    MeasurableSet[prefixPermSigma S n] B ↔
      MeasurableSet B ∧
        ∀ π : Equiv.Perm ℕ, (∀ m, n ≤ m → π m = m) → (fun ω i ↦ ω (π i)) ⁻¹' B = B := by
  rw [prefixPermSigma_def, MeasurableSpace.measurableSet_iInf]
  constructor
  · intro hB
    refine ⟨?_, fun π hπ ↦ (MeasurableSpace.measurableSet_invariants.mp (hB ⟨π, hπ⟩)).2⟩
    exact (MeasurableSpace.invariants_le (fun ω (i : ℕ) ↦ ω i)) B (hB ⟨1, fun _ _ ↦ rfl⟩)
  · rintro ⟨hB_meas, hB_inv⟩ ⟨π, hπ⟩
    exact MeasurableSpace.measurableSet_invariants.mpr ⟨hB_meas, hB_inv π hπ⟩

/-- Every `prefixPermSigma S n` is a sub-$\sigma$-algebra of the product $\sigma$-algebra on
$S^\mathbb{N}$. -/
theorem prefixPermSigma_le (S : Type*) [MeasurableSpace S] (n : ℕ) :
    prefixPermSigma S n ≤ (inferInstance : MeasurableSpace (ℕ → S)) :=
  fun _ hB ↦ (mem_prefixPermSigma_iff.mp hB).1

/-- The family `n ↦ prefixPermSigma S n` is antitone: $\mathcal{G}_{n_2} \le \mathcal{G}_{n_1}$
whenever $n_1 \le n_2$. -/
theorem antitone_prefixPermSigma (S : Type*) [MeasurableSpace S] :
    Antitone (prefixPermSigma S) := by
  intro n₁ n₂ hn B hB
  rcases mem_prefixPermSigma_iff.mp hB with ⟨hB_meas, hB_inv⟩
  exact mem_prefixPermSigma_iff.mpr ⟨hB_meas, fun π hπ ↦ hB_inv π fun m hm ↦ hπ m (hn.trans hm)⟩

/-- The intersection $\bigsqcap_{n \in \mathbb{N}} \mathcal{G}_n$ of the prefix-permutation
$\sigma$-algebras equals the exchangeable $\sigma$-algebra `TauCeti.Probability.exchangeableSigma`
on $S^\mathbb{N}$. -/
theorem iInf_prefixPermSigma_eq_exchangeableSigma (S : Type*) [MeasurableSpace S] :
    (⨅ n, prefixPermSigma S n) = TauCeti.Probability.exchangeableSigma S := by
  ext B
  rw [MeasurableSpace.measurableSet_iInf, TauCeti.Probability.mem_exchangeableSigma_iff]
  constructor
  · intro hB
    refine ⟨(mem_prefixPermSigma_iff.mp (hB 0)).1, fun π hπ ↦ ?_⟩
    obtain ⟨N, hN⟩ := TauCeti.eventually_eq_self_of_finite_compl_fixedBy hπ
    exact (mem_prefixPermSigma_iff.mp (hB N)).2 π hN
  · rintro ⟨hB_meas, hB_inv⟩ n
    refine mem_prefixPermSigma_iff.mpr ⟨hB_meas, fun π hπ ↦ ?_⟩
    exact hB_inv π (TauCeti.finite_compl_fixedBy_of_eventually_eq_self ⟨n, hπ⟩)

/-- The infimum $\bigsqcap_{n \in \mathbb{N}} \mathcal{G}_n$ is contained in
`TauCeti.Probability.exchangeableSigma`. -/
theorem iInf_prefixPermSigma_le_exchangeableSigma (S : Type*) [MeasurableSpace S] :
    (⨅ n, prefixPermSigma S n) ≤ TauCeti.Probability.exchangeableSigma S :=
  (iInf_prefixPermSigma_eq_exchangeableSigma S).le

private def restrictPermToFin {n : ℕ} (π : Equiv.Perm ℕ) (hπ : ∀ m, n ≤ m → π m = m) :
    Equiv.Perm (Fin n) where
  toFun i := ⟨π i.val, by
    by_contra hge
    have hi : π i.val = i.val := π.injective (hπ (π i.val) (Nat.le_of_not_lt hge))
    exact hge (by rw [hi]; exact i.isLt)⟩
  invFun i := ⟨π.symm i.val, by
    by_contra hge
    have hfix : π (π.symm i.val) = π.symm i.val := hπ (π.symm i.val) (Nat.le_of_not_lt hge)
    rw [π.apply_symm_apply] at hfix
    exact hge (by rw [← hfix]; exact i.isLt)⟩
  left_inv i := Fin.ext (π.symm_apply_apply i.val)
  right_inv i := Fin.ext (π.apply_symm_apply i.val)

private lemma measurable_orderedUStatistic_prefix {S : Type*} [MeasurableSpace S] {k : ℕ}
    {Φ : (Fin k → S) → ℝ} (hΦ_meas : Measurable Φ) (n : ℕ) :
    Measurable (fun ω : ℕ → S ↦ orderedUStatistic Φ (fun i : Fin n ↦ ω i)) := by
  simp only [orderedUStatistic_def, smul_eq_mul]
  refine Measurable.const_mul ?_ _
  refine Finset.measurable_sum Finset.univ fun e _ ↦ ?_
  exact hΦ_meas.comp (Measurable.of_eval fun j ↦ measurable_pi_apply (e j).val)

/-- For any measurable kernel $\Phi : (\mathrm{Fin}\,k \to S) \to \mathbb{R}$ and
$n \in \mathbb{N}$, the observable $\omega \mapsto U_n(\Phi; (\omega_0, \dots, \omega_{n-1}))$
is measurable with respect to `prefixPermSigma S n`. -/
theorem measurable_prefixPermSigma_orderedUStatistic {S : Type*} [MeasurableSpace S]
    {k : ℕ} {Φ : (Fin k → S) → ℝ} (hΦ_meas : Measurable Φ) (n : ℕ) :
    @Measurable (ℕ → S) ℝ (prefixPermSigma S n) _
      (fun ω ↦ orderedUStatistic Φ (fun i : Fin n ↦ ω i)) := by
  intro s hs
  refine mem_prefixPermSigma_iff.mpr ⟨measurable_orderedUStatistic_prefix hΦ_meas n hs, ?_⟩
  intro π hπ
  ext ω
  simp only [mem_preimage]
  let σ : Equiv.Perm (Fin n) := restrictPermToFin π hπ
  have hrew : (fun i : Fin n ↦ ω (π i.val)) = (fun i : Fin n ↦ ω i.val) ∘ σ := rfl
  rw [hrew, orderedUStatistic_comp_equiv]

private lemma measurePreserving_infinitePi_sel {S : Type*} [MeasurableSpace S]
    (α : Measure S) [IsProbabilityMeasure α] {m : ℕ} {φ : Fin m → ℕ} (hφ : Function.Injective φ) :
    MeasurePreserving (fun (ω : ℕ → S) (i : Fin m) ↦ ω (φ i))
      (Measure.infinitePi fun _ : ℕ ↦ α) (Measure.pi fun _ : Fin m ↦ α) := by
  refine ⟨Measurable.of_eval fun i ↦ measurable_pi_apply (φ i), ?_⟩
  have hind : iIndepFun (fun (i : Fin m) (ω : ℕ → S) ↦ ω (φ i))
      (Measure.infinitePi fun _ : ℕ ↦ α) :=
    (TauCeti.Probability.iIndepFun_eval_infinitePi (fun _ : ℕ ↦ α)).precomp hφ
  rw [hind.map_fun_eq_pi_map fun i ↦ (measurable_pi_apply (φ i)).aemeasurable]
  congr 1; funext i
  exact Measure.infinitePi_map_eval (fun _ : ℕ ↦ α) (φ i)

/-- **Reverse-martingale conditional expectation representation of `orderedUStatistic`.**
For $k \le n$ and a measurable integrable kernel $\Phi \in L^1(\alpha^{\otimes k})$ on a
probability space $(S, \alpha)$, $\omega \mapsto U_n(\Phi; (\omega_0, \dots, \omega_{n-1}))$
equals the conditional expectation of $\omega \mapsto \widetilde{\Phi}(\omega_0, \dots,
\omega_{k-1})$ given `prefixPermSigma S n` almost surely under $\alpha^{\otimes \mathbb{N}}$. -/
theorem orderedUStatistic_ae_eq_condExp_prefixPermSigma {S : Type*} [MeasurableSpace S]
    (α : Measure S) [IsProbabilityMeasure α] {k n : ℕ} (hkn : k ≤ n)
    {Φ : (Fin k → S) → ℝ} (hΦ_meas : Measurable Φ)
    (hΦ_int : Integrable Φ (Measure.pi fun _ : Fin k ↦ α)) :
    (fun ω : ℕ → S ↦ orderedUStatistic Φ (fun i : Fin n ↦ ω i))
      =ᵐ[Measure.infinitePi fun _ : ℕ ↦ α]
      (Measure.infinitePi fun _ : ℕ ↦ α)[
        fun ω ↦ symmetrizeKernel Φ (fun i : Fin k ↦ ω i) | prefixPermSigma S n] := by
  set Pα : Measure (ℕ → S) := Measure.infinitePi fun _ : ℕ ↦ α
  set Ψ : (Fin k → S) → ℝ := symmetrizeKernel Φ
  set f : (ℕ → S) → ℝ := fun ω ↦ Ψ (fun i : Fin k ↦ ω i)
  set g : (ℕ → S) → ℝ := fun ω ↦ orderedUStatistic Ψ (fun i : Fin n ↦ ω i)
  have hΨ_meas : Measurable Ψ := measurable_symmetrizeKernel hΦ_meas
  have hΨ_int : Integrable Ψ (Measure.pi fun _ : Fin k ↦ α) :=
    integrable_symmetrizeKernel_pi hΦ_int
  have hf_int : Integrable f Pα :=
    (measurePreserving_infinitePi_sel α Fin.val_injective).integrable_comp_of_integrable hΨ_int
  have hg_int : Integrable g Pα :=
    (measurePreserving_infinitePi_sel α Fin.val_injective).integrable_comp_of_integrable
      (integrable_orderedUStatistic_pi α hΨ_int)
  have hg_eq : (fun ω : ℕ → S ↦ orderedUStatistic Φ (fun i : Fin n ↦ ω i)) = g := by
    ext ω; exact (orderedUStatistic_symmetrizeKernel Φ _).symm
  have hg_meas : StronglyMeasurable[prefixPermSigma S n] g :=
    (measurable_prefixPermSigma_orderedUStatistic hΨ_meas n).stronglyMeasurable
  rw [hg_eq]
  refine ae_eq_condExp_of_forall_setIntegral_eq (prefixPermSigma_le S n) hf_int
    (fun _ _ _ ↦ hg_int.integrableOn) (fun B hB _ ↦ ?_) hg_meas.aestronglyMeasurable
  rcases mem_prefixPermSigma_iff.mp hB with ⟨hB_meas, hB_inv⟩
  have hint_e : ∀ e : Fin k ↪ Fin n,
      IntegrableOn (fun ω : ℕ → S ↦ Ψ (fun i : Fin k ↦ ω (e i).val)) B Pα := fun e ↦
    ((measurePreserving_infinitePi_sel α
      (Fin.val_injective.comp e.injective)).integrable_comp_of_integrable hΨ_int).integrableOn
  have heval_e : ∀ e : Fin k ↪ Fin n,
      ∫ ω in B, Ψ (fun i : Fin k ↦ ω (e i).val) ∂Pα = ∫ ω in B, f ω ∂Pα := by
    intro e
    let e₀ : Fin k ↪ Fin n := Fin.castLEEmb hkn
    obtain ⟨σ, hσ⟩ := Equiv.Perm.exists_extending_pair e₀ e e₀.injective e.injective
    let π : Equiv.Perm ℕ := Equiv.Perm.viaFintypeEmbedding σ Fin.valEmbedding
    have hπ_fix : ∀ m, n ≤ m → π m = m := fun m hm ↦ by
      refine Equiv.Perm.viaFintypeEmbedding_apply_notMem_range _ _ ?_
      rintro ⟨j, rfl⟩
      exact j.isLt.not_ge hm
    have hπ_emb : ∀ i : Fin k, π i.val = (e i).val := fun i ↦ by
      have hi : i.val = Fin.valEmbedding (e₀ i) := rfl
      rw [hi, Equiv.Perm.viaFintypeEmbedding_apply_image, hσ i]
      rfl
    let T : (ℕ → S) → (ℕ → S) := fun ω m ↦ ω (π m)
    have hmpT : MeasurePreserving T Pα Pα :=
      ⟨Measurable.of_eval fun m ↦ measurable_pi_apply (π m),
        Measure.map_infinitePi_infinitePi_of_inj (P := fun _ : ℕ ↦ α) π.injective⟩
    have hTB : T ⁻¹' B = B := hB_inv π hπ_fix
    have hpoint : (fun ω : ℕ → S ↦ B.indicator (fun ω' ↦ Ψ (fun i : Fin k ↦ ω' (e i).val)) ω) =
        fun ω ↦ (B.indicator f) (T ω) := by
      ext ω
      by_cases hω : ω ∈ B
      · have hTω : T ω ∈ B := by rwa [← mem_preimage, hTB]
        simp [indicator_of_mem hω, indicator_of_mem hTω, f, T, hπ_emb]
      · have hTω : T ω ∉ B := by rwa [← mem_preimage, hTB]
        simp [indicator_of_notMem hω, indicator_of_notMem hTω]
    rw [← integral_indicator hB_meas, ← integral_indicator hB_meas, hpoint]
    exact integral_comp_mp hmpT (hf_int.indicator hB_meas).aestronglyMeasurable
  have hcard_ne : ((Fintype.card (Fin k ↪ Fin n) : ℕ) : ℝ) ≠ 0 :=
    Nat.cast_ne_zero.mpr (Fintype.card_pos_iff.mpr ⟨Fin.castLEEmb hkn⟩).ne'
  simp only [g, orderedUStatistic_def, Function.comp_def, smul_eq_mul]
  rw [integral_const_mul, integral_finsetSum Finset.univ fun e _ ↦ hint_e e]
  simp_rw [heval_e, Finset.sum_const, Finset.card_univ, nsmul_eq_mul, ← mul_assoc,
    inv_mul_cancel₀ hcard_ne, one_mul]

end PrefixPermFiltration

/-! ### 3. Korolyuk–Borovskich Strong Law of Large Numbers for $U$-Statistics -/

section StrongLaw

/-- **Korolyuk–Borovskich Strong Law of Large Numbers on canonical path space.**
For any probability measure $\alpha$ on $(S, \mathcal{A})$ and measurable integrable kernel
$\Phi \in L^1(\alpha^{\otimes k})$, the sequence $U_n(\Phi; (\omega_0, \dots, \omega_{n-1}))$
converges almost surely under $\alpha^{\otimes \mathbb{N}}$ to
$\int \Phi\,\mathrm{d}\alpha^{\otimes k}$ as $n \to \infty$. -/
theorem ae_tendsto_orderedUStatistic_infinitePi {S : Type*} [MeasurableSpace S]
    (α : Measure S) [IsProbabilityMeasure α] {k : ℕ} {Φ : (Fin k → S) → ℝ}
    (hΦ_meas : Measurable Φ) (hΦ_int : Integrable Φ (Measure.pi fun _ : Fin k ↦ α)) :
    ∀ᵐ ω ∂(Measure.infinitePi fun _ : ℕ ↦ α),
      Tendsto (fun n : ℕ ↦ orderedUStatistic Φ (fun i : Fin n ↦ ω i))
        atTop (𝓝 (∫ y, Φ y ∂(Measure.pi fun _ : Fin k ↦ α))) := by
  set Pα : Measure (ℕ → S) := Measure.infinitePi fun _ : ℕ ↦ α
  set f : (ℕ → S) → ℝ := fun ω ↦ symmetrizeKernel Φ (fun i : Fin k ↦ ω i)
  have hae_rep : ∀ᵐ ω ∂Pα, ∀ n, k ≤ n →
      orderedUStatistic Φ (fun i : Fin n ↦ ω i) = Pα[f | prefixPermSigma S n] ω := by
    rw [ae_all_iff]
    intro n
    by_cases hkn : k ≤ n
    · filter_upwards [orderedUStatistic_ae_eq_condExp_prefixPermSigma α hkn hΦ_meas hΦ_int]
        with ω hω _ using hω
    · exact Eventually.of_forall fun _ h ↦ (hkn h).elim
  have hae_levy : ∀ᵐ ω ∂Pα,
      Tendsto (fun n : ℕ ↦ Pα[f | prefixPermSigma S n] ω)
        atTop (𝓝 (Pα[f | ⨅ n, prefixPermSigma S n] ω)) :=
    tendsto_ae_condExp_iInf (antitone_prefixPermSigma S) (prefixPermSigma_le S 0) f
  have htriv : ∀ s, MeasurableSet[⨅ n, prefixPermSigma S n] s → Pα s = 0 ∨ Pα s = 1 := fun s hs ↦
    TauCeti.Probability.exchangeableSigma_trivial_of_infinitePi ⟨α, inferInstance⟩
      (iInf_prefixPermSigma_le_exchangeableSigma S s hs)
  have hiInf_le : (⨅ n, prefixPermSigma S n) ≤ (inferInstance : MeasurableSpace (ℕ → S)) :=
    (iInf_prefixPermSigma_le_exchangeableSigma S).trans TauCeti.Probability.exchangeableSigma_le
  have hae_const : Pα[f | ⨅ n, prefixPermSigma S n] =ᵐ[Pα] fun _ ↦ ∫ ω, f ω ∂Pα :=
    TauCeti.MeasureTheory.condExp_ae_eq_integral_of_forall_zero_or_one hiInf_le htriv f
  have hint_f : ∫ ω, f ω ∂Pα = ∫ y, Φ y ∂(Measure.pi fun _ : Fin k ↦ α) := by
    have hmp := measurePreserving_infinitePi_sel α (m := k) Fin.val_injective
    have hΨ_int := integrable_symmetrizeKernel_pi hΦ_int
    exact (integral_comp_mp hmp hΨ_int.aestronglyMeasurable).trans
      (integral_symmetrizeKernel_pi hΦ_int)
  filter_upwards [hae_rep, hae_levy, hae_const] with ω hrep hlevy hconst
  rw [← hint_f, ← hconst]
  exact hlevy.congr' (eventually_atTop.mpr ⟨k, fun n hn ↦ (hrep n hn).symm⟩)

/-- **Korolyuk–Borovskich Strong Law of Large Numbers for $U$-Statistics (`HasLaw` form).**
Let $(X_m)_{m \in \mathbb{N}}$ be independent $S$-valued random variables on $(\Omega, P)$ each
having law $\alpha$, and let $\Phi : (\mathrm{Fin}\,k \to S) \to \mathbb{R}$ be measurable and
$\alpha^{\otimes k}$-integrable. Then $U_n(\Phi; (X_0(\omega), \dots, X_{n-1}(\omega)))$ converges
$P$-almost surely to $\int \Phi\,\mathrm{d}\alpha^{\otimes k}$. -/
theorem ae_tendsto_orderedUStatistic_of_iIndepFun {Ω S : Type*} [MeasurableSpace Ω]
    [MeasurableSpace S] {P : Measure Ω} {α : Measure S} {X : ℕ → Ω → S}
    (hind : iIndepFun X P) (hX : ∀ m, HasLaw (X m) α P) {k : ℕ} {Φ : (Fin k → S) → ℝ}
    (hΦ_meas : Measurable Φ) (hΦ_int : Integrable Φ (Measure.pi fun _ : Fin k ↦ α)) :
    ∀ᵐ ω ∂P,
      Tendsto (fun n : ℕ ↦ orderedUStatistic Φ (fun i : Fin n ↦ X i ω))
        atTop (𝓝 (∫ y, Φ y ∂(Measure.pi fun _ : Fin k ↦ α))) := by
  have hP : IsProbabilityMeasure P := hind.isProbabilityMeasure
  have hα : IsProbabilityMeasure α := (hX 0).isProbabilityMeasure_iff.mp hP
  have hpath : HasLaw (fun ω m ↦ X m ω) (Measure.infinitePi fun _ : ℕ ↦ α) P :=
    hind.hasLaw_infinitePi hX (aemeasurable_pi_iff.2 fun m ↦ (hX m).aemeasurable)
  have hmeas : Measurable (fun x : ℕ → S ↦
      Tendsto (fun n : ℕ ↦ orderedUStatistic Φ (fun i : Fin n ↦ x i))
        atTop (𝓝 (∫ y, Φ y ∂(Measure.pi fun _ : Fin k ↦ α)))) :=
    measurableSet_setOfPred.mp (measurableSet_tendsto_fun
      (fun n ↦ measurable_orderedUStatistic_prefix hΦ_meas n) measurable_const)
  exact (hpath.ae_iff hmeas).mpr (ae_tendsto_orderedUStatistic_infinitePi α hΦ_meas hΦ_int)

/-- **Korolyuk–Borovskich Strong Law of Large Numbers for $U$-Statistics (`IdentDistrib` form).**
For an independent sequence $(X_m)_{m \in \mathbb{N}}$ with $X_m \stackrel{d}{=} X_0$ under $P$
and a measurable kernel $\Phi \in L^1((P \circ X_0^{-1})^{\otimes k})$, the ordered $U$-statistics
converge $P$-almost surely to $\int \Phi\,\mathrm{d}(P \circ X_0^{-1})^{\otimes k}$. -/
theorem ae_tendsto_orderedUStatistic_of_identDistrib {Ω S : Type*} [MeasurableSpace Ω]
    [MeasurableSpace S] {P : Measure Ω} {X : ℕ → Ω → S}
    (hind : iIndepFun X P) (hident : ∀ m, IdentDistrib (X m) (X 0) P P)
    {k : ℕ} {Φ : (Fin k → S) → ℝ} (hΦ_meas : Measurable Φ)
    (hΦ_int : Integrable Φ (Measure.pi fun _ : Fin k ↦ P.map (X 0))) :
    ∀ᵐ ω ∂P,
      Tendsto (fun n : ℕ ↦ orderedUStatistic Φ (fun i : Fin n ↦ X i ω))
        atTop (𝓝 (∫ y, Φ y ∂(Measure.pi fun _ : Fin k ↦ P.map (X 0)))) :=
  ae_tendsto_orderedUStatistic_of_iIndepFun hind
    (fun m ↦ ⟨(hident m).aemeasurable_fst, (hident m).map_eq⟩) hΦ_meas hΦ_int

end StrongLaw

/-! ### 4. Non-Degenerate Gaussian and Boundary Witnesses -/

section Witnesses

/-- Whenever the sample size $n$ is strictly smaller than the kernel order $k$, no injective map
$\mathrm{Fin}\,k \hookrightarrow \mathrm{Fin}\,n$ exists and `orderedUStatistic` vanishes. -/
theorem orderedUStatistic_fin_of_lt {k n : ℕ} (hnk : n < k) {S E : Type*}
    [AddCommMonoid E] [Module ℝ E] (Φ : (Fin k → S) → E) (x : Fin n → S) :
    orderedUStatistic Φ x = 0 := by
  have hempty : IsEmpty (Fin k ↪ Fin n) := ⟨fun e ↦ by
    have hcard := Fintype.card_le_of_injective e e.injective
    simp only [Fintype.card_fin] at hcard
    exact hnk.not_ge hcard⟩
  exact orderedUStatistic_of_isEmpty Φ x

/-- **Non-degenerate Gaussian pair-kernel witness on $\mathbb{R}$**: under
$(\mathcal{N}(1, 1))^{\otimes \mathbb{N}}$, the order-$2$ multiplicative $U$-statistic
$U_n(y_0 y_1; (\omega_0, \dots, \omega_{n-1}))$ converges almost surely to $1$. -/
theorem ae_tendsto_orderedUStatistic_mul_gaussianReal :
    ∀ᵐ ω ∂(Measure.infinitePi fun _ : ℕ ↦ gaussianReal 1 1),
      Tendsto (fun n : ℕ ↦ orderedUStatistic (fun y : Fin 2 → ℝ ↦ y 0 * y 1)
        (fun i : Fin n ↦ ω i)) atTop (𝓝 1) := by
  let Φ : (Fin 2 → ℝ) → ℝ := fun y ↦ y 0 * y 1
  have hΦ_meas : Measurable Φ := (measurable_pi_apply 0).mul (measurable_pi_apply 1)
  have hm0 : MemLp (fun y : Fin 2 → ℝ ↦ y 0) 2 (Measure.pi fun _ : Fin 2 ↦ gaussianReal 1 1) :=
    (memLp_id_gaussianReal 2).comp_measurePreserving
      (measurePreserving_eval (fun _ : Fin 2 ↦ gaussianReal 1 1) 0)
  have hm1 : MemLp (fun y : Fin 2 → ℝ ↦ y 1) 2 (Measure.pi fun _ : Fin 2 ↦ gaussianReal 1 1) :=
    (memLp_id_gaussianReal 2).comp_measurePreserving
      (measurePreserving_eval (fun _ : Fin 2 ↦ gaussianReal 1 1) 1)
  have hΦ_int : Integrable Φ (Measure.pi fun _ : Fin 2 ↦ gaussianReal 1 1) :=
    hm0.integrable_mul hm1
  have hmean : ∫ y, Φ y ∂(Measure.pi fun _ : Fin 2 ↦ gaussianReal 1 1) = 1 := by
    simp_rw [show ∀ y : Fin 2 → ℝ,
      Φ y = (fun p : ℝ × ℝ ↦ p.1 * p.2) (MeasurableEquiv.finTwoArrow y) from fun _ ↦ rfl]
    rw [(measurePreserving_finTwoArrow (gaussianReal 1 1)).integral_comp'
      (g := fun p : ℝ × ℝ ↦ p.1 * p.2),
      integral_prod_mul (f := fun x : ℝ ↦ x) (g := fun y : ℝ ↦ y),
      integral_id_gaussianReal, mul_one]
  simpa only [Φ, hmean] using
    ae_tendsto_orderedUStatistic_infinitePi (gaussianReal 1 1) hΦ_meas hΦ_int

/-- **Finite-sample $n < k$ boundary vs. asymptotic limit witness on $\mathbb{R}$**: for the
order-$2$ pair kernel $\Phi(y) = y_0 y_1$ under $\mathcal{N}(1, 1)$, every sample path evaluates
to $U_n(\Phi) = 0$ for all $n < 2$, whereas $U_n(\Phi) \to 1 \ne 0$ almost surely as
$n \to \infty$. -/
theorem orderedUStatistic_lt_eq_zero_and_ae_tendsto_one :
    (∀ (ω : ℕ → ℝ) {n : ℕ}, n < 2 →
      orderedUStatistic (fun y : Fin 2 → ℝ ↦ y 0 * y 1) (fun i : Fin n ↦ ω i) = 0) ∧
    (∀ᵐ ω ∂(Measure.infinitePi fun _ : ℕ ↦ gaussianReal 1 1),
      Tendsto (fun n : ℕ ↦ orderedUStatistic (fun y : Fin 2 → ℝ ↦ y 0 * y 1)
        (fun i : Fin n ↦ ω i)) atTop (𝓝 1)) :=
  ⟨fun ω _ hn ↦ orderedUStatistic_fin_of_lt hn _ (fun i ↦ ω i),
    ae_tendsto_orderedUStatistic_mul_gaussianReal⟩

end Witnesses

end ProbabilityTheory
