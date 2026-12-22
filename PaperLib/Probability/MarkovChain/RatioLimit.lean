module

public import PaperLib.Probability.MarkovChain.SpectralRadius

/-!
# Strong Aperiodicity and the Kingman–Orey–Gerl Markov Chain Ratio Limit Theorem

For a transition kernel $\kappa$ on a measurable space $(S, \mathcal{S})$, the **strong return
times** of $\kappa$ are the positive step counts $n \ge 1$ whose uniform diagonal lower bound
$\inf_{x \in S} \kappa^n(x, \{x\})$ is strictly positive. The kernel $\kappa$ is **strongly
aperiodic** (`ProbabilityTheory.Kernel.IsStronglyAperiodic`) when the greatest common divisor of
its strong return times equals $1$. Strong aperiodicity implies `Nonempty S` and aperiodicity
(`ProbabilityTheory.Kernel.IsAperiodic`), holds automatically for $\alpha$-lazy kernels
($\alpha > 0$) on nonempty finite-kernel spaces and for aperiodic finite-state kernels, and
provides the uniform diagonal minorization needed for the Kingman–Orey–Gerl ratio limit theorem
$$\lim_{n \to \infty} \frac{\kappa^{n+1}(x, \{y\})}{\kappa^n(x, \{y\})} = \rho(\kappa, x)$$
on every irreducible strongly aperiodic Markov chain (`ProbabilityTheory.Kernel.spectralRadius`).

## Main declarations

- `ProbabilityTheory.Kernel.strongReturnTimes`, `strongReturnTimes_def`,
  `mem_strongReturnTimes_iff`, `nonempty_of_mem_strongReturnTimes`,
  `mem_strongReturnTimes_iff_exists`, `strongReturnTimes_subset_returnLengths`,
  `add_mem_strongReturnTimes`.
- `ProbabilityTheory.Kernel.IsStronglyAperiodic`, `isStronglyAperiodic_def`,
  `isStronglyAperiodic_iff`, `IsStronglyAperiodic.nonempty`, `IsStronglyAperiodic.isAperiodic`,
  `IsStronglyAperiodic.eventually_mem_strongReturnTimes`,
  `IsStronglyAperiodic.of_pos_iInf_apply_singleton_self`, `IsStronglyAperiodic.lazyKernel`,
  `IsStronglyAperiodic.stdLazyKernel`, `IsAperiodic.isStronglyAperiodic_of_finite`,
  `IsStronglyAperiodic.tendsto_div_pow_apply_singleton`.
- `ProbabilityTheory.Kernel.isStronglyAperiodic_stdLazyKernel_cycleKernel_two`,
  `tendsto_div_pow_stdLazyKernel_cycleKernel_two`,
  `exists_nontrivial_stronglyAperiodic_ratioLimit_witness`,
  `not_isStronglyAperiodic_cycleKernel_two`, `div_pow_cycleKernel_two_eq_zero`,
  `spectralRadius_cycleKernel_two`, `not_tendsto_div_pow_cycleKernel_two`.

## References

* Wolfgang Woess, *Some old and basic facts about random walks on groups*, arXiv:2209.00319
  (2022) (source licensed under CC BY 4.0).
-/

@[expose] public section

open Filter MeasureTheory ProbabilityTheory Set
open scoped ENNReal Topology

namespace ProbabilityTheory.Kernel

/-! ### 1. Strong return times and strong aperiodicity -/

section StrongAperiodicity

variable {S : Type*} [MeasurableSpace S]

/-- The set of **strong return times** of `κ`: positive integers `n ≥ 1` for which the uniform
diagonal return probability `⨅ x : S, ((κ ^ n) x {x}).toReal` is strictly positive. -/
noncomputable def strongReturnTimes (κ : Kernel S S) : Set ℕ :=
  {n : ℕ | 0 < n ∧ 0 < ⨅ x : S, ((κ ^ n) x {x}).toReal}

/-- Definitional unfolding of `ProbabilityTheory.Kernel.strongReturnTimes`. -/
theorem strongReturnTimes_def (κ : Kernel S S) :
    κ.strongReturnTimes = {n : ℕ | 0 < n ∧ 0 < ⨅ x : S, ((κ ^ n) x {x}).toReal} := rfl

/-- Membership characterization for `ProbabilityTheory.Kernel.strongReturnTimes`. -/
@[simp, grind =]
theorem mem_strongReturnTimes_iff (κ : Kernel S S) (n : ℕ) :
    n ∈ κ.strongReturnTimes ↔ 0 < n ∧ 0 < ⨅ x : S, ((κ ^ n) x {x}).toReal := Iff.rfl

/-- Having any strong return time forces the state space to be nonempty (since `ℝ` has
`⨅ x : Empty, ... = 0`). -/
theorem nonempty_of_mem_strongReturnTimes {κ : Kernel S S} {n : ℕ}
    (hn : n ∈ κ.strongReturnTimes) : Nonempty S := by
  by_contra h; rw [not_nonempty_iff] at h
  have hinf := ((mem_strongReturnTimes_iff κ n).mp hn).2
  rw [Real.iInf_of_isEmpty] at hinf; exact lt_irrefl 0 hinf

/-- On a nonempty state space, `n ∈ κ.strongReturnTimes` iff `n ≥ 1` and there exists a uniform
positive lower bound `c > 0` for `((κ ^ n) x {x}).toReal`. -/
theorem mem_strongReturnTimes_iff_exists [Nonempty S] (κ : Kernel S S) (n : ℕ) :
    n ∈ κ.strongReturnTimes ↔
      0 < n ∧ ∃ c : ℝ, 0 < c ∧ ∀ x : S, c ≤ ((κ ^ n) x {x}).toReal := by
  rw [mem_strongReturnTimes_iff]
  refine and_congr_right fun _ ↦ ⟨fun hinf ↦ ⟨_, hinf, fun x ↦
    ciInf_le ⟨0, fun _ ⟨y, hy⟩ ↦ hy ▸ ENNReal.toReal_nonneg⟩ x⟩,
    fun ⟨_, hc, hle⟩ ↦ lt_of_lt_of_le hc (le_ciInf hle)⟩

/-- Every strong return time of `κ` belongs to the return-length set of every state `x`. -/
theorem strongReturnTimes_subset_returnLengths (κ : Kernel S S) (x : S) :
    κ.strongReturnTimes ⊆ κ.returnLengths x := fun n hn ↦ by
  have hne : Nonempty S := nonempty_of_mem_strongReturnTimes hn
  obtain ⟨hn_pos, c, hc_pos, hle⟩ := (mem_strongReturnTimes_iff_exists κ n).mp hn
  exact mem_returnLengths.mpr ⟨hn_pos, (ENNReal.toReal_pos_iff.mp (hc_pos.trans_le (hle x))).1⟩

/-- For any finite kernel, the strong return times are closed under addition. -/
theorem add_mem_strongReturnTimes {κ : Kernel S S} [IsFiniteKernel κ] {m n : ℕ}
    (hm : m ∈ κ.strongReturnTimes) (hn : n ∈ κ.strongReturnTimes) :
    m + n ∈ κ.strongReturnTimes := by
  have hne : Nonempty S := nonempty_of_mem_strongReturnTimes hm
  obtain ⟨hm_pos, c₁, hc₁, hle₁⟩ := (mem_strongReturnTimes_iff_exists κ m).mp hm
  obtain ⟨_, c₂, hc₂, hle₂⟩ := (mem_strongReturnTimes_iff_exists κ n).mp hn
  refine (mem_strongReturnTimes_iff_exists κ (m + n)).mpr
    ⟨Nat.add_pos_left hm_pos n, c₁ * c₂, mul_pos hc₁ hc₂, fun x ↦ ?_⟩
  refine (mul_le_mul (hle₁ x) (hle₂ x) hc₂.le ENNReal.toReal_nonneg).trans ?_
  rw [← ENNReal.toReal_mul]
  exact ENNReal.toReal_mono (measure_ne_top _ _)
    (pow_apply_singleton_mul_le_pow_add_apply κ m n x x)

/-- A transition kernel `κ` is **strongly aperiodic** when the greatest common divisor of its
strong return times is `1`. -/
def IsStronglyAperiodic (κ : Kernel S S) : Prop := Nat.setGcd κ.strongReturnTimes = 1

/-- Definitional unfolding of `ProbabilityTheory.Kernel.IsStronglyAperiodic`. -/
theorem isStronglyAperiodic_def (κ : Kernel S S) :
    κ.IsStronglyAperiodic = (Nat.setGcd κ.strongReturnTimes = 1) := rfl

/-- Characterization of `ProbabilityTheory.Kernel.IsStronglyAperiodic`. -/
@[simp, grind =]
theorem isStronglyAperiodic_iff (κ : Kernel S S) :
    κ.IsStronglyAperiodic ↔ Nat.setGcd κ.strongReturnTimes = 1 := Iff.rfl

/-- Every strongly aperiodic kernel lives on a nonempty state space. -/
theorem IsStronglyAperiodic.nonempty {κ : Kernel S S} (hκ : κ.IsStronglyAperiodic) :
    Nonempty S := by
  by_cases hempty : κ.strongReturnTimes = ∅
  · rw [isStronglyAperiodic_iff, hempty, Nat.setGcd_eq_zero_iff.mpr fun _ h ↦ False.elim h] at hκ
    omega
  · obtain ⟨n, hn⟩ := Set.ne_empty_iff_nonempty.mp hempty
    exact nonempty_of_mem_strongReturnTimes hn

/-- Every strongly aperiodic kernel is aperiodic. -/
theorem IsStronglyAperiodic.isAperiodic {κ : Kernel S S} (hκ : κ.IsStronglyAperiodic) :
    κ.IsAperiodic := by
  rw [isAperiodic_iff]; intro x
  have hdvd : κ.period x ∣ Nat.setGcd κ.strongReturnTimes := by
    rw [period_def]; exact Nat.setGcd_mono (strongReturnTimes_subset_returnLengths κ x)
  rw [(isStronglyAperiodic_iff κ).mp hκ] at hdvd; exact Nat.dvd_one.mp hdvd

/-- For a strongly aperiodic finite kernel, every sufficiently large integer is a strong return
time. -/
theorem IsStronglyAperiodic.eventually_mem_strongReturnTimes {κ : Kernel S S} [IsFiniteKernel κ]
    (hκ : κ.IsStronglyAperiodic) : ∀ᶠ m in atTop, m ∈ κ.strongReturnTimes :=
  Nat.eventually_mem_of_setGcd_eq_one (fun _ ha _ hb ↦ add_mem_strongReturnTimes ha hb)
    ((isStronglyAperiodic_iff κ).mp hκ)

/-- A kernel with positive uniform one-step diagonal return probability is strongly aperiodic. -/
theorem IsStronglyAperiodic.of_pos_iInf_apply_singleton_self {κ : Kernel S S}
    (h : 0 < ⨅ x : S, (κ x {x}).toReal) : κ.IsStronglyAperiodic :=
  (isStronglyAperiodic_iff κ).mpr <| Nat.dvd_one.mp <| Nat.setGcd_dvd_of_mem <|
    (mem_strongReturnTimes_iff κ 1).mpr ⟨one_pos, by simpa only [pow_one] using h⟩

/-- For `α > 0` on a nonempty state space, the `α`-lazy kernel of any finite kernel is strongly
aperiodic. -/
theorem IsStronglyAperiodic.lazyKernel (κ : Kernel S S) [IsFiniteKernel κ] [Nonempty S]
    {α : ℝ} (hα : 0 < α) : (κ.lazyKernel α).IsStronglyAperiodic :=
  IsStronglyAperiodic.of_pos_iInf_apply_singleton_self (lt_of_lt_of_le hα (le_ciInf fun x ↦ by
    simpa only [ENNReal.toReal_ofReal hα.le] using
      ENNReal.toReal_mono (measure_ne_top _ _) (ofReal_le_lazyKernel_apply_singleton_self κ α x)))

/-- On a nonempty state space, the standard lazy kernel of any finite kernel is strongly
aperiodic. -/
theorem IsStronglyAperiodic.stdLazyKernel (κ : Kernel S S) [IsFiniteKernel κ] [Nonempty S] :
    κ.stdLazyKernel.IsStronglyAperiodic :=
  stdLazyKernel_def κ ▸ IsStronglyAperiodic.lazyKernel κ (by norm_num)

/-- On a nonempty finite state space, every aperiodic finite kernel is strongly aperiodic. -/
theorem IsAperiodic.isStronglyAperiodic_of_finite {κ : Kernel S S} [Finite S] [Nonempty S]
    [IsFiniteKernel κ] (hκ : κ.IsAperiodic) : κ.IsStronglyAperiodic := by
  classical
  have hfintype : Fintype S := Fintype.ofFinite S
  have hall : ∀ᶠ n in atTop, ∀ x : S, 0 < (κ ^ n) x {x} := Filter.eventually_all.mpr fun x ↦
    eventually_pos_pow_apply_singleton_self_of_period_eq_one (isAperiodic_iff.mp hκ x)
  obtain ⟨N, hN⟩ := eventually_atTop.mp (hall.and (eventually_ge_atTop 1))
  have hmem : ∀ n ≥ N, n ∈ κ.strongReturnTimes := fun n hn ↦ by
    obtain ⟨x₀, _, hx₀⟩ :=
      Finset.univ.exists_min_image (fun x : S ↦ ((κ ^ n) x {x}).toReal) Finset.univ_nonempty
    exact (mem_strongReturnTimes_iff_exists κ n).mpr ⟨(hN n hn).2, ((κ ^ n) x₀ {x₀}).toReal,
      ENNReal.toReal_pos ((hN n hn).1 x₀).ne' (measure_ne_top _ _),
      fun x ↦ hx₀ x (Finset.mem_univ x)⟩
  have hdvd : Nat.setGcd κ.strongReturnTimes ∣ Nat.gcd N (N + 1) := Nat.dvd_gcd
    (Nat.setGcd_dvd_of_mem (hmem N le_rfl)) (Nat.setGcd_dvd_of_mem (hmem (N + 1) (Nat.le_succ N)))
  rw [(Nat.coprime_self_add_right.mpr (Nat.coprime_one_right N)).gcd_eq_one] at hdvd
  exact (isStronglyAperiodic_iff κ).mpr (Nat.dvd_one.mp hdvd)

end StrongAperiodicity

/-! ### 2. Real substochastic matrix algebra -/

section SubstochasticMatrices

private def IsSubstochastic {S : Type*} (A : S → S → ℝ) : Prop :=
  (∀ u v, 0 ≤ A u v) ∧ ∀ u, Summable (A u) ∧ ∑' v, A u v ≤ 1

private lemma IsSubstochastic.nonneg {S : Type*} {A : S → S → ℝ} (hA : IsSubstochastic A)
    (u v : S) : 0 ≤ A u v := hA.1 u v

private lemma IsSubstochastic.summable {S : Type*} {A : S → S → ℝ} (hA : IsSubstochastic A)
    (u : S) : Summable (A u) := (hA.2 u).1

private lemma IsSubstochastic.tsum_le_one {S : Type*} {A : S → S → ℝ} (hA : IsSubstochastic A)
    (u : S) : ∑' v, A u v ≤ 1 := (hA.2 u).2

private lemma IsSubstochastic.le_one {S : Type*} {A : S → S → ℝ} (hA : IsSubstochastic A)
    (u v : S) : A u v ≤ 1 :=
  (Summable.le_tsum (hA.summable u) v fun w _ ↦ hA.nonneg u w).trans (hA.tsum_le_one u)

private noncomputable def matId {S : Type*} (u v : S) : ℝ := by
  classical exact if u = v then 1 else 0

private lemma matId_substochastic (S : Type*) : IsSubstochastic (matId (S := S)) := by
  classical
  refine ⟨fun u v ↦ by simp only [matId]; split_ifs <;> norm_num, fun u ↦
    ⟨summable_of_ne_finset_zero (s := {u}) fun v hv ↦ by
      simp [matId, Ne.symm (Finset.mem_singleton.not.mp hv)],
    by rw [tsum_eq_single u fun v hv ↦ by simp [matId, Ne.symm hv]]; simp [matId]⟩⟩

private noncomputable def matMul {S : Type*} (A B : S → S → ℝ) (u v : S) : ℝ :=
  ∑' z : S, A u z * B z v

private lemma summable_matMul_entry {S : Type*} {A B : S → S → ℝ}
    (hA : IsSubstochastic A) (hB : IsSubstochastic B) (u v : S) :
    Summable (fun z : S ↦ A u z * B z v) :=
  Summable.of_nonneg_of_le (fun z ↦ mul_nonneg (hA.nonneg u z) (hB.nonneg z v))
    (fun z ↦ mul_le_of_le_one_right (hA.nonneg u z) (hB.le_one z v)) (hA.summable u)

private lemma matMul_substochastic {S : Type*} {A B : S → S → ℝ}
    (hA : IsSubstochastic A) (hB : IsSubstochastic B) : IsSubstochastic (matMul A B) := by
  refine ⟨fun u v ↦ tsum_nonneg fun z ↦ mul_nonneg (hA.nonneg u z) (hB.nonneg z v), fun u ↦ ?_⟩
  have hfin : ∀ F : Finset S, ∑ v ∈ F, matMul A B u v ≤ 1 := fun F ↦ by
    have hleB : ∀ z, ∑ v ∈ F, B z v ≤ 1 := fun z ↦
      ((hB.summable z).sum_le_tsum F fun w _ ↦ hB.nonneg z w).trans (hB.tsum_le_one z)
    have hsum_F := Summable.of_nonneg_of_le
      (fun z ↦ mul_nonneg (hA.nonneg u z) (Finset.sum_nonneg fun v _ ↦ hB.nonneg z v))
      (fun z ↦ mul_le_of_le_one_right (hA.nonneg u z) (hleB z)) (hA.summable u)
    calc ∑ v ∈ F, matMul A B u v
        = ∑' z : S, A u z * ∑ v ∈ F, B z v := by
          dsimp only [matMul]
          rw [← Summable.tsum_finsetSum fun v _ ↦ summable_matMul_entry hA hB u v]
          exact tsum_congr fun z ↦ (Finset.mul_sum _ _ _).symm
      _ ≤ ∑' z : S, A u z := hsum_F.tsum_le_tsum
          (fun z ↦ mul_le_of_le_one_right (hA.nonneg u z) (hleB z)) (hA.summable u)
      _ ≤ 1 := hA.tsum_le_one u
  exact ⟨summable_of_sum_le (c := 1) (fun v ↦ tsum_nonneg fun z ↦
      mul_nonneg (hA.nonneg u z) (hB.nonneg z v)) hfin,
    Real.tsum_le_of_sum_le (fun v ↦ tsum_nonneg fun z ↦
      mul_nonneg (hA.nonneg u z) (hB.nonneg z v)) hfin⟩

private lemma matMul_matId {S : Type*} (A : S → S → ℝ) (u v : S) :
    matMul A matId u v = A u v := by
  classical
  dsimp only [matMul]; rw [tsum_eq_single v (fun z hz ↦ by simp [matId, hz])]; simp [matId]

private lemma matMul_assoc {S : Type*} {A B C : S → S → ℝ} (hA : IsSubstochastic A)
    (hB : IsSubstochastic B) (hC : IsSubstochastic C) (u w : S) :
    matMul (matMul A B) C u w = matMul A (matMul B C) u w := by
  classical
  have hprod : Summable (fun p : S × S ↦ A u p.1 * B p.1 p.2 * C p.2 w) :=
    summable_of_sum_le (c := 1) (fun p ↦ mul_nonneg (mul_nonneg (hA.nonneg u p.1)
      (hB.nonneg p.1 p.2)) (hC.nonneg p.2 w)) fun F ↦ by
      calc ∑ p ∈ F, A u p.1 * B p.1 p.2 * C p.2 w
          ≤ ∑ p ∈ F.image Prod.fst ×ˢ F.image Prod.snd, A u p.1 * B p.1 p.2 * C p.2 w :=
            Finset.sum_le_sum_of_subset_of_nonneg (fun p hp ↦ Finset.mem_product.mpr
              ⟨Finset.mem_image_of_mem _ hp, Finset.mem_image_of_mem _ hp⟩) fun p _ _ ↦
              mul_nonneg (mul_nonneg (hA.nonneg u p.1) (hB.nonneg p.1 p.2)) (hC.nonneg p.2 w)
        _ = ∑ x ∈ F.image Prod.fst, A u x * ∑ y ∈ F.image Prod.snd, B x y * C y w := by
            rw [Finset.sum_product]; refine Finset.sum_congr rfl fun x _ ↦ ?_
            rw [Finset.mul_sum]; exact Finset.sum_congr rfl fun y _ ↦ by ring
        _ ≤ ∑ x ∈ F.image Prod.fst, A u x * 1 := Finset.sum_le_sum fun x _ ↦
            mul_le_mul_of_nonneg_left ((Finset.sum_le_sum fun y _ ↦ mul_le_of_le_one_right
              (hB.nonneg x y) (hC.le_one y w)).trans (((hB.summable x).sum_le_tsum
              (F.image Prod.snd) fun y _ ↦ hB.nonneg x y).trans (hB.tsum_le_one x))) (hA.nonneg u x)
        _ ≤ 1 := by simpa only [mul_one] using ((hA.summable u).sum_le_tsum
            (F.image Prod.fst) fun x _ ↦ hA.nonneg u x).trans (hA.tsum_le_one u)
  calc matMul (matMul A B) C u w
      = ∑' y : S, ∑' x : S, A u x * B x y * C y w := tsum_congr fun y ↦ (tsum_mul_right).symm
    _ = ∑' x : S, ∑' y : S, A u x * B x y * C y w := Summable.tsum_comm' hprod
        (fun x ↦ ((summable_matMul_entry hB hC x w).mul_left (A u x)).congr
          fun y ↦ (mul_assoc _ _ _).symm)
        (fun y ↦ (summable_matMul_entry hA hB u y).mul_right (C y w))
    _ = matMul A (matMul B C) u w := tsum_congr fun x ↦ by
        dsimp only [matMul]; rw [← tsum_mul_left]; exact tsum_congr fun y ↦ mul_assoc _ _ _

private lemma matMul_mul_le_const_add_mul {S : Type*} {R M₁ M₂ : S → S → ℝ}
    (hR : IsSubstochastic R) (hM₁ : IsSubstochastic M₁) (hM₂ : IsSubstochastic M₂)
    {k c d : ℝ} (hc : 0 ≤ c) (hle : ∀ u v, k * M₁ u v ≤ c + d * M₂ u v) (x y : S) :
    k * matMul R M₁ x y ≤ c + d * matMul R M₂ x y := by
  have h1 : k * matMul R M₁ x y ≤ ∑' z : S, (c * R x z + d * (R x z * M₂ z y)) := by
    dsimp only [matMul]; rw [← tsum_mul_left]
    refine ((summable_matMul_entry hR hM₁ x y).mul_left k).tsum_le_tsum (fun z ↦ by
      rw [mul_left_comm]
      exact (mul_le_mul_of_nonneg_left (hle z y) (hR.nonneg x z)).trans_eq (by ring))
      (((hR.summable x).mul_left c).add ((summable_matMul_entry hR hM₂ x y).mul_left d))
  rw [Summable.tsum_add ((hR.summable x).mul_left c)
    ((summable_matMul_entry hR hM₂ x y).mul_left d), tsum_mul_left, tsum_mul_left] at h1
  dsimp only [matMul] at h1 ⊢; linarith [mul_le_mul_of_nonneg_left (hR.tsum_le_one x) hc]

private noncomputable def matPow {S : Type*} (A : S → S → ℝ) : ℕ → S → S → ℝ
  | 0 => matId | n + 1 => matMul (matPow A n) A

private lemma matPow_substochastic {S : Type*} {A : S → S → ℝ} (hA : IsSubstochastic A)
    (n : ℕ) : IsSubstochastic (matPow A n) := by
  induction n with
  | zero => exact matId_substochastic S | succ n ih => exact matMul_substochastic ih hA

private lemma matPow_nonneg {S : Type*} {A : S → S → ℝ} (hA : IsSubstochastic A)
    (n : ℕ) (u v : S) : 0 ≤ matPow A n u v := (matPow_substochastic hA n).nonneg u v

private lemma matPow_le_one {S : Type*} {A : S → S → ℝ} (hA : IsSubstochastic A)
    (n : ℕ) (u v : S) : matPow A n u v ≤ 1 := (matPow_substochastic hA n).le_one u v

private lemma matPow_add {S : Type*} {A : S → S → ℝ} (hA : IsSubstochastic A) (m n : ℕ) :
    matPow A (m + n) = matMul (matPow A m) (matPow A n) := by
  induction n with
  | zero => ext u v; rw [Nat.add_zero, matPow, matMul_matId]
  | succ n ih => ext u v; rw [Nat.add_succ, matPow, ih, matPow]
                 exact matMul_assoc (matPow_substochastic hA m) (matPow_substochastic hA n) hA u v

private lemma matPow_mul {S : Type*} {A : S → S → ℝ} (hA : IsSubstochastic A) (m n : ℕ) :
    matPow (matPow A m) n = matPow A (m * n) := by
  induction n with
  | zero => simp [matPow] | succ n ih => rw [Nat.mul_succ, matPow, ih, matPow_add hA]

private noncomputable def binomWeight (a : ℝ) (n k : ℕ) : ℝ :=
  (n.choose k : ℝ) * a ^ k * (1 - a) ^ (n - k)

private lemma binomWeight_nonneg {a : ℝ} (ha0 : 0 ≤ a) (ha1 : a ≤ 1) (n k : ℕ) :
    0 ≤ binomWeight a n k :=
  mul_nonneg (mul_nonneg (Nat.cast_nonneg _) (pow_nonneg ha0 k))
    (pow_nonneg (sub_nonneg.mpr ha1) (n - k))

private lemma binomWeight_ratio_eq (a : ℝ) (n k : ℕ) :
    (n + 1 : ℝ) * a * binomWeight a n k = (k + 1 : ℝ) * binomWeight a (n + 1) (k + 1) := by
  have hchoose : ((n + 1 : ℕ) : ℝ) * (n.choose k : ℝ) =
      ((n + 1).choose (k + 1) : ℝ) * ((k + 1 : ℕ) : ℝ) := by
    exact_mod_cast Nat.add_one_mul_choose_eq n k
  dsimp only [binomWeight]; rw [Nat.succ_sub_succ_eq_sub, pow_succ']; push_cast at hchoose
  linear_combination (a ^ k * a * (1 - a) ^ (n - k)) * hchoose

private lemma binomWeight_le_mul_succ {a ε : ℝ} (ha0 : 0 ≤ a) (ha1 : a ≤ 1)
    {n k : ℕ} (hle : ((k : ℝ) + 1) / ((n : ℝ) + 1) ≤ (1 + ε) * a) :
    binomWeight a n k ≤ (1 + ε) * binomWeight a (n + 1) (k + 1) := by
  have hmul := (div_le_iff₀ (by positivity : (0 : ℝ) < (n : ℝ) + 1)).mp hle
  refine le_of_mul_le_mul_left ((mul_le_mul_of_nonneg_right hmul
    (binomWeight_nonneg ha0 ha1 n k)).trans_eq ?_) (by positivity : (0 : ℝ) < (k : ℝ) + 1)
  rw [show (1 + ε) * a * ((n : ℝ) + 1) * binomWeight a n k =
    (1 + ε) * (((n : ℝ) + 1) * a * binomWeight a n k) by ring, binomWeight_ratio_eq]; ring

private lemma binomWeight_succ_le_mul {a ε : ℝ} (ha0 : 0 < a) (ha1 : a ≤ 1)
    {n k : ℕ} (hle : a / (1 + ε) ≤ ((k : ℝ) + 1) / ((n : ℝ) + 1)) (hε : 0 < ε) :
    binomWeight a (n + 1) (k + 1) ≤ (1 + ε) * binomWeight a n k := by
  have hn1 : (0 : ℝ) < (n : ℝ) + 1 := by positivity
  have hmul : ((n : ℝ) + 1) * a ≤ (1 + ε) * ((k : ℝ) + 1) := by
    linarith [(div_le_div_iff₀ (by positivity : (0 : ℝ) < 1 + ε) hn1).mp hle]
  refine le_of_mul_le_mul_left ((mul_le_mul_of_nonneg_right hmul
    (binomWeight_nonneg ha0.le ha1 (n + 1) (k + 1))).trans_eq ?_) (mul_pos hn1 ha0)
  rw [show (1 + ε) * ((k : ℝ) + 1) * binomWeight a (n + 1) (k + 1) =
    (1 + ε) * (((k : ℝ) + 1) * binomWeight a (n + 1) (k + 1)) by ring,
    ← binomWeight_ratio_eq]; ring

private lemma matMul_finset_sum_left {S : Type*} {ι : Type*} (s : Finset ι) (c : ι → ℝ)
    (F : ι → S → S → ℝ) (B : S → S → ℝ) (hF : ∀ k ∈ s, IsSubstochastic (F k))
    (hB : IsSubstochastic B) (u v : S) :
    matMul (fun x z ↦ ∑ k ∈ s, c k * F k x z) B u v = ∑ k ∈ s, c k * matMul (F k) B u v := by
  rw [matMul, tsum_congr fun z ↦ Finset.sum_mul .., Summable.tsum_finsetSum fun k hk ↦
    ((summable_matMul_entry (hF k hk) hB u v).mul_left (c k)).congr fun z ↦ (mul_assoc ..).symm]
  exact Finset.sum_congr rfl fun k _ ↦ by simp_rw [mul_assoc, tsum_mul_left]; rfl

private lemma matMul_split_right {S : Type*} {A P Q : S → S → ℝ} (hA : IsSubstochastic A)
    (hQ : IsSubstochastic Q) (a : ℝ) (hsplit : ∀ u v, P u v = a * Q u v + (1 - a) * matId u v)
    (u v : S) : matMul A P u v = a * matMul A Q u v + (1 - a) * A u v := by
  have h1 := (summable_matMul_entry hA hQ u v).mul_left a
  have h2 := (summable_matMul_entry hA (matId_substochastic S) u v).mul_left (1 - a)
  rw [show matMul A P u v = ∑' z : S, (a * (A u z * Q z v) + (1 - a) * (A u z * matId z v)) from
      tsum_congr fun z ↦ by rw [hsplit z v]; ring,
    h1.tsum_add h2, tsum_mul_left, tsum_mul_left,
    show (∑' z : S, A u z * matId z v) = matMul A matId u v from rfl, matMul_matId]; rfl

private lemma matPow_split_eq_sum_binomWeight {S : Type*} {P Q : S → S → ℝ}
    (hP : IsSubstochastic P) (hQ : IsSubstochastic Q) (a : ℝ)
    (hsplit : ∀ u v, P u v = a * Q u v + (1 - a) * matId u v) (n : ℕ) (u v : S) :
    matPow P n u v = ∑ k ∈ Finset.range (n + 1), binomWeight a n k * matPow Q k u v := by
  induction n generalizing u v with
  | zero => simp [matPow, binomWeight]
  | succ n ih =>
    have h1 : matMul (matPow P n) P u v =
        matMul (fun x z ↦ ∑ k ∈ Finset.range (n + 1), binomWeight a n k * matPow Q k x z) P u v :=
      tsum_congr fun z ↦ by rw [ih u z]
    have h3 : ∀ k, matMul (matPow Q k) P u v =
        a * matPow Q (k + 1) u v + (1 - a) * matPow Q k u v :=
      fun k ↦ matMul_split_right (matPow_substochastic hQ k) hQ a hsplit u v
    rw [matPow, h1, matMul_finset_sum_left _ _ _ _ (fun k _ ↦ matPow_substochastic hQ k) hP,
      Finset.sum_congr rfl fun k _ ↦ by rw [h3 k]]
    simp_rw [mul_add, Finset.sum_add_distrib]
    rw [Finset.sum_range_succ, Finset.sum_range_succ',
      Finset.sum_range_succ' (f := fun k ↦ binomWeight a (n + 1) k * matPow Q k u v),
      Finset.sum_range_succ (f := fun k ↦ binomWeight a (n + 1) (k + 1) * matPow Q (k + 1) u v)]
    have hmid : (∑ k ∈ Finset.range n, binomWeight a n k * (a * matPow Q (k + 1) u v)) +
        (∑ k ∈ Finset.range n, binomWeight a n (k + 1) * ((1 - a) * matPow Q (k + 1) u v)) =
        ∑ k ∈ Finset.range n, binomWeight a (n + 1) (k + 1) * matPow Q (k + 1) u v := by
      rw [← Finset.sum_add_distrib]; refine Finset.sum_congr rfl fun k hk ↦ ?_
      have hkn : k < n := Finset.mem_range.mp hk
      dsimp only [binomWeight]; rw [Nat.choose_succ_succ, Nat.cast_add, Nat.succ_sub_succ_eq_sub,
        show n - k = (n - (k + 1)) + 1 by omega, pow_succ, pow_succ]; ring
    linarith [hmid,
      show binomWeight a n n * (a * matPow Q (n + 1) u v) =
        binomWeight a (n + 1) (n + 1) * matPow Q (n + 1) u v by simp [binomWeight, pow_succ]; ring,
      show binomWeight a n 0 * ((1 - a) * matPow Q 0 u v) =
        binomWeight a (n + 1) 0 * matPow Q 0 u v by simp [binomWeight, pow_succ]; ring]

private lemma matMul_matPow_split_right {S : Type*} {P Q : S → S → ℝ}
    (hP : IsSubstochastic P) (hQ : IsSubstochastic Q) (a : ℝ)
    (hsplit : ∀ u v, P u v = a * Q u v + (1 - a) * matId u v) (n : ℕ) (u v : S) :
    matMul (matPow P n) Q u v =
      ∑ k ∈ Finset.range (n + 1), binomWeight a n k * matPow Q (k + 1) u v := by
  have h1 : matMul (matPow P n) Q u v =
      matMul (fun x z ↦ ∑ k ∈ Finset.range (n + 1), binomWeight a n k * matPow Q k x z) Q u v :=
    tsum_congr fun z ↦ by rw [matPow_split_eq_sum_binomWeight hP hQ a hsplit n u z]
  rw [h1, matMul_finset_sum_left _ _ _ _ (fun k _ ↦ matPow_substochastic hQ k) hQ u v]; rfl

end SubstochasticMatrices

/-! ### 3. Discrete binomial–Chernoff exponential tail bounds -/

section BinomialChernoff

private lemma exists_mgf_tilt_decay {a c s : ℝ} (ha0 : 0 < a) (ha1 : a < 1) (hneg : c + a * s < 0) :
    ∃ t > 0, ∃ δ > 0, Real.exp (c * t) * (a * Real.exp (s * t) + (1 - a)) = Real.exp (-δ) := by
  let f : ℝ → ℝ := fun t ↦ Real.exp (c * t) * (1 - a + a * Real.exp (s * t))
  have hl : ∀ k : ℝ, HasDerivAt (fun t : ℝ ↦ k * t) k 0 := fun k ↦ by
    simpa using (hasDerivAt_id (0 : ℝ)).const_mul k
  have hd2 : HasDerivAt (fun t : ℝ ↦ 1 - a + a * Real.exp (s * t)) (a * s) 0 :=
    (((hasDerivAt_const (0 : ℝ) (1 - a)).add (by simpa using (hl s).exp.const_mul a)).congr_deriv
      (zero_add _)).congr_of_eventuallyEq (Eventually.of_forall fun _ ↦ rfl)
  have hderiv : HasDerivAt f (c + a * s) 0 :=
    ((by simpa using (hl c).exp : HasDerivAt (fun t : ℝ ↦ Real.exp (c * t)) c 0).mul
      hd2).congr_deriv (by simp)
  obtain ⟨t, ht_neg, ht_pos⟩ := (((hasDerivAt_iff_tendsto_slope_left_right.mp hderiv).2.eventually
    (Iio_mem_nhds hneg)).and self_mem_nhdsWithin).exists
  have hft_lt : f t < 1 := by
    have hmul := mul_neg_of_neg_of_pos
      (by simpa [slope_def_field] using ht_neg : (f t - f 0) / t < 0) ht_pos
    rw [div_mul_cancel₀ _ ht_pos.ne'] at hmul; have hf0 : f 0 = 1 := by simp [f]
    linarith
  have hft_pos : 0 < f t :=
    mul_pos (Real.exp_pos _) (add_pos (sub_pos.mpr ha1) (mul_pos ha0 (Real.exp_pos _)))
  refine ⟨t, ht_pos, -Real.log (f t), neg_pos.mpr (Real.log_neg hft_pos hft_lt), ?_⟩
  rw [neg_neg, Real.exp_log hft_pos]; dsimp only [f]; ring

private lemma binom_tail_le_mul_mgf {a : ℝ} (ha0 : 0 ≤ a) (ha1 : a ≤ 1) (t : ℝ)
    {n : ℕ} {s : Finset ℕ} (hs : s ⊆ Finset.range (n + 1)) {B : ℝ} (hB_nonneg : 0 ≤ B)
    (hB : ∀ k ∈ s, 1 ≤ B * Real.exp (t * k)) :
    ∑ k ∈ s, binomWeight a n k ≤ B * (a * Real.exp t + (1 - a)) ^ n := by
  calc ∑ k ∈ s, binomWeight a n k
      ≤ ∑ k ∈ s, B * (binomWeight a n k * Real.exp (t * k)) := Finset.sum_le_sum fun k hk ↦
        (mul_le_mul_of_nonneg_left (hB k hk) (binomWeight_nonneg ha0 ha1 n k)).trans_eq'
          (mul_one _) |>.trans_eq (by ring)
    _ = B * ∑ k ∈ s, binomWeight a n k * Real.exp (t * k) := (Finset.mul_sum _ _ _).symm
    _ ≤ B * ∑ k ∈ Finset.range (n + 1), binomWeight a n k * Real.exp (t * k) :=
        mul_le_mul_of_nonneg_left (Finset.sum_le_sum_of_subset_of_nonneg hs fun k _ _ ↦
          mul_nonneg (binomWeight_nonneg ha0 ha1 n k) (Real.exp_pos _).le) hB_nonneg
    _ = B * (a * Real.exp t + (1 - a)) ^ n := by
        rw [add_pow]; congr 1; refine Finset.sum_congr rfl fun k _ ↦ ?_
        dsimp only [binomWeight]; rw [mul_pow, ← Real.exp_natCast_mul]; ring_nf

private lemma binomWeight_upper_tail_bound {a : ℝ} (ha0 : 0 < a) (ha1 : a < 1)
    {ε : ℝ} (hε : 0 < ε) :
    ∃ C > 0, ∃ δ > 0, ∀ n : ℕ, ∑ k ∈ (Finset.range (n + 1)).filter
      (fun k : ℕ ↦ (1 + ε) * a < ((k : ℝ) + 1) / ((n : ℝ) + 1)), binomWeight a n k ≤
        C * Real.exp (-δ * n) := by
  obtain ⟨t, ht_pos, δ, hδ, hmgf⟩ := exists_mgf_tilt_decay ha0 ha1
    (show -((1 + ε) * a) + a * 1 < 0 by nlinarith)
  refine ⟨Real.exp t, Real.exp_pos t, δ, hδ, fun n ↦ ?_⟩
  let S_n := (Finset.range (n + 1)).filter
    (fun k : ℕ ↦ (1 + ε) * a < ((k : ℝ) + 1) / ((n : ℝ) + 1))
  have hB := binom_tail_le_mul_mgf ha0.le ha1.le t (Finset.filter_subset _ _)
    (mul_pos (Real.exp_pos _) (Real.exp_pos _)).le (s := S_n)
    (B := Real.exp t * Real.exp (-((1 + ε) * a) * t * (n : ℝ))) fun k hk ↦ by
      have hlt := (lt_div_iff₀ (by positivity : (0 : ℝ) < (n : ℝ) + 1)).mp
        (Finset.mem_filter.mp hk).2
      have hle_n : (1 + ε) * a * (n : ℝ) ≤ (k : ℝ) + 1 :=
        (mul_le_mul_of_nonneg_left (by linarith) (by positivity)).trans hlt.le
      rw [mul_assoc, ← Real.exp_add, ← Real.exp_add]
      exact Real.one_le_exp (by nlinarith [mul_le_mul_of_nonneg_left hle_n ht_pos.le])
  refine hB.trans_eq ?_
  calc Real.exp t * Real.exp (-((1 + ε) * a) * t * (n : ℝ)) * (a * Real.exp t + (1 - a)) ^ n
      = Real.exp t * ((Real.exp (-((1 + ε) * a) * t)) ^ n * (a * Real.exp t + (1 - a)) ^ n) := by
        rw [mul_assoc, ← Real.exp_natCast_mul]; congr 2; ring_nf
    _ = Real.exp t * Real.exp (-δ * n) := by
        rw [← mul_pow, show Real.exp (-((1 + ε) * a) * t) * (a * Real.exp t + (1 - a)) =
            Real.exp (-δ) by simpa only [one_mul] using hmgf, ← Real.exp_natCast_mul]; congr 2; ring

private lemma binomWeight_lower_tail_bound {a : ℝ} (ha0 : 0 < a) (ha1 : a < 1)
    {ε : ℝ} (hε : 0 < ε) :
    ∃ δ > 0, ∀ n : ℕ, ∑ j ∈ (Finset.range (n + 2)).filter
      (fun j : ℕ ↦ (j : ℝ) / ((n : ℝ) + 1) < a / (1 + ε)), binomWeight a (n + 1) j ≤
        Real.exp (-δ * n) := by
  have hneg : a / (1 + ε) + a * (-1) < 0 := by
    rw [show a / (1 + ε) + a * (-1) = -(a * ε / (1 + ε)) by field_simp; ring]
    exact neg_lt_zero.mpr (by positivity)
  obtain ⟨t, ht_pos, δ, hδ, hmgf⟩ := exists_mgf_tilt_decay ha0 ha1 hneg
  refine ⟨δ, hδ, fun n ↦ ?_⟩
  let T_n := (Finset.range (n + 2)).filter
    (fun j : ℕ ↦ (j : ℝ) / ((n : ℝ) + 1) < a / (1 + ε))
  have hB := binom_tail_le_mul_mgf ha0.le ha1.le (-t) (Finset.filter_subset _ _)
    (Real.exp_pos _).le (s := T_n) (B := Real.exp (a / (1 + ε) * t * ((n : ℝ) + 1))) fun j hj ↦ by
      have hlt := (div_lt_iff₀ (by positivity : (0 : ℝ) < (n : ℝ) + 1)).mp
        (Finset.mem_filter.mp hj).2
      rw [← Real.exp_add]; exact Real.one_le_exp (by nlinarith [mul_lt_mul_of_pos_left hlt ht_pos])
  refine hB.trans ?_
  calc Real.exp (a / (1 + ε) * t * ((n : ℝ) + 1)) * (a * Real.exp (-t) + (1 - a)) ^ (n + 1)
      = Real.exp (-δ * ((n + 1 : ℕ) : ℝ)) := by
        rw [show Real.exp (a / (1 + ε) * t * ((n : ℝ) + 1)) =
            (Real.exp (a / (1 + ε) * t)) ^ (n + 1) by
              rw [← Real.exp_natCast_mul]; congr 1; push_cast; ring,
          ← mul_pow, show Real.exp (a / (1 + ε) * t) * (a * Real.exp (-t) + (1 - a)) =
            Real.exp (-δ) by simpa only [neg_one_mul] using hmgf, ← Real.exp_natCast_mul]
        congr 1; ring
    _ ≤ Real.exp (-δ * n) := Real.exp_le_exp.mpr
        (by nlinarith [(by exact_mod_cast Nat.le_succ n : (n : ℝ) ≤ (n + 1 : ℕ))])

end BinomialChernoff

/-! ### 4. Kingman–Orey–Gerl ratio limit theorem -/

section RatioLimitTheorem

private noncomputable def hProcess {S : Type*} [MeasurableSpace S] (κ : Kernel S S)
    (ρ : ℝ) (h : S → ℝ) (u v : S) : ℝ :=
  (κ u {v}).toReal * h v / (ρ * h u)

private lemma hProcess_substochastic {S : Type*} [MeasurableSpace S] (κ : Kernel S S)
    {ρ : ℝ} (hρ : 0 < ρ) {h : S → ℝ} (hh_pos : ∀ u, 0 < h u)
    (hh_sum : ∀ u, Summable fun v : S ↦ (κ u {v}).toReal * h v)
    (hh_sub : ∀ u, ∑' v : S, (κ u {v}).toReal * h v ≤ ρ * h u) :
    IsSubstochastic (hProcess κ ρ h) := by
  refine ⟨fun u v ↦ div_nonneg (mul_nonneg ENNReal.toReal_nonneg (hh_pos v).le)
    (mul_pos hρ (hh_pos u)).le, fun u ↦ ⟨(hh_sum u).div_const (ρ * h u), ?_⟩⟩
  simp_rw [hProcess, tsum_div_const]; exact div_le_one_of_le₀ (hh_sub u) (mul_pos hρ (hh_pos u)).le

private lemma tsum_pow_apply_singleton_mul_apply_singleton {S : Type*} [MeasurableSpace S]
    [Countable S] [MeasurableSingletonClass S] (κ : Kernel S S) [IsMarkovKernel κ]
    (n : ℕ) (u v : S) :
    ∑' z : S, ((κ ^ n) u {z}).toReal * (κ z {v}).toReal = ((κ ^ (n + 1)) u {v}).toReal := by
  have henn : (κ ^ (n + 1)) u {v} = ∑' z : S, (κ ^ n) u {z} * κ z {v} := by
    rw [pow_add_apply_eq_lintegral κ n 1 u (measurableSet_singleton v), pow_one,
      lintegral_countable']
    exact tsum_congr fun z ↦ mul_comm _ _
  rw [henn, ENNReal.tsum_toReal_eq fun z ↦ ENNReal.mul_ne_top (measure_ne_top _ _)
    (measure_ne_top _ _)]
  exact tsum_congr fun z ↦ ENNReal.toReal_mul.symm

private lemma matPow_hProcess_eq {S : Type*} [MeasurableSpace S] [Countable S]
    [MeasurableSingletonClass S] (κ : Kernel S S) [IsMarkovKernel κ] {ρ : ℝ} (hρ : 0 < ρ)
    {h : S → ℝ} (hh_pos : ∀ u, 0 < h u) (n : ℕ) (u v : S) :
    matPow (hProcess κ ρ h) n u v = ((κ ^ n) u {v}).toReal * h v / (ρ ^ n * h u) := by
  induction n generalizing u v with
  | zero =>
    classical
    rw [matPow, pow_zero, one_def, Kernel.id_apply, pow_zero, one_mul,
      Measure.dirac_apply' _ (measurableSet_singleton v)]
    by_cases huv : u = v
    · subst huv; simp [matId, (hh_pos u).ne']
    · simp [Set.indicator, huv, matId]
  | succ n ih =>
    have hrew : (fun z : S ↦ matPow (hProcess κ ρ h) n u z * hProcess κ ρ h z v) = fun z : S ↦
        (((κ ^ n) u {z}).toReal * (κ z {v}).toReal) * (h v / (ρ ^ (n + 1) * h u)) := funext fun z ↦
      by rw [ih u z, hProcess, _root_.pow_succ]; field_simp [(hh_pos z).ne', (hh_pos u).ne', hρ.ne']
    rw [matPow, matMul, hrew, tsum_mul_right,
      tsum_pow_apply_singleton_mul_apply_singleton κ n u v, mul_div_assoc']

private lemma tendsto_rpow_matPow_hProcess_one {S : Type*} [MeasurableSpace S] [Countable S]
    [MeasurableSingletonClass S] {κ : Kernel S S} [IsMarkovKernel κ]
    [κ.IsIrreducible Measure.count] (haper : κ.IsAperiodic) {x₀ : S} {h : S → ℝ}
    (hh_pos : ∀ u, 0 < h u) (x y : S) :
    Tendsto (fun N : ℕ ↦ (matPow (hProcess κ (κ.spectralRadius x₀) h) N x y) ^ (N : ℝ)⁻¹)
      atTop (𝓝 1) := by
  let ρ : ℝ := κ.spectralRadius x₀; have hρ_pos : 0 < ρ := spectralRadius_pos x₀
  have h1 : Tendsto (fun N : ℕ ↦ (((κ ^ N) x {y}).toReal) ^ (N : ℝ)⁻¹ / ρ) atTop (𝓝 1) := by
    have hr := (haper.tendsto_pow_apply_singleton_rpow x y).div_const ρ
    rwa [spectralRadius_eq x x₀, div_self hρ_pos.ne'] at hr
  have h2 : Tendsto (fun N : ℕ ↦ (h y / h x) ^ (N : ℝ)⁻¹) atTop (𝓝 1) :=
    ((Real.continuous_const_rpow (div_pos (hh_pos y) (hh_pos x)).ne').tendsto' 0 1
      (Real.rpow_zero _)).comp tendsto_inv_atTop_nhds_zero_nat
  refine (by simpa only [mul_one] using h1.mul h2 :
      Tendsto (fun N : ℕ ↦ ((((κ ^ N) x {y}).toReal) ^ (N : ℝ)⁻¹ / ρ) *
        (h y / h x) ^ (N : ℝ)⁻¹) atTop (𝓝 1)).congr'
    ((eventually_ge_atTop 1).mono fun N hN ↦ ?_)
  have hN_pos : (0 : ℝ) < N := Nat.cast_pos.mpr hN; dsimp only
  rw [matPow_hProcess_eq κ hρ_pos hh_pos N x y,
    show ((κ ^ N) x {y}).toReal * h y / (ρ ^ N * h x) =
      (((κ ^ N) x {y}).toReal / ρ ^ N) * (h y / h x) by ring,
    Real.mul_rpow (div_nonneg ENNReal.toReal_nonneg (pow_nonneg hρ_pos.le N))
      (div_pos (hh_pos y) (hh_pos x)).le,
    Real.div_rpow ENNReal.toReal_nonneg (pow_nonneg hρ_pos.le N),
    ← Real.rpow_natCast ρ N, ← Real.rpow_mul hρ_pos.le, mul_inv_cancel₀ hN_pos.ne', Real.rpow_one]

private lemma tendsto_exp_neg_div_matPow_hProcess {S : Type*} [MeasurableSpace S] [Countable S]
    [MeasurableSingletonClass S] {κ : Kernel S S} [IsMarkovKernel κ]
    [κ.IsIrreducible Measure.count] (haper : κ.IsAperiodic) {x₀ : S} {h : S → ℝ}
    (hh_pos : ∀ u, 0 < h u) (x y : S) {m r : ℕ} (hm : 1 ≤ m) {δ : ℝ} (hδ : 0 < δ) :
    Tendsto (fun n : ℕ ↦
        Real.exp (-δ * n) / matPow (hProcess κ (κ.spectralRadius x₀) h) (m * n + r) x y)
      atTop (𝓝 0) := by
  let ph := hProcess κ (κ.spectralRadius x₀) h; let η : ℝ := δ / (2 * m)
  have hη_pos : 0 < η := by positivity
  have hev_root : ∀ᶠ n : ℕ in atTop,
      Real.exp (-η / 2) ≤ (matPow ph (m * n + r) x y) ^ ((m * n + r : ℕ) : ℝ)⁻¹ :=
    ((tendsto_rpow_matPow_hProcess_one haper hh_pos x y).comp
      (tendsto_atTop_mono (fun n ↦ show n ≤ m * n + r by nlinarith) tendsto_id)).eventually
      (le_mem_nhds (Real.exp_lt_one_iff.mpr (by linarith)))
  have hmat_nn : ∀ k, 0 ≤ matPow ph k x y := fun k ↦ by
    rw [matPow_hProcess_eq κ (spectralRadius_pos x₀) hh_pos]
    exact div_nonneg (mul_nonneg ENNReal.toReal_nonneg (hh_pos y).le)
      (mul_pos (pow_pos (spectralRadius_pos x₀) _) (hh_pos x)).le
  have hlower : ∀ᶠ n : ℕ in atTop,
      Real.exp (-(η / 2) * ((m * n + r : ℕ) : ℝ)) ≤ matPow ph (m * n + r) x y := by
    filter_upwards [hev_root, eventually_ge_atTop 1] with n hn_root _
    have hpow := Real.rpow_le_rpow (Real.exp_pos _).le hn_root (Nat.cast_nonneg (m * n + r))
    rw [← Real.rpow_mul (hmat_nn _), inv_mul_cancel₀ (Nat.cast_pos.mpr (by nlinarith)).ne',
      Real.rpow_one, Real.rpow_natCast, ← Real.exp_natCast_mul] at hpow
    simpa only [neg_div, mul_comm ((m * n + r : ℕ) : ℝ) (-(η / 2)), neg_mul] using hpow
  have hupper : ∀ᶠ n : ℕ in atTop, Real.exp (-δ * n) / matPow ph (m * n + r) x y ≤
      Real.exp (-(η / 2) * ((m * n + r : ℕ) : ℝ)) := by
    filter_upwards [hlower, eventually_ge_atTop r] with n hn_low hn_r
    have hr_le_mn : (r : ℝ) ≤ (m : ℝ) * (n : ℝ) := (by exact_mod_cast hn_r : (r : ℝ) ≤ n).trans
      (le_mul_of_one_le_left (Nat.cast_nonneg n) (by exact_mod_cast hm))
    have hδ_ge : η * ((m * n + r : ℕ) : ℝ) ≤ δ * (n : ℝ) :=
      (mul_le_mul_of_nonneg_left (by push_cast; linarith :
        ((m * n + r : ℕ) : ℝ) ≤ 2 * (m : ℝ) * (n : ℝ)) hη_pos.le).trans_eq
        (by dsimp only [η]; field_simp)
    refine (div_le_div₀ (Real.exp_pos _).le (Real.exp_le_exp.mpr
      (by linarith : -δ * (n : ℝ) ≤ -η * ((m * n + r : ℕ) : ℝ)))
      (Real.exp_pos _) hn_low).trans_eq (by rw [← Real.exp_sub]; congr 1; ring)
  have hzero : Tendsto (fun n : ℕ ↦ Real.exp (-(η / 2) * ((m * n + r : ℕ) : ℝ))) atTop (𝓝 0) :=
    Real.tendsto_exp_atBot.comp (tendsto_atBot.mpr fun b ↦
      (eventually_atTop.mpr ⟨Nat.ceil (max ((-2 * b) / η) 0), fun n hn ↦ by
        have hmnr : (n : ℝ) ≤ ((m * n + r : ℕ) : ℝ) := by
          exact_mod_cast (by nlinarith : n ≤ m * n + r)
        have hN : max ((-2 * b) / η) 0 ≤ (n : ℝ) := (Nat.le_ceil _).trans (Nat.cast_le.mpr hn)
        have hprod : -2 * b ≤ η * (n : ℝ) := by
          linarith [(div_le_iff₀ hη_pos).mp ((le_max_left _ _).trans hN)]
        nlinarith⟩))
  exact tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds hzero
    (Eventually.of_forall fun n ↦ div_nonneg (Real.exp_pos _).le (hmat_nn _)) hupper

private lemma matPow_split_upper_bound {S : Type*} {P Q : S → S → ℝ}
    (hP : IsSubstochastic P) (hQ : IsSubstochastic Q) {a : ℝ} (ha0 : 0 < a) (ha1 : a < 1)
    (hsplit : ∀ u v, P u v = a * Q u v + (1 - a) * matId u v) {ε : ℝ} (hε : 0 < ε) :
    ∃ C > 0, ∃ δ > 0, ∀ n u v, (1 - (a / (1 - a)) * ε) * matPow P (n + 1) u v ≤
      (a / (1 - a)) * C * Real.exp (-δ * n) + 1 * matPow P n u v := by
  obtain ⟨C, hC, δ, hδ, htail⟩ := binomWeight_upper_tail_bound ha0 ha1 hε
  refine ⟨C, hC, δ, hδ, fun n u v ↦ ?_⟩
  let p : ℕ → Prop := fun k ↦ ((k : ℝ) + 1) / ((n : ℝ) + 1) ≤ (1 + ε) * a
  classical
  have hQ_bound : matMul (matPow P n) Q u v ≤
      C * Real.exp (-δ * n) + (1 + ε) * matPow P (n + 1) u v := by
    rw [matMul_matPow_split_right hP hQ a hsplit n u v, ← Finset.sum_filter_add_sum_filter_not
      (Finset.range (n + 1)) p (fun k ↦ binomWeight a n k * matPow Q (k + 1) u v), add_comm]
    refine add_le_add ((Finset.sum_le_sum fun k _ ↦ mul_le_of_le_one_right
      (binomWeight_nonneg ha0.le ha1.le n k) (matPow_le_one hQ (k + 1) u v)).trans
      (by simpa only [p, not_le] using htail n)) ?_
    have hfull := matPow_split_eq_sum_binomWeight hP hQ a hsplit (n + 1) u v
    rw [Finset.sum_range_succ'] at hfull
    have h0 := mul_nonneg (binomWeight_nonneg ha0.le ha1.le (n + 1) 0) (matPow_nonneg hQ 0 u v)
    refine le_trans ?_ (mul_le_mul_of_nonneg_left (by linarith :
      ∑ k ∈ Finset.range (n + 1), binomWeight a (n + 1) (k + 1) * matPow Q (k + 1) u v ≤
        matPow P (n + 1) u v) (by positivity))
    rw [Finset.mul_sum]; refine (Finset.sum_le_sum fun k hk ↦ (mul_le_mul_of_nonneg_right
      (binomWeight_le_mul_succ ha0.le ha1.le (Finset.mem_filter.mp hk).2)
      (matPow_nonneg hQ (k + 1) u v)).trans_eq (by ring)).trans
        (Finset.sum_le_sum_of_subset_of_nonneg (Finset.filter_subset _ _) fun k _ _ ↦
          mul_nonneg (by positivity)
            (mul_nonneg (binomWeight_nonneg ha0.le ha1.le _ _) (matPow_nonneg hQ _ u v)))
  have h1a : 0 < 1 - a := sub_pos.mpr ha1
  have hs : matPow P (n + 1) u v = a * matMul (matPow P n) Q u v + (1 - a) * matPow P n u v :=
    matMul_split_right (matPow_substochastic hP n) hQ a hsplit u v
  exact ((div_le_div_of_nonneg_right (by nlinarith :
      ((1 - a) - a * ε) * matPow P (n + 1) u v ≤
        a * C * Real.exp (-δ * n) + (1 - a) * matPow P n u v) h1a.le).trans_eq'
    (by field_simp [h1a.ne'])).trans_eq (by field_simp [h1a.ne'])

private lemma matPow_split_lower_bound {S : Type*} {P Q : S → S → ℝ}
    (hP : IsSubstochastic P) (hQ : IsSubstochastic Q) {a : ℝ} (ha0 : 0 < a) (ha1 : a < 1)
    (hsplit : ∀ u v, P u v = a * Q u v + (1 - a) * matId u v) {ε : ℝ} (hε : 0 < ε) :
    ∃ δ > 0, ∀ n u v, (1 + ε) * matPow P n u v ≤
      (a / (1 - a)) * Real.exp (-δ * n) + (1 + ε / (1 - a)) * matPow P (n + 1) u v := by
  obtain ⟨δ, hδ, htail⟩ := binomWeight_lower_tail_bound ha0 ha1 hε
  refine ⟨δ, hδ, fun n u v ↦ ?_⟩
  let q : ℕ → Prop := fun j ↦ (j : ℝ) / ((n : ℝ) + 1) < a / (1 + ε)
  let S_ok := (Finset.range (n + 1)).filter
    (fun k : ℕ ↦ a / (1 + ε) ≤ ((k : ℝ) + 1) / ((n : ℝ) + 1))
  classical
  have hsub_img : (Finset.range (n + 2)).filter (fun j ↦ ¬ q j) ⊆ S_ok.image (· + 1) := by
    intro j hj; obtain ⟨hj_range, hj_not⟩ := Finset.mem_filter.mp hj
    have hj_ge : a / (1 + ε) ≤ (j : ℝ) / ((n : ℝ) + 1) := not_lt.mp hj_not
    have hj_pos : 0 < j := by
      by_contra hj0; rw [Nat.eq_zero_of_not_pos hj0, Nat.cast_zero, zero_div] at hj_ge
      linarith [show (0 : ℝ) < a / (1 + ε) by positivity]
    refine Finset.mem_image.mpr ⟨j - 1, Finset.mem_filter.mpr
      ⟨Finset.mem_range.mpr (by have := Finset.mem_range.mp hj_range; omega), ?_⟩, by omega⟩
    simpa only [Nat.cast_sub hj_pos, Nat.cast_one, sub_add_cancel] using hj_ge
  have hP_bound : matPow P (n + 1) u v ≤
      Real.exp (-δ * n) + (1 + ε) * matMul (matPow P n) Q u v := by
    rw [matPow_split_eq_sum_binomWeight hP hQ a hsplit (n + 1) u v,
      ← Finset.sum_filter_add_sum_filter_not (Finset.range (n + 2)) q
        (fun j ↦ binomWeight a (n + 1) j * matPow Q j u v)]
    refine add_le_add ((Finset.sum_le_sum fun j _ ↦ mul_le_of_le_one_right
      (binomWeight_nonneg ha0.le ha1.le (n + 1) j) (matPow_le_one hQ j u v)).trans (htail n)) ?_
    refine (Finset.sum_le_sum_of_subset_of_nonneg hsub_img fun j _ _ ↦ mul_nonneg
      (binomWeight_nonneg ha0.le ha1.le (n + 1) j) (matPow_nonneg hQ j u v)).trans ?_
    rw [Finset.sum_image fun _ _ _ _ h ↦ Nat.succ_inj.mp h,
      matMul_matPow_split_right hP hQ a hsplit n u v, Finset.mul_sum]
    refine (Finset.sum_le_sum fun k hk ↦ (mul_le_mul_of_nonneg_right
      (binomWeight_succ_le_mul ha0 ha1.le (Finset.mem_filter.mp hk).2 hε)
      (matPow_nonneg hQ (k + 1) u v)).trans_eq (by ring)).trans
        (Finset.sum_le_sum_of_subset_of_nonneg (Finset.filter_subset _ _) fun k _ _ ↦
          mul_nonneg (by positivity)
            (mul_nonneg (binomWeight_nonneg ha0.le ha1.le n k) (matPow_nonneg hQ (k + 1) u v)))
  have h1a : 0 < 1 - a := sub_pos.mpr ha1
  have hs : matPow P (n + 1) u v = a * matMul (matPow P n) Q u v + (1 - a) * matPow P n u v :=
    matMul_split_right (matPow_substochastic hP n) hQ a hsplit u v
  exact ((div_le_div_of_nonneg_right (by nlinarith :
      (1 + ε) * (1 - a) * matPow P n u v ≤
        a * Real.exp (-δ * n) + ((1 - a) + ε) * matPow P (n + 1) u v) h1a.le).trans_eq'
    (by field_simp [h1a.ne'])).trans_eq (by field_simp [h1a.ne'])

private lemma exists_substochastic_decomp_of_strongReturnTime {S : Type*} [MeasurableSpace S]
    [Countable S] [MeasurableSingletonClass S] {κ : Kernel S S} [IsMarkovKernel κ]
    {ρ : ℝ} (hρ_pos : 0 < ρ) {h : S → ℝ} (hh_pos : ∀ u, 0 < h u)
    (hh_sum : ∀ u, Summable fun v : S ↦ (κ u {v}).toReal * h v)
    (hh_sub : ∀ u, ∑' v : S, (κ u {v}).toReal * h v ≤ ρ * h u)
    {m : ℕ} (hm : m ∈ κ.strongReturnTimes) :
    ∃ (a : ℝ) (Q : S → S → ℝ), 0 < a ∧ a < 1 ∧ IsSubstochastic Q ∧
      ∀ u v, matPow (hProcess κ ρ h) m u v = a * Q u v + (1 - a) * matId u v := by
  have hne : Nonempty S := nonempty_of_mem_strongReturnTimes hm
  obtain ⟨_, cm, hcm_pos, hcm_le⟩ := (mem_strongReturnTimes_iff_exists κ m).mp hm
  let ph := hProcess κ ρ h; have hph := hProcess_substochastic κ hρ_pos hh_pos hh_sum hh_sub
  let P := matPow ph m; have hP := matPow_substochastic hph m
  have hP_diag : ∀ u, ((κ ^ m) u {u}).toReal / ρ ^ m = P u u := fun u ↦ by
    dsimp only [P, ph]; rw [matPow_hProcess_eq κ hρ_pos hh_pos m u u,
      mul_div_mul_right _ _ (hh_pos u).ne']
  let x₀ := Classical.arbitrary S
  have hcm_le_ρ : cm ≤ ρ ^ m := (hcm_le x₀).trans ((div_le_one (pow_pos hρ_pos m)).mp
    ((hP_diag x₀).symm ▸ matPow_le_one hph m x₀ x₀))
  let b : ℝ := cm / (2 * ρ ^ m)
  have hb_le : b ≤ 1 / 2 := by
    dsimp only [b]; rw [div_le_div_iff₀ (by positivity) (by norm_num : (0 : ℝ) < 2)]; linarith
  let a : ℝ := 1 - b; have ha0 : 0 < a := by dsimp only [a]; linarith
  let Q : S → S → ℝ := fun u v ↦ a⁻¹ * (P u v - (1 - a) * matId u v)
  refine ⟨a, Q, ha0, by dsimp only [a]; linarith [div_pos hcm_pos (by positivity : 0 < 2 * ρ ^ m)],
    ⟨fun u v ↦ ?_, fun u ↦ ?_⟩, fun u v ↦ by dsimp only [Q]; field_simp [ha0.ne']; ring⟩
  · classical
    by_cases huv : u = v
    · subst huv; dsimp only [Q]; simp only [matId, ↓reduceIte, mul_one]
      have hPuu : 1 - a ≤ P u u := by
        have h4 : 2 * b ≤ P u u := (by dsimp only [b]; field_simp : 2 * b = cm / ρ ^ m).trans_le
          ((div_le_div_of_nonneg_right (hcm_le u) (pow_pos hρ_pos m).le).trans_eq (hP_diag u))
        linarith [show 1 - a = b by dsimp only [a]; ring,
          div_pos hcm_pos (by positivity : 0 < 2 * ρ ^ m)]
      exact mul_nonneg (inv_pos.mpr ha0).le (sub_nonneg.mpr hPuu)
    · dsimp only [Q]; simp only [matId, huv, ↓reduceIte, mul_zero, sub_zero]
      exact mul_nonneg (inv_pos.mpr ha0).le (hP.nonneg u v)
  · have hId := matId_substochastic S
    refine ⟨((hP.summable u).sub ((hId.summable u).mul_left (1 - a))).mul_left a⁻¹, ?_⟩
    have hId_sum : ∑' v : S, matId u v = 1 := by
      classical rw [tsum_eq_single u fun v hv ↦ by simp [matId, Ne.symm hv]]; simp [matId]
    dsimp only [Q]
    rw [tsum_mul_left, (hP.summable u).tsum_sub ((hId.summable u).mul_left (1 - a)),
      tsum_mul_left, hId_sum, mul_one]
    exact (mul_le_mul_of_nonneg_left (by linarith [hP.tsum_le_one u] :
      ∑' v : S, P u v - (1 - a) ≤ a) (inv_pos.mpr ha0).le).trans_eq (inv_mul_cancel₀ ha0.ne')

private lemma tendsto_nhdsGT_zero_one {f : ℝ → ℝ} (hf : ContinuousAt f 0) (hf0 : f 0 = 1) :
    Tendsto f (𝓝[>] 0) (𝓝 1) := hf0 ▸ hf.tendsto.mono_left nhdsWithin_le_nhds

private lemma tendsto_div_matPow_hProcess_step {S : Type*} [MeasurableSpace S] [Countable S]
    [MeasurableSingletonClass S] {κ : Kernel S S} [IsMarkovKernel κ]
    [κ.IsIrreducible Measure.count] (haper : κ.IsAperiodic) {x₀ : S} {h : S → ℝ}
    (hh_pos : ∀ u, 0 < h u) (hh_sum : ∀ u, Summable fun v : S ↦ (κ u {v}).toReal * h v)
    (hh_sub : ∀ u, ∑' v : S, (κ u {v}).toReal * h v ≤ κ.spectralRadius x₀ * h u)
    {m : ℕ} (hm : m ∈ κ.strongReturnTimes) (r : ℕ) (x y : S) :
    Tendsto (fun n : ℕ ↦
        matPow (hProcess κ (κ.spectralRadius x₀) h) (m * n + m + r) x y /
        matPow (hProcess κ (κ.spectralRadius x₀) h) (m * n + r) x y) atTop (𝓝 1) := by
  let ρ : ℝ := κ.spectralRadius x₀; have hρ_pos : 0 < ρ := spectralRadius_pos x₀
  let ph := hProcess κ ρ h; have hph := hProcess_substochastic κ hρ_pos hh_pos hh_sum hh_sub
  have hm_pos : 0 < m := ((mem_strongReturnTimes_iff κ m).mp hm).1
  let P := matPow ph m; have hP := matPow_substochastic hph m
  obtain ⟨a, Q, ha0, ha1, hQ, hsplit⟩ :=
    exists_substochastic_decomp_of_strongReturnTime hρ_pos hh_pos hh_sum hh_sub hm
  have h1a : 0 < 1 - a := sub_pos.mpr ha1
  let R := matPow ph r; have hR := matPow_substochastic hph r
  have hA_eq : ∀ n : ℕ, matPow ph (m * n + r) x y = matMul R (matPow P n) x y := fun n ↦ by
    rw [Nat.add_comm (m * n) r, matPow_add hph r (m * n), ← matPow_mul hph m n]
  have hB_eq : ∀ n : ℕ, matPow ph (m * n + m + r) x y = matMul R (matPow P (n + 1)) x y :=
    fun n ↦ by rw [show m * n + m + r = r + m * (n + 1) by ring,
      matPow_add hph r (m * (n + 1)), ← matPow_mul hph m (n + 1)]
  have hA_pos : ∀ᶠ n : ℕ in atTop, 0 < matPow ph (m * n + r) x y := by
    filter_upwards [(tendsto_atTop_mono (fun n ↦ show n ≤ m * n + r by nlinarith)
      tendsto_id).eventually (haper.eventually_pos_pow_apply_singleton x y)] with n hn
    rw [matPow_hProcess_eq κ hρ_pos hh_pos]
    exact div_pos (mul_pos (ENNReal.toReal_pos hn.ne' (measure_ne_top _ _)) (hh_pos y))
      (mul_pos (pow_pos hρ_pos _) (hh_pos x))
  rw [tendsto_order]; refine ⟨fun l hl ↦ ?_, fun u hu ↦ ?_⟩
  · have hcont := tendsto_nhdsGT_zero_one
      (f := fun ε : ℝ ↦ (1 + ε) / (1 + ε / (1 - a)))
      (by fun_prop (disch := norm_num)) (by norm_num)
    obtain ⟨ε, hε_lt, hε_pos⟩ :=
      ((hcont.eventually (lt_mem_nhds hl)).and self_mem_nhdsWithin).exists
    obtain ⟨δ, hδ, hbound⟩ := matPow_split_lower_bound hP hQ ha0 ha1 hsplit hε_pos
    have hlim : Tendsto (fun n : ℕ ↦ ((1 + ε) - (a / (1 - a)) *
        (Real.exp (-δ * n) / matPow ph (m * n + r) x y)) / (1 + ε / (1 - a)))
        atTop (𝓝 ((1 + ε) / (1 + ε / (1 - a)))) := by
      simpa only [mul_zero, sub_zero] using (tendsto_const_nhds.sub (tendsto_const_nhds.mul
        (tendsto_exp_neg_div_matPow_hProcess (x₀ := x₀) (r := r)
          haper hh_pos x y hm_pos hδ))).div_const _
    filter_upwards [hlim.eventually (lt_mem_nhds hε_lt), hA_pos] with n hn_lt hn_pos
    have hmul := matMul_mul_le_const_add_mul hR (matPow_substochastic hP n)
      (matPow_substochastic hP (n + 1)) (mul_nonneg (div_nonneg ha0.le h1a.le) (Real.exp_pos _).le)
      (fun u v ↦ hbound n u v) x y
    rw [← hA_eq n, ← hB_eq n] at hmul; refine hn_lt.trans_le ?_
    rw [div_le_div_iff₀ (by positivity : 0 < 1 + ε / (1 - a)) hn_pos,
      sub_mul, mul_assoc (a / (1 - a)), div_mul_cancel₀ _ hn_pos.ne']; linarith
  · have hcont := tendsto_nhdsGT_zero_one
      (f := fun ε : ℝ ↦ (1 - (a / (1 - a)) * ε)⁻¹) (by fun_prop (disch := norm_num)) (by norm_num)
    have hcont_pos := tendsto_nhdsGT_zero_one
      (f := fun ε : ℝ ↦ 1 - (a / (1 - a)) * ε) (by fun_prop) (by norm_num)
    obtain ⟨ε, ⟨hε_lt, hε_pos_coef⟩, hε_pos⟩ := (((hcont.eventually (gt_mem_nhds hu)).and
      (hcont_pos.eventually (lt_mem_nhds zero_lt_one))).and self_mem_nhdsWithin).exists
    obtain ⟨C, hC, δ, hδ, hbound⟩ := matPow_split_upper_bound hP hQ ha0 ha1 hsplit hε_pos
    have hlim : Tendsto (fun n : ℕ ↦ (1 - (a / (1 - a)) * ε)⁻¹ * (1 + (a / (1 - a)) * C *
        (Real.exp (-δ * n) / matPow ph (m * n + r) x y)))
        atTop (𝓝 ((1 - (a / (1 - a)) * ε)⁻¹)) := by
      simpa only [mul_zero, add_zero, mul_one] using
        (tendsto_const_nhds (x := (1 - (a / (1 - a)) * ε)⁻¹)).mul
          ((tendsto_const_nhds (x := (1 : ℝ))).add
            ((tendsto_const_nhds (x := (a / (1 - a)) * C)).mul
              (tendsto_exp_neg_div_matPow_hProcess (x₀ := x₀) (r := r)
                haper hh_pos x y hm_pos hδ)))
    filter_upwards [hlim.eventually (gt_mem_nhds hε_lt), hA_pos] with n hn_lt hn_pos
    have hmul := matMul_mul_le_const_add_mul hR (matPow_substochastic hP (n + 1))
      (matPow_substochastic hP n) (mul_nonneg (mul_nonneg (div_nonneg ha0.le h1a.le) hC.le)
        (Real.exp_pos _).le) (fun u v ↦ hbound n u v) x y
    rw [← hB_eq n, ← hA_eq n, one_mul] at hmul
    refine lt_of_le_of_lt ?_ hn_lt; rw [div_le_iff₀ hn_pos]
    have h1 : matPow ph (m * n + m + r) x y ≤ (1 - (a / (1 - a)) * ε)⁻¹ *
        ((a / (1 - a)) * C * Real.exp (-δ * n) + matPow ph (m * n + r) x y) := by
      rw [← div_eq_inv_mul, le_div_iff₀' hε_pos_coef]; exact hmul
    exact h1.trans_eq (by field_simp [hn_pos.ne']; ring)

private lemma tendsto_of_tendsto_mul_add {f : ℕ → ℝ} {m : ℕ} (hm : 0 < m) {L : ℝ}
    (hrem : ∀ r < m, Tendsto (fun n : ℕ ↦ f (m * n + r)) atTop (𝓝 L)) :
    Tendsto f atTop (𝓝 L) := by
  rw [Filter.tendsto_atTop']; intro U hU
  choose N hN using fun r (hr : r ∈ Finset.range m) ↦
    (Filter.tendsto_atTop'.mp (hrem r (Finset.mem_range.mp hr))) U hU
  refine ⟨m * ((Finset.range m).sup fun r ↦ if hr : r ∈ Finset.range m then N r hr else 0) + m,
    fun k hk ↦ ?_⟩
  let q : ℕ := k / m; let r : ℕ := k % m
  have hrmem : r ∈ Finset.range m := Finset.mem_range.mpr (Nat.mod_lt k hm)
  have hq : N r hrmem ≤ q := by
    have hleM := Finset.le_sup (f := fun r ↦ if hr : r ∈ Finset.range m then N r hr else 0) hrmem
    have hmul : m * ((Finset.range m).sup fun r ↦
      if hr : r ∈ Finset.range m then N r hr else 0) + m ≤ m * q + r := by
      simpa only [q, r, Nat.div_add_mod k m] using hk
    have hr_lt : r < m := Finset.mem_range.mp hrmem
    simpa [hrmem] using (by nlinarith : (if h : r ∈ Finset.range m then N r h else 0) ≤ q)
  simpa only [q, r, Nat.div_add_mod k m] using hN r hrmem q hq

/-- **Kingman–Orey–Gerl Markov chain ratio limit theorem**: for an irreducible strongly aperiodic
Markov transition kernel `κ` on a measurable space with measurable singletons,
`((κ ^ (n + 1)) x {y}).toReal / ((κ ^ n) x {y}).toReal` converges to `κ.spectralRadius x`
for all `x, y : S`. -/
theorem IsStronglyAperiodic.tendsto_div_pow_apply_singleton {S : Type*} [MeasurableSpace S]
    [MeasurableSingletonClass S] {κ : Kernel S S} [IsMarkovKernel κ]
    [κ.IsIrreducible Measure.count] (hκ : κ.IsStronglyAperiodic) (x y : S) :
    Tendsto (fun n : ℕ ↦ ((κ ^ (n + 1)) x {y}).toReal / ((κ ^ n) x {y}).toReal)
      atTop (𝓝 (κ.spectralRadius x)) := by
  have hcount : Countable S := countable_of_isIrreducible_count (κ := κ)
  have haper : κ.IsAperiodic := hκ.isAperiodic
  let ρ : ℝ := κ.spectralRadius x; have hρ_pos : 0 < ρ := spectralRadius_pos x
  obtain ⟨h, hh_pos, hh_sum, hh_sub⟩ := exists_pos_subharmonic_of_isIrreducible (κ := κ) x
  let ph := hProcess κ ρ h
  obtain ⟨k₀, hk₀⟩ := eventually_atTop.mp hκ.eventually_mem_strongReturnTimes
  have hadd : ∀ {m : ℕ}, k₀ ≤ m →
      Tendsto (fun N : ℕ ↦ matPow ph (N + m) x y / matPow ph N x y) atTop (𝓝 1) := fun hm ↦
    tendsto_of_tendsto_mul_add ((mem_strongReturnTimes_iff κ _).mp (hk₀ _ hm)).1 fun r _ ↦ by
      simpa only [Nat.add_right_comm (_ * _) r _] using
        tendsto_div_matPow_hProcess_step haper hh_pos hh_sum hh_sub (hk₀ _ hm) r x y
  have hquot : Tendsto (fun N : ℕ ↦ (matPow ph (N + (k₀ + 1)) x y / matPow ph N x y) /
      (matPow ph (N + k₀) x y / matPow ph N x y)) atTop (𝓝 1) := by
    change Tendsto ((fun N ↦ matPow ph (N + (k₀ + 1)) x y / matPow ph N x y) /
      (fun N ↦ matPow ph (N + k₀) x y / matPow ph N x y)) atTop (𝓝 1)
    simpa only [div_one] using (hadd (Nat.le_succ k₀)).div (hadd le_rfl) one_ne_zero
  have hev_pos : ∀ᶠ N : ℕ in atTop, 0 < matPow ph N x y := by
    filter_upwards [haper.eventually_pos_pow_apply_singleton x y] with N hN
    rw [matPow_hProcess_eq κ hρ_pos hh_pos]
    exact div_pos (mul_pos (ENNReal.toReal_pos hN.ne' (measure_ne_top _ _)) (hh_pos y))
      (mul_pos (pow_pos hρ_pos N) (hh_pos x))
  have hph_one : Tendsto (fun N : ℕ ↦ matPow ph (N + 1) x y / matPow ph N x y) atTop (𝓝 1) :=
    (tendsto_add_atTop_iff_nat k₀).mp (hquot.congr'
      (hev_pos.mono fun N hN ↦ by rw [div_div_div_cancel_right₀ hN.ne', ← Nat.add_assoc]))
  refine (by simpa only [mul_one] using tendsto_const_nhds.mul hph_one :
      Tendsto (fun N : ℕ ↦ ρ * (matPow ph (N + 1) x y / matPow ph N x y)) atTop (𝓝 ρ)).congr
    fun N ↦ ?_
  rw [matPow_hProcess_eq κ hρ_pos hh_pos (N + 1) x y, matPow_hProcess_eq κ hρ_pos hh_pos N x y]
  by_cases h0 : ((κ ^ N) x {y}).toReal = 0
  · simp [h0]
  · rw [_root_.pow_succ ρ N]; field_simp [h0, (hh_pos y).ne', (hh_pos x).ne', hρ_pos.ne']

end RatioLimitTheorem

/-! ### 5. Concrete `[Nontrivial]` positive and sharpness witnesses -/

section Witnesses

/-- Concrete `[Nontrivial]` positive witness: the standard lazy 2-cycle
`(TauCeti.Probability.cycleKernel 2).stdLazyKernel` on `Fin 2` is strongly aperiodic. -/
theorem isStronglyAperiodic_stdLazyKernel_cycleKernel_two :
    (TauCeti.Probability.cycleKernel 2).stdLazyKernel.IsStronglyAperiodic :=
  IsStronglyAperiodic.stdLazyKernel _

/-- Concrete `[Nontrivial]` ratio-limit convergence witness on `Fin 2`:
`(((cycleKernel 2).stdLazyKernel ^ (n + 1)) x {y}).toReal` divided by
`(((cycleKernel 2).stdLazyKernel ^ n) x {y}).toReal` converges to `1 = spectralRadius` for all
`x, y : Fin 2`. -/
theorem tendsto_div_pow_stdLazyKernel_cycleKernel_two (x y : Fin 2) :
    Tendsto (fun n : ℕ ↦
      (((TauCeti.Probability.cycleKernel 2).stdLazyKernel ^ (n + 1)) x {y}).toReal /
        (((TauCeti.Probability.cycleKernel 2).stdLazyKernel ^ n) x {y}).toReal)
      atTop (𝓝 1) := by
  simpa only [spectralRadius_stdLazyKernel_cycleKernel_two x] using
    isStronglyAperiodic_stdLazyKernel_cycleKernel_two.tendsto_div_pow_apply_singleton x y

/-- Combined `[Nontrivial]` witness with `IsIrreducible`, `IsStronglyAperiodic`,
`spectralRadius = 1`, and ratio-limit convergence to `spectralRadius`. -/
theorem exists_nontrivial_stronglyAperiodic_ratioLimit_witness :
    ∃ (S : Type) (_ : Nontrivial S) (_ : MeasurableSpace S) (_ : MeasurableSingletonClass S)
      (κ : Kernel S S) (_ : IsMarkovKernel κ),
      κ.IsIrreducible Measure.count ∧ κ.IsStronglyAperiodic ∧
        (∀ x : S, κ.spectralRadius x = 1) ∧
        ∀ x y : S, Tendsto (fun n : ℕ ↦ ((κ ^ (n + 1)) x {y}).toReal / ((κ ^ n) x {y}).toReal)
          atTop (𝓝 (κ.spectralRadius x)) :=
  ⟨Fin 2, inferInstance, inferInstance, inferInstance,
    (TauCeti.Probability.cycleKernel 2).stdLazyKernel, inferInstance, inferInstance,
    isStronglyAperiodic_stdLazyKernel_cycleKernel_two, spectralRadius_stdLazyKernel_cycleKernel_two,
    fun x y ↦ isStronglyAperiodic_stdLazyKernel_cycleKernel_two.tendsto_div_pow_apply_singleton x y⟩

/-- Concrete `[Nontrivial]` sharpness witness: `TauCeti.Probability.cycleKernel 2` on `Fin 2` is
irreducible yet NOT strongly aperiodic. -/
theorem not_isStronglyAperiodic_cycleKernel_two :
    ¬ (TauCeti.Probability.cycleKernel 2).IsStronglyAperiodic :=
  fun h ↦ not_isAperiodic_cycleKernel_two h.isAperiodic

/-- For `TauCeti.Probability.cycleKernel 2` on `Fin 2`, every consecutive diagonal return ratio
vanishes identically. -/
theorem div_pow_cycleKernel_two_eq_zero (x : Fin 2) (n : ℕ) :
    ((TauCeti.Probability.cycleKernel 2 ^ (n + 1)) x {x}).toReal /
      ((TauCeti.Probability.cycleKernel 2 ^ n) x {x}).toReal = 0 := by
  rw [TauCeti.Probability.cycleKernel_pow_apply_singleton_self,
    TauCeti.Probability.cycleKernel_pow_apply_singleton_self]
  by_cases hn : 2 ∣ n
  · have hn1 : ¬ (2 ∣ n + 1) := by omega
    simp [hn, hn1]
  · simp [hn]

/-- `TauCeti.Probability.cycleKernel 2` on `Fin 2` has spectral radius `1` at every state. -/
theorem spectralRadius_cycleKernel_two (x : Fin 2) :
    (TauCeti.Probability.cycleKernel 2).spectralRadius x = 1 := by
  refine le_antisymm (spectralRadius_le_one x) ?_; rw [spectralRadius_def]
  exact Filter.le_limsup_of_frequently_le (Filter.frequently_atTop.mpr fun N ↦ ⟨2 * (N + 1),
    by omega, by rw [TauCeti.Probability.cycleKernel_pow_apply_singleton_self]; simp⟩)
    (Filter.isBoundedUnder_of ⟨1, fun n ↦ Real.rpow_le_one ENNReal.toReal_nonneg
      (ENNReal.toReal_le_of_le_ofReal zero_le_one (by simpa using (prob_le_one :
        (TauCeti.Probability.cycleKernel 2 ^ n) x {x} ≤ 1))) (inv_nonneg.mpr (Nat.cast_nonneg n))⟩)

/-- Negative sharpness witness: `TauCeti.Probability.cycleKernel 2` on `Fin 2` is irreducible,
not strongly aperiodic, and its ratio `((κ ^ (n + 1)) 0 {0}).toReal / ((κ ^ n) 0 {0}).toReal`
equals `0` for all `n` (never converging to `spectralRadius = 1`). -/
theorem not_tendsto_div_pow_cycleKernel_two :
    (TauCeti.Probability.cycleKernel 2).IsIrreducible Measure.count ∧
      ¬ (TauCeti.Probability.cycleKernel 2).IsStronglyAperiodic ∧
      (TauCeti.Probability.cycleKernel 2).spectralRadius 0 = 1 ∧
      (∀ n : ℕ, ((TauCeti.Probability.cycleKernel 2 ^ (n + 1)) 0 {0}).toReal /
        ((TauCeti.Probability.cycleKernel 2 ^ n) 0 {0}).toReal = 0) ∧
      ¬ Tendsto (fun n : ℕ ↦ ((TauCeti.Probability.cycleKernel 2 ^ (n + 1)) 0 {0}).toReal /
        ((TauCeti.Probability.cycleKernel 2 ^ n) 0 {0}).toReal)
        atTop (𝓝 ((TauCeti.Probability.cycleKernel 2).spectralRadius 0)) := by
  refine ⟨inferInstance, not_isStronglyAperiodic_cycleKernel_two,
    spectralRadius_cycleKernel_two 0, div_pow_cycleKernel_two_eq_zero 0, fun htend ↦
    zero_ne_one (tendsto_const_nhds_iff.mp <| by
      simpa only [div_pow_cycleKernel_two_eq_zero 0, spectralRadius_cycleKernel_two 0] using htend)⟩

end Witnesses

end ProbabilityTheory.Kernel
