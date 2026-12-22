module

public import PaperLib.Analysis.Calculus.PeanoTaylor
public import Mathlib.Analysis.SpecialFunctions.Pow.Real

import Mathlib.Analysis.Asymptotics.Lemmas
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Deriv

/-!
# Sikkema's Asymptotic Approximation Theorem for Positive Linear Operators

Pointwise asymptotic expansion theorem of Sikkema (1970, Theorem 3) for sequences of linear
operators positive on a domain $I \subseteq \mathbb{R}$, together with the $q = 1$ Voronovskaja
corollary, concrete symmetric two-point positive-operator instantiation, and sharpness witness
showing failure when positivity is omitted.

## Main declarations

- `Approximation.sikkema_asymptotic_expansion`: Sikkema's general asymptotic expansion of order
  $2 q$ for sequences of eventually linear and positive functionals on a subspace $D \subseteq
  \mathbb{R}^{\mathbb{R}}$ at an expansion point $x_0 \in \mathbb{R}$ under pointwise
  `Calculus.HasIteratedDerivAt (2 * q) f x₀` (resp. `ContinuousAt f x₀` for $q = 0$) and growth
  $|f(t)| \le M (1 + (t - x_0)^{2 q})$ on $I$.
- `Approximation.sikkema_asymptotic_expansion_of_isBigO`: variant accepting
  $L_n((t - x_0)^{2q+2}) = O(n^{-(q+1)})$ directly.
- `Approximation.sikkema_asymptotic_expansion_of_bounded`: variant for bounded functions on $I$.
- `Approximation.voronovskaja_of_positiveLinear`: $q = 1$ Voronovskaja limit theorem.
- `Approximation.exists_sikkema_twoPoint_witness`: non-vacuity witness instantiating the theorem
  on a symmetric two-point positive linear operator.
- `Approximation.exists_sikkema_nonpos_counterexample`: sharpness counterexample refuting the
  expansion when positivity is dropped while exact moments through order $4$ vanish.

## References

- P. C. Sikkema, *On some linear positive operators*, Indag. Math. 32 (1970), 327–337, Theorem 3.
* Ulrich Abel, Octavian Agratini, Radu Paltanea, *A complete asymptotic expansion for the
  semi-exponential Post-Widder operators*, arXiv:2509.12270 (2025) (source licensed under CC BY
  4.0).
-/

public section

open Filter Set Topology

namespace Approximation

section Sikkema

private lemma eval_taylor_sum_mem {D : Submodule ℝ (ℝ → ℝ)} {f : ℝ → ℝ} {x₀ : ℝ} {n : ℕ}
    (hmono : ∀ s ≤ n, (fun t ↦ (t - x₀) ^ s) ∈ D) :
    (fun t ↦ ∑ s ∈ Finset.range (n + 1),
      (iteratedDeriv s f x₀ / (s.factorial : ℝ)) * (t - x₀) ^ s) ∈ D := by
  have hcoe : (fun t ↦ ∑ s ∈ Finset.range (n + 1),
      (iteratedDeriv s f x₀ / (s.factorial : ℝ)) * (t - x₀) ^ s) =
      (∑ s ∈ Finset.range (n + 1),
        (iteratedDeriv s f x₀ / (s.factorial : ℝ)) • (fun t ↦ (t - x₀) ^ s)) := by
    ext t
    simp [Finset.sum_apply, Pi.smul_apply, smul_eq_mul]
  rw [hcoe]
  exact D.sum_mem fun s hs ↦ D.smul_mem _ (hmono s (Nat.lt_succ_iff.mp (Finset.mem_range.mp hs)))

private lemma linear_pos_abs_le {I : Set ℝ} {D : Submodule ℝ (ℝ → ℝ)} {L : (ℝ → ℝ) → ℝ}
    (hadd : ∀ g ∈ D, ∀ h ∈ D, L (g + h) = L g + L h)
    (hsmul : ∀ (c : ℝ) g, g ∈ D → L (c • g) = c * L g)
    (hpos : ∀ g ∈ D, (∀ t ∈ I, 0 ≤ g t) → 0 ≤ L g)
    {g h : ℝ → ℝ} (hg : g ∈ D) (hh : h ∈ D) (hle : ∀ t ∈ I, |g t| ≤ h t) :
    |L g| ≤ L h := by
  have hsub1 : h - g ∈ D := D.sub_mem hh hg
  have hsub2 : h + g ∈ D := D.add_mem hh hg
  have hnonneg1 : ∀ t ∈ I, 0 ≤ (h - g) t := fun t ht ↦
    sub_nonneg.mpr ((le_abs_self (g t)).trans (hle t ht))
  have hnonneg2 : ∀ t ∈ I, 0 ≤ (h + g) t := fun t ht ↦ by
    have habs := abs_le.mp (hle t ht)
    dsimp [Pi.add_apply]
    linarith
  have hLsub1 : L (h - g) = L h - L g := by
    rw [sub_eq_add_neg, hadd h hh (-g) (D.neg_mem hg), show (-g) = (-1 : ℝ) • g by ext; simp,
      hsmul (-1) g hg]
    ring
  have hLsub2 : L (h + g) = L h + L g := hadd h hh g hg
  have h1 : 0 ≤ L h - L g := hLsub1 ▸ hpos (h - g) hsub1 hnonneg1
  have h2 : 0 ≤ L h + L g := hLsub2 ▸ hpos (h + g) hsub2 hnonneg2
  exact abs_le.mpr ⟨by linarith, by linarith⟩

private lemma linear_apply_sum {D : Submodule ℝ (ℝ → ℝ)} {L : (ℝ → ℝ) → ℝ}
    (hadd : ∀ g ∈ D, ∀ h ∈ D, L (g + h) = L g + L h)
    (hsmul : ∀ (c : ℝ) g, g ∈ D → L (c • g) = c * L g)
    {ι : Type*} (s : Finset ι) (c : ι → ℝ) (g : ι → ℝ → ℝ) (hg : ∀ i ∈ s, g i ∈ D) :
    L (∑ i ∈ s, c i • g i) = ∑ i ∈ s, c i * L (g i) := by
  classical
  induction s using Finset.induction_on with
  | empty =>
    simp only [Finset.sum_empty]
    have h0 : L (0 : ℝ → ℝ) = 0 := by
      simpa using hsmul 0 0 D.zero_mem
    exact h0
  | @insert a s ha ih =>
    rw [Finset.sum_insert ha, Finset.sum_insert ha]
    have hga : c a • g a ∈ D := D.smul_mem (c a) (hg a (Finset.mem_insert_self a s))
    have hgs : ∑ i ∈ s, c i • g i ∈ D :=
      D.sum_mem fun i hi ↦ D.smul_mem (c i) (hg i (Finset.mem_insert_of_mem hi))
    rw [hadd _ hga _ hgs, hsmul (c a) (g a) (hg a (Finset.mem_insert_self a s)),
      ih fun i hi ↦ hg i (Finset.mem_insert_of_mem hi)]

private lemma exists_taylor_domination_const {I : Set ℝ} {f : ℝ → ℝ} {x₀ : ℝ} {q : ℕ}
    {M η : ℝ} (hM : 0 ≤ M) (hη : 0 < η)
    (hbound : ∀ t ∈ I, |f t| ≤ M * (1 + (t - x₀) ^ (2 * q))) :
    ∃ K : ℝ, 0 ≤ K ∧ ∀ t ∈ I, η ≤ |t - x₀| →
      |f t - taylorWithinEval f (2 * q) Set.univ x₀ t| ≤ K * (t - x₀) ^ (2 * q + 2) := by
  let coeffBound : ℝ :=
    ∑ s ∈ Finset.range (2 * q + 1), |iteratedDeriv s f x₀ / (s.factorial : ℝ)| * η ^ (s : ℤ)
  let K : ℝ := (M * (1 / η ^ (2 * q) + 1) + coeffBound / η ^ (2 * q)) / η ^ 2
  have hcb_nonneg : 0 ≤ coeffBound :=
    Finset.sum_nonneg fun s _ ↦ by positivity
  have hK_nonneg : 0 ≤ K := by positivity
  refine ⟨K, hK_nonneg, fun t htI htd ↦ ?_⟩
  have hpow2q_eq : (t - x₀) ^ (2 * q) = |t - x₀| ^ (2 * q) := by
    rw [pow_mul, pow_mul, sq_abs]
  have hpow2q2_eq : (t - x₀) ^ (2 * q + 2) = |t - x₀| ^ (2 * q + 2) := by
    rw [show 2 * q + 2 = 2 * (q + 1) by ring, pow_mul, pow_mul, sq_abs]
  have h1_le : 1 ≤ (1 / η ^ (2 * q)) * (t - x₀) ^ (2 * q) := by
    rw [hpow2q_eq, one_div, inv_mul_eq_div, le_div_iff₀ (pow_pos hη _), one_mul]
    exact pow_le_pow_left₀ hη.le htd _
  have hf_le : |f t| ≤ M * (1 / η ^ (2 * q) + 1) * (t - x₀) ^ (2 * q) := by
    calc
      |f t| ≤ M * (1 + (t - x₀) ^ (2 * q)) := hbound t htI
      _ ≤ M * ((1 / η ^ (2 * q)) * (t - x₀) ^ (2 * q) + (t - x₀) ^ (2 * q)) := by
        gcongr
      _ = M * (1 / η ^ (2 * q) + 1) * (t - x₀) ^ (2 * q) := by ring
  have htaylor_le : |taylorWithinEval f (2 * q) Set.univ x₀ t| ≤
      (coeffBound / η ^ (2 * q)) * (t - x₀) ^ (2 * q) := by
    rw [Calculus.taylorWithinEval_univ_eq_sum]
    calc
      |∑ s ∈ Finset.range (2 * q + 1),
          ((s.factorial : ℝ)⁻¹ * (t - x₀) ^ s) • iteratedDeriv s f x₀|
          ≤ ∑ s ∈ Finset.range (2 * q + 1),
              |((s.factorial : ℝ)⁻¹ * (t - x₀) ^ s) • iteratedDeriv s f x₀| :=
            Finset.abs_sum_le_sum_abs _ _
      _ = ∑ s ∈ Finset.range (2 * q + 1),
            |iteratedDeriv s f x₀ / (s.factorial : ℝ)| * |t - x₀| ^ s := by
          refine Finset.sum_congr rfl fun s _ ↦ ?_
          rw [smul_eq_mul, abs_mul, abs_mul, abs_inv, abs_pow, Nat.abs_cast, div_eq_mul_inv,
            abs_mul, abs_inv, Nat.abs_cast]
          ring
      _ ≤ ∑ s ∈ Finset.range (2 * q + 1),
            (|iteratedDeriv s f x₀ / (s.factorial : ℝ)| * η ^ (s : ℤ) / η ^ (2 * q)) *
              (t - x₀) ^ (2 * q) := by
          refine Finset.sum_le_sum fun s hs ↦ ?_
          have hs_le : s ≤ 2 * q := Nat.lt_succ_iff.mp (Finset.mem_range.mp hs)
          have hterm : |t - x₀| ^ s ≤ (η ^ (s : ℤ) / η ^ (2 * q)) * (t - x₀) ^ (2 * q) := by
            rw [hpow2q_eq, div_mul_eq_mul_div, le_div_iff₀ (pow_pos hη (2 * q))]
            calc
              |t - x₀| ^ s * η ^ (2 * q)
                  = |t - x₀| ^ s * (η ^ s * η ^ (2 * q - s)) := by
                    rw [← pow_add, Nat.add_sub_of_le hs_le]
              _ ≤ |t - x₀| ^ s * (η ^ s * |t - x₀| ^ (2 * q - s)) := by
                    gcongr
              _ = η ^ (s : ℤ) * (|t - x₀| ^ s * |t - x₀| ^ (2 * q - s)) := by
                    rw [zpow_natCast]; ring
              _ = η ^ (s : ℤ) * |t - x₀| ^ (2 * q) := by
                    rw [← pow_add, Nat.add_sub_of_le hs_le]
          calc
            |iteratedDeriv s f x₀ / (s.factorial : ℝ)| * |t - x₀| ^ s
                ≤ |iteratedDeriv s f x₀ / (s.factorial : ℝ)| *
                    ((η ^ (s : ℤ) / η ^ (2 * q)) * (t - x₀) ^ (2 * q)) :=
                  mul_le_mul_of_nonneg_left hterm (abs_nonneg _)
            _ = (|iteratedDeriv s f x₀ / (s.factorial : ℝ)| * η ^ (s : ℤ) / η ^ (2 * q)) *
                  (t - x₀) ^ (2 * q) := by ring
      _ = (coeffBound / η ^ (2 * q)) * (t - x₀) ^ (2 * q) := by
          rw [← Finset.sum_mul, Finset.sum_div]
  have hcomb : |f t - taylorWithinEval f (2 * q) Set.univ x₀ t| ≤
      (M * (1 / η ^ (2 * q) + 1) + coeffBound / η ^ (2 * q)) * (t - x₀) ^ (2 * q) := by
    calc
      |f t - taylorWithinEval f (2 * q) Set.univ x₀ t|
          ≤ |f t| + |taylorWithinEval f (2 * q) Set.univ x₀ t| := abs_sub _ _
      _ ≤ M * (1 / η ^ (2 * q) + 1) * (t - x₀) ^ (2 * q) +
            (coeffBound / η ^ (2 * q)) * (t - x₀) ^ (2 * q) := add_le_add hf_le htaylor_le
      _ = _ := by ring
  have hstep : (t - x₀) ^ (2 * q) ≤ (1 / η ^ 2) * (t - x₀) ^ (2 * q + 2) := by
    rw [hpow2q_eq, hpow2q2_eq, one_div, inv_mul_eq_div, le_div_iff₀ (pow_pos hη 2), pow_add]
    exact mul_le_mul_of_nonneg_left (pow_le_pow_left₀ hη.le htd 2) (by positivity)
  calc
    |f t - taylorWithinEval f (2 * q) Set.univ x₀ t|
        ≤ (M * (1 / η ^ (2 * q) + 1) + coeffBound / η ^ (2 * q)) * (t - x₀) ^ (2 * q) := hcomb
    _ ≤ (M * (1 / η ^ (2 * q) + 1) + coeffBound / η ^ (2 * q)) *
          ((1 / η ^ 2) * (t - x₀) ^ (2 * q + 2)) := by
        gcongr
    _ = K * (t - x₀) ^ (2 * q + 2) := by dsimp [K]; ring

/-- **Sikkema's asymptotic approximation theorem** (Sikkema 1970, Theorem 3):
Let `L n` be a sequence of real-valued functionals that are eventually linear and positive on `I`
on a subspace `D` containing `(t - x₀)^s` for `0 ≤ s ≤ 2 * q + 2`. If `f ∈ D` satisfies
`|f t| ≤ M * (1 + (t - x₀)^(2 * q))` on `I`, admits the `(2 * q)`-th pointwise derivative at `x₀`
(or is continuous at `x₀` when `q = 0`), and the central moments satisfy
`L n (· - x₀)^(2 * q) = O(n^(-q))` and `L n (· - x₀)^(2 * q + 2) = o(n^(-q))`, then
$$L_n f = \sum_{s=0}^{2 q} \frac{f^{(s)}(x_0)}{s!} L_n\bigl((\cdot - x_0)^s\bigr) + o(n^{-q}).$$ -/
theorem sikkema_asymptotic_expansion {I : Set ℝ} {D : Submodule ℝ (ℝ → ℝ)}
    {L : ℕ → (ℝ → ℝ) → ℝ} {f : ℝ → ℝ} {x₀ : ℝ} {q : ℕ}
    (hL_add : ∀ᶠ n in atTop, ∀ g ∈ D, ∀ h ∈ D, L n (g + h) = L n g + L n h)
    (hL_smul : ∀ᶠ n in atTop, ∀ (c : ℝ) g, g ∈ D → L n (c • g) = c * L n g)
    (hL_pos : ∀ᶠ n in atTop, ∀ g ∈ D, (∀ t ∈ I, 0 ≤ g t) → 0 ≤ L n g)
    (hmono : ∀ s ≤ 2 * q + 2, (fun t ↦ (t - x₀) ^ s) ∈ D)
    (hfD : f ∈ D)
    (hbound : ∃ M : ℝ, 0 ≤ M ∧ ∀ t ∈ I, |f t| ≤ M * (1 + (t - x₀) ^ (2 * q)))
    (hf_diff : 1 ≤ q → Calculus.HasIteratedDerivAt (2 * q) f x₀)
    (hf_cont : q = 0 → ContinuousAt f x₀)
    (hmom1 : (fun n : ℕ ↦ L n (fun t ↦ (t - x₀) ^ (2 * q))) =O[atTop]
      fun n : ℕ ↦ (n : ℝ) ^ (-(q : ℝ)))
    (hmom2 : (fun n : ℕ ↦ L n (fun t ↦ (t - x₀) ^ (2 * q + 2))) =o[atTop]
      fun n : ℕ ↦ (n : ℝ) ^ (-(q : ℝ))) :
    (fun n : ℕ ↦ L n f -
      ∑ s ∈ Finset.range (2 * q + 1),
        (iteratedDeriv s f x₀ / (s.factorial : ℝ)) * L n (fun t ↦ (t - x₀) ^ s)) =o[atTop]
      fun n : ℕ ↦ (n : ℝ) ^ (-(q : ℝ)) := by
  obtain ⟨M, hM, hMb⟩ := hbound
  obtain ⟨C, hC, hC_ev⟩ := hmom1.exists_nonneg
  have hC1 : 0 < C + 1 := by linarith
  have hpeano :
      (fun t ↦ f t - taylorWithinEval f (2 * q) Set.univ x₀ t) =o[𝓝 x₀]
        fun t ↦ (t - x₀) ^ (2 * q) :=
    Calculus.taylorWithinEval_isLittleO_of_hasIteratedDerivAt
      (fun _ ↦ hf_diff (by omega)) (fun h0 ↦ hf_cont (by omega))
  rw [Asymptotics.isLittleO_iff]
  intro ε hε
  let ε' : ℝ := ε / (2 * (C + 1))
  have hε' : 0 < ε' := by positivity
  obtain ⟨η, hη, hη_ball⟩ := Metric.eventually_nhds_iff.mp
    ((Asymptotics.isLittleO_iff.mp hpeano) hε')
  obtain ⟨K, hK, hK_dom⟩ := exists_taylor_domination_const hM hη hMb
  have hpow2q_even : ∀ t : ℝ, |(t - x₀) ^ (2 * q)| = (t - x₀) ^ (2 * q) := fun t ↦ by
    rw [abs_pow, pow_mul, pow_mul, sq_abs]
  have hR_bound : ∀ t ∈ I, |f t - taylorWithinEval f (2 * q) Set.univ x₀ t| ≤
      ε' * (t - x₀) ^ (2 * q) + K * (t - x₀) ^ (2 * q + 2) := by
    intro t htI
    by_cases hlt : |t - x₀| < η
    · have hball : dist t x₀ < η := by rwa [Real.dist_eq]
      have hloc := hη_ball hball
      rw [Real.norm_eq_abs, Real.norm_eq_abs, hpow2q_even] at hloc
      have hnonneg2 : 0 ≤ K * (t - x₀) ^ (2 * q + 2) := by
        have hp : 0 ≤ (t - x₀) ^ (2 * q + 2) := by
          rw [show 2 * q + 2 = 2 * (q + 1) by ring, pow_mul]
          positivity
        exact mul_nonneg hK hp
      linarith
    · have hge : η ≤ |t - x₀| := not_lt.mp hlt
      have hfar := hK_dom t htI hge
      have hnonneg1 : 0 ≤ ε' * (t - x₀) ^ (2 * q) := by
        have hp : 0 ≤ (t - x₀) ^ (2 * q) := by rw [pow_mul]; positivity
        exact mul_nonneg hε'.le hp
      linarith
  let T : ℝ → ℝ := fun t ↦ ∑ s ∈ Finset.range (2 * q + 1),
    (iteratedDeriv s f x₀ / (s.factorial : ℝ)) * (t - x₀) ^ s
  have hT_eq : T = fun t ↦ taylorWithinEval f (2 * q) Set.univ x₀ t := by
    ext t
    rw [Calculus.taylorWithinEval_univ_eq_sum]
    refine Finset.sum_congr rfl fun s _ ↦ ?_
    rw [smul_eq_mul, div_eq_mul_inv]
    ring
  have hTD : T ∈ D := eval_taylor_sum_mem fun s hs ↦ hmono s (by omega)
  have hRD : f - T ∈ D := D.sub_mem hfD hTD
  let maj : ℝ → ℝ := fun t ↦ ε' * (t - x₀) ^ (2 * q) + K * (t - x₀) ^ (2 * q + 2)
  have hmajD : maj ∈ D := D.add_mem
    (D.smul_mem ε' (hmono (2 * q) (by omega)))
    (D.smul_mem K (hmono (2 * q + 2) le_rfl))
  have hm2_ev : ∀ᶠ n : ℕ in atTop,
      (K + 1) * ‖L n (fun t ↦ (t - x₀) ^ (2 * q + 2))‖ ≤ (ε / 2) * ‖(n : ℝ) ^ (-(q : ℝ))‖ := by
    have hK1 : 0 < K + 1 := by linarith
    have hlt := (Asymptotics.isLittleO_iff.mp hmom2) (show 0 < (ε / 2) / (K + 1) by positivity)
    filter_upwards [hlt] with n hn
    calc
      (K + 1) * ‖L n (fun t ↦ (t - x₀) ^ (2 * q + 2))‖
          ≤ (K + 1) * (((ε / 2) / (K + 1)) * ‖(n : ℝ) ^ (-(q : ℝ))‖) :=
            mul_le_mul_of_nonneg_left hn hK1.le
      _ = (ε / 2) * ‖(n : ℝ) ^ (-(q : ℝ))‖ := by field_simp [hK1.ne']
  have hC_ev' := (Asymptotics.isBigOWith_iff.mp hC_ev)
  filter_upwards [hL_add, hL_smul, hL_pos, hC_ev', hm2_ev] with n hadd hsmul hpos h1 h2
  have hLn_sub : L n (f - T) =
      L n f - ∑ s ∈ Finset.range (2 * q + 1),
        (iteratedDeriv s f x₀ / (s.factorial : ℝ)) * L n (fun t ↦ (t - x₀) ^ s) := by
    have hsub : f - T = f + (-1 : ℝ) • T := by
      ext t
      simp only [Pi.sub_apply, Pi.add_apply, Pi.smul_apply, smul_eq_mul]
      ring
    rw [hsub, hadd f hfD ((-1 : ℝ) • T) (D.smul_mem (-1) hTD), hsmul (-1) T hTD]
    have hLT : L n T = ∑ s ∈ Finset.range (2 * q + 1),
        (iteratedDeriv s f x₀ / (s.factorial : ℝ)) * L n (fun t ↦ (t - x₀) ^ s) := by
      have hT_smul : T = ∑ s ∈ Finset.range (2 * q + 1),
          (iteratedDeriv s f x₀ / (s.factorial : ℝ)) • (fun t ↦ (t - x₀) ^ s) := by
        ext t
        simp [T, Finset.sum_apply, Pi.smul_apply, smul_eq_mul]
      rw [hT_smul]
      exact linear_apply_sum hadd hsmul _ _ _ fun s hs ↦
        hmono s (by have := Finset.mem_range.mp hs; omega)
    rw [hLT]
    ring
  have hLn_maj : L n maj =
      ε' * L n (fun t ↦ (t - x₀) ^ (2 * q)) + K * L n (fun t ↦ (t - x₀) ^ (2 * q + 2)) := by
    have hsplit : maj = ε' • (fun t ↦ (t - x₀) ^ (2 * q)) +
        K • (fun t ↦ (t - x₀) ^ (2 * q + 2)) := rfl
    rw [hsplit, hadd _ (D.smul_mem ε' (hmono (2 * q) (by omega))) _
        (D.smul_mem K (hmono (2 * q + 2) le_rfl)),
      hsmul ε' _ (hmono (2 * q) (by omega)), hsmul K _ (hmono (2 * q + 2) le_rfl)]
  have habs_le := linear_pos_abs_le hadd hsmul hpos hRD hmajD (fun t ht ↦ by
    rw [Pi.sub_apply, hT_eq]
    exact hR_bound t ht)
  rw [hLn_sub, hLn_maj] at habs_le
  rw [Real.norm_eq_abs]
  calc
    |L n f - ∑ s ∈ Finset.range (2 * q + 1),
        (iteratedDeriv s f x₀ / (s.factorial : ℝ)) * L n (fun t ↦ (t - x₀) ^ s)|
        ≤ ε' * L n (fun t ↦ (t - x₀) ^ (2 * q)) +
            K * L n (fun t ↦ (t - x₀) ^ (2 * q + 2)) := habs_le
    _ ≤ ε' * ‖L n (fun t ↦ (t - x₀) ^ (2 * q))‖ +
          (K + 1) * ‖L n (fun t ↦ (t - x₀) ^ (2 * q + 2))‖ := by
        have ha : ε' * L n (fun t ↦ (t - x₀) ^ (2 * q)) ≤
            ε' * |L n (fun t ↦ (t - x₀) ^ (2 * q))| :=
          mul_le_mul_of_nonneg_left (le_abs_self _) hε'.le
        have hb : K * L n (fun t ↦ (t - x₀) ^ (2 * q + 2)) ≤
            (K + 1) * |L n (fun t ↦ (t - x₀) ^ (2 * q + 2))| := by
          calc
            K * L n (fun t ↦ (t - x₀) ^ (2 * q + 2))
                ≤ K * |L n (fun t ↦ (t - x₀) ^ (2 * q + 2))| :=
                  mul_le_mul_of_nonneg_left (le_abs_self _) hK
            _ ≤ (K + 1) * |L n (fun t ↦ (t - x₀) ^ (2 * q + 2))| :=
                  mul_le_mul_of_nonneg_right (by linarith) (abs_nonneg _)
        simpa only [Real.norm_eq_abs] using add_le_add ha hb
    _ ≤ ε' * (C * ‖(n : ℝ) ^ (-(q : ℝ))‖) + (ε / 2) * ‖(n : ℝ) ^ (-(q : ℝ))‖ := by
        gcongr
    _ ≤ (ε / 2) * ‖(n : ℝ) ^ (-(q : ℝ))‖ + (ε / 2) * ‖(n : ℝ) ^ (-(q : ℝ))‖ := by
        have hC_le : ε' * C ≤ ε / 2 := by
          dsimp [ε']
          rw [div_mul_eq_mul_div, div_le_div_iff₀ (by positivity) (by norm_num)]
          nlinarith
        rw [← mul_assoc]
        exact add_le_add (mul_le_mul_of_nonneg_right hC_le (norm_nonneg _)) le_rfl
    _ = ε * ‖(n : ℝ) ^ (-(q : ℝ))‖ := by ring

/-- Variant of `Approximation.sikkema_asymptotic_expansion` assuming the $(2q + 2)$-th central
moment is $O(n^{-(q + 1)})$ rather than $o(n^{-q})$. -/
theorem sikkema_asymptotic_expansion_of_isBigO {I : Set ℝ} {D : Submodule ℝ (ℝ → ℝ)}
    {L : ℕ → (ℝ → ℝ) → ℝ} {f : ℝ → ℝ} {x₀ : ℝ} {q : ℕ}
    (hL_add : ∀ᶠ n in atTop, ∀ g ∈ D, ∀ h ∈ D, L n (g + h) = L n g + L n h)
    (hL_smul : ∀ᶠ n in atTop, ∀ (c : ℝ) g, g ∈ D → L n (c • g) = c * L n g)
    (hL_pos : ∀ᶠ n in atTop, ∀ g ∈ D, (∀ t ∈ I, 0 ≤ g t) → 0 ≤ L n g)
    (hmono : ∀ s ≤ 2 * q + 2, (fun t ↦ (t - x₀) ^ s) ∈ D)
    (hfD : f ∈ D)
    (hbound : ∃ M : ℝ, 0 ≤ M ∧ ∀ t ∈ I, |f t| ≤ M * (1 + (t - x₀) ^ (2 * q)))
    (hf_diff : 1 ≤ q → Calculus.HasIteratedDerivAt (2 * q) f x₀)
    (hf_cont : q = 0 → ContinuousAt f x₀)
    (hmom1 : (fun n : ℕ ↦ L n (fun t ↦ (t - x₀) ^ (2 * q))) =O[atTop]
      fun n : ℕ ↦ (n : ℝ) ^ (-(q : ℝ)))
    (hmom2 : (fun n : ℕ ↦ L n (fun t ↦ (t - x₀) ^ (2 * q + 2))) =O[atTop]
      fun n : ℕ ↦ (n : ℝ) ^ (-((q + 1 : ℕ) : ℝ))) :
    (fun n : ℕ ↦ L n f -
      ∑ s ∈ Finset.range (2 * q + 1),
        (iteratedDeriv s f x₀ / (s.factorial : ℝ)) * L n (fun t ↦ (t - x₀) ^ s)) =o[atTop]
      fun n : ℕ ↦ (n : ℝ) ^ (-(q : ℝ)) := by
  have hstep : (fun n : ℕ ↦ (n : ℝ) ^ (-((q + 1 : ℕ) : ℝ))) =o[atTop]
      fun n : ℕ ↦ (n : ℝ) ^ (-(q : ℝ)) := by
    rw [Asymptotics.isLittleO_iff_tendsto']
    · have ht : Tendsto (fun n : ℕ ↦ (n : ℝ)⁻¹) atTop (𝓝 0) :=
        tendsto_inv_atTop_zero.comp tendsto_natCast_atTop_atTop
      refine ht.congr' ?_
      filter_upwards [eventually_ge_atTop 1] with n hn
      have hn_pos : (0 : ℝ) < n := by positivity
      rw [Nat.cast_add, Nat.cast_one, neg_add, Real.rpow_add hn_pos, Real.rpow_neg_one,
        mul_div_cancel_left₀ _ (Real.rpow_pos_of_pos hn_pos _).ne']
    · filter_upwards [eventually_ge_atTop 1] with n hn h0
      have hn_pos : (0 : ℝ) < n := by positivity
      exact absurd h0 (Real.rpow_pos_of_pos hn_pos _).ne'
  exact sikkema_asymptotic_expansion hL_add hL_smul hL_pos hmono hfD hbound hf_diff hf_cont hmom1
    (hmom2.trans_isLittleO hstep)

/-- Bounded-function specialization of `Approximation.sikkema_asymptotic_expansion`. -/
theorem sikkema_asymptotic_expansion_of_bounded {I : Set ℝ} {D : Submodule ℝ (ℝ → ℝ)}
    {L : ℕ → (ℝ → ℝ) → ℝ} {f : ℝ → ℝ} {x₀ : ℝ} {q : ℕ}
    (hL_add : ∀ᶠ n in atTop, ∀ g ∈ D, ∀ h ∈ D, L n (g + h) = L n g + L n h)
    (hL_smul : ∀ᶠ n in atTop, ∀ (c : ℝ) g, g ∈ D → L n (c • g) = c * L n g)
    (hL_pos : ∀ᶠ n in atTop, ∀ g ∈ D, (∀ t ∈ I, 0 ≤ g t) → 0 ≤ L n g)
    (hmono : ∀ s ≤ 2 * q + 2, (fun t ↦ (t - x₀) ^ s) ∈ D)
    (hfD : f ∈ D)
    (hbound : ∃ M : ℝ, 0 ≤ M ∧ ∀ t ∈ I, |f t| ≤ M)
    (hf_diff : 1 ≤ q → Calculus.HasIteratedDerivAt (2 * q) f x₀)
    (hf_cont : q = 0 → ContinuousAt f x₀)
    (hmom1 : (fun n : ℕ ↦ L n (fun t ↦ (t - x₀) ^ (2 * q))) =O[atTop]
      fun n : ℕ ↦ (n : ℝ) ^ (-(q : ℝ)))
    (hmom2 : (fun n : ℕ ↦ L n (fun t ↦ (t - x₀) ^ (2 * q + 2))) =o[atTop]
      fun n : ℕ ↦ (n : ℝ) ^ (-(q : ℝ))) :
    (fun n : ℕ ↦ L n f -
      ∑ s ∈ Finset.range (2 * q + 1),
        (iteratedDeriv s f x₀ / (s.factorial : ℝ)) * L n (fun t ↦ (t - x₀) ^ s)) =o[atTop]
      fun n : ℕ ↦ (n : ℝ) ^ (-(q : ℝ)) := by
  obtain ⟨M, hM, hMb⟩ := hbound
  refine sikkema_asymptotic_expansion hL_add hL_smul hL_pos hmono hfD
    ⟨M, hM, fun t ht ↦ ?_⟩ hf_diff hf_cont hmom1 hmom2
  have hp : 0 ≤ (t - x₀) ^ (2 * q) := by rw [pow_mul]; positivity
  calc
    |f t| ≤ M := hMb t ht
    _ ≤ M * (1 + (t - x₀) ^ (2 * q)) := by nlinarith

/-- **Voronovskaja asymptotic theorem** ($q = 1$ specialization of Sikkema's theorem):
if $L_n(1) = 1 + o(n^{-1})$, $n L_n(\cdot - x_0) \to a$, $n L_n((\cdot - x_0)^2) \to b$, and
$L_n((\cdot - x_0)^4) = o(n^{-1})$, then for every $f \in D$ admitting $f''(x_0)$ with
$|f(t)| \le M (1 + (t - x_0)^2)$ on $I$,
$$\lim_{n \to \infty} n\bigl(L_n f - f(x_0)\bigr) = a f'(x_0) + \frac{b}{2} f''(x_0).$$ -/
theorem voronovskaja_of_positiveLinear {I : Set ℝ} {D : Submodule ℝ (ℝ → ℝ)}
    {L : ℕ → (ℝ → ℝ) → ℝ} {f : ℝ → ℝ} {x₀ a b : ℝ}
    (hL_add : ∀ᶠ n in atTop, ∀ g ∈ D, ∀ h ∈ D, L n (g + h) = L n g + L n h)
    (hL_smul : ∀ᶠ n in atTop, ∀ (c : ℝ) g, g ∈ D → L n (c • g) = c * L n g)
    (hL_pos : ∀ᶠ n in atTop, ∀ g ∈ D, (∀ t ∈ I, 0 ≤ g t) → 0 ≤ L n g)
    (hmono : ∀ s ≤ 4, (fun t ↦ (t - x₀) ^ s) ∈ D)
    (hfD : f ∈ D)
    (hbound : ∃ M : ℝ, 0 ≤ M ∧ ∀ t ∈ I, |f t| ≤ M * (1 + (t - x₀) ^ 2))
    (hf_diff : Calculus.HasIteratedDerivAt 2 f x₀)
    (h0 : (fun n : ℕ ↦ (n : ℝ) * (L n (fun _ ↦ (1 : ℝ)) - 1)) =o[atTop] fun _ ↦ (1 : ℝ))
    (h1 : Tendsto (fun n : ℕ ↦ (n : ℝ) * L n (fun t ↦ t - x₀)) atTop (𝓝 a))
    (h2 : Tendsto (fun n : ℕ ↦ (n : ℝ) * L n (fun t ↦ (t - x₀) ^ 2)) atTop (𝓝 b))
    (h4 : (fun n : ℕ ↦ L n (fun t ↦ (t - x₀) ^ 4)) =o[atTop] fun n : ℕ ↦ (n : ℝ)⁻¹) :
    Tendsto (fun n : ℕ ↦ (n : ℝ) * (L n f - f x₀)) atTop
      (𝓝 (a * deriv f x₀ + (1 / 2 : ℝ) * b * iteratedDeriv 2 f x₀)) := by
  have hmom1 : (fun n : ℕ ↦ L n (fun t ↦ (t - x₀) ^ (2 * 1))) =O[atTop]
      fun n : ℕ ↦ (n : ℝ) ^ (-((1 : ℕ) : ℝ)) := by
    have h2b := h2.isBigO_one ℝ
    rw [Asymptotics.isBigO_iff] at h2b ⊢
    obtain ⟨C, hC⟩ := h2b
    refine ⟨C, ?_⟩
    filter_upwards [hC, eventually_ge_atTop 1] with n hn hn1
    have hn_pos : (0 : ℝ) < n := by positivity
    simp only [norm_one, mul_one, Real.norm_eq_abs] at hn ⊢
    rw [Nat.cast_one, Real.rpow_neg_one, abs_inv, abs_of_pos hn_pos]
    calc
      |L n (fun t ↦ (t - x₀) ^ 2)| = |(n : ℝ) * L n (fun t ↦ (t - x₀) ^ 2)| * (n : ℝ)⁻¹ := by
        rw [abs_mul, abs_of_pos hn_pos]
        field_simp [hn_pos.ne']
      _ ≤ C * (n : ℝ)⁻¹ := mul_le_mul_of_nonneg_right hn (by positivity)
  have hmom2 : (fun n : ℕ ↦ L n (fun t ↦ (t - x₀) ^ (2 * 1 + 2))) =o[atTop]
      fun n : ℕ ↦ (n : ℝ) ^ (-((1 : ℕ) : ℝ)) := by
    simpa only [Nat.cast_one, Real.rpow_neg_one] using h4
  have hbound' : ∃ M : ℝ, 0 ≤ M ∧ ∀ t ∈ I, |f t| ≤ M * (1 + (t - x₀) ^ (2 * 1)) := by
    simpa only [mul_one] using hbound
  have hsik := sikkema_asymptotic_expansion hL_add hL_smul hL_pos hmono hfD hbound'
    (fun _ ↦ hf_diff) (fun h ↦ absurd h one_ne_zero) hmom1 hmom2
  have hsik_tend : Tendsto (fun n : ℕ ↦ (n : ℝ) * (L n f -
      (f x₀ * L n (fun _ ↦ (1 : ℝ)) + deriv f x₀ * L n (fun t ↦ t - x₀) +
        (iteratedDeriv 2 f x₀ / 2) * L n (fun t ↦ (t - x₀) ^ 2)))) atTop (𝓝 0) := by
    have hlo : (fun n : ℕ ↦ L n f - (f x₀ * L n (fun _ ↦ (1 : ℝ)) +
        deriv f x₀ * L n (fun t ↦ t - x₀) +
        (iteratedDeriv 2 f x₀ / 2) * L n (fun t ↦ (t - x₀) ^ 2))) =o[atTop]
        fun n : ℕ ↦ (n : ℝ)⁻¹ := by
      refine hsik.congr (fun n ↦ ?_) (fun n ↦ ?_)
      · rw [Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range_one]
        simp [iteratedDeriv_zero, iteratedDeriv_one, Nat.factorial]
      · simp [Real.rpow_neg_one]
    rw [Asymptotics.isLittleO_iff_tendsto'] at hlo
    · refine hlo.congr' ?_
      filter_upwards [eventually_ge_atTop 1] with n hn
      have hn_pos : (0 : ℝ) < n := by positivity
      rw [div_inv_eq_mul, mul_comm]
    · filter_upwards [eventually_ge_atTop 1] with n hn h0'
      have hn_pos : (0 : ℝ) < n := by positivity
      exact absurd h0' (inv_ne_zero hn_pos.ne')
  have h0_tend : Tendsto (fun n : ℕ ↦ f x₀ * ((n : ℝ) * (L n (fun _ ↦ (1 : ℝ)) - 1))) atTop
      (𝓝 0) := by
    have h0' : Tendsto (fun n : ℕ ↦ (n : ℝ) * (L n (fun _ ↦ (1 : ℝ)) - 1)) atTop (𝓝 0) := by
      simpa [Asymptotics.isLittleO_one_iff] using h0
    simpa using h0'.const_mul (f x₀)
  have hcomb := hsik_tend.add (h0_tend.add ((h1.const_mul (deriv f x₀)).add
    (h2.const_mul (iteratedDeriv 2 f x₀ / 2))))
  refine (hcomb.congr' (Eventually.of_forall fun n ↦ by ring)).trans_eq (congrArg 𝓝 ?_)
  ring

end Sikkema

section Witnesses

private noncomputable def twoPtOp (x₀ : ℝ) (n : ℕ) (g : ℝ → ℝ) : ℝ :=
  if n = 0 then g x₀ else (g (x₀ + 1 / Real.sqrt n) + g (x₀ - 1 / Real.sqrt n)) / 2

private noncomputable def fifthDiffOp (_ : ℕ) (g : ℝ → ℝ) : ℝ :=
  g 5 - 5 * g 4 + 10 * g 3 - 10 * g 2 + 5 * g 1

private noncomputable def pointOneBump (t : ℝ) : ℝ :=
  if t = 1 then 1 else 0

/-- Non-vacuity witness: the symmetric two-point positive linear operator satisfies all hypotheses
of `Approximation.sikkema_asymptotic_expansion` on `ℝ` for every `q : ℕ` and smooth bounded
functions such as `Real.sin`, realizing the exact asymptotic expansion. -/
theorem exists_sikkema_twoPoint_witness (x₀ : ℝ) (q : ℕ) :
    ∃ L : ℕ → (ℝ → ℝ) → ℝ,
      (∀ᶠ n in atTop, ∀ g ∈ (⊤ : Submodule ℝ (ℝ → ℝ)), ∀ h ∈ (⊤ : Submodule ℝ (ℝ → ℝ)),
        L n (g + h) = L n g + L n h) ∧
      (∀ᶠ n in atTop, ∀ (c : ℝ) g, g ∈ (⊤ : Submodule ℝ (ℝ → ℝ)) →
        L n (c • g) = c * L n g) ∧
      (∀ᶠ n in atTop, ∀ g ∈ (⊤ : Submodule ℝ (ℝ → ℝ)),
        (∀ t ∈ (Set.univ : Set ℝ), 0 ≤ g t) → 0 ≤ L n g) ∧
      (∀ n ≥ 1, ∀ g : ℝ → ℝ,
        L n g = (g (x₀ + 1 / Real.sqrt n) + g (x₀ - 1 / Real.sqrt n)) / 2) ∧
      ((fun n : ℕ ↦ L n Real.sin -
        ∑ s ∈ Finset.range (2 * q + 1),
          (iteratedDeriv s Real.sin x₀ / (s.factorial : ℝ)) *
            L n (fun t ↦ (t - x₀) ^ s)) =o[atTop]
        fun n : ℕ ↦ (n : ℝ) ^ (-(q : ℝ))) := by
  have hadd : ∀ᶠ n in atTop, ∀ g ∈ (⊤ : Submodule ℝ (ℝ → ℝ)), ∀ h ∈ (⊤ : Submodule ℝ (ℝ → ℝ)),
      twoPtOp x₀ n (g + h) = twoPtOp x₀ n g + twoPtOp x₀ n h :=
    Eventually.of_forall fun n g _ h _ ↦ by
      dsimp [twoPtOp]
      split_ifs <;> simp; ring
  have hsmul : ∀ᶠ n in atTop, ∀ (c : ℝ) g, g ∈ (⊤ : Submodule ℝ (ℝ → ℝ)) →
      twoPtOp x₀ n (c • g) = c * twoPtOp x₀ n g :=
    Eventually.of_forall fun n c g _ ↦ by
      dsimp [twoPtOp]
      split_ifs <;> simp; ring
  have hpos : ∀ᶠ n in atTop, ∀ g ∈ (⊤ : Submodule ℝ (ℝ → ℝ)),
      (∀ t ∈ (Set.univ : Set ℝ), 0 ≤ g t) → 0 ≤ twoPtOp x₀ n g :=
    Eventually.of_forall fun n g _ hg ↦ by
      dsimp [twoPtOp]
      split_ifs
      · exact hg x₀ trivial
      · exact div_nonneg (add_nonneg (hg _ trivial) (hg _ trivial)) (by norm_num)
  have hdef : ∀ n ≥ 1, ∀ g : ℝ → ℝ,
      twoPtOp x₀ n g = (g (x₀ + 1 / Real.sqrt n) + g (x₀ - 1 / Real.sqrt n)) / 2 := by
    intro n hn g
    have hn0 : n ≠ 0 := by omega
    simp [twoPtOp, hn0]
  have hmom : ∀ m : ℕ, (fun n : ℕ ↦ twoPtOp x₀ n (fun t ↦ (t - x₀) ^ (2 * m))) =O[atTop]
      fun n : ℕ ↦ (n : ℝ) ^ (-(m : ℝ)) := by
    intro m
    rw [Asymptotics.isBigO_iff]
    refine ⟨1, ?_⟩
    filter_upwards [eventually_ge_atTop 1] with n hn
    have hn0 : n ≠ 0 := by omega
    have hn_pos : (0 : ℝ) < n := by positivity
    have hval : twoPtOp x₀ n (fun t ↦ (t - x₀) ^ (2 * m)) = (n : ℝ) ^ (-(m : ℝ)) := by
      simp only [twoPtOp, hn0, ↓reduceIte, add_sub_cancel_left, sub_sub_cancel_left]
      have hneg : (-(1 / Real.sqrt n)) ^ (2 * m) = (1 / Real.sqrt n) ^ (2 * m) := by
        rw [pow_mul, pow_mul, neg_sq]
      rw [hneg, ← two_mul, mul_div_cancel_left₀ _ (by norm_num), pow_mul, one_div, inv_pow,
        Real.sq_sqrt hn_pos.le, Real.rpow_neg hn_pos.le, Real.rpow_natCast, inv_pow]
    rw [hval, one_mul]
  refine ⟨twoPtOp x₀, hadd, hsmul, hpos, hdef, ?_⟩
  exact sikkema_asymptotic_expansion_of_isBigO hadd hsmul hpos (fun _ _ ↦ trivial) trivial
    ⟨1, by norm_num, fun t _ ↦ by
      have hp : 0 ≤ (t - x₀) ^ (2 * q) := by rw [pow_mul]; positivity
      linarith [Real.abs_sin_le_one t]⟩
    (fun _ ↦ Calculus.contDiffAt_hasIteratedDerivAt Real.contDiff_sin.contDiffAt)
    (fun _ ↦ Real.continuous_sin.continuousAt)
    (hmom q) (by simpa only [mul_add, mul_one] using hmom (q + 1))

/-- Sharpness counterexample: dropping positivity allows linear functionals (here the shifted fifth
finite-difference functional `fifthDiffOp`) that reproduce `1` for every `n : ℕ` and annihilate
`(t - 0)^s` for `1 ≤ s ≤ 4`, yet fail Sikkema's asymptotic expansion at `0` on the bounded function
`pointOneBump` (which vanishes identically, hence is smooth, in a neighborhood of `0`). -/
theorem exists_sikkema_nonpos_counterexample :
    ∃ (L : ℕ → (ℝ → ℝ) → ℝ) (f : ℝ → ℝ),
      (∀ n g h, L n (g + h) = L n g + L n h) ∧
      (∀ n (c : ℝ) g, L n (c • g) = c * L n g) ∧
      (∀ t : ℝ, |f t| ≤ 1) ∧
      Calculus.HasIteratedDerivAt 2 f 0 ∧
      (∀ n : ℕ, L n (fun _ ↦ (1 : ℝ)) = 1) ∧
      (∀ s ∈ Finset.Icc 1 4, ∀ n : ℕ, L n (fun t ↦ t ^ s) = 0) ∧
      ¬ ((fun n : ℕ ↦ L n f -
          ∑ s ∈ Finset.range 3, (iteratedDeriv s f 0 / (s.factorial : ℝ)) * L n (fun t ↦ t ^ s))
        =o[atTop] fun n : ℕ ↦ (n : ℝ) ^ (-(1 : ℝ))) := by
  refine ⟨fifthDiffOp, pointOneBump, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · intro n g h
    simp [fifthDiffOp]
    ring
  · intro n c g
    simp [fifthDiffOp]
    ring
  · intro t
    dsimp [pointOneBump]
    split_ifs <;> norm_num
  · have hzero : pointOneBump =ᶠ[𝓝 (0 : ℝ)] (fun _ ↦ (0 : ℝ)) := by
      filter_upwards [Metric.ball_mem_nhds (0 : ℝ) (by norm_num : (0 : ℝ) < 1 / 2)] with t ht
      rw [Metric.mem_ball, Real.dist_eq, sub_zero] at ht
      have ht1 : t ≠ 1 := by linarith [(abs_lt.mp ht).2]
      simp [pointOneBump, ht1]
    exact (Calculus.HasIteratedDerivAt.const 2 0 0).congr_of_eventuallyEq hzero.symm
  · intro n
    dsimp [fifthDiffOp]
    norm_num
  · intro s hs n
    have hs' : s = 1 ∨ s = 2 ∨ s = 3 ∨ s = 4 := by
      have := Finset.mem_Icc.mp hs
      omega
    rcases hs' with rfl | rfl | rfl | rfl <;> (dsimp [fifthDiffOp]; norm_num)
  · intro hlo
    have hzero : pointOneBump =ᶠ[𝓝 (0 : ℝ)] (fun _ ↦ (0 : ℝ)) := by
      filter_upwards [Metric.ball_mem_nhds (0 : ℝ) (by norm_num : (0 : ℝ) < 1 / 2)] with t ht
      rw [Metric.mem_ball, Real.dist_eq, sub_zero] at ht
      have ht1 : t ≠ 1 := by linarith [(abs_lt.mp ht).2]
      simp [pointOneBump, ht1]
    have hval_L : ∀ n : ℕ, fifthDiffOp n pointOneBump = 5 := fun n ↦ by
      dsimp [fifthDiffOp, pointOneBump]
      norm_num
    have hval_sum : ∀ n : ℕ, (∑ s ∈ Finset.range 3,
        (iteratedDeriv s pointOneBump 0 / (s.factorial : ℝ)) *
          fifthDiffOp n (fun t ↦ t ^ s)) = 0 := fun n ↦ by
      refine Finset.sum_eq_zero fun s _ ↦ ?_
      have hs0 : iteratedDeriv s pointOneBump 0 = 0 := by
        rw [(hzero.iteratedDeriv s).self_of_nhds, iteratedDeriv_const, ite_self]
      rw [hs0, zero_div, zero_mul]
    have hconst : (fun _ : ℕ ↦ (5 : ℝ)) =o[atTop] fun n : ℕ ↦ (n : ℝ)⁻¹ := by
      simpa only [hval_L, hval_sum, sub_zero, Real.rpow_neg_one] using hlo
    have h5 : (5 : ℝ) ≤ 1 / 2 := by
      have hb := (Asymptotics.isLittleO_iff.mp hconst) (by norm_num : (0 : ℝ) < 1 / 2)
      obtain ⟨N₁, hN₁⟩ := eventually_atTop.mp hb
      let N := max N₁ 1
      have hbad := hN₁ N (le_max_left _ _)
      have hN_ge : (1 : ℝ) ≤ (N : ℝ) := by exact_mod_cast le_max_right N₁ 1
      have hinv_le : ((N : ℝ)⁻¹) ≤ 1 := inv_le_one_of_one_le₀ hN_ge
      simp only [Real.norm_eq_abs, abs_of_pos (by norm_num : (0 : ℝ) < 5), abs_inv,
        abs_of_pos (by positivity : (0 : ℝ) < N)] at hbad
      nlinarith
    norm_num at h5

end Witnesses

end Approximation

end
