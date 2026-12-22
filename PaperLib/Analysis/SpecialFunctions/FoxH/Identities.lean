module

public import PaperLib.Analysis.SpecialFunctions.FoxH.Contour

import PaperLib.Analysis.SpecialFunctions.FoxH.GaussEuler
import Mathlib.Analysis.MellinInversion
import Mathlib.Analysis.SpecialFunctions.Gamma.Deriv

/-!
# Transformation Identities and Closed Forms of the Fox $H$-Function

This module establishes the fundamental algebraic and analytic transformation laws of the
Mellin--Barnes Fox $H$-function $H_{p,q}^{m,l}[z]$ on the positive half-line $(0, \infty)$,
together with its Gauss multiplication order reduction, the Mellin-inversion evaluation of
$H_{0,1}^{1,0}[z \mid - ; (b, 1)] = z^b e^{-z}$, and conjugate-permutation symmetry ensuring
real-valuedness along $(0, \infty)$:

1. **Reciprocal argument duality**: exchanging $(m, l, p, q, a_i, \alpha_i, b_j, \beta_j)$ with
   $(l, m, q, p, 1 - b_j, \beta_j, 1 - a_i, \alpha_i)$ maps $H_{p,q}^{m,l}[z]$ to
   $H_{q,p}^{l,m}[z^{-1}]$ for $z > 0$.
2. **Positive power scaling**: for $k > 0$ and $z > 0$, rescaling all weights by $k$ satisfies
   $H_{p,q}^{m,l}[z \mid (a_i, \alpha_i); (b_j, \beta_j)] =
   k \, H_{p,q}^{m,l}[z^k \mid (a_i, k \alpha_i); (b_j, k \beta_j)]$.
3. **Complex and real power multiplier shifts**: multiplying $H_{p,q}^{m,l}[z]$ by $z^\sigma$
   ($\sigma \in \mathbb{C}$) shifts parameters to $(a_i + \sigma \alpha_i, \alpha_i)$ and
   $(b_j + \sigma \beta_j, \beta_j)$.
4. **Gauss multiplication order reduction**: appending $(1, r)$ on the upper right and
   $((j/r, 1))_{1 \le j \le r}$ on the lower numerator block reduces $H_{p+1, r+q}^{m+r, l}[z]$ to
   $((2\pi)^{(r-1)/2} / \sqrt{r}) H_{p,q}^{m,l}[r^r z]$ whenever the left-hand pole-separation
   strip is nonempty (in particular unconditionally when $l = 0$), with right-appended and $r = 1$
   cancellation variants when $m = q$.
5. **Closed form of $H_{0,1}^{1,0}$**: Mellin inversion of Euler's Gamma integral identifies
   $H_{0,1}^{1,0}[z \mid - ; (0, 1)] = e^{-z}$ for $z > 0$, and the power multiplier shift yields
   $H_{0,1}^{1,0}[z \mid - ; (b_0, 1)] = z^{b_0} e^{-z}$ for all $b_0 \in \mathbb{C}$.
6. **Conjugate symmetry and real-valuedness on $(0, \infty)$**: block-preserving permutations that
   conjugate $(a_i, \alpha_i)$ and $(b_j, \beta_j)$ force $\overline{H_{p,q}^{m,l}[z]} =
   H_{p,q}^{m,l}[z]$ and hence $\mathrm{Im}(H_{p,q}^{m,l}[z]) = 0$ for $z > 0$.

## Main declarations

* `Real.neg_mem_foxHStrip_swap_iff`, `Real.foxHStrip_swap_nonempty_iff`,
  `Real.div_mem_foxHStrip_const_mul_iff`, `Real.add_re_mem_foxHStrip_shift_iff`,
  `Real.foxHStrip_cast`, `Real.foxHOmega_gauss_reduction`, `Real.foxHStrip_gauss_reduction`,
  `Real.foxHAbscissa_conj`
* `Complex.foxHTheta_swap_neg`, `Complex.foxHContour_inv_swap`,
  `Complex.foxH_inv_swap`, `Complex.foxH_inv_swap'`
* `Complex.foxHTheta_const_mul_div`, `Complex.foxHContour_eq_mul_foxHContour_rpow`,
  `Complex.foxH_eq_mul_foxH_rpow`
* `Complex.foxHTheta_shift_add`, `Complex.cpow_mul_foxHContour`,
  `Complex.cpow_mul_foxH_of_arg_lt`, `Complex.cpow_mul_foxH`, `Complex.ofReal_rpow_mul_foxH`
* `Complex.foxH_cast`, `Complex.foxHTheta_gauss_reduction`,
  `Complex.foxH_gauss_reduction`, `Complex.foxH_gauss_reduction_zero_left`,
  `Complex.foxH_gauss_reduction_append_right`,
  `Complex.foxH_gauss_reduction_append_right_zero_left`,
  `Complex.foxH_snoc_one_eq`, `Complex.foxH_snoc_one_zero_left_eq`
* `Complex.foxH_zero_one_zero_eq_exp_neg`, `Complex.foxH_zero_one_eq_cpow_mul_exp_neg`,
  `Complex.foxH_zero_one_ofReal_eq`
* `Complex.foxHTheta_conj`, `Complex.conj_foxHContour_ofReal`, `Complex.conj_foxH_ofReal`,
  `Complex.conj_foxH_eq_self_of_conj_perm`, `Complex.im_foxH_eq_zero_of_conj_perm`,
  `Complex.ofReal_re_foxH_of_conj_perm`, `Complex.im_foxH_eq_zero_of_im_eq_zero`,
  `Complex.ofReal_re_foxH_of_im_eq_zero`

## References

* Ganbileg Bat-Ochir, Khongorzul Dorjgotov, Uuganbayar Zunderiya, *Solutions of time fractional
  anomalous diffusion equations with coefficients depending on both time and space variables*,
  arXiv:2405.07285 (2024) (source licensed under CC BY 4.0).
-/

public section

open Filter Set MeasureTheory
open scoped Real Topology ComplexConjugate

/-! ### Part 1: Pole-Separation Strip and Index Transformations -/

namespace Real

/-- Negation maps `Real.foxHStrip m l p q a α b β` onto the reciprocal-dual strip
`Real.foxHStrip l m q p (1 - b) β (1 - a) α`. -/
theorem neg_mem_foxHStrip_swap_iff {m l p q : ℕ} {a : Fin p → ℂ} {α : Fin p → ℝ}
    {b : Fin q → ℂ} {β : Fin q → ℝ} {γ : ℝ} :
    -γ ∈ foxHStrip l m q p (fun j ↦ 1 - b j) β (fun i ↦ 1 - a i) α ↔
      γ ∈ foxHStrip m l p q a α b β := by
  simp only [mem_foxHStrip_iff, Complex.sub_re, Complex.one_re, mul_neg]
  exact ⟨fun ⟨h1, h2⟩ ↦ ⟨fun i hi ↦ by linarith [h2 i hi], fun j hj ↦ by linarith [h1 j hj]⟩,
    fun ⟨h1, h2⟩ ↦ ⟨fun j hj ↦ by linarith [h2 j hj], fun i hi ↦ by linarith [h1 i hi]⟩⟩

/-- Nonemptiness of the reciprocal-dual pole-separation strip is equivalent to nonemptiness of the
original strip. -/
theorem foxHStrip_swap_nonempty_iff {m l p q : ℕ} {a : Fin p → ℂ} {α : Fin p → ℝ}
    {b : Fin q → ℂ} {β : Fin q → ℝ} :
    (foxHStrip l m q p (fun j ↦ 1 - b j) β (fun i ↦ 1 - a i) α).Nonempty ↔
      (foxHStrip m l p q a α b β).Nonempty :=
  ⟨fun ⟨γ, hγ⟩ ↦ ⟨-γ, neg_mem_foxHStrip_swap_iff.mp (by simpa using hγ)⟩,
    fun ⟨γ, hγ⟩ ↦ ⟨-γ, neg_mem_foxHStrip_swap_iff.mpr hγ⟩⟩

/-- Dividing the abscissa by $k \ne 0$ characterizes membership in the $k$-rescaled strip
`Real.foxHStrip m l p q a (k * α) b (k * β)`. -/
theorem div_mem_foxHStrip_const_mul_iff {m l p q : ℕ} {a : Fin p → ℂ} {α : Fin p → ℝ}
    {b : Fin q → ℂ} {β : Fin q → ℝ} {k : ℝ} (hk : k ≠ 0) {γ : ℝ} :
    γ / k ∈ foxHStrip m l p q a (fun i ↦ k * α i) b (fun j ↦ k * β j) ↔
      γ ∈ foxHStrip m l p q a α b β := by
  have hmul (c : ℝ) : k * c * (γ / k) = c * γ := by
    rw [mul_comm k c, mul_assoc, mul_div_cancel₀ _ hk]
  simp only [mem_foxHStrip_iff, hmul]

/-- Translating the abscissa by $\mathrm{Re}(\sigma)$ characterizes membership in the
$\sigma$-shifted strip `Real.foxHStrip m l p q (a + σ * α) α (b + σ * β) β`. -/
theorem add_re_mem_foxHStrip_shift_iff {m l p q : ℕ} {a : Fin p → ℂ} {α : Fin p → ℝ}
    {b : Fin q → ℂ} {β : Fin q → ℝ} (σ : ℂ) {γ : ℝ} :
    γ + σ.re ∈ foxHStrip m l p q (fun i ↦ a i + σ * (α i : ℂ)) α
        (fun j ↦ b j + σ * (β j : ℂ)) β ↔
      γ ∈ foxHStrip m l p q a α b β := by
  simp only [mem_foxHStrip_iff, Complex.add_re, Complex.mul_re, Complex.ofReal_re,
    Complex.ofReal_im, mul_zero, sub_zero]
  exact ⟨fun ⟨h1, h2⟩ ↦ ⟨fun i hi ↦ by linarith [h1 i hi], fun j hj ↦ by linarith [h2 j hj]⟩,
    fun ⟨h1, h2⟩ ↦ ⟨fun i hi ↦ by linarith [h1 i hi], fun j hj ↦ by linarith [h2 j hj]⟩⟩

/-- Invariance of `Real.foxHStrip` under index-bound equalities and `Fin.cast` reindexing. -/
theorem foxHStrip_cast {m₁ m₂ l₁ l₂ p₁ p₂ q₁ q₂ : ℕ}
    (hm : m₁ = m₂) (hl : l₁ = l₂) (hp : p₁ = p₂) (hq : q₁ = q₂)
    (a : Fin p₂ → ℂ) (α : Fin p₂ → ℝ) (b : Fin q₂ → ℂ) (β : Fin q₂ → ℝ) :
    foxHStrip m₁ l₁ p₁ q₁ (a ∘ Fin.cast hp) (α ∘ Fin.cast hp)
        (b ∘ Fin.cast hq) (β ∘ Fin.cast hq) =
      foxHStrip m₂ l₂ p₂ q₂ a α b β := by
  subst hm hl hp hq; rfl

/-- Under $l \le p$, appending $(1, r)$ to the upper right and $r$ copies of $(\cdot, 1)$ to the
lower numerator block leaves the angular decay index `Real.foxHOmega` unchanged. -/
theorem foxHOmega_gauss_reduction {m l p q r : ℕ} (hl : l ≤ p)
    (α : Fin p → ℝ) (β : Fin q → ℝ) :
    foxHOmega (m + r) l (p + 1) (r + q)
        (Fin.snoc α (r : ℝ)) (Fin.append (fun _ : Fin r ↦ (1 : ℝ)) β) =
      foxHOmega m l p q α β := by
  let α' : Fin (p + 1) → ℝ := Fin.snoc α (r : ℝ)
  let β' : Fin (r + q) → ℝ := Fin.append (fun _ : Fin r ↦ (1 : ℝ)) β
  change foxHOmega (m + r) l (p + 1) (r + q) α' β' = foxHOmega m l p q α β
  rw [foxHOmega_def, foxHOmega_def]
  simp only [Finset.sum_filter]
  rw [Fin.sum_univ_castSucc, Fin.sum_univ_castSucc, Fin.sum_univ_add, Fin.sum_univ_add]
  have hp1 : (∑ i : Fin p, if (Fin.castSucc i).val < l then α' (Fin.castSucc i) else 0) +
      (if (Fin.last p).val < l then α' (Fin.last p) else 0) =
      ∑ i : Fin p, if i.val < l then α i else 0 := by
    simp [α', not_lt.mpr hl]
  have hp2 : (∑ i : Fin p, if l ≤ (Fin.castSucc i).val then α' (Fin.castSucc i) else 0) +
      (if l ≤ (Fin.last p).val then α' (Fin.last p) else 0) =
      (∑ i : Fin p, if l ≤ i.val then α i else 0) + (r : ℝ) := by
    simp [α', hl]
  have hq1 : (∑ j : Fin r, if (Fin.castAdd q j).val < m + r then β' (Fin.castAdd q j) else 0) +
      (∑ j : Fin q, if (Fin.natAdd r j).val < m + r then β' (Fin.natAdd r j) else 0) =
      (r : ℝ) + ∑ j : Fin q, if j.val < m then β j else 0 := by
    have hleft : (∑ j : Fin r, if (Fin.castAdd q j).val < m + r then β' (Fin.castAdd q j)
        else 0) = (r : ℝ) := by
      have hcond : ∀ j ∈ (Finset.univ : Finset (Fin r)),
          (if (Fin.castAdd q j).val < m + r then β' (Fin.castAdd q j) else 0) = (1 : ℝ) :=
        fun j _ ↦ by
          have hj : j.val < m + r := by omega
          simp [β', hj]
      rw [Finset.sum_congr rfl hcond]; simp
    have hright : (∑ j : Fin q, if (Fin.natAdd r j).val < m + r then β' (Fin.natAdd r j) else 0) =
        ∑ j : Fin q, if j.val < m then β j else 0 :=
      Finset.sum_congr rfl fun j _ ↦ by
        have hiff : r + j.val < m + r ↔ j.val < m := by omega
        simp [β', hiff]
    rw [hleft, hright]
  have hq2 : (∑ j : Fin r, if m + r ≤ (Fin.castAdd q j).val then β' (Fin.castAdd q j) else 0) +
      (∑ j : Fin q, if m + r ≤ (Fin.natAdd r j).val then β' (Fin.natAdd r j) else 0) =
      ∑ j : Fin q, if m ≤ j.val then β j else 0 := by
    have hleft : (∑ j : Fin r, if m + r ≤ (Fin.castAdd q j).val then β' (Fin.castAdd q j)
        else 0) = 0 :=
      Finset.sum_eq_zero fun j _ ↦ by
        have hj : ¬ m + r ≤ j.val := by omega
        simp [hj]
    have hright : (∑ j : Fin q, if m + r ≤ (Fin.natAdd r j).val then β' (Fin.natAdd r j) else 0) =
        ∑ j : Fin q, if m ≤ j.val then β j else 0 :=
      Finset.sum_congr rfl fun j _ ↦ by
        have hiff : m + r ≤ r + j.val ↔ m ≤ j.val := by omega
        simp [β', hiff]
    rw [hleft, hright, zero_add]
  rw [hp1, hp2, hq1, hq2]; ring

/-- For $l \le p$ and $r \ge 1$, the pole-separation strip of the Gauss-augmented Fox $H$-function
equals `Real.foxHStrip m l p q a α b β ∩ Set.Iio (1 / r)`. -/
theorem foxHStrip_gauss_reduction {m l p q r : ℕ} (hl : l ≤ p) (hr : 1 ≤ r)
    (a : Fin p → ℂ) (α : Fin p → ℝ) (b : Fin q → ℂ) (β : Fin q → ℝ) :
    foxHStrip (m + r) l (p + 1) (r + q) (Fin.snoc a 1) (Fin.snoc α (r : ℝ))
        (Fin.append (fun j : Fin r ↦ ((j.val + 1 : ℕ) : ℂ) / (r : ℂ)) b)
        (Fin.append (fun _ : Fin r ↦ (1 : ℝ)) β) =
      foxHStrip m l p q a α b β ∩ Set.Iio (1 / (r : ℝ)) := by
  have hr_pos : 0 < (r : ℝ) := by positivity
  have hre_div (n : ℕ) : (((n : ℂ) / (r : ℂ)).re) = (n : ℝ) / (r : ℝ) := by
    rw [← Complex.ofReal_natCast n, ← Complex.ofReal_natCast r, ← Complex.ofReal_div,
      Complex.ofReal_re]
  ext γ
  simp only [mem_foxHStrip_iff, Set.mem_inter_iff, Set.mem_Iio]
  constructor
  · rintro ⟨h1, h2⟩
    refine ⟨⟨fun i hi ↦ ?_, fun j hj ↦ ?_⟩, ?_⟩
    · simpa using h1 (Fin.castSucc i) (by simp only [Fin.val_castSucc]; exact hi)
    · simpa using h2 (Fin.natAdd r j) (by simp only [Fin.val_natAdd]; omega)
    · let j₀ : Fin r := ⟨0, by omega⟩
      have h0 := h2 (Fin.castAdd q j₀) (by simp only [Fin.val_castAdd, j₀]; omega)
      simp only [Fin.append_left, one_mul, j₀, zero_add, Nat.cast_one] at h0
      have hre1 : ((1 : ℂ) / (r : ℂ)).re = 1 / (r : ℝ) := by simp
      linarith
  · rintro ⟨⟨h1, h2⟩, hγ_lt⟩
    refine ⟨?_, ?_⟩
    · intro i hi
      refine Fin.lastCases (fun hlast ↦ absurd hlast (by simp [hl])) (fun i₀ hi₀ ↦ ?_) i hi
      simp only [Fin.val_castSucc] at hi₀; simpa using h1 i₀ hi₀
    · intro k hk
      refine Fin.addCases (fun j _ ↦ ?_) (fun j hj ↦ ?_) k hk
      · simp only [Fin.append_left, one_mul, hre_div]
        have h1_le : (1 : ℝ) / (r : ℝ) ≤ ((j.val + 1 : ℕ) : ℝ) / (r : ℝ) :=
          div_le_div_of_nonneg_right (by exact_mod_cast Nat.succ_pos j.val) hr_pos.le
        exact hγ_lt.trans_le h1_le
      · simp only [Fin.val_natAdd] at hj; simpa using h2 j (by omega)

/-- Conjugating all complex parameters $(a_i, b_j)$ leaves `Real.foxHAbscissa` unchanged. -/
theorem foxHAbscissa_conj (m l p q : ℕ) (a : Fin p → ℂ) (α : Fin p → ℝ)
    (b : Fin q → ℂ) (β : Fin q → ℝ) :
    foxHAbscissa m l p q (fun i ↦ conj (a i)) α (fun j ↦ conj (b j)) β =
      foxHAbscissa m l p q a α b β := by
  simp only [foxHAbscissa_def, Complex.conj_re]

end Real

/-! ### Part 2: Reciprocal Duality, Power Scaling, and Power Multiplier Shifts -/

namespace Complex

private lemma ofReal_arg_lt_foxHOmega {m l p q : ℕ} {α : Fin p → ℝ} {β : Fin q → ℝ}
    (hω : 0 < Real.foxHOmega m l p q α β) {z : ℝ} (hz : 0 < z) :
    |(z : ℂ).arg| < Real.pi * Real.foxHOmega m l p q α β / 2 := by
  rw [Complex.arg_ofReal_of_nonneg hz.le, abs_zero]
  exact div_pos (mul_pos Real.pi_pos hω) two_pos

private lemma ofReal_inv_cpow_neg {z : ℝ} (hz : 0 < z) (s : ℂ) :
    (((z⁻¹ : ℝ) : ℂ)) ^ (-s) = (z : ℂ) ^ s := by
  have hz_ne : (z : ℂ) ≠ 0 := ofReal_ne_zero.mpr hz.ne'
  have hz_inv_pos : 0 < z⁻¹ := inv_pos.mpr hz
  have hz_inv_ne : (((z⁻¹ : ℝ) : ℂ)) ≠ 0 := ofReal_ne_zero.mpr hz_inv_pos.ne'
  rw [cpow_def_of_ne_zero hz_inv_ne, cpow_def_of_ne_zero hz_ne,
    ← ofReal_log hz_inv_pos.le, ← ofReal_log hz.le, Real.log_inv]
  congr 1; push_cast; ring

/-- Reciprocal duality of the Mellin--Barnes kernel:
$\Theta_{q,p}^{l,m}(1 - b, \beta; 1 - a, \alpha; -s) = \Theta_{p,q}^{m,l}(a, \alpha; b, \beta; s)$
for all $s \in \mathbb{C}$. -/
theorem foxHTheta_swap_neg (m l p q : ℕ) (a : Fin p → ℂ) (α : Fin p → ℝ)
    (b : Fin q → ℂ) (β : Fin q → ℝ) (s : ℂ) :
    foxHTheta l m q p (fun j ↦ 1 - b j) β (fun i ↦ 1 - a i) α (-s) =
      foxHTheta m l p q a α b β s := by
  rw [foxHTheta_def, foxHTheta_def]
  have h1 := Finset.prod_congr (s₁ := Finset.univ.filter (fun i : Fin p ↦ i.val < l)) rfl fun i _ ↦
    congrArg Complex.Gamma (by ring : 1 - a i - (α i : ℂ) * -s = 1 - a i + (α i : ℂ) * s)
  have h2 := Finset.prod_congr (s₁ := Finset.univ.filter (fun j : Fin q ↦ j.val < m)) rfl fun j _ ↦
    congrArg Complex.Gamma (by ring : 1 - (1 - b j) + (β j : ℂ) * -s = b j - (β j : ℂ) * s)
  have h3 := Finset.prod_congr (s₁ := Finset.univ.filter (fun j : Fin q ↦ m ≤ j.val)) rfl fun j _ ↦
    congrArg Complex.Gamma (by ring : 1 - b j - (β j : ℂ) * -s = 1 - b j + (β j : ℂ) * s)
  have h4 := Finset.prod_congr (s₁ := Finset.univ.filter (fun i : Fin p ↦ l ≤ i.val)) rfl fun i _ ↦
    congrArg Complex.Gamma (by ring : 1 - (1 - a i) + (α i : ℂ) * -s = a i - (α i : ℂ) * s)
  rw [h1, h2, h3, h4]; ring

/-- Contour-level reciprocal argument identity on $(0, \infty)$: negating the abscissa $\gamma$
identifies `foxHContour` at $z > 0$ with the reciprocal-dual `foxHContour` at $z^{-1}$. -/
theorem foxHContour_inv_swap (m l p q : ℕ) (a : Fin p → ℂ) (α : Fin p → ℝ)
    (b : Fin q → ℂ) (β : Fin q → ℝ) (γ : ℝ) {z : ℝ} (hz : 0 < z) :
    foxHContour m l p q a α b β γ (z : ℂ) =
      foxHContour l m q p (fun j ↦ 1 - b j) β (fun i ↦ 1 - a i) α (-γ) (((z⁻¹ : ℝ) : ℂ)) := by
  rw [foxHContour_def, foxHContour_def]
  conv_rhs => rw [← integral_neg_eq_self]
  congr 1; refine integral_congr_ae (.of_forall fun t ↦ ?_)
  dsimp only
  have hs : ((-γ : ℝ) : ℂ) + ((-t : ℝ) : ℂ) * I = -((γ : ℂ) + (t : ℂ) * I) := by
    push_cast; ring
  rw [hs, foxHTheta_swap_neg, ofReal_inv_cpow_neg hz]

/-- **Reciprocal argument identity for the Fox $H$-function** on $(0, \infty)$: under
$\alpha_i > 0$, $\beta_j > 0$, $\omega > 0$, nonempty pole-separation strip, and $z > 0$,
$H_{p,q}^{m,l}[z \mid (a_i, \alpha_i); (b_j, \beta_j)] =
H_{q,p}^{l,m}[z^{-1} \mid (1 - b_j, \beta_j); (1 - a_i, \alpha_i)]$. -/
theorem foxH_inv_swap {m l p q : ℕ} {a : Fin p → ℂ} {α : Fin p → ℝ}
    {b : Fin q → ℂ} {β : Fin q → ℝ}
    (hα : ∀ i, 0 < α i) (hβ : ∀ j, 0 < β j)
    (hω : 0 < Real.foxHOmega m l p q α β)
    (hne : (Real.foxHStrip m l p q a α b β).Nonempty)
    {z : ℝ} (hz : 0 < z) :
    foxHAuto m l p q a α b β (z : ℂ) =
      foxHAuto l m q p (fun j ↦ 1 - b j) β (fun i ↦ 1 - a i) α (((z⁻¹ : ℝ) : ℂ)) := by
  obtain ⟨γ, hγ⟩ := hne
  have hω_swap : 0 < Real.foxHOmega l m q p β α := by rwa [Real.foxHOmega_swap]
  have hz_inv : 0 < z⁻¹ := inv_pos.mpr hz
  rw [foxH_eq_foxHContour hα hβ (ofReal_ne_zero.mpr hz.ne')
      (ofReal_arg_lt_foxHOmega hω hz) hγ,
    foxH_eq_foxHContour hβ hα (ofReal_ne_zero.mpr hz_inv.ne')
      (ofReal_arg_lt_foxHOmega hω_swap hz_inv) (Real.neg_mem_foxHStrip_swap_iff.mpr hγ),
    foxHContour_inv_swap m l p q a α b β γ hz]

/-- Variant of `Complex.foxH_inv_swap` written with complex inversion `(z : ℂ)⁻¹`. -/
theorem foxH_inv_swap' {m l p q : ℕ} {a : Fin p → ℂ} {α : Fin p → ℝ}
    {b : Fin q → ℂ} {β : Fin q → ℝ}
    (hα : ∀ i, 0 < α i) (hβ : ∀ j, 0 < β j)
    (hω : 0 < Real.foxHOmega m l p q α β)
    (hne : (Real.foxHStrip m l p q a α b β).Nonempty)
    {z : ℝ} (hz : 0 < z) :
    foxHAuto m l p q a α b β (z : ℂ) =
      foxHAuto l m q p (fun j ↦ 1 - b j) β (fun i ↦ 1 - a i) α (z : ℂ)⁻¹ := by
  rw [← ofReal_inv]; exact foxH_inv_swap hα hβ hω hne hz

private lemma ofReal_rpow_cpow_div {z k : ℝ} (hz : 0 < z) (hk : k ≠ 0) (s : ℂ) :
    (((z ^ k : ℝ) : ℂ)) ^ (s / (k : ℂ)) = (z : ℂ) ^ s := by
  have hz_ne : (z : ℂ) ≠ 0 := ofReal_ne_zero.mpr hz.ne'
  have hzk_pos : 0 < z ^ k := Real.rpow_pos_of_pos hz k
  have hzk_ne : (((z ^ k : ℝ) : ℂ)) ≠ 0 := ofReal_ne_zero.mpr hzk_pos.ne'
  have hk_ne : (k : ℂ) ≠ 0 := ofReal_ne_zero.mpr hk
  rw [cpow_def_of_ne_zero hzk_ne, cpow_def_of_ne_zero hz_ne,
    ← ofReal_log hzk_pos.le, ← ofReal_log hz.le, Real.log_rpow hz]
  congr 1; push_cast
  calc (k : ℂ) * (Real.log z : ℂ) * (s / (k : ℂ))
      = (Real.log z : ℂ) * ((k : ℂ) * (s / (k : ℂ))) := by ring
    _ = (Real.log z : ℂ) * s := by rw [mul_div_cancel₀ _ hk_ne]

/-- Scaling all weights $(\alpha_i, \beta_j)$ by $k \ne 0$ and dividing $s$ by $k$ leaves
`Complex.foxHTheta` invariant. -/
theorem foxHTheta_const_mul_div (m l p q : ℕ) (a : Fin p → ℂ) (α : Fin p → ℝ)
    (b : Fin q → ℂ) (β : Fin q → ℝ) {k : ℝ} (hk : k ≠ 0) (s : ℂ) :
    foxHTheta m l p q a (fun i ↦ k * α i) b (fun j ↦ k * β j) (s / (k : ℂ)) =
      foxHTheta m l p q a α b β s := by
  have hk_ne : (k : ℂ) ≠ 0 := ofReal_ne_zero.mpr hk
  have hmul (c : ℝ) : ((k * c : ℝ) : ℂ) * (s / (k : ℂ)) = (c : ℂ) * s := by
    push_cast; rw [mul_comm (k : ℂ) (c : ℂ), mul_assoc, mul_div_cancel₀ _ hk_ne]
  simp only [foxHTheta_def, hmul]

/-- Contour-level positive power scaling identity on $(0, \infty)$: for $k > 0$ and $z > 0$,
`foxHContour` at $(z, \gamma)$ equals $k$ times the $k$-rescaled `foxHContour` at
$(z^k, \gamma / k)$. -/
theorem foxHContour_eq_mul_foxHContour_rpow (m l p q : ℕ) (a : Fin p → ℂ) (α : Fin p → ℝ)
    (b : Fin q → ℂ) (β : Fin q → ℝ) (γ : ℝ) {k : ℝ} (hk : 0 < k) {z : ℝ} (hz : 0 < z) :
    foxHContour m l p q a α b β γ (z : ℂ) =
      (k : ℂ) * foxHContour m l p q a (fun i ↦ k * α i) b (fun j ↦ k * β j)
        (γ / k) (((z ^ k : ℝ) : ℂ)) := by
  have hk_ne : (k : ℂ) ≠ 0 := ofReal_ne_zero.mpr hk.ne'
  rw [foxHContour_def, foxHContour_def]
  let F : ℝ → ℂ := fun t ↦
    foxHTheta m l p q a α b β ((γ : ℂ) + (t : ℂ) * I) * (z : ℂ) ^ ((γ : ℂ) + (t : ℂ) * I)
  have hcomp : (∫ τ : ℝ, F (k * τ)) = k⁻¹ • ∫ t : ℝ, F t := by
    simpa [abs_of_pos (inv_pos.mpr hk)] using Measure.integral_comp_mul_left F (a := k)
  have hint_eq : (∫ τ : ℝ,
      foxHTheta m l p q a (fun i ↦ k * α i) b (fun j ↦ k * β j)
        (((γ / k : ℝ) : ℂ) + (τ : ℂ) * I) *
        (((z ^ k : ℝ) : ℂ)) ^ (((γ / k : ℝ) : ℂ) + (τ : ℂ) * I)) = ∫ τ : ℝ, F (k * τ) := by
    refine integral_congr_ae (.of_forall fun τ ↦ ?_)
    dsimp only [F]
    have hs : (((γ / k : ℝ) : ℂ) + (τ : ℂ) * I) =
        ((γ : ℂ) + ((k * τ : ℝ) : ℂ) * I) / (k : ℂ) := by
      push_cast; field_simp [hk_ne]
    rw [hs, foxHTheta_const_mul_div m l p q a α b β hk.ne',
      ofReal_rpow_cpow_div hz hk.ne']
  rw [hint_eq, hcomp, Complex.real_smul, ofReal_inv]
  calc (2 * Real.pi : ℂ)⁻¹ * ∫ t : ℝ, F t
      = (k : ℂ) * ((2 * Real.pi : ℂ)⁻¹ * ((k : ℂ)⁻¹ * ∫ t : ℝ, F t)) := by
        rw [mul_left_comm (2 * Real.pi : ℂ)⁻¹, ← mul_assoc, mul_inv_cancel₀ hk_ne, one_mul]

/-- **Positive power scaling identity for the Fox $H$-function**: for $\alpha_i > 0$,
$\beta_j > 0$, $\omega > 0$, nonempty pole-separation strip, $k > 0$, and $z > 0$,
$H_{p,q}^{m,l}[z \mid (a_i, \alpha_i); (b_j, \beta_j)] =
k \, H_{p,q}^{m,l}[z^k \mid (a_i, k \alpha_i); (b_j, k \beta_j)]$. -/
theorem foxH_eq_mul_foxH_rpow {m l p q : ℕ} {a : Fin p → ℂ} {α : Fin p → ℝ}
    {b : Fin q → ℂ} {β : Fin q → ℝ}
    (hα : ∀ i, 0 < α i) (hβ : ∀ j, 0 < β j)
    (hω : 0 < Real.foxHOmega m l p q α β)
    (hne : (Real.foxHStrip m l p q a α b β).Nonempty)
    {k : ℝ} (hk : 0 < k) {z : ℝ} (hz : 0 < z) :
    foxHAuto m l p q a α b β (z : ℂ) =
      (k : ℂ) * foxHAuto m l p q a (fun i ↦ k * α i) b (fun j ↦ k * β j) (((z ^ k : ℝ) : ℂ)) := by
  obtain ⟨γ, hγ⟩ := hne
  have hα' : ∀ i, 0 < k * α i := fun i ↦ mul_pos hk (hα i)
  have hβ' : ∀ j, 0 < k * β j := fun j ↦ mul_pos hk (hβ j)
  have hω' : 0 < Real.foxHOmega m l p q (fun i ↦ k * α i) (fun j ↦ k * β j) := by
    rw [Real.foxHOmega_const_mul]; exact mul_pos hk hω
  have hzk : 0 < z ^ k := Real.rpow_pos_of_pos hz k
  rw [foxH_eq_foxHContour hα hβ (ofReal_ne_zero.mpr hz.ne')
      (ofReal_arg_lt_foxHOmega hω hz) hγ,
    foxH_eq_foxHContour hα' hβ' (ofReal_ne_zero.mpr hzk.ne')
      (ofReal_arg_lt_foxHOmega hω' hzk) ((Real.div_mem_foxHStrip_const_mul_iff hk.ne').mpr hγ),
    foxHContour_eq_mul_foxHContour_rpow m l p q a α b β γ hk hz]

/-- Shifting $(a_i, b_j)$ by $\sigma (\alpha_i, \beta_j)$ and translating $s \mapsto s + \sigma$
leaves `Complex.foxHTheta` invariant for all $\sigma, s \in \mathbb{C}$. -/
theorem foxHTheta_shift_add (m l p q : ℕ) (a : Fin p → ℂ) (α : Fin p → ℝ)
    (b : Fin q → ℂ) (β : Fin q → ℝ) (σ s : ℂ) :
    foxHTheta m l p q (fun i ↦ a i + σ * (α i : ℂ)) α
        (fun j ↦ b j + σ * (β j : ℂ)) β (s + σ) =
      foxHTheta m l p q a α b β s := by
  rw [foxHTheta_def, foxHTheta_def]
  have h1 : ∀ j : Fin q, b j + σ * (β j : ℂ) - (β j : ℂ) * (s + σ) = b j - (β j : ℂ) * s :=
    fun _ ↦ by ring
  have h2 : ∀ i : Fin p, 1 - (a i + σ * (α i : ℂ)) + (α i : ℂ) * (s + σ) =
      1 - a i + (α i : ℂ) * s := fun _ ↦ by ring
  have h3 : ∀ i : Fin p, a i + σ * (α i : ℂ) - (α i : ℂ) * (s + σ) = a i - (α i : ℂ) * s :=
    fun _ ↦ by ring
  have h4 : ∀ j : Fin q, 1 - (b j + σ * (β j : ℂ)) + (β j : ℂ) * (s + σ) =
      1 - b j + (β j : ℂ) * s := fun _ ↦ by ring
  simp only [h1, h2, h3, h4]

/-- Contour-level complex power multiplier shift for any $z \in \mathbb{C} \setminus \{0\}$,
$\sigma \in \mathbb{C}$, and $\gamma \in \mathbb{R}$. -/
theorem cpow_mul_foxHContour (m l p q : ℕ) (a : Fin p → ℂ) (α : Fin p → ℝ)
    (b : Fin q → ℂ) (β : Fin q → ℝ) {z : ℂ} (hz0 : z ≠ 0) (σ : ℂ) (γ : ℝ) :
    z ^ σ * foxHContour m l p q a α b β γ z =
      foxHContour m l p q (fun i ↦ a i + σ * (α i : ℂ)) α
        (fun j ↦ b j + σ * (β j : ℂ)) β (γ + σ.re) z := by
  rw [foxHContour_def, foxHContour_def, mul_left_comm (z ^ σ), ← integral_const_mul]
  let G : ℝ → ℂ := fun τ ↦
    foxHTheta m l p q (fun i ↦ a i + σ * (α i : ℂ)) α
      (fun j ↦ b j + σ * (β j : ℂ)) β (((γ + σ.re : ℝ) : ℂ) + (τ : ℂ) * I) *
      z ^ (((γ + σ.re : ℝ) : ℂ) + (τ : ℂ) * I)
  have hint_eq : (∫ t : ℝ, z ^ σ *
      (foxHTheta m l p q a α b β ((γ : ℂ) + (t : ℂ) * I) *
        z ^ ((γ : ℂ) + (t : ℂ) * I))) = ∫ t : ℝ, G (t + σ.im) := by
    refine integral_congr_ae (.of_forall fun t ↦ ?_)
    have hs : (((γ + σ.re : ℝ) : ℂ) + ((t + σ.im : ℝ) : ℂ) * I) =
        ((γ : ℂ) + (t : ℂ) * I) + σ := by
      apply Complex.ext <;> simp
    dsimp only [G]
    rw [hs, foxHTheta_shift_add, mul_left_comm (z ^ σ), ← cpow_add _ _ hz0,
      add_comm σ ((γ : ℂ) + (t : ℂ) * I)]
  rw [hint_eq, integral_add_right_eq_self G σ.im]

/-- **Sectorial complex power multiplier shift for the Fox $H$-function**: for $z \ne 0$ with
$|\arg z| < \pi \omega / 2$ and $\sigma \in \mathbb{C}$, multiplying $H_{p,q}^{m,l}[z]$ by
$z^\sigma$ shifts $(a_i, b_j)$ to $(a_i + \sigma \alpha_i, b_j + \sigma \beta_j)$. -/
theorem cpow_mul_foxH_of_arg_lt {m l p q : ℕ} {a : Fin p → ℂ} {α : Fin p → ℝ}
    {b : Fin q → ℂ} {β : Fin q → ℝ}
    (hα : ∀ i, 0 < α i) (hβ : ∀ j, 0 < β j)
    (hne : (Real.foxHStrip m l p q a α b β).Nonempty)
    {z : ℂ} (hz0 : z ≠ 0) (harg : |z.arg| < Real.pi * Real.foxHOmega m l p q α β / 2)
    (σ : ℂ) :
    z ^ σ * foxHAuto m l p q a α b β z =
      foxHAuto m l p q (fun i ↦ a i + σ * (α i : ℂ)) α
        (fun j ↦ b j + σ * (β j : ℂ)) β z := by
  obtain ⟨γ, hγ⟩ := hne
  rw [foxH_eq_foxHContour hα hβ hz0 harg hγ,
    foxH_eq_foxHContour hα hβ hz0 harg ((Real.add_re_mem_foxHStrip_shift_iff σ).mpr hγ),
    cpow_mul_foxHContour m l p q a α b β hz0 σ γ]

/-- **Power multiplier shift identity for the Fox $H$-function** on $(0, \infty)$: for
$\alpha_i > 0$, $\beta_j > 0$, $\omega > 0$, nonempty pole-separation strip, $z > 0$, and
$\sigma \in \mathbb{C}$,
$z^\sigma H_{p,q}^{m,l}[z \mid (a_i, \alpha_i); (b_j, \beta_j)] =
H_{p,q}^{m,l}[z \mid (a_i + \sigma \alpha_i, \alpha_i); (b_j + \sigma \beta_j, \beta_j)]$. -/
theorem cpow_mul_foxH {m l p q : ℕ} {a : Fin p → ℂ} {α : Fin p → ℝ}
    {b : Fin q → ℂ} {β : Fin q → ℝ}
    (hα : ∀ i, 0 < α i) (hβ : ∀ j, 0 < β j)
    (hω : 0 < Real.foxHOmega m l p q α β)
    (hne : (Real.foxHStrip m l p q a α b β).Nonempty)
    {z : ℝ} (hz : 0 < z) (σ : ℂ) :
    (z : ℂ) ^ σ * foxHAuto m l p q a α b β (z : ℂ) =
      foxHAuto m l p q (fun i ↦ a i + σ * (α i : ℂ)) α
        (fun j ↦ b j + σ * (β j : ℂ)) β (z : ℂ) :=
  cpow_mul_foxH_of_arg_lt hα hβ hne (ofReal_ne_zero.mpr hz.ne')
    (ofReal_arg_lt_foxHOmega hω hz) σ

/-- Real-exponent specialization of `Complex.cpow_mul_foxH` for $s \in \mathbb{R}$ and $z > 0$. -/
theorem ofReal_rpow_mul_foxH {m l p q : ℕ} {a : Fin p → ℂ} {α : Fin p → ℝ}
    {b : Fin q → ℂ} {β : Fin q → ℝ}
    (hα : ∀ i, 0 < α i) (hβ : ∀ j, 0 < β j)
    (hω : 0 < Real.foxHOmega m l p q α β)
    (hne : (Real.foxHStrip m l p q a α b β).Nonempty)
    {z : ℝ} (hz : 0 < z) (s : ℝ) :
    ((z ^ s : ℝ) : ℂ) * foxHAuto m l p q a α b β (z : ℂ) =
      foxHAuto m l p q (fun i ↦ a i + (s : ℂ) * (α i : ℂ)) α
        (fun j ↦ b j + (s : ℂ) * (β j : ℂ)) β (z : ℂ) := by
  rw [ofReal_cpow hz.le]; exact cpow_mul_foxH hα hβ hω hne hz (s : ℂ)

/-! ### Part 3: Gauss Multiplication Reduction -/

/-- Invariance of `Complex.foxHAuto` under index-bound equalities and `Fin.cast` reindexing. -/
theorem foxH_cast {m₁ m₂ l₁ l₂ p₁ p₂ q₁ q₂ : ℕ}
    (hm : m₁ = m₂) (hl : l₁ = l₂) (hp : p₁ = p₂) (hq : q₁ = q₂)
    (a : Fin p₂ → ℂ) (α : Fin p₂ → ℝ) (b : Fin q₂ → ℂ) (β : Fin q₂ → ℝ) (z : ℂ) :
    foxHAuto m₁ l₁ p₁ q₁ (a ∘ Fin.cast hp) (α ∘ Fin.cast hp)
        (b ∘ Fin.cast hq) (β ∘ Fin.cast hq) z =
      foxHAuto m₂ l₂ p₂ q₂ a α b β z := by
  subst hm hl hp hq; rfl

/-- Kernel-level Gauss multiplication reduction: away from the poles $1 - r s \in -\mathbb{N}$,
appending $(1, r)$ on the upper right and $((j/r, 1))_{1 \le j \le r}$ on the lower numerator
multiplies `Complex.foxHTheta` by $((2\pi)^{(r-1)/2} / \sqrt{r}) (r^r)^s$. -/
theorem foxHTheta_gauss_reduction {m l p q r : ℕ} (hl : l ≤ p) (hr : 1 ≤ r)
    (a : Fin p → ℂ) (α : Fin p → ℝ) (b : Fin q → ℂ) (β : Fin q → ℝ)
    {s : ℂ} (hs : ∀ k : ℕ, 1 - (r : ℂ) * s ≠ -(k : ℂ)) :
    foxHTheta (m + r) l (p + 1) (r + q) (Fin.snoc a 1) (Fin.snoc α (r : ℝ))
        (Fin.append (fun j : Fin r ↦ ((j.val + 1 : ℕ) : ℂ) / (r : ℂ)) b)
        (Fin.append (fun _ : Fin r ↦ (1 : ℝ)) β) s =
      ((2 * Real.pi : ℝ) : ℂ) ^ (((r : ℂ) - 1) / 2) / ((Real.sqrt r : ℝ) : ℂ) *
        (((r : ℝ) ^ r : ℝ) : ℂ) ^ s * foxHTheta m l p q a α b β s := by
  let a' : Fin (p + 1) → ℂ := Fin.snoc a 1
  let α' : Fin (p + 1) → ℝ := Fin.snoc α (r : ℝ)
  let b' : Fin (r + q) → ℂ := Fin.append (fun j : Fin r ↦ ((j.val + 1 : ℕ) : ℂ) / (r : ℂ)) b
  let β' : Fin (r + q) → ℝ := Fin.append (fun _ : Fin r ↦ (1 : ℝ)) β
  change foxHTheta (m + r) l (p + 1) (r + q) a' α' b' β' s = _
  rw [foxHTheta_def, foxHTheta_def]
  simp only [Finset.prod_filter]
  rw [Fin.prod_univ_add, Fin.prod_univ_castSucc, Fin.prod_univ_castSucc, Fin.prod_univ_add]
  have hnum_q : (∏ j : Fin r, if (Fin.castAdd q j).val < m + r then
        Complex.Gamma (b' (Fin.castAdd q j) - (β' (Fin.castAdd q j) : ℂ) * s) else 1) *
      (∏ j : Fin q, if (Fin.natAdd r j).val < m + r then
        Complex.Gamma (b' (Fin.natAdd r j) - (β' (Fin.natAdd r j) : ℂ) * s) else 1) =
      (∏ j ∈ Finset.range r, Complex.Gamma (((j + 1 : ℕ) : ℂ) / (r : ℂ) - s)) *
        ∏ j : Fin q, if j.val < m then Complex.Gamma (b j - (β j : ℂ) * s) else 1 := by
    have hleft : (∏ j : Fin r, if (Fin.castAdd q j).val < m + r then
        Complex.Gamma (b' (Fin.castAdd q j) - (β' (Fin.castAdd q j) : ℂ) * s) else 1) =
        ∏ j ∈ Finset.range r, Complex.Gamma (((j + 1 : ℕ) : ℂ) / (r : ℂ) - s) := by
      have hcond (j : Fin r) : (Fin.castAdd q j).val < m + r := by simp; omega
      simp only [b', β', hcond, ↓reduceIte, Fin.append_left, ofReal_one, one_mul]
      exact Fin.prod_univ_eq_prod_range
        (fun j ↦ Complex.Gamma (((j + 1 : ℕ) : ℂ) / (r : ℂ) - s)) r
    have hright : (∏ j : Fin q, if (Fin.natAdd r j).val < m + r then
        Complex.Gamma (b' (Fin.natAdd r j) - (β' (Fin.natAdd r j) : ℂ) * s) else 1) =
        ∏ j : Fin q, if j.val < m then Complex.Gamma (b j - (β j : ℂ) * s) else 1 :=
      Finset.prod_congr rfl fun j _ ↦ by
        have hiff : r + j.val < m + r ↔ j.val < m := by omega
        simp [b', β', hiff]
    rw [hleft, hright]
  have hnum_p : (∏ i : Fin p, if (Fin.castSucc i).val < l then
        Complex.Gamma (1 - a' (Fin.castSucc i) + (α' (Fin.castSucc i) : ℂ) * s) else 1) *
      (if (Fin.last p).val < l then
        Complex.Gamma (1 - a' (Fin.last p) + (α' (Fin.last p) : ℂ) * s) else 1) =
      ∏ i : Fin p, if i.val < l then Complex.Gamma (1 - a i + (α i : ℂ) * s) else 1 := by
    simp [a', α', not_lt.mpr hl]
  have hden_p : (∏ i : Fin p, if l ≤ (Fin.castSucc i).val then
        Complex.Gamma (a' (Fin.castSucc i) - (α' (Fin.castSucc i) : ℂ) * s) else 1) *
      (if l ≤ (Fin.last p).val then
        Complex.Gamma (a' (Fin.last p) - (α' (Fin.last p) : ℂ) * s) else 1) =
      (∏ i : Fin p, if l ≤ i.val then Complex.Gamma (a i - (α i : ℂ) * s) else 1) *
        Complex.Gamma (1 - (r : ℂ) * s) := by
    simp [a', α', hl]
  have hden_q : (∏ j : Fin r, if m + r ≤ (Fin.castAdd q j).val then
        Complex.Gamma (1 - b' (Fin.castAdd q j) + (β' (Fin.castAdd q j) : ℂ) * s) else 1) *
      (∏ j : Fin q, if m + r ≤ (Fin.natAdd r j).val then
        Complex.Gamma (1 - b' (Fin.natAdd r j) + (β' (Fin.natAdd r j) : ℂ) * s) else 1) =
      ∏ j : Fin q, if m ≤ j.val then Complex.Gamma (1 - b j + (β j : ℂ) * s) else 1 := by
    have hleft : (∏ j : Fin r, if m + r ≤ (Fin.castAdd q j).val then
        Complex.Gamma (1 - b' (Fin.castAdd q j) + (β' (Fin.castAdd q j) : ℂ) * s) else 1) = 1 :=
      Finset.prod_eq_one fun j _ ↦ by
        have hj : ¬ m + r ≤ j.val := by omega
        simp [hj]
    have hright : (∏ j : Fin q, if m + r ≤ (Fin.natAdd r j).val then
        Complex.Gamma (1 - b' (Fin.natAdd r j) + (β' (Fin.natAdd r j) : ℂ) * s) else 1) =
        ∏ j : Fin q, if m ≤ j.val then Complex.Gamma (1 - b j + (β j : ℂ) * s) else 1 :=
      Finset.prod_congr rfl fun j _ ↦ by
        have hiff : m + r ≤ r + j.val ↔ m ≤ j.val := by omega
        simp [b', β', hiff]
    rw [hleft, hright, one_mul]
  rw [hnum_q, hnum_p, hden_p, hden_q]
  have hsplit : ∀ P Q1 Q2 D1 G D2 : ℂ,
      (P * Q1 * Q2) / ((D1 * G) * D2) = (P / G) * ((Q1 * Q2) / (D1 * D2)) :=
    fun _ _ _ _ _ _ ↦ by ring
  rw [hsplit, prod_Gamma_add_one_div_sub_div_Gamma hr hs]

/-- **Gauss multiplication order reduction for the Fox $H$-function**: for $\alpha_i > 0$,
$\beta_j > 0$, $\omega > 0$, $l \le p$, $r \ge 1$, $z > 0$, and nonempty pole-separation strip of
the left-hand side,
$H_{p+1, r+q}^{m+r, l}[z \mid (a_i, \alpha_i), (1, r); (j/r, 1)_{1,r}, (b_j, \beta_j)] =
((2\pi)^{(r-1)/2} / \sqrt{r}) H_{p,q}^{m,l}[r^r z \mid (a_i, \alpha_i); (b_j, \beta_j)]$. -/
theorem foxH_gauss_reduction {m l p q r : ℕ} {a : Fin p → ℂ} {α : Fin p → ℝ}
    {b : Fin q → ℂ} {β : Fin q → ℝ}
    (hα : ∀ i, 0 < α i) (hβ : ∀ j, 0 < β j)
    (hω : 0 < Real.foxHOmega m l p q α β)
    (hl : l ≤ p) (hr : 1 ≤ r)
    (hne_lhs : (Real.foxHStrip (m + r) l (p + 1) (r + q) (Fin.snoc a 1) (Fin.snoc α (r : ℝ))
      (Fin.append (fun j : Fin r ↦ ((j.val + 1 : ℕ) : ℂ) / (r : ℂ)) b)
      (Fin.append (fun _ : Fin r ↦ (1 : ℝ)) β)).Nonempty)
    {z : ℝ} (hz : 0 < z) :
    foxHAuto (m + r) l (p + 1) (r + q) (Fin.snoc a 1) (Fin.snoc α (r : ℝ))
        (Fin.append (fun j : Fin r ↦ ((j.val + 1 : ℕ) : ℂ) / (r : ℂ)) b)
        (Fin.append (fun _ : Fin r ↦ (1 : ℝ)) β) (z : ℂ) =
      ((2 * Real.pi : ℝ) : ℂ) ^ (((r : ℂ) - 1) / 2) / ((Real.sqrt r : ℝ) : ℂ) *
        foxHAuto m l p q a α b β ((((r : ℝ) ^ r * z : ℝ) : ℂ)) := by
  have hr_pos : 0 < (r : ℝ) := by positivity
  have hrpow_pos : 0 < (r : ℝ) ^ r := pow_pos hr_pos r
  have hrz_pos : 0 < (r : ℝ) ^ r * z := mul_pos hrpow_pos hz
  have hα' : ∀ i : Fin (p + 1), 0 < Fin.snoc (α := fun _ ↦ ℝ) α (r : ℝ) i := by
    intro i; refine Fin.lastCases ?_ (fun i₀ ↦ ?_) i
    · simpa using hr_pos
    · simpa using hα i₀
  have hβ' : ∀ k : Fin (r + q), 0 < Fin.append (fun _ : Fin r ↦ (1 : ℝ)) β k :=
    Fin.addCases (fun _ ↦ by simp) fun j ↦ by simpa using hβ j
  have hω' : 0 < Real.foxHOmega (m + r) l (p + 1) (r + q)
      (Fin.snoc α (r : ℝ)) (Fin.append (fun _ : Fin r ↦ (1 : ℝ)) β) := by
    rwa [Real.foxHOmega_gauss_reduction hl]
  obtain ⟨γ, hγ_lhs⟩ := hne_lhs
  have ⟨hγ, hγ_lt⟩ : γ ∈ Real.foxHStrip m l p q a α b β ∧ γ < 1 / (r : ℝ) := by
    simpa only [Real.foxHStrip_gauss_reduction hl hr, Set.mem_inter_iff, Set.mem_Iio] using hγ_lhs
  rw [foxH_eq_foxHContour hα' hβ' (ofReal_ne_zero.mpr hz.ne')
      (ofReal_arg_lt_foxHOmega hω' hz) hγ_lhs,
    foxH_eq_foxHContour hα hβ (ofReal_ne_zero.mpr hrz_pos.ne')
      (ofReal_arg_lt_foxHOmega hω hrz_pos) hγ,
    foxHContour_def, foxHContour_def,
    mul_left_comm (((2 * Real.pi : ℝ) : ℂ) ^ (((r : ℂ) - 1) / 2) / ((Real.sqrt r : ℝ) : ℂ)),
    ← integral_const_mul (((2 * Real.pi : ℝ) : ℂ) ^ (((r : ℂ) - 1) / 2) /
      ((Real.sqrt r : ℝ) : ℂ))]
  congr 1; refine integral_congr_ae (.of_forall fun t ↦ ?_)
  dsimp only
  have hs_poles : ∀ k : ℕ, 1 - (r : ℂ) * ((γ : ℂ) + (t : ℂ) * I) ≠ -(k : ℂ) := by
    intro k hk
    have hre : (1 - (r : ℂ) * ((γ : ℂ) + (t : ℂ) * I)).re = 1 - (r : ℝ) * γ := by
      rw [← ofReal_natCast r]; simp
    have hk_re : (-(k : ℂ)).re = -(k : ℝ) := by simp
    have hrγ : (r : ℝ) * γ < 1 := by
      have h := (lt_div_iff₀ hr_pos).mp hγ_lt; linarith
    linarith [congrArg Complex.re hk, Nat.cast_nonneg (α := ℝ) k]
  rw [foxHTheta_gauss_reduction hl hr a α b β hs_poles]
  have hpow : (((r : ℝ) ^ r : ℝ) : ℂ) ^ ((γ : ℂ) + (t : ℂ) * I) *
      (z : ℂ) ^ ((γ : ℂ) + (t : ℂ) * I) =
      ((((r : ℝ) ^ r * z : ℝ) : ℂ)) ^ ((γ : ℂ) + (t : ℂ) * I) := by
    rw [ofReal_mul, ofReal_mul_cpow hrpow_pos.le]
  linear_combination
    (((2 * Real.pi : ℝ) : ℂ) ^ (((r : ℂ) - 1) / 2) / ((Real.sqrt r : ℝ) : ℂ)) *
      foxHTheta m l p q a α b β ((γ : ℂ) + (t : ℂ) * I) * hpow

/-- Unconditional $l = 0$ specialization of `Complex.foxH_gauss_reduction` (with no strip
nonemptiness hypothesis, since `Real.foxHStrip` is unbounded below whenever $l = 0$). -/
theorem foxH_gauss_reduction_zero_left {m p q r : ℕ} {a : Fin p → ℂ} {α : Fin p → ℝ}
    {b : Fin q → ℂ} {β : Fin q → ℝ}
    (hα : ∀ i, 0 < α i) (hβ : ∀ j, 0 < β j)
    (hω : 0 < Real.foxHOmega m 0 p q α β)
    (hr : 1 ≤ r) {z : ℝ} (hz : 0 < z) :
    foxHAuto (m + r) 0 (p + 1) (r + q) (Fin.snoc a 1) (Fin.snoc α (r : ℝ))
        (Fin.append (fun j : Fin r ↦ ((j.val + 1 : ℕ) : ℂ) / (r : ℂ)) b)
        (Fin.append (fun _ : Fin r ↦ (1 : ℝ)) β) (z : ℂ) =
      ((2 * Real.pi : ℝ) : ℂ) ^ (((r : ℂ) - 1) / 2) / ((Real.sqrt r : ℝ) : ℂ) *
        foxHAuto m 0 p q a α b β ((((r : ℝ) ^ r * z : ℝ) : ℂ)) := by
  have hβ' : ∀ k : Fin (r + q), 0 < Fin.append (fun _ : Fin r ↦ (1 : ℝ)) β k :=
    Fin.addCases (fun _ ↦ by simp) fun j ↦ by simpa using hβ j
  exact foxH_gauss_reduction hα hβ hω (Nat.zero_le p) hr
    (Real.foxHStrip_nonempty_of_zero_left _ _ _ hβ') hz

private def appendSwapPerm (r q : ℕ) : Equiv.Perm (Fin (r + q)) :=
  (finSumFinEquiv.symm.trans ((Equiv.sumComm (Fin r) (Fin q)).trans finSumFinEquiv)).trans
    (Fin.castOrderIso (Nat.add_comm q r)).toEquiv

private lemma append_comp_cast_comp_appendSwapPerm {α : Type*} {r q : ℕ}
    (u : Fin r → α) (v : Fin q → α) :
    (Fin.append v u ∘ Fin.cast (Nat.add_comm r q)) ∘ appendSwapPerm r q = Fin.append u v := by
  ext k
  refine Fin.addCases (fun i ↦ ?_) (fun j ↦ ?_) k
  · simp [appendSwapPerm, finSumFinEquiv_apply_right]
  · simp [appendSwapPerm, finSumFinEquiv_apply_left]

/-- Right-appended lower-parameter variant of `Complex.foxH_gauss_reduction` when $m = q$ (so all
$q + r$ lower parameters lie in the numerator block and $(b_j, \beta_j)$ precedes
$((j/r, 1))_{1,r}$). -/
theorem foxH_gauss_reduction_append_right {l p q r : ℕ} {a : Fin p → ℂ} {α : Fin p → ℝ}
    {b : Fin q → ℂ} {β : Fin q → ℝ}
    (hα : ∀ i, 0 < α i) (hβ : ∀ j, 0 < β j)
    (hω : 0 < Real.foxHOmega q l p q α β)
    (hl : l ≤ p) (hr : 1 ≤ r)
    (hne_lhs : (Real.foxHStrip (q + r) l (p + 1) (q + r) (Fin.snoc a 1) (Fin.snoc α (r : ℝ))
      (Fin.append b (fun j : Fin r ↦ ((j.val + 1 : ℕ) : ℂ) / (r : ℂ)))
      (Fin.append β (fun _ : Fin r ↦ (1 : ℝ)))).Nonempty)
    {z : ℝ} (hz : 0 < z) :
    foxHAuto (q + r) l (p + 1) (q + r) (Fin.snoc a 1) (Fin.snoc α (r : ℝ))
        (Fin.append b (fun j : Fin r ↦ ((j.val + 1 : ℕ) : ℂ) / (r : ℂ)))
        (Fin.append β (fun _ : Fin r ↦ (1 : ℝ))) (z : ℂ) =
      ((2 * Real.pi : ℝ) : ℂ) ^ (((r : ℂ) - 1) / 2) / ((Real.sqrt r : ℝ) : ℂ) *
        foxHAuto q l p q a α b β ((((r : ℝ) ^ r * z : ℝ) : ℂ)) := by
  let u : Fin r → ℂ := fun j ↦ ((j.val + 1 : ℕ) : ℂ) / (r : ℂ)
  let ones : Fin r → ℝ := fun _ ↦ 1
  let b_cast := Fin.append b u ∘ Fin.cast (Nat.add_comm r q)
  let β_cast := Fin.append β ones ∘ Fin.cast (Nat.add_comm r q)
  have hcast_strip : Real.foxHStrip (q + r) l (p + 1) (r + q)
      (Fin.snoc a 1) (Fin.snoc α (r : ℝ)) b_cast β_cast =
      Real.foxHStrip (q + r) l (p + 1) (q + r)
        (Fin.snoc a 1) (Fin.snoc α (r : ℝ)) (Fin.append b u) (Fin.append β ones) :=
    Real.foxHStrip_cast rfl rfl rfl (Nat.add_comm r q)
      (Fin.snoc a 1) (Fin.snoc α (r : ℝ)) (Fin.append b u) (Fin.append β ones)
  have hperm_strip := Real.foxHStrip_comp_perm (m := q + r) (l := l)
    (Fin.snoc a 1) (Fin.snoc α (r : ℝ)) b_cast β_cast
    (σp := Equiv.refl _) (σq := appendSwapPerm r q)
    (fun _ ↦ Iff.rfl) (fun _ ↦ ⟨fun _ ↦ by omega, fun _ ↦ by omega⟩)
  have hne_std : (Real.foxHStrip (q + r) l (p + 1) (r + q) (Fin.snoc a 1) (Fin.snoc α (r : ℝ))
      (Fin.append u b) (Fin.append ones β)).Nonempty := by
    rw [← append_comp_cast_comp_appendSwapPerm u b, ← append_comp_cast_comp_appendSwapPerm ones β]
    change (Real.foxHStrip (q + r) l (p + 1) (r + q)
      (Fin.snoc a 1 ∘ Equiv.refl _) (Fin.snoc α (r : ℝ) ∘ Equiv.refl _)
      (b_cast ∘ appendSwapPerm r q) (β_cast ∘ appendSwapPerm r q)).Nonempty
    rwa [hperm_strip, hcast_strip]
  have hcast_fox : foxHAuto (q + r) l (p + 1) (r + q)
      (Fin.snoc a 1) (Fin.snoc α (r : ℝ)) b_cast β_cast (z : ℂ) =
      foxHAuto (q + r) l (p + 1) (q + r)
        (Fin.snoc a 1) (Fin.snoc α (r : ℝ)) (Fin.append b u) (Fin.append β ones) (z : ℂ) :=
    foxH_cast rfl rfl rfl (Nat.add_comm r q)
      (Fin.snoc a 1) (Fin.snoc α (r : ℝ)) (Fin.append b u) (Fin.append β ones) (z : ℂ)
  have hperm_fox := foxH_comp_perm (m := q + r) (l := l)
    (Fin.snoc a 1) (Fin.snoc α (r : ℝ)) b_cast β_cast
    (σp := Equiv.refl _) (σq := appendSwapPerm r q)
    (fun _ ↦ Iff.rfl) (fun _ ↦ ⟨fun _ ↦ by omega, fun _ ↦ by omega⟩) (z : ℂ)
  rw [← hcast_fox, ← hperm_fox]
  change foxHAuto (q + r) l (p + 1) (r + q) (Fin.snoc a 1) (Fin.snoc α (r : ℝ))
      (b_cast ∘ appendSwapPerm r q) (β_cast ∘ appendSwapPerm r q) (z : ℂ) = _
  rw [append_comp_cast_comp_appendSwapPerm u b, append_comp_cast_comp_appendSwapPerm ones β]
  exact foxH_gauss_reduction hα hβ hω hl hr hne_std hz

/-- Unconditional $l = 0$, $m = q$ right-appended specialization of
`Complex.foxH_gauss_reduction_append_right`. -/
theorem foxH_gauss_reduction_append_right_zero_left {p q r : ℕ} {a : Fin p → ℂ} {α : Fin p → ℝ}
    {b : Fin q → ℂ} {β : Fin q → ℝ}
    (hα : ∀ i, 0 < α i) (hβ : ∀ j, 0 < β j)
    (hω : 0 < Real.foxHOmega q 0 p q α β)
    (hr : 1 ≤ r) {z : ℝ} (hz : 0 < z) :
    foxHAuto (q + r) 0 (p + 1) (q + r) (Fin.snoc a 1) (Fin.snoc α (r : ℝ))
        (Fin.append b (fun j : Fin r ↦ ((j.val + 1 : ℕ) : ℂ) / (r : ℂ)))
        (Fin.append β (fun _ : Fin r ↦ (1 : ℝ))) (z : ℂ) =
      ((2 * Real.pi : ℝ) : ℂ) ^ (((r : ℂ) - 1) / 2) / ((Real.sqrt r : ℝ) : ℂ) *
        foxHAuto q 0 p q a α b β ((((r : ℝ) ^ r * z : ℝ) : ℂ)) := by
  have hβ' : ∀ k : Fin (q + r), 0 < Fin.append β (fun _ : Fin r ↦ (1 : ℝ)) k :=
    Fin.addCases (fun j ↦ by simpa using hβ j) fun _ ↦ by simp
  exact foxH_gauss_reduction_append_right hα hβ hω (Nat.zero_le p) hr
    (Real.foxHStrip_nonempty_of_zero_left _ _ _ hβ') hz

private lemma fin_append_one_eq_snoc {α : Type*} {q : ℕ} (v : Fin q → α) (x : α) :
    Fin.append v (fun _ : Fin 1 ↦ x) = Fin.snoc v x := by
  ext k
  refine Fin.lastCases ?_ (fun j ↦ ?_) k
  · have hlast : Fin.last q = Fin.natAdd q (0 : Fin 1) := by ext; simp
    rw [Fin.snoc_last, hlast, Fin.append_right]
  · have hcast : Fin.castSucc j = Fin.castAdd 1 j := by ext; simp
    rw [Fin.snoc_castSucc, hcast, Fin.append_left]

/-- `Fin.snoc` cancellation specialization ($r = 1$, $m = q$) of
`Complex.foxH_gauss_reduction_append_right`. -/
theorem foxH_snoc_one_eq {l p q : ℕ} {a : Fin p → ℂ} {α : Fin p → ℝ}
    {b : Fin q → ℂ} {β : Fin q → ℝ}
    (hα : ∀ i, 0 < α i) (hβ : ∀ j, 0 < β j)
    (hω : 0 < Real.foxHOmega q l p q α β)
    (hl : l ≤ p)
    (hne_lhs : (Real.foxHStrip (q + 1) l (p + 1) (q + 1) (Fin.snoc a 1) (Fin.snoc α 1)
      (Fin.snoc b 1) (Fin.snoc β 1)).Nonempty)
    {z : ℝ} (hz : 0 < z) :
    foxHAuto (q + 1) l (p + 1) (q + 1) (Fin.snoc a 1) (Fin.snoc α 1)
        (Fin.snoc b 1) (Fin.snoc β 1) (z : ℂ) =
      foxHAuto q l p q a α b β (z : ℂ) := by
  have hb_eq : Fin.snoc b 1 =
      Fin.append b (fun j : Fin 1 ↦ ((j.val + 1 : ℕ) : ℂ) / ((1 : ℕ) : ℂ)) := by
    rw [← fin_append_one_eq_snoc]; congr 1; ext j; fin_cases j; simp
  have hβ_eq : Fin.snoc β 1 = Fin.append β (fun _ : Fin 1 ↦ (1 : ℝ)) :=
    (fin_append_one_eq_snoc β 1).symm
  have hα_eq : Fin.snoc (α := fun _ ↦ ℝ) α 1 = Fin.snoc (α := fun _ ↦ ℝ) α ((1 : ℕ) : ℝ) := by
    simp
  rw [hα_eq, hb_eq, hβ_eq] at hne_lhs ⊢
  have h := foxH_gauss_reduction_append_right hα hβ hω hl le_rfl hne_lhs hz
  simpa using h

/-- Unconditional $l = 0$ specialization of `Complex.foxH_snoc_one_eq`. -/
theorem foxH_snoc_one_zero_left_eq {p q : ℕ} {a : Fin p → ℂ} {α : Fin p → ℝ}
    {b : Fin q → ℂ} {β : Fin q → ℝ}
    (hα : ∀ i, 0 < α i) (hβ : ∀ j, 0 < β j)
    (hω : 0 < Real.foxHOmega q 0 p q α β)
    {z : ℝ} (hz : 0 < z) :
    foxHAuto (q + 1) 0 (p + 1) (q + 1) (Fin.snoc a 1) (Fin.snoc α 1)
        (Fin.snoc b 1) (Fin.snoc β 1) (z : ℂ) =
      foxHAuto q 0 p q a α b β (z : ℂ) := by
  have hβ' : ∀ k : Fin (q + 1), 0 < Fin.snoc (α := fun _ ↦ ℝ) β 1 k := by
    intro k; refine Fin.lastCases ?_ (fun j ↦ ?_) k
    · simp
    · simpa using hβ j
  exact foxH_snoc_one_eq hα hβ hω (Nat.zero_le p)
    (Real.foxHStrip_nonempty_of_zero_left _ _ _ hβ') hz

/-! ### Part 4: Closed Form of $H_{0,1}^{1,0}$ via Mellin Inversion -/

/-- **Exponential base case of $H_{0,1}^{1,0}$**: for every $z > 0$,
$H_{0,1}^{1,0}[z \mid - ; (0, 1)] = e^{-z}$. -/
theorem foxH_zero_one_zero_eq_exp_neg {z : ℝ} (hz : 0 < z) :
    foxHAuto 1 0 0 1 Fin.elim0 Fin.elim0 (fun _ ↦ 0) (fun _ ↦ 1) (z : ℂ) =
      Complex.exp (-(z : ℂ)) := by
  have hlt : Finset.univ.filter (fun j : Fin 1 ↦ j.val < 1) = {0} := by ext j; fin_cases j; simp
  have hge : Finset.univ.filter (fun j : Fin 1 ↦ 1 ≤ j.val) = ∅ := by ext j; fin_cases j; simp
  have hα : ∀ i : Fin 0, (0 : ℝ) < Fin.elim0 i := fun i ↦ i.elim0
  have hβ : ∀ _ : Fin 1, 0 < (1 : ℝ) := fun _ ↦ one_pos
  have hω : Real.foxHOmega 1 0 0 1 Fin.elim0 (fun _ ↦ 1) = 1 := by
    rw [Real.foxHOmega_zero_left, hlt, hge]; simp
  have hω_pos : 0 < Real.foxHOmega 1 0 0 1 Fin.elim0 (fun _ ↦ 1) := by rw [hω]; exact one_pos
  have hγ_mem : (-1 : ℝ) ∈ Real.foxHStrip 1 0 0 1 Fin.elim0 Fin.elim0 (fun _ ↦ 0) (fun _ ↦ 1) := by
    rw [Real.mem_foxHStrip_iff]
    exact ⟨fun i ↦ i.elim0, fun _ _ ↦ by norm_num⟩
  have hker (s : ℂ) :
      foxHTheta 1 0 0 1 Fin.elim0 Fin.elim0 (fun _ ↦ 0) (fun _ ↦ 1) s = Complex.Gamma (-s) := by
    simp [foxHTheta_def]
  let f : ℝ → ℂ := fun x ↦ ((Real.exp (-x) : ℝ) : ℂ)
  have hmellin_eq (y : ℝ) : mellin f ((1 : ℂ) + (y : ℂ) * I) =
      Complex.Gamma ((1 : ℂ) + (y : ℂ) * I) := by
    rw [← GammaIntegral_eq_mellin, ← Gamma_eq_integral (by simp)]
  have hf_conv : MellinConvergent f 1 :=
    (GammaIntegral_convergent (s := 1) (by simp)).congr_fun
      (fun x _ ↦ by simp [f, smul_eq_mul, mul_comm]) measurableSet_Ioi
  have hvert : VerticalIntegrable (mellin f) 1 := by
    have hint0 := integrable_foxHTheta_mul_cpow hα hβ one_ne_zero
      (by rw [Complex.arg_one, abs_zero, hω]; positivity) hγ_mem
    have hint_neg := hint0.comp_neg
    refine hint_neg.congr (.of_forall fun y ↦ ?_)
    dsimp only [Function.comp_apply]
    have hs : -(((-1 : ℝ) : ℂ) + ((-y : ℝ) : ℂ) * I) = (1 : ℂ) + (y : ℂ) * I := by
      push_cast; ring
    rw [hker, Complex.one_cpow, mul_one, hs, ← hmellin_eq y, ofReal_one]
  have hf_cont : ContinuousAt f z :=
    (continuous_ofReal.comp (Real.continuous_exp.comp continuous_neg)).continuousAt
  have hinv := mellinInv_mellin_eq 1 f hz hf_conv hvert hf_cont
  rw [foxH_eq_foxHContour hα hβ (ofReal_ne_zero.mpr hz.ne')
      (ofReal_arg_lt_foxHOmega hω_pos hz) hγ_mem,
    foxHContour_def, ← integral_neg_eq_self]
  have heq_mellinInv : (2 * Real.pi : ℂ)⁻¹ *
      (∫ y : ℝ, foxHTheta 1 0 0 1 Fin.elim0 Fin.elim0 (fun _ ↦ 0) (fun _ ↦ 1)
        (((-1 : ℝ) : ℂ) + ((-y : ℝ) : ℂ) * I) *
        (z : ℂ) ^ (((-1 : ℝ) : ℂ) + ((-y : ℝ) : ℂ) * I)) =
      mellinInv 1 (mellin f) z := by
    rw [mellinInv, one_div, Complex.real_smul, ofReal_inv, ofReal_mul, ofReal_ofNat]
    congr 1; refine integral_congr_ae (.of_forall fun y ↦ ?_)
    dsimp only
    have hs : (((-1 : ℝ) : ℂ) + ((-y : ℝ) : ℂ) * I) = -((1 : ℂ) + (y : ℂ) * I) := by
      push_cast; ring
    rw [hs, hker, neg_neg, ofReal_one, ← hmellin_eq y, smul_eq_mul, mul_comm]
  rw [heq_mellinInv, hinv]
  simp [f, ofReal_exp]

/-- **Closed form of $H_{0,1}^{1,0}[z \mid - ; (b_0, 1)]$**: for every $b_0 \in \mathbb{C}$ and
$z > 0$, $H_{0,1}^{1,0}[z \mid - ; (b_0, 1)] = z^{b_0} e^{-z}$. -/
theorem foxH_zero_one_eq_cpow_mul_exp_neg (b₀ : ℂ) {z : ℝ} (hz : 0 < z) :
    foxHAuto 1 0 0 1 Fin.elim0 Fin.elim0 (fun _ ↦ b₀) (fun _ ↦ 1) (z : ℂ) =
      (z : ℂ) ^ b₀ * Complex.exp (-(z : ℂ)) := by
  have hlt : Finset.univ.filter (fun j : Fin 1 ↦ j.val < 1) = {0} := by ext j; fin_cases j; simp
  have hge : Finset.univ.filter (fun j : Fin 1 ↦ 1 ≤ j.val) = ∅ := by ext j; fin_cases j; simp
  have hα : ∀ i : Fin 0, (0 : ℝ) < Fin.elim0 i := fun i ↦ i.elim0
  have hβ : ∀ _ : Fin 1, 0 < (1 : ℝ) := fun _ ↦ one_pos
  have hω : 0 < Real.foxHOmega 1 0 0 1 Fin.elim0 (fun _ ↦ 1) := by
    rw [Real.foxHOmega_zero_left, hlt, hge]; norm_num
  have hshift := cpow_mul_foxH (a := Fin.elim0) (b := fun _ ↦ (0 : ℂ))
    hα hβ hω (Real.foxHStrip_nonempty_of_zero_left _ _ _ hβ) hz b₀
  have ha_eq : (fun i : Fin 0 ↦ Fin.elim0 i + b₀ * ((Fin.elim0 i : ℝ) : ℂ)) = Fin.elim0 :=
    funext fun i ↦ i.elim0
  have hb_eq : (fun _ : Fin 1 ↦ (0 : ℂ) + b₀ * ((1 : ℝ) : ℂ)) = (fun _ ↦ b₀) :=
    funext fun _ ↦ by simp
  rw [foxH_zero_one_zero_eq_exp_neg hz, ha_eq, hb_eq] at hshift
  exact hshift.symm

/-- Real-parameter specialization of `Complex.foxH_zero_one_eq_cpow_mul_exp_neg` for
$b_0 \in \mathbb{R}$ and $z > 0$. -/
theorem foxH_zero_one_ofReal_eq (b₀ : ℝ) {z : ℝ} (hz : 0 < z) :
    foxHAuto 1 0 0 1 Fin.elim0 Fin.elim0 (fun _ ↦ (b₀ : ℂ)) (fun _ ↦ 1) (z : ℂ) =
      ((z ^ b₀ * Real.exp (-z) : ℝ) : ℂ) := by
  rw [foxH_zero_one_eq_cpow_mul_exp_neg (b₀ : ℂ) hz, ofReal_mul, ofReal_cpow hz.le,
    ofReal_exp, ofReal_neg]

/-! ### Part 5: Conjugate Symmetry and Real-Valuedness on $(0, \infty)$ -/

private lemma conj_ofReal_cpow {z : ℝ} (hz : 0 < z) (s : ℂ) :
    conj ((z : ℂ) ^ s) = (z : ℂ) ^ conj s := by
  have hz_ne : (z : ℂ) ≠ 0 := ofReal_ne_zero.mpr hz.ne'
  rw [cpow_def_of_ne_zero hz_ne, cpow_def_of_ne_zero hz_ne, ← exp_conj, map_mul,
    ← ofReal_log hz.le, conj_ofReal]

/-- Complex conjugation of `Complex.foxHTheta` conjugates $(a_i, b_j)$ and the complex variable
$s$. -/
theorem foxHTheta_conj (m l p q : ℕ) (a : Fin p → ℂ) (α : Fin p → ℝ)
    (b : Fin q → ℂ) (β : Fin q → ℝ) (s : ℂ) :
    conj (foxHTheta m l p q a α b β s) =
      foxHTheta m l p q (fun i ↦ conj (a i)) α (fun j ↦ conj (b j)) β (conj s) := by
  rw [foxHTheta_def, foxHTheta_def, map_div₀, map_mul, map_mul,
    map_prod, map_prod, map_prod, map_prod]
  simp only [← Gamma_conj, map_sub, map_add, map_one, map_mul, conj_ofReal]

/-- On $[0, \infty)$, conjugating `Complex.foxHContour` conjugates the parameters $(a_i, b_j)$ at
the same abscissa $\gamma$. -/
theorem conj_foxHContour_ofReal (m l p q : ℕ) (a : Fin p → ℂ) (α : Fin p → ℝ)
    (b : Fin q → ℂ) (β : Fin q → ℝ) (γ : ℝ) {z : ℝ} (hz : 0 ≤ z) :
    conj (foxHContour m l p q a α b β γ (z : ℂ)) =
      foxHContour m l p q (fun i ↦ conj (a i)) α (fun j ↦ conj (b j)) β γ (z : ℂ) := by
  rcases eq_or_lt_of_le hz with rfl | hz_pos
  · simp
  · have h2pi : conj (2 * Real.pi : ℂ)⁻¹ = (2 * Real.pi : ℂ)⁻¹ := by
      simp [map_ofNat]
    rw [foxHContour_def, foxHContour_def, map_mul, h2pi,
      ← integral_conj, ← integral_neg_eq_self]
    congr 1; refine integral_congr_ae (.of_forall fun t ↦ ?_)
    dsimp only
    have hs : conj ((γ : ℂ) + ((-t : ℝ) : ℂ) * I) = (γ : ℂ) + (t : ℂ) * I := by
      simp
    rw [map_mul, foxHTheta_conj, conj_ofReal_cpow hz_pos, hs]

/-- On $[0, \infty)$, conjugating `Complex.foxHAuto` conjugates $(a_i, b_j)$. -/
theorem conj_foxH_ofReal (m l p q : ℕ) (a : Fin p → ℂ) (α : Fin p → ℝ)
    (b : Fin q → ℂ) (β : Fin q → ℝ) {z : ℝ} (hz : 0 ≤ z) :
    conj (foxHAuto m l p q a α b β (z : ℂ)) =
      foxHAuto m l p q (fun i ↦ conj (a i)) α (fun j ↦ conj (b j)) β (z : ℂ) := by
  rw [foxHAuto_def, foxHAuto_def, Real.foxHAbscissa_conj,
    conj_foxHContour_ofReal _ _ _ _ _ _ _ _ _ hz]

/-- **Conjugate invariance of `Complex.foxHAuto` on $(0, \infty)$ under conjugate-paired
parameters**:
if block-preserving permutations $\sigma_p, \sigma_q$ conjugate $(a_i, \alpha_i)$ and
$(b_j, \beta_j)$, then $\overline{H_{p,q}^{m,l}[z]} = H_{p,q}^{m,l}[z]$ for all $z > 0$. -/
theorem conj_foxH_eq_self_of_conj_perm {m l p q : ℕ} {a : Fin p → ℂ} {α : Fin p → ℝ}
    {b : Fin q → ℂ} {β : Fin q → ℝ}
    {σp : Equiv.Perm (Fin p)} {σq : Equiv.Perm (Fin q)}
    (hσp : ∀ i : Fin p, (σp i).val < l ↔ i.val < l)
    (hσq : ∀ j : Fin q, (σq j).val < m ↔ j.val < m)
    (ha : ∀ i : Fin p, a (σp i) = conj (a i) ∧ α (σp i) = α i)
    (hb : ∀ j : Fin q, b (σq j) = conj (b j) ∧ β (σq j) = β j)
    {z : ℝ} (hz : 0 < z) :
    conj (foxHAuto m l p q a α b β (z : ℂ)) = foxHAuto m l p q a α b β (z : ℂ) := by
  rw [conj_foxH_ofReal m l p q a α b β hz.le]
  have ha_eq : (fun i ↦ conj (a i)) = a ∘ σp := funext fun i ↦ (ha i).1.symm
  have hα_eq : α = α ∘ σp := funext fun i ↦ (ha i).2.symm
  have hb_eq : (fun j ↦ conj (b j)) = b ∘ σq := funext fun j ↦ (hb j).1.symm
  have hβ_eq : β = β ∘ σq := funext fun j ↦ (hb j).2.symm
  conv_lhs => rw [ha_eq, hα_eq, hb_eq, hβ_eq]
  exact foxH_comp_perm a α b β hσp hσq (z : ℂ)

/-- **Real-valuedness of `Complex.foxHAuto` on $(0, \infty)$ under conjugate-paired parameters**:
under the hypotheses of `Complex.conj_foxH_eq_self_of_conj_perm`,
$\mathrm{Im}(H_{p,q}^{m,l}[z]) = 0$. -/
theorem im_foxH_eq_zero_of_conj_perm {m l p q : ℕ} {a : Fin p → ℂ} {α : Fin p → ℝ}
    {b : Fin q → ℂ} {β : Fin q → ℝ}
    {σp : Equiv.Perm (Fin p)} {σq : Equiv.Perm (Fin q)}
    (hσp : ∀ i : Fin p, (σp i).val < l ↔ i.val < l)
    (hσq : ∀ j : Fin q, (σq j).val < m ↔ j.val < m)
    (ha : ∀ i : Fin p, a (σp i) = conj (a i) ∧ α (σp i) = α i)
    (hb : ∀ j : Fin q, b (σq j) = conj (b j) ∧ β (σq j) = β j)
    {z : ℝ} (hz : 0 < z) :
    (foxHAuto m l p q a α b β (z : ℂ)).im = 0 :=
  Complex.conj_eq_iff_im.mp (conj_foxH_eq_self_of_conj_perm hσp hσq ha hb hz)

/-- Real-part coercion corollary of `Complex.im_foxH_eq_zero_of_conj_perm`. -/
theorem ofReal_re_foxH_of_conj_perm {m l p q : ℕ} {a : Fin p → ℂ} {α : Fin p → ℝ}
    {b : Fin q → ℂ} {β : Fin q → ℝ}
    {σp : Equiv.Perm (Fin p)} {σq : Equiv.Perm (Fin q)}
    (hσp : ∀ i : Fin p, (σp i).val < l ↔ i.val < l)
    (hσq : ∀ j : Fin q, (σq j).val < m ↔ j.val < m)
    (ha : ∀ i : Fin p, a (σp i) = conj (a i) ∧ α (σp i) = α i)
    (hb : ∀ j : Fin q, b (σq j) = conj (b j) ∧ β (σq j) = β j)
    {z : ℝ} (hz : 0 < z) :
    ((foxHAuto m l p q a α b β (z : ℂ)).re : ℂ) = foxHAuto m l p q a α b β (z : ℂ) :=
  Complex.conj_eq_iff_re.mp (conj_foxH_eq_self_of_conj_perm hσp hσq ha hb hz)

/-- Specialization of `Complex.im_foxH_eq_zero_of_conj_perm` when every $a_i$ and $b_j$ has zero
imaginary part. -/
theorem im_foxH_eq_zero_of_im_eq_zero {m l p q : ℕ} {a : Fin p → ℂ} {α : Fin p → ℝ}
    {b : Fin q → ℂ} {β : Fin q → ℝ}
    (ha : ∀ i : Fin p, (a i).im = 0) (hb : ∀ j : Fin q, (b j).im = 0)
    {z : ℝ} (hz : 0 < z) :
    (foxHAuto m l p q a α b β (z : ℂ)).im = 0 :=
  im_foxH_eq_zero_of_conj_perm (σp := Equiv.refl _) (σq := Equiv.refl _)
    (fun _ ↦ Iff.rfl) (fun _ ↦ Iff.rfl)
    (fun i ↦ ⟨(Complex.conj_eq_iff_im.mpr (ha i)).symm, rfl⟩)
    (fun j ↦ ⟨(Complex.conj_eq_iff_im.mpr (hb j)).symm, rfl⟩) hz

/-- Specialization of `Complex.ofReal_re_foxH_of_conj_perm` when every $a_i$ and $b_j$ has zero
imaginary part. -/
theorem ofReal_re_foxH_of_im_eq_zero {m l p q : ℕ} {a : Fin p → ℂ} {α : Fin p → ℝ}
    {b : Fin q → ℂ} {β : Fin q → ℝ}
    (ha : ∀ i : Fin p, (a i).im = 0) (hb : ∀ j : Fin q, (b j).im = 0)
    {z : ℝ} (hz : 0 < z) :
    ((foxHAuto m l p q a α b β (z : ℂ)).re : ℂ) = foxHAuto m l p q a α b β (z : ℂ) :=
  ofReal_re_foxH_of_conj_perm (σp := Equiv.refl _) (σq := Equiv.refl _)
    (fun _ ↦ Iff.rfl) (fun _ ↦ Iff.rfl)
    (fun i ↦ ⟨(Complex.conj_eq_iff_im.mpr (ha i)).symm, rfl⟩)
    (fun j ↦ ⟨(Complex.conj_eq_iff_im.mpr (hb j)).symm, rfl⟩) hz

end Complex
