module

public import PaperLib.Analysis.FoxWright.FoxH
public import PaperLib.Analysis.MellinTransform.Inversion

import TauCeti.Analysis.SpecialFunctions.Gamma.Stirling.Vertical

/-!
# General Univariate Fox $H$-Function $H_{p,q}^{m,n}$
Develops the general univariate Fox $H$-function $H_{p,q}^{m,n}(z \mid (a, \alpha); (b, \beta))$
from vertical Mellin–Barnes integrals (`mellinInv` and `MeasureTheory.holomorphicMellinInv`) in
the sectorial regime $\Delta^* > 0$ with straight-line pole separation:

1. **Symbol, strip predicates, and definitions**: `Complex.foxHKernelGen`, `Complex.foxHDeltaStar`,
   `Complex.InFoxHStrip`, `Complex.SeparatesFoxHPoles`, `Complex.foxHAbscissa`, `Complex.FoxHValid`,
   `Complex.sectorialFoxH`, `Real.sectorialFoxH`, Schwarz reflection, and `foxH1110` consistency.
2. **Stirling decay, abscissa invariance, analyticity, and Mellin**: holomorphy on `InFoxHStrip`,
   vertical exponential decay $O(\mathrm{e}^{-\theta_0 |t|})$, contour shift invariance,
   power-law bounds, complex/real analyticity, measurability, and `Real.hasMellin_sectorialFoxH`.
3. **Parameter transformations (`dual`, `shift`, `scale`)**: complex abscissa invariance
   `Complex.sectorialFoxH_eq_holomorphicMellinInv`, reciprocal duality `z ↦ z⁻¹`, real shifts
   `z ^ σ * H(z)`, and positive exponent scaling `z ↦ z ^ k`.

## References
* Long Kong, Steven Kisseleff, Symeon Chatzinotas, Björn Ottersten, Melike Erol-Kantarci,
  *Effective Rate of RIS-aided Networks with Location and Phase Estimation Uncertainty*,
  arXiv:2112.08985 (2021) (source licensed under CC BY 4.0). -/

public section
noncomputable section

open Filter MeasureTheory Set
open scoped Interval Nat Real Topology

namespace Complex

/-! ### 1. General Mellin–Barnes Symbol, Strip Predicates, and Fox $H$-Function Definitions -/

/-- General Mellin–Barnes Gamma-ratio symbol $\Theta(s)$ of the Fox $H$-function $H_{p,q}^{m,n}$:
$$\Theta(s) = \frac{\left(\prod_{j < m} \Gamma(b_j + \beta_j s)\right)
  \left(\prod_{i < n} \Gamma(1 - a_i - \alpha_i s)\right)}
  {\left(\prod_{j \ge m} \Gamma(1 - b_j - \beta_j s)\right)
  \left(\prod_{i \ge n} \Gamma(a_i + \alpha_i s)\right)}.$$ -/
@[expose] def foxHKernelGen (m n p q : ℕ) (a α : Fin p → ℝ) (b β : Fin q → ℝ)
    (s : ℂ) : ℂ :=
  ((∏ j : Fin q, if (j : ℕ) < m then Complex.Gamma ((b j : ℂ) + (β j : ℂ) * s) else 1) *
    (∏ i : Fin p, if (i : ℕ) < n then
      Complex.Gamma (1 - (a i : ℂ) - (α i : ℂ) * s) else 1)) /
  ((∏ j : Fin q, if m ≤ (j : ℕ) then
      Complex.Gamma (1 - (b j : ℂ) - (β j : ℂ) * s) else 1) *
    (∏ i : Fin p, if n ≤ (i : ℕ) then Complex.Gamma ((a i : ℂ) + (α i : ℂ) * s) else 1))

/-- Function-level unfolding of `Complex.foxHKernelGen`. -/
lemma foxHKernelGen_def (m n p q : ℕ) (a α : Fin p → ℝ) (b β : Fin q → ℝ) :
    foxHKernelGen m n p q a α b β = fun s ↦
      ((∏ j : Fin q, if (j : ℕ) < m then
          Complex.Gamma ((b j : ℂ) + (β j : ℂ) * s) else 1) *
        (∏ i : Fin p, if (i : ℕ) < n then
          Complex.Gamma (1 - (a i : ℂ) - (α i : ℂ) * s) else 1)) /
      ((∏ j : Fin q, if m ≤ (j : ℕ) then
          Complex.Gamma (1 - (b j : ℂ) - (β j : ℂ) * s) else 1) *
        (∏ i : Fin p, if n ≤ (i : ℕ) then
          Complex.Gamma ((a i : ℂ) + (α i : ℂ) * s) else 1)) := rfl

/-- Pointwise evaluation of `Complex.foxHKernelGen`. -/
@[simp, grind =]
lemma foxHKernelGen_apply (m n p q : ℕ) (a α : Fin p → ℝ) (b β : Fin q → ℝ) (s : ℂ) :
    foxHKernelGen m n p q a α b β s =
      ((∏ j : Fin q, if (j : ℕ) < m then
          Complex.Gamma ((b j : ℂ) + (β j : ℂ) * s) else 1) *
        (∏ i : Fin p, if (i : ℕ) < n then
          Complex.Gamma (1 - (a i : ℂ) - (α i : ℂ) * s) else 1)) /
      ((∏ j : Fin q, if m ≤ (j : ℕ) then
          Complex.Gamma (1 - (b j : ℂ) - (β j : ℂ) * s) else 1) *
        (∏ i : Fin p, if n ≤ (i : ℕ) then
          Complex.Gamma ((a i : ℂ) + (α i : ℂ) * s) else 1)) := rfl

/-- Sectorial convergence exponent
$\Delta^* = \sum_{j < m} \beta_j + \sum_{i < n} \alpha_i - \sum_{j \ge m} \beta_j -
\sum_{i \ge n} \alpha_i$ governing exponential decay along vertical lines. -/
@[expose] def foxHDeltaStar (m n p q : ℕ) (α : Fin p → ℝ) (β : Fin q → ℝ) : ℝ :=
  (∑ j : Fin q, if (j : ℕ) < m then β j else -β j) +
    (∑ i : Fin p, if (i : ℕ) < n then α i else -α i)

/-- Open vertical convergence strip predicate `InFoxHStrip m n p q a α b β σ`:
every left pole abscissa `-b j / β j` (`j < m`) lies strictly to the left of `σ`, and every right
pole abscissa `(1 - a i) / α i` (`i < n`) lies strictly to the right of `σ`. -/
@[expose] def InFoxHStrip (m n p q : ℕ) (a α : Fin p → ℝ) (b β : Fin q → ℝ)
    (σ : ℝ) : Prop :=
  (∀ j : Fin q, (j : ℕ) < m → -b j / β j < σ) ∧
    (∀ i : Fin p, (i : ℕ) < n → σ < (1 - a i) / α i)

/-- Straight-line pole separation predicate `SeparatesFoxHPoles`: every left pole bound
`-b j / β j` (`j < m`) is strictly smaller than every right pole bound `(1 - a i) / α i`
(`i < n`). -/
@[expose] def SeparatesFoxHPoles (m n p q : ℕ) (a α : Fin p → ℝ)
    (b β : Fin q → ℝ) : Prop :=
  ∀ (j : Fin q), (j : ℕ) < m → ∀ (i : Fin p), (i : ℕ) < n →
    -b j / β j < (1 - a i) / α i

/-- Canonical vertical contour abscissa `foxHAbscissa` lying strictly inside `InFoxHStrip`
whenever `SeparatesFoxHPoles` holds. -/
@[expose] def foxHAbscissa (m n p q : ℕ) (a α : Fin p → ℝ) (b β : Fin q → ℝ) : ℝ :=
  let L : Finset (Fin q) := Finset.univ.filter fun j ↦ (j : ℕ) < m
  let R : Finset (Fin p) := Finset.univ.filter fun i ↦ (i : ℕ) < n
  if hL : L.Nonempty then
    if hR : R.Nonempty then
      ((L.image fun j ↦ -b j / β j).max' (hL.image _) +
        (R.image fun i ↦ (1 - a i) / α i).min' (hR.image _)) / 2
    else
      (L.image fun j ↦ -b j / β j).max' (hL.image _) + 1
  else if hR : R.Nonempty then
    (R.image fun i ↦ (1 - a i) / α i).min' (hR.image _) - 1
  else 0

/-- Admissibility predicate `FoxHValid` for the sectorial vertical Mellin–Barnes integral of
$H_{p,q}^{m,n}$: index bounds `m ≤ q` and `n ≤ p`, positive scaling weights `0 < α i` and
`0 < β j`, positive sector exponent `0 < foxHDeltaStar m n p q α β`, and straight-line pole
separation `SeparatesFoxHPoles`. -/
@[expose] def FoxHValid (m n p q : ℕ) (a α : Fin p → ℝ) (b β : Fin q → ℝ) : Prop :=
  m ≤ q ∧ n ≤ p ∧ (∀ i, 0 < α i) ∧ (∀ j, 0 < β j) ∧
    0 < foxHDeltaStar m n p q α β ∧ SeparatesFoxHPoles m n p q a α b β

/-- The canonical abscissa `foxHAbscissa` satisfies `InFoxHStrip` whenever
`SeparatesFoxHPoles` holds. -/
lemma foxHAbscissa_mem_inFoxHStrip {m n p q : ℕ} {a α : Fin p → ℝ} {b β : Fin q → ℝ}
    (hsep : SeparatesFoxHPoles m n p q a α b β) :
    InFoxHStrip m n p q a α b β (foxHAbscissa m n p q a α b β) := by
  unfold foxHAbscissa InFoxHStrip; dsimp only
  set L : Finset (Fin q) := Finset.univ.filter fun j ↦ (j : ℕ) < m
  set R : Finset (Fin p) := Finset.univ.filter fun i ↦ (i : ℕ) < n
  have hL_le : ∀ (hL : L.Nonempty) (j : Fin q), (j : ℕ) < m →
      -b j / β j ≤ (L.image fun j ↦ -b j / β j).max' (hL.image _) := fun hL j hj ↦
    Finset.le_max' (L.image fun j ↦ -b j / β j) (-b j / β j)
      (Finset.mem_image_of_mem (fun j ↦ -b j / β j)
        (Finset.mem_filter.mpr ⟨Finset.mem_univ j, hj⟩))
  have hR_le : ∀ (hR : R.Nonempty) (i : Fin p), (i : ℕ) < n →
      (R.image fun i ↦ (1 - a i) / α i).min' (hR.image _) ≤ (1 - a i) / α i := fun hR i hi ↦
    Finset.min'_le (R.image fun i ↦ (1 - a i) / α i) ((1 - a i) / α i)
      (Finset.mem_image_of_mem (fun i ↦ (1 - a i) / α i)
        (Finset.mem_filter.mpr ⟨Finset.mem_univ i, hi⟩))
  by_cases hL : L.Nonempty <;> by_cases hR : R.Nonempty
  · obtain ⟨j₀, hj₀, hj₀_eq⟩ := Finset.mem_image.mp
      (Finset.max'_mem (L.image fun j ↦ -b j / β j) (hL.image _))
    obtain ⟨i₀, hi₀, hi₀_eq⟩ := Finset.mem_image.mp
      (Finset.min'_mem (R.image fun i ↦ (1 - a i) / α i) (hR.image _))
    have hlt := hsep j₀ (Finset.mem_filter.mp hj₀).2 i₀ (Finset.mem_filter.mp hi₀).2
    rw [hj₀_eq, hi₀_eq] at hlt; rw [dite_eq_left hL, dite_eq_left hR]
    exact ⟨fun j hj ↦ by linarith [hL_le hL j hj], fun i hi ↦ by linarith [hR_le hR i hi]⟩
  · rw [dite_eq_left hL, dite_eq_right hR]
    exact ⟨fun j hj ↦ by linarith [hL_le hL j hj],
      fun i hi ↦ (hR ⟨i, by simp [R, hi]⟩).elim⟩
  · rw [dite_eq_right hL, dite_eq_left hR]
    exact ⟨fun j hj ↦ (hL ⟨j, by simp [L, hj]⟩).elim,
      fun i hi ↦ by linarith [hR_le hR i hi]⟩
  · rw [dite_eq_right hL, dite_eq_right hR]
    exact ⟨fun j hj ↦ (hL ⟨j, by simp [L, hj]⟩).elim,
      fun i hi ↦ (hR ⟨i, by simp [R, hi]⟩).elim⟩

/-- Convexity of the open strip `{σ : ℝ | InFoxHStrip ... σ}`: if `σ₁, σ₂` lie in
`InFoxHStrip` and `σ ∈ Icc σ₁ σ₂`, then `σ` lies in `InFoxHStrip`. -/
lemma inFoxHStrip_of_mem_Icc {m n p q : ℕ} {a α : Fin p → ℝ} {b β : Fin q → ℝ}
    {σ₁ σ₂ σ : ℝ} (h₁ : InFoxHStrip m n p q a α b β σ₁)
    (h₂ : InFoxHStrip m n p q a α b β σ₂) (hσ : σ ∈ Icc σ₁ σ₂) :
    InFoxHStrip m n p q a α b β σ :=
  ⟨fun j hj ↦ (h₁.1 j hj).trans_le hσ.1, fun i hi ↦ hσ.2.trans_lt (h₂.2 i hi)⟩

/-- Openness of the complex vertical convergence strip `{s : ℂ | InFoxHStrip ... s.re}`. -/
lemma isOpen_inFoxHStrip (m n p q : ℕ) (a α : Fin p → ℝ) (b β : Fin q → ℝ) :
    IsOpen {s : ℂ | InFoxHStrip m n p q a α b β s.re} := by
  have heq : {s : ℂ | InFoxHStrip m n p q a α b β s.re} =
      (⋂ j : {j : Fin q // (j : ℕ) < m}, {s : ℂ | -b j.val / β j.val < s.re}) ∩
        (⋂ i : {i : Fin p // (i : ℕ) < n}, {s : ℂ | s.re < (1 - a i.val) / α i.val}) := by
    ext s; simp [InFoxHStrip]
  rw [heq]
  exact (isOpen_iInter_of_finite fun j ↦ isOpen_lt continuous_const Complex.continuous_re).inter
    (isOpen_iInter_of_finite fun i ↦ isOpen_lt Complex.continuous_re continuous_const)

/-- Complex general univariate Fox $H$-function $H_{p,q}^{m,n}(z \mid (a, \alpha); (b, \beta))$,
defined when `FoxHValid m n p q a α b β` holds by the principal-branch vertical Mellin–Barnes
contour integral `MeasureTheory.holomorphicMellinInv (foxHAbscissa ...) (foxHKernelGen ...) z`,
and `0` outside the admissible parameter regime. -/
@[expose] def sectorialFoxH (m n p q : ℕ) (a α : Fin p → ℝ) (b β : Fin q → ℝ)
    (z : ℂ) : ℂ :=
  @ite ℂ (FoxHValid m n p q a α b β) (Classical.propDecidable _)
    (MeasureTheory.holomorphicMellinInv (foxHAbscissa m n p q a α b β)
      (foxHKernelGen m n p q a α b β) z) 0

/-- Evaluation of `Complex.sectorialFoxH` in the admissible regime `FoxHValid`. -/
@[simp, grind =]
theorem sectorialFoxH_of_valid {m n p q : ℕ} {a α : Fin p → ℝ} {b β : Fin q → ℝ}
    (h : FoxHValid m n p q a α b β) (z : ℂ) :
    sectorialFoxH m n p q a α b β z =
      MeasureTheory.holomorphicMellinInv (foxHAbscissa m n p q a α b β)
        (foxHKernelGen m n p q a α b β) z := by unfold sectorialFoxH; split_ifs; rfl

/-- Outside `FoxHValid`, `Complex.sectorialFoxH` takes the value `0`. -/
@[simp, grind =]
theorem sectorialFoxH_of_not_valid {m n p q : ℕ} {a α : Fin p → ℝ} {b β : Fin q → ℝ}
    (h : ¬ FoxHValid m n p q a α b β) (z : ℂ) :
    sectorialFoxH m n p q a α b β z = 0 := by unfold sectorialFoxH; split_ifs; rfl

end Complex

namespace Real

/-- Real general univariate Fox $H$-function $H_{p,q}^{m,n}(x \mid (a, \alpha); (b, \beta))$,
defined when `FoxHValid m n p q a α b β` and `0 < x` as the real part of the Mellin–Barnes
vertical line integral `mellinInv (foxHAbscissa ...) (foxHKernelGen ...) x`, and `0` otherwise. -/
@[expose] def sectorialFoxH (m n p q : ℕ) (a α : Fin p → ℝ) (b β : Fin q → ℝ)
    (x : ℝ) : ℝ :=
  @ite ℝ (Complex.FoxHValid m n p q a α b β ∧ 0 < x) (Classical.propDecidable _)
    ((mellinInv (Complex.foxHAbscissa m n p q a α b β)
      (Complex.foxHKernelGen m n p q a α b β) x).re) 0

/-- Evaluation of `Real.sectorialFoxH` for admissible parameters and `0 < x`. -/
@[simp, grind =]
theorem sectorialFoxH_of_valid {m n p q : ℕ} {a α : Fin p → ℝ} {b β : Fin q → ℝ}
    {x : ℝ} (h : Complex.FoxHValid m n p q a α b β) (hx : 0 < x) :
    sectorialFoxH m n p q a α b β x =
      (mellinInv (Complex.foxHAbscissa m n p q a α b β)
        (Complex.foxHKernelGen m n p q a α b β) x).re := by
  unfold sectorialFoxH; split_ifs with hv; exacts [rfl, (hv ⟨h, hx⟩).elim]

/-- Support vanishing of `Real.sectorialFoxH` on `(-∞, 0]`. -/
@[simp, grind =]
theorem sectorialFoxH_of_nonpos (m n p q : ℕ) (a α : Fin p → ℝ) (b β : Fin q → ℝ)
    {x : ℝ} (hx : x ≤ 0) :
    sectorialFoxH m n p q a α b β x = 0 := by
  unfold sectorialFoxH; split_ifs with h; exacts [(not_lt_of_ge hx h.2).elim, rfl]

/-- Outside `Complex.FoxHValid`, `Real.sectorialFoxH` vanishes identically. -/
@[simp, grind =]
theorem sectorialFoxH_of_not_valid {m n p q : ℕ} {a α : Fin p → ℝ} {b β : Fin q → ℝ}
    (h : ¬ Complex.FoxHValid m n p q a α b β) (x : ℝ) :
    sectorialFoxH m n p q a α b β x = 0 := by
  unfold sectorialFoxH; split_ifs with hv; exacts [(h hv.1).elim, rfl]

end Real

namespace Complex

/-! ### 2. Schwarz Reflection, Consistency with `foxH1110`, and Coercion Compatibility -/

/-- Schwarz reflection symmetry $\Theta(\overline{s}) = \overline{\Theta(s)}$ for the general
Fox $H$ symbol with real parameters. -/
theorem foxHKernelGen_conj (m n p q : ℕ) (a α : Fin p → ℝ) (b β : Fin q → ℝ) (s : ℂ) :
    foxHKernelGen m n p q a α b β (starRingEnd ℂ s) =
      starRingEnd ℂ (foxHKernelGen m n p q a α b β s) := by
  rw [foxHKernelGen_apply, foxHKernelGen_apply, map_div₀, map_mul, map_mul,
    map_prod, map_prod, map_prod, map_prod]
  congr 1 <;> congr 1 <;> refine Finset.prod_congr rfl fun _ _ ↦ ?_ <;>
    split_ifs <;> simp [← Complex.Gamma_conj]

private lemma mellinInv_conj_eq_self_gen {F : ℂ → ℂ}
    (hF : ∀ s : ℂ, F (starRingEnd ℂ s) = starRingEnd ℂ (F s))
    (c : ℝ) {x : ℝ} (hx : 0 < x) :
    starRingEnd ℂ (mellinInv c F x) = mellinInv c F x := by
  have hx0 : (x : ℂ) ≠ 0 := ofReal_ne_zero.mpr hx.ne'
  let g : ℝ → ℂ := fun t ↦
    (x : ℂ) ^ (-((c : ℂ) + (t : ℂ) * I)) • F ((c : ℂ) + (t : ℂ) * I)
  have hg_neg (t : ℝ) : starRingEnd ℂ (g t) = g (-t) := by
    dsimp only [g, smul_eq_mul]
    have hs : starRingEnd ℂ ((c : ℂ) + (t : ℂ) * I) = (c : ℂ) + ((-t : ℝ) : ℂ) * I := by
      simp [mul_neg]
    rw [map_mul, cpow_def_of_ne_zero hx0, cpow_def_of_ne_zero hx0, ← Complex.exp_conj, map_mul,
      map_neg, hs, ← ofReal_log hx.le, conj_ofReal, ← hF, hs]
  rw [mellinInv, Complex.real_smul, map_mul, conj_ofReal]
  congr 1; rw [← integral_conj, funext hg_neg, MeasureTheory.integral_neg_eq_self]

private lemma ofReal_re_mellinInv_foxHKernelGen (m n p q : ℕ) (a α : Fin p → ℝ)
    (b β : Fin q → ℝ) (c : ℝ) {x : ℝ} (hx : 0 < x) :
    ((mellinInv c (foxHKernelGen m n p q a α b β) x).re : ℂ) =
      mellinInv c (foxHKernelGen m n p q a α b β) x := by
  have h := mellinInv_conj_eq_self_gen (foxHKernelGen_conj m n p q a α b β) c hx
  exact Complex.ext (by simp) (by simpa using (Complex.conj_eq_iff_im.mp h).symm)

/-- Specialization of `Complex.foxHKernelGen` at `(m, n, p, q) = (1, 0, 1, 1)` equals
`Complex.foxHKernel`. -/
theorem foxHKernelGen_1011_eq_foxHKernel (a₁ A₁ b₁ B₁ : ℝ) (s : ℂ) :
    foxHKernelGen 1 0 1 1 ![a₁] ![A₁] ![b₁] ![B₁] s = foxHKernel a₁ A₁ b₁ B₁ s := by
  simp [foxHKernelGen_apply, foxHKernel_apply, show ¬ (1 ≤ (0 : ℕ)) by decide]

private lemma foxHValid_1011_iff {a₁ A₁ b₁ B₁ : ℝ} :
    FoxHValid 1 0 1 1 ![a₁] ![A₁] ![b₁] ![B₁] ↔ 0 < A₁ ∧ A₁ < B₁ := by
  constructor
  · rintro ⟨_, _, hα, _, hΔ, _⟩
    exact ⟨by simpa using hα 0, sub_pos.mp <| by
      simpa [foxHDeltaStar, Fin.sum_univ_one, sub_eq_add_neg] using hΔ⟩
  · rintro ⟨hA₁, hAB⟩
    refine ⟨le_rfl, Nat.zero_le 1, fun i ↦ by fin_cases i; exact hA₁,
      fun j ↦ by fin_cases j; exact hA₁.trans hAB, ?_,
      fun _ _ _ hi ↦ absurd hi (Nat.not_lt_zero _)⟩
    simpa [foxHDeltaStar, Fin.sum_univ_one, sub_eq_add_neg] using sub_pos.mpr hAB

private lemma foxHAbscissa_1011 (a₁ A₁ b₁ B₁ : ℝ) :
    foxHAbscissa 1 0 1 1 ![a₁] ![A₁] ![b₁] ![B₁] = 1 - b₁ / B₁ := by
  unfold foxHAbscissa; dsimp only
  have hL : (Finset.univ.filter fun j : Fin 1 ↦ (j : ℕ) < 1) = {0} := by
    ext j; fin_cases j; simp
  have hR : (Finset.univ.filter fun i : Fin 1 ↦ (i : ℕ) < 0) = ∅ := by ext i; simp
  rw [dite_eq_left (by rw [hL]; exact ⟨0, by simp⟩), dite_eq_right (by rw [hR]; simp)]
  simp_rw [hL, Finset.image_singleton, Finset.max'_singleton]; simp; ring

/-- Consistency between `Complex.sectorialFoxH 1 0 1 1` and `Complex.foxH1110`. -/
theorem sectorialFoxH_1011_eq_foxH1110 (a₁ A₁ b₁ B₁ : ℝ) (z : ℂ) :
    sectorialFoxH 1 0 1 1 ![a₁] ![A₁] ![b₁] ![B₁] z = foxH1110 a₁ A₁ b₁ B₁ z := by
  by_cases hv : 0 < A₁ ∧ A₁ < B₁
  · rw [sectorialFoxH_of_valid (foxHValid_1011_iff.mpr hv), foxH1110_of_valid hv.1 hv.2,
      foxHAbscissa_1011, funext_iff.mpr (foxHKernelGen_1011_eq_foxHKernel a₁ A₁ b₁ B₁)]
  · rw [sectorialFoxH_of_not_valid (mt foxHValid_1011_iff.mp hv), foxH1110_of_not_valid hv]

/-- Coercion compatibility `(Real.sectorialFoxH ... x : ℂ) = Complex.sectorialFoxH ... x` on
`(0, ∞)` when `FoxHValid` holds. -/
theorem ofReal_sectorialFoxH {m n p q : ℕ} {a α : Fin p → ℝ} {b β : Fin q → ℝ}
    (h : FoxHValid m n p q a α b β) {x : ℝ} (hx : 0 < x) :
    (Real.sectorialFoxH m n p q a α b β x : ℂ) = sectorialFoxH m n p q a α b β (x : ℂ) := by
  rw [Real.sectorialFoxH_of_valid h hx, sectorialFoxH_of_valid h,
    MeasureTheory.holomorphicMellinInv_ofReal_eq_mellinInv _ _ hx,
    ofReal_re_mellinInv_foxHKernelGen _ _ _ _ _ _ _ _ _ hx]

end Complex

namespace Real

/-- Consistency between `Real.sectorialFoxH 1 0 1 1` and `Real.foxH1110`. -/
theorem sectorialFoxH_1011_eq_foxH1110 (a₁ A₁ b₁ B₁ x : ℝ) :
    sectorialFoxH 1 0 1 1 ![a₁] ![A₁] ![b₁] ![B₁] x = foxH1110 a₁ A₁ b₁ B₁ x := by
  by_cases hv : 0 < A₁ ∧ A₁ < B₁
  · by_cases hx : 0 < x
    · rw [sectorialFoxH_of_valid (Complex.foxHValid_1011_iff.mpr hv) hx,
        foxH1110_of_valid hv.1 hv.2 hx, Complex.foxHAbscissa_1011,
        funext_iff.mpr (Complex.foxHKernelGen_1011_eq_foxHKernel a₁ A₁ b₁ B₁)]
    · rw [sectorialFoxH_of_nonpos _ _ _ _ _ _ _ _ (not_lt.mp hx),
        foxH1110_of_nonpos _ _ _ _ (not_lt.mp hx)]
  · rw [sectorialFoxH_of_not_valid (mt Complex.foxHValid_1011_iff.mp hv), foxH1110_of_not_valid hv]

end Real

/-! ### 3. Holomorphy, Stirling Vertical Decay, Abscissa Invariance, Analyticity, and Mellin -/

namespace Complex

private lemma mul_log_le_mul_self_add' {D η x : ℝ} (hD : 0 ≤ D) (hη : 0 < η) (hx : 1 ≤ x) :
    D * Real.log x ≤ η * x + (D + 1) * |Real.log (η / (D + 1))| := by
  have hD1 : 0 < D + 1 := by linarith
  have hlog := Real.log_le_sub_one_of_pos (by positivity : 0 < (η / (D + 1)) * x)
  rw [Real.log_mul (by positivity) (by positivity)] at hlog
  have hm := mul_le_mul_of_nonneg_left hlog hD1.le
  have hcancel : (D + 1) * (η / (D + 1) * x) = η * x := by field_simp [hD1.ne']
  have := Real.log_nonneg hx; have := neg_le_abs (Real.log (η / (D + 1))); nlinarith

private lemma gamma_both_upper_of_pos (u₀ : ℝ) {lam : ℝ} (hlam : 0 < lam)
    (σ₁ σ₂ : ℝ) :
    ∃ (C D : ℝ), 0 < C ∧ 0 ≤ D ∧ ∀ σ ∈ Icc σ₁ σ₂, ∀ t : ℝ, 1 ≤ |t| →
      ‖Complex.Gamma ((u₀ : ℂ) + (lam : ℂ) * ((σ : ℂ) + (t : ℂ) * I))‖ ≤
        C * (1 + |t|) ^ D * Real.exp (-(Real.pi / 2) * lam * |t|) ∧
      ‖(Complex.Gamma ((u₀ : ℂ) + (lam : ℂ) * ((σ : ℂ) + (t : ℂ) * I)))⁻¹‖ ≤
        C * (1 + |t|) ^ D * Real.exp ((Real.pi / 2) * lam * |t|) := by
  let a : ℝ := u₀ + lam * σ₁
  let b : ℝ := u₀ + lam * σ₂
  obtain ⟨C₁, hC₁, hbd₁⟩ := TauCeti.exists_norm_Gamma_vertical_strip_le a b hlam
  obtain ⟨C₂, hC₂, hbd₂⟩ := TauCeti.exists_norm_inv_Gamma_vertical_strip_le a b
  let D : ℝ := max (max (b - 1 / 2) (1 / 2 - a)) 0
  have hD : 0 ≤ D := le_max_right _ _
  let K : ℝ := max lam 1
  have hK : 1 ≤ K := le_max_right _ _
  refine ⟨max C₁ C₂ * K ^ D, D, by positivity, hD, fun σ hσ t ht1 ↦ ?_⟩
  set w : ℂ := (u₀ : ℂ) + (lam : ℂ) * ((σ : ℂ) + (t : ℂ) * I)
  have hw_re : w.re ∈ Icc a b := by
    have hre : w.re = u₀ + lam * σ := by simp [w]
    rw [hre]
    exact ⟨by dsimp [a]; linarith [mul_le_mul_of_nonneg_left hσ.1 hlam.le],
      by dsimp [b]; linarith [mul_le_mul_of_nonneg_left hσ.2 hlam.le]⟩
  have hw_im : |w.im| = lam * |t| := by simp [w, abs_mul, abs_of_pos hlam]
  have hw_im_ge : lam ≤ |w.im| := by rw [hw_im]; nlinarith
  have h1_pos : 0 < 1 + |w.im| := by positivity
  have h1_le : 1 + |w.im| ≤ K * (1 + |t|) := by
    rw [hw_im]
    nlinarith [le_max_left lam 1, hK, abs_nonneg t]
  have hpow_le {e : ℝ} (he : e ≤ D) : (1 + |w.im|) ^ e ≤ K ^ D * (1 + |t|) ^ D := by
    calc (1 + |w.im|) ^ e ≤ (1 + |w.im|) ^ D :=
          Real.rpow_le_rpow_of_exponent_le (by linarith [abs_nonneg w.im]) he
      _ ≤ (K * (1 + |t|)) ^ D :=
          Real.rpow_le_rpow h1_pos.le h1_le hD
      _ = K ^ D * (1 + |t|) ^ D :=
          Real.mul_rpow (by positivity) (by positivity)
  have he₁ : w.re - 1 / 2 ≤ D := (sub_le_sub_right hw_re.2 _).trans
    ((le_max_left _ _).trans (le_max_left _ _))
  have he₂ : 1 / 2 - w.re ≤ D := (sub_le_sub_left hw_re.1 _).trans
    ((le_max_right _ _).trans (le_max_left _ _))
  refine ⟨(hbd₁ w hw_re hw_im_ge).trans ?_, (hbd₂ w hw_re).trans ?_⟩
  · calc C₁ * (1 + |w.im|) ^ (w.re - 1 / 2) * Real.exp (-(Real.pi / 2) * |w.im|)
        ≤ max C₁ C₂ * (K ^ D * (1 + |t|) ^ D) * Real.exp (-(Real.pi / 2) * (lam * |t|)) := by
          rw [← hw_im]
          exact mul_le_mul_of_nonneg_right
            (mul_le_mul (le_max_left _ _) (hpow_le he₁) (by positivity) (by positivity))
            (Real.exp_pos _).le
      _ = (max C₁ C₂ * K ^ D) * (1 + |t|) ^ D * Real.exp (-(Real.pi / 2) * lam * |t|) := by ring
  · calc C₂ * (1 + |w.im|) ^ (1 / 2 - w.re) * Real.exp (Real.pi / 2 * |w.im|)
        ≤ max C₁ C₂ * (K ^ D * (1 + |t|) ^ D) * Real.exp (Real.pi / 2 * (lam * |t|)) := by
          rw [← hw_im]
          exact mul_le_mul_of_nonneg_right
            (mul_le_mul (le_max_right _ _) (hpow_le he₂) (by positivity) (by positivity))
            (Real.exp_pos _).le
      _ = (max C₁ C₂ * K ^ D) * (1 + |t|) ^ D * Real.exp ((Real.pi / 2) * lam * |t|) := by ring

private lemma gamma_both_upper_of_neg (u₀ : ℝ) {lam : ℝ} (hlam : 0 < lam)
    (σ₁ σ₂ : ℝ) :
    ∃ (C D : ℝ), 0 < C ∧ 0 ≤ D ∧ ∀ σ ∈ Icc σ₁ σ₂, ∀ t : ℝ, 1 ≤ |t| →
      ‖Complex.Gamma ((u₀ : ℂ) - (lam : ℂ) * ((σ : ℂ) + (t : ℂ) * I))‖ ≤
        C * (1 + |t|) ^ D * Real.exp (-(Real.pi / 2) * lam * |t|) ∧
      ‖(Complex.Gamma ((u₀ : ℂ) - (lam : ℂ) * ((σ : ℂ) + (t : ℂ) * I)))⁻¹‖ ≤
        C * (1 + |t|) ^ D * Real.exp ((Real.pi / 2) * lam * |t|) := by
  obtain ⟨C, D, hC, hD, hbd⟩ := gamma_both_upper_of_pos u₀ hlam (-σ₂) (-σ₁)
  refine ⟨C, D, hC, hD, fun σ hσ t ht1 ↦ ?_⟩
  rw [show (u₀ : ℂ) - (lam : ℂ) * ((σ : ℂ) + (t : ℂ) * I) =
    (u₀ : ℂ) + (lam : ℂ) * (((-σ : ℝ) : ℂ) + ((-t : ℝ) : ℂ) * I) by push_cast; ring]
  simpa [abs_neg] using hbd (-σ) ⟨neg_le_neg hσ.2, neg_le_neg hσ.1⟩ (-t) (by simpa using ht1)

/-- Holomorphy of `Complex.foxHKernelGen` on the open vertical strip
`{s : ℂ | InFoxHStrip m n p q a α b β s.re}` when scaling weights are positive. -/
theorem differentiableOn_foxHKernelGen {m n p q : ℕ} {a α : Fin p → ℝ} {b β : Fin q → ℝ}
    (hα : ∀ i, 0 < α i) (hβ : ∀ j, 0 < β j) :
    DifferentiableOn ℂ (foxHKernelGen m n p q a α b β)
      {s : ℂ | InFoxHStrip m n p q a α b β s.re} := by
  intro s hs
  have hrew : foxHKernelGen m n p q a α b β = fun w ↦
      ((∏ j : Fin q, if (j : ℕ) < m then
          Complex.Gamma ((b j : ℂ) + (β j : ℂ) * w) else 1) *
        (∏ i : Fin p, if (i : ℕ) < n then
          Complex.Gamma (1 - (a i : ℂ) - (α i : ℂ) * w) else 1)) *
      ((∏ j : Fin q, if m ≤ (j : ℕ) then
          (Complex.Gamma (1 - (b j : ℂ) - (β j : ℂ) * w))⁻¹ else 1) *
        (∏ i : Fin p, if n ≤ (i : ℕ) then
          (Complex.Gamma ((a i : ℂ) + (α i : ℂ) * w))⁻¹ else 1)) := by
    ext w; rw [foxHKernelGen_apply, div_eq_mul_inv, mul_inv]; congr 1
    congr 1 <;> rw [← Finset.prod_inv_distrib] <;> refine Finset.prod_congr rfl fun _ _ ↦ ?_ <;>
      split_ifs <;> simp
  rw [hrew]
  refine (((DifferentiableAt.fun_finsetProd fun j _ ↦ ?_).mul
      (DifferentiableAt.fun_finsetProd fun i _ ↦ ?_)).mul
    ((DifferentiableAt.fun_finsetProd fun j _ ↦ ?_).mul
      (DifferentiableAt.fun_finsetProd fun i _ ↦ ?_))).differentiableWithinAt
  · split_ifs with hj
    · have hlt := (div_lt_iff₀ (hβ j)).mp (hs.1 j hj)
      exact (Complex.differentiableAt_Gamma _ fun k hk ↦ by
        have := congrArg Complex.re hk; simp only [Complex.add_re, Complex.ofReal_re,
          Complex.mul_re, Complex.ofReal_im, zero_mul, sub_zero, Complex.neg_re,
          Complex.natCast_re] at this; linarith [Nat.cast_nonneg (α := ℝ) k]).comp s
        (differentiableAt_const _ |>.add (differentiableAt_id.const_mul _))
    · exact differentiableAt_const _
  · split_ifs with hi
    · have hlt := (lt_div_iff₀ (hα i)).mp (hs.2 i hi)
      exact (Complex.differentiableAt_Gamma _ fun k hk ↦ by
        have := congrArg Complex.re hk; simp only [Complex.sub_re, Complex.one_re,
          Complex.ofReal_re, Complex.mul_re, Complex.ofReal_im, zero_mul, sub_zero,
          Complex.neg_re, Complex.natCast_re] at this
        linarith [Nat.cast_nonneg (α := ℝ) k]).comp s
        ((differentiableAt_const _).sub (differentiableAt_id.const_mul _))
    · exact differentiableAt_const _
  · split_ifs <;> [exact (Complex.differentiable_one_div_Gamma _).comp s
      ((differentiableAt_const _).sub (differentiableAt_id.const_mul _));
      exact differentiableAt_const _]
  · split_ifs <;> [exact (Complex.differentiable_one_div_Gamma _).comp s
      (differentiableAt_const _ |>.add (differentiableAt_id.const_mul _));
      exact differentiableAt_const _]

/-- Analyticity of `Complex.foxHKernelGen` on `{s : ℂ | InFoxHStrip ... s.re}`. -/
theorem analyticOnNhd_foxHKernelGen {m n p q : ℕ} {a α : Fin p → ℝ} {b β : Fin q → ℝ}
    (hα : ∀ i, 0 < α i) (hβ : ∀ j, 0 < β j) :
    AnalyticOnNhd ℂ (foxHKernelGen m n p q a α b β)
      {s : ℂ | InFoxHStrip m n p q a α b β s.re} :=
  (differentiableOn_foxHKernelGen hα hβ).analyticOnNhd (isOpen_inFoxHStrip m n p q a α b β)

private lemma prod_ite_gamma_norm_le {ι : Type*} [Fintype ι] (p : ι → Prop) [DecidablePred p]
    (g : ι → ℂ) (C D : ι → ℝ) (s : ℝ) (w : ι → ℝ) {t : ℝ} (ht : 0 < 1 + |t|)
    (hbd : ∀ k, p k → ‖g k‖ ≤ C k * (1 + |t|) ^ D k * Real.exp (s * w k * |t|)) :
    (∏ k, ‖if p k then g k else 1‖) ≤
      (∏ k, if p k then C k else 1) * (1 + |t|) ^ (∑ k, if p k then D k else 0) *
        Real.exp (s * (∑ k, if p k then w k else 0) * |t|) := by
  calc (∏ k, ‖if p k then g k else 1‖)
      ≤ ∏ k, (if p k then C k else 1) * (1 + |t|) ^ (if p k then D k else 0) *
          Real.exp ((if p k then s * w k else 0) * |t|) :=
        Finset.prod_le_prod₀ (fun _ _ ↦ norm_nonneg _) fun k _ ↦ by
          split_ifs with hk; exacts [hbd k hk, by simp]
    _ = (∏ k, if p k then C k else 1) * (∏ k, (1 + |t|) ^ (if p k then D k else 0)) *
          (∏ k, Real.exp ((if p k then s * w k else 0) * |t|)) := by
        rw [Finset.prod_mul_distrib, Finset.prod_mul_distrib]
    _ = _ := by
        rw [← Real.rpow_sum_of_pos ht, ← Real.exp_sum, ← Finset.sum_mul, Finset.mul_sum]
        congr 3; refine Finset.sum_congr rfl fun k _ ↦ ?_; split_ifs <;> ring

private lemma exists_norm_foxHKernelGen_le_exp_of_one_le_abs {m n p q : ℕ} {a α : Fin p → ℝ}
    {b β : Fin q → ℝ} (hα : ∀ i, 0 < α i) (hβ : ∀ j, 0 < β j)
    (σ₁ σ₂ θ₀ : ℝ) (hθ : θ₀ < Real.pi * foxHDeltaStar m n p q α β / 2) :
    ∃ M > 0, ∀ σ ∈ Icc σ₁ σ₂, ∀ t : ℝ, 1 ≤ |t| →
      ‖foxHKernelGen m n p q a α b β ((σ : ℂ) + (t : ℂ) * I)‖ ≤
        M * Real.exp (-θ₀ * |t|) := by
  choose Cb₁ Db₁ hCb₁ hDb₁ hbd_b₁ using
    fun j ↦ gamma_both_upper_of_pos (b j) (hβ j) σ₁ σ₂
  choose Ca₁ Da₁ hCa₁ hDa₁ hbd_a₁ using
    fun i ↦ gamma_both_upper_of_neg (1 - a i) (hα i) σ₁ σ₂
  choose Cb₂ Db₂ hCb₂ hDb₂ hbd_b₂ using
    fun j ↦ gamma_both_upper_of_neg (1 - b j) (hβ j) σ₁ σ₂
  choose Ca₂ Da₂ hCa₂ hDa₂ hbd_a₂ using
    fun i ↦ gamma_both_upper_of_pos (a i) (hα i) σ₁ σ₂
  let Ctot : ℝ := (∏ j : Fin q, if (j : ℕ) < m then Cb₁ j else 1) *
    (∏ i : Fin p, if (i : ℕ) < n then Ca₁ i else 1) *
    ((∏ j : Fin q, if m ≤ (j : ℕ) then Cb₂ j else 1) *
      (∏ i : Fin p, if n ≤ (i : ℕ) then Ca₂ i else 1))
  let Dtot : ℝ := (∑ j : Fin q, if (j : ℕ) < m then Db₁ j else 0) +
    (∑ i : Fin p, if (i : ℕ) < n then Da₁ i else 0) +
    ((∑ j : Fin q, if m ≤ (j : ℕ) then Db₂ j else 0) +
      (∑ i : Fin p, if n ≤ (i : ℕ) then Da₂ i else 0))
  have hCtot : 0 < Ctot := by
    refine mul_pos (mul_pos ?_ ?_) (mul_pos ?_ ?_) <;> refine Finset.prod_pos fun k _ ↦ ?_ <;>
      split_ifs <;> first | exact zero_lt_one | apply_assumption
  have hDtot : 0 ≤ Dtot := by
    refine add_nonneg (add_nonneg ?_ ?_) (add_nonneg ?_ ?_) <;>
      refine Finset.sum_nonneg fun k _ ↦ ?_ <;> split_ifs <;>
        first | exact le_rfl | apply_assumption
  let η : ℝ := Real.pi * foxHDeltaStar m n p q α β / 2 - θ₀
  have hη : 0 < η := sub_pos.mpr hθ
  refine ⟨Ctot * Real.exp (η + (Dtot + 1) * |Real.log (η / (Dtot + 1))|),
    by positivity, fun σ hσ t ht1 ↦ ?_⟩
  have ht_pos : 0 < 1 + |t| := by positivity
  let w : ℂ := (σ : ℂ) + (t : ℂ) * I
  have hrew : ‖foxHKernelGen m n p q a α b β w‖ =
      ((∏ j : Fin q,
          ‖if (j : ℕ) < m then Complex.Gamma ((b j : ℂ) + (β j : ℂ) * w) else 1‖) *
        (∏ i : Fin p, ‖if (i : ℕ) < n then
          Complex.Gamma (1 - (a i : ℂ) - (α i : ℂ) * w) else 1‖)) *
      ((∏ j : Fin q, ‖if m ≤ (j : ℕ) then
          (Complex.Gamma (1 - (b j : ℂ) - (β j : ℂ) * w))⁻¹ else 1‖) *
        (∏ i : Fin p, ‖if n ≤ (i : ℕ) then
          (Complex.Gamma ((a i : ℂ) + (α i : ℂ) * w))⁻¹ else 1‖)) := by
    rw [foxHKernelGen_apply, div_eq_mul_inv, mul_inv, norm_mul, norm_mul, norm_mul,
      ← Finset.prod_inv_distrib, ← Finset.prod_inv_distrib,
      Complex.norm_prod, Complex.norm_prod, Complex.norm_prod, Complex.norm_prod]
    congr 1; congr 1 <;>
      refine Finset.prod_congr rfl fun k _ ↦ congrArg norm (by split_ifs <;> simp)
  have hp1 := prod_ite_gamma_norm_le (fun j : Fin q ↦ (j : ℕ) < m)
    (fun j ↦ Complex.Gamma ((b j : ℂ) + (β j : ℂ) * w))
    Cb₁ Db₁ (-(Real.pi / 2)) β ht_pos (fun j _ ↦ (hbd_b₁ j σ hσ t ht1).1)
  have hp2 := prod_ite_gamma_norm_le (fun i : Fin p ↦ (i : ℕ) < n)
    (fun i ↦ Complex.Gamma (1 - (a i : ℂ) - (α i : ℂ) * w))
    Ca₁ Da₁ (-(Real.pi / 2)) α ht_pos fun i _ ↦ by
      simpa [Complex.ofReal_sub, Complex.ofReal_one] using (hbd_a₁ i σ hσ t ht1).1
  have hp3 := prod_ite_gamma_norm_le (fun j : Fin q ↦ m ≤ (j : ℕ))
    (fun j ↦ (Complex.Gamma (1 - (b j : ℂ) - (β j : ℂ) * w))⁻¹)
    Cb₂ Db₂ (Real.pi / 2) β ht_pos fun j _ ↦ by
      simpa [Complex.ofReal_sub, Complex.ofReal_one] using (hbd_b₂ j σ hσ t ht1).2
  have hp4 := prod_ite_gamma_norm_le (fun i : Fin p ↦ n ≤ (i : ℕ))
    (fun i ↦ (Complex.Gamma ((a i : ℂ) + (α i : ℂ) * w))⁻¹)
    Ca₂ Da₂ (Real.pi / 2) α ht_pos (fun i _ ↦ (hbd_a₂ i σ hσ t ht1).2)
  have hsum_q : (∑ j : Fin q, if (j : ℕ) < m then β j else 0) -
      (∑ j : Fin q, if m ≤ (j : ℕ) then β j else 0) =
      ∑ j : Fin q, if (j : ℕ) < m then β j else -β j :=
    (Finset.sum_sub_distrib _ _).symm.trans <| Finset.sum_congr rfl fun j _ ↦ by
      by_cases hj : (j : ℕ) < m <;> simp [hj, not_le]
  have hsum_p : (∑ i : Fin p, if (i : ℕ) < n then α i else 0) -
      (∑ i : Fin p, if n ≤ (i : ℕ) then α i else 0) =
      ∑ i : Fin p, if (i : ℕ) < n then α i else -α i :=
    (Finset.sum_sub_distrib _ _).symm.trans <| Finset.sum_congr rfl fun i _ ↦ by
      by_cases hi : (i : ℕ) < n <;> simp [hi, not_le]
  have hcomb : ‖foxHKernelGen m n p q a α b β w‖ ≤
      Ctot * (1 + |t|) ^ Dtot * Real.exp (-(Real.pi / 2) * foxHDeltaStar m n p q α β * |t|) := by
    rw [hrew]
    have hnn₁ : 0 ≤ (∏ j : Fin q, if (j : ℕ) < m then Cb₁ j else 1) *
        (1 + |t|) ^ (∑ j : Fin q, if (j : ℕ) < m then Db₁ j else 0) *
        Real.exp (-(Real.pi / 2) * (∑ j : Fin q, if (j : ℕ) < m then β j else 0) * |t|) :=
      mul_nonneg (mul_nonneg (Finset.prod_nonneg fun j _ ↦ by
        split_ifs <;> [exact (hCb₁ j).le; exact zero_le_one]) (by positivity)) (Real.exp_pos _).le
    have hnn₂ : 0 ≤ (∏ j : Fin q, if m ≤ (j : ℕ) then Cb₂ j else 1) *
        (1 + |t|) ^ (∑ j : Fin q, if m ≤ (j : ℕ) then Db₂ j else 0) *
        Real.exp ((Real.pi / 2) * (∑ j : Fin q, if m ≤ (j : ℕ) then β j else 0) * |t|) :=
      mul_nonneg (mul_nonneg (Finset.prod_nonneg fun j _ ↦ by
        split_ifs <;> [exact (hCb₂ j).le; exact zero_le_one]) (by positivity)) (Real.exp_pos _).le
    refine (mul_le_mul (mul_le_mul hp1 hp2 (by positivity) hnn₁)
      (mul_le_mul hp3 hp4 (by positivity) hnn₂) (by positivity)
      (mul_nonneg hnn₁ (mul_nonneg (mul_nonneg (Finset.prod_nonneg fun i _ ↦ by
        split_ifs <;> [exact (hCa₁ i).le; exact zero_le_one]) (by positivity))
        (Real.exp_pos _).le))).trans_eq ?_
    have hrpow : (1 + |t|) ^ (∑ j : Fin q, if (j : ℕ) < m then Db₁ j else 0) *
        (1 + |t|) ^ (∑ i : Fin p, if (i : ℕ) < n then Da₁ i else 0) *
        ((1 + |t|) ^ (∑ j : Fin q, if m ≤ (j : ℕ) then Db₂ j else 0) *
          (1 + |t|) ^ (∑ i : Fin p, if n ≤ (i : ℕ) then Da₂ i else 0)) =
        (1 + |t|) ^ Dtot := by
      rw [← Real.rpow_add ht_pos, ← Real.rpow_add ht_pos, ← Real.rpow_add ht_pos]
    have hexp :
        Real.exp (-(Real.pi / 2) * (∑ j : Fin q, if (j : ℕ) < m then β j else 0) * |t|) *
        Real.exp (-(Real.pi / 2) * (∑ i : Fin p, if (i : ℕ) < n then α i else 0) * |t|) *
        (Real.exp ((Real.pi / 2) * (∑ j : Fin q, if m ≤ (j : ℕ) then β j else 0) * |t|) *
        Real.exp ((Real.pi / 2) * (∑ i : Fin p, if n ≤ (i : ℕ) then α i else 0) * |t|)) =
        Real.exp (-(Real.pi / 2) * foxHDeltaStar m n p q α β * |t|) := by
      rw [← Real.exp_add, ← Real.exp_add, ← Real.exp_add]
      congr 1; rw [foxHDeltaStar, ← hsum_q, ← hsum_p]; ring
    rw [← hrpow, ← hexp]; dsimp [Ctot]; ring
  have hD_log := mul_log_le_mul_self_add' hDtot hη (by linarith [abs_nonneg t] : 1 ≤ 1 + |t|)
  have hexp_abs :
      (1 + |t|) ^ Dtot * Real.exp (-(Real.pi / 2) * foxHDeltaStar m n p q α β * |t|) ≤
      Real.exp (η + (Dtot + 1) * |Real.log (η / (Dtot + 1))|) * Real.exp (-θ₀ * |t|) := by
    rw [Real.rpow_def_of_pos ht_pos, ← Real.exp_add, ← Real.exp_add]
    refine Real.exp_le_exp.mpr ?_; dsimp [η] at hD_log ⊢; nlinarith
  change ‖foxHKernelGen m n p q a α b β w‖ ≤ _
  exact hcomb.trans <| (mul_assoc Ctot _ _).symm ▸
    ((mul_le_mul_of_nonneg_left hexp_abs hCtot.le).trans_eq (by ring))

/-- Uniform vertical exponential decay of `Complex.foxHKernelGen` on any compact sub-interval
`[c₁, c₂]` inside `InFoxHStrip`: for every `θ₀ < π * foxHDeltaStar / 2`, there exists
`M > 0` such that `‖foxHKernelGen ... (c + t * I)‖ ≤ M * Real.exp (-θ₀ * |t|)` for all
`c ∈ [c₁, c₂]` and all `t : ℝ`. -/
theorem exists_norm_foxHKernelGen_le_exp {m n p q : ℕ} {a α : Fin p → ℝ}
    {b β : Fin q → ℝ} (hvalid : FoxHValid m n p q a α b β) {c₁ c₂ : ℝ}
    (hc₁ : InFoxHStrip m n p q a α b β c₁) (hc₂ : InFoxHStrip m n p q a α b β c₂)
    {θ₀ : ℝ} (hθ : θ₀ < Real.pi * foxHDeltaStar m n p q α β / 2) :
    ∃ M > 0, ∀ c ∈ Icc c₁ c₂, ∀ t : ℝ,
      ‖foxHKernelGen m n p q a α b β ((c : ℂ) + (t : ℂ) * I)‖ ≤
        M * Real.exp (-θ₀ * |t|) := by
  have hα := hvalid.2.2.1; have hβ := hvalid.2.2.2.1
  obtain ⟨M₁, hM₁, hbd⟩ :=
    exists_norm_foxHKernelGen_le_exp_of_one_le_abs hα hβ c₁ c₂ θ₀ hθ
  have hcont : ContinuousOn
      (fun r : ℝ × ℝ ↦ foxHKernelGen m n p q a α b β ((r.1 : ℂ) + (r.2 : ℂ) * I))
      (Icc c₁ c₂ ×ˢ Icc (-1) 1) :=
    (differentiableOn_foxHKernelGen hα hβ).continuousOn.comp
      (by fun_prop : Continuous fun r : ℝ × ℝ ↦ (r.1 : ℂ) + (r.2 : ℂ) * I).continuousOn
      fun ⟨_, _⟩ ⟨hσ, _⟩ ↦ by simpa using inFoxHStrip_of_mem_Icc hc₁ hc₂ hσ
  obtain ⟨M₂, hM₂⟩ := (isCompact_Icc.prod isCompact_Icc).exists_bound_of_continuousOn hcont
  let M : ℝ := max M₁ (max M₂ 1 * Real.exp |θ₀|)
  refine ⟨M, lt_max_of_lt_left hM₁, fun c hc t ↦ ?_⟩
  rcases le_or_gt 1 |t| with ht | ht
  · exact (hbd c hc t ht).trans (mul_le_mul_of_nonneg_right (le_max_left _ _) (Real.exp_pos _).le)
  · have hθt : 0 ≤ |θ₀| + -θ₀ * |t| := by
      have h1 : θ₀ * |t| ≤ |θ₀| * |t| :=
        mul_le_mul_of_nonneg_right (le_abs_self θ₀) (abs_nonneg t)
      linarith [mul_le_mul_of_nonneg_left ht.le (abs_nonneg θ₀)]
    have hexp_le : 1 ≤ Real.exp |θ₀| * Real.exp (-θ₀ * |t|) := by
      rw [← Real.exp_add, ← Real.exp_zero]; exact Real.exp_le_exp.mpr hθt
    calc ‖foxHKernelGen m n p q a α b β ((c : ℂ) + (t : ℂ) * I)‖
        ≤ max M₂ 1 := (hM₂ (c, t) ⟨hc, abs_le.mp ht.le⟩).trans (le_max_left _ _)
      _ ≤ (max M₂ 1 * Real.exp |θ₀|) * Real.exp (-θ₀ * |t|) :=
          (le_mul_of_one_le_right (by positivity) hexp_le).trans_eq (by ring)
      _ ≤ M * Real.exp (-θ₀ * |t|) :=
          mul_le_mul_of_nonneg_right (le_max_right _ _) (Real.exp_pos _).le

private lemma integrable_exp_neg_mul_abs_gen {η : ℝ} (hη : 0 < η) :
    Integrable (fun t : ℝ ↦ Real.exp (-η * |t|)) volume := by
  have h1 : IntegrableOn (fun t : ℝ ↦ Real.exp (-η * |t|)) (Ioi 0) :=
    (integrableOn_exp_mul_Ioi (a := -η) (neg_lt_zero.mpr hη) 0).congr_fun
      (fun t ht ↦ by simp only [abs_of_pos ht]) measurableSet_Ioi
  have h2 : IntegrableOn (fun t : ℝ ↦ Real.exp (-η * |t|)) (Iic 0) :=
    (integrableOn_exp_mul_Iic (a := η) hη 0).congr_fun
      (fun t ht ↦ by rw [abs_of_nonpos ht, mul_neg, neg_mul, neg_neg]) measurableSet_Iic
  exact integrableOn_univ.mp (Iic_union_Ioi (a := (0 : ℝ)) ▸ h2.union h1)

/-- Vertical integrability of `Complex.foxHKernelGen` along every abscissa `c` inside
`InFoxHStrip` when `FoxHValid` holds. -/
theorem verticalIntegrable_foxHKernelGen {m n p q : ℕ} {a α : Fin p → ℝ}
    {b β : Fin q → ℝ} (hvalid : FoxHValid m n p q a α b β) {c : ℝ}
    (hc : InFoxHStrip m n p q a α b β c) :
    Complex.VerticalIntegrable (foxHKernelGen m n p q a α b β) c := by
  have hΔ : 0 < foxHDeltaStar m n p q α β := hvalid.2.2.2.2.1
  let η : ℝ := Real.pi * foxHDeltaStar m n p q α β / 4
  have hη : 0 < η := div_pos (mul_pos Real.pi_pos hΔ) (by norm_num)
  obtain ⟨M, _, hbd⟩ := exists_norm_foxHKernelGen_le_exp hvalid hc hc (θ₀ := η)
    (by dsimp [η]; linarith [mul_pos Real.pi_pos hΔ])
  have hmeas : AEStronglyMeasurable
      (fun t : ℝ ↦ foxHKernelGen m n p q a α b β ((c : ℂ) + (t : ℂ) * I)) volume :=
    ((differentiableOn_foxHKernelGen hvalid.2.2.1 hvalid.2.2.2.1).continuousOn.comp_continuous
      (by fun_prop) fun t ↦ by simpa using hc).aestronglyMeasurable
  exact ((integrable_exp_neg_mul_abs_gen hη).const_mul M).mono' hmeas
    (.of_forall fun t ↦ hbd c ⟨le_rfl, le_rfl⟩ t)

private lemma exists_inFoxHStrip_Ioo_of_mem {m n p q : ℕ} {a α : Fin p → ℝ}
    {b β : Fin q → ℝ} {c₁ c₂ : ℝ} (hc₁ : InFoxHStrip m n p q a α b β c₁)
    (hc₂ : InFoxHStrip m n p q a α b β c₂) :
    ∃ a₀ b₀ : ℝ, a₀ < min c₁ c₂ ∧ max c₁ c₂ < b₀ ∧
      ∀ σ ∈ Ioo a₀ b₀, InFoxHStrip m n p q a α b β σ := by
  let L : Finset (Fin q) := Finset.univ.filter fun j ↦ (j : ℕ) < m
  let R : Finset (Fin p) := Finset.univ.filter fun i ↦ (i : ℕ) < n
  have hmin : InFoxHStrip m n p q a α b β (min c₁ c₂) :=
    by rcases min_cases c₁ c₂ with ⟨h, _⟩ | ⟨h, _⟩ <;> rwa [h]
  have hmax : InFoxHStrip m n p q a α b β (max c₁ c₂) :=
    by rcases max_cases c₁ c₂ with ⟨h, _⟩ | ⟨h, _⟩ <;> rwa [h]
  obtain ⟨a₀, ha₀_lt, ha₀_bd⟩ : ∃ a₀ : ℝ,
      a₀ < min c₁ c₂ ∧ ∀ j : Fin q, (j : ℕ) < m → -b j / β j < a₀ := by
    by_cases hL : L.Nonempty
    · obtain ⟨j₀, hj₀, hj₀_eq⟩ :=
        Finset.mem_image.mp (Finset.max'_mem _ (hL.image fun j ↦ -b j / β j))
      have hmax_lt := hmin.1 j₀ (Finset.mem_filter.mp hj₀).2; rw [hj₀_eq] at hmax_lt
      refine ⟨((L.image fun j ↦ -b j / β j).max' (hL.image _) + min c₁ c₂) / 2,
        by linarith, fun j hj ↦ ?_⟩
      linarith [Finset.le_max' (L.image fun j ↦ -b j / β j) (-b j / β j)
        (Finset.mem_image.mpr ⟨j, Finset.mem_filter.mpr ⟨Finset.mem_univ j, hj⟩, rfl⟩)]
    · exact ⟨min c₁ c₂ - 1, by linarith, fun j hj ↦ (hL ⟨j, by simp [L, hj]⟩).elim⟩
  obtain ⟨b₀, hb₀_lt, hb₀_bd⟩ : ∃ b₀ : ℝ,
      max c₁ c₂ < b₀ ∧ ∀ i : Fin p, (i : ℕ) < n → b₀ < (1 - a i) / α i := by
    by_cases hR : R.Nonempty
    · obtain ⟨i₀, hi₀, hi₀_eq⟩ :=
        Finset.mem_image.mp (Finset.min'_mem _ (hR.image fun i ↦ (1 - a i) / α i))
      have hmin_lt := hmax.2 i₀ (Finset.mem_filter.mp hi₀).2; rw [hi₀_eq] at hmin_lt
      refine ⟨(max c₁ c₂ + (R.image fun i ↦ (1 - a i) / α i).min' (hR.image _)) / 2,
        by linarith, fun i hi ↦ ?_⟩
      linarith [Finset.min'_le (R.image fun i ↦ (1 - a i) / α i) ((1 - a i) / α i)
        (Finset.mem_image.mpr ⟨i, Finset.mem_filter.mpr ⟨Finset.mem_univ i, hi⟩, rfl⟩)]
    · exact ⟨max c₁ c₂ + 1, by linarith, fun i hi ↦ (hR ⟨i, by simp [R, hi]⟩).elim⟩
  exact ⟨a₀, b₀, ha₀_lt, hb₀_lt, fun _ hσ ↦
    ⟨fun j hj ↦ (ha₀_bd j hj).trans hσ.1, fun i hi ↦ hσ.2.trans (hb₀_bd i hi)⟩⟩

private lemma exists_foxHKernelGen_tail_bound {m n p q : ℕ} {a α : Fin p → ℝ}
    {b β : Fin q → ℝ} (hvalid : FoxHValid m n p q a α b β) {σ₁ σ₂ : ℝ}
    (h₁ : InFoxHStrip m n p q a α b β σ₁) (h₂ : InFoxHStrip m n p q a α b β σ₂)
    {ε : ℝ} (hε : 0 < ε) :
    ∃ T₀ : ℝ, ∀ t : ℝ, T₀ ≤ |t| → ∀ σ ∈ Icc σ₁ σ₂,
      ‖foxHKernelGen m n p q a α b β ((σ : ℂ) + (t : ℂ) * I)‖ ≤ ε := by
  have hΔ : 0 < foxHDeltaStar m n p q α β := hvalid.2.2.2.2.1
  let η : ℝ := Real.pi * foxHDeltaStar m n p q α β / 4
  have hη : 0 < η := by positivity [Real.pi_pos]
  obtain ⟨M, _, hbd⟩ := exists_norm_foxHKernelGen_le_exp hvalid h₁ h₂ (θ₀ := η)
    (by dsimp [η]; linarith [mul_pos Real.pi_pos hΔ])
  obtain ⟨T₀, hT₀⟩ := (Metric.tendsto_atTop.mp (by
    simpa using (Real.tendsto_exp_atBot.comp
      (tendsto_id.const_mul_atTop_of_neg (neg_lt_zero.mpr hη))).const_mul M)) ε hε
  refine ⟨max T₀ 0, fun t ht σ hσ ↦ ?_⟩
  have hdist := hT₀ |t| ((le_max_left T₀ 0).trans ht)
  rw [dist_zero_right, Real.norm_of_nonneg (by positivity), ← neg_mul] at hdist
  exact (hbd σ hσ t).trans hdist.le

end Complex

namespace Real

/-- Abscissa invariance of `Real.sectorialFoxH`: for admissible parameters, every abscissa `c`
inside `InFoxHStrip`, and `x > 0`,
`(Real.sectorialFoxH ... x : ℂ) = mellinInv c (Complex.foxHKernelGen ...) x`. -/
theorem sectorialFoxH_eq_mellinInv {m n p q : ℕ} {a α : Fin p → ℝ} {b β : Fin q → ℝ}
    (hvalid : Complex.FoxHValid m n p q a α b β) {c x : ℝ}
    (hc : Complex.InFoxHStrip m n p q a α b β c) (hx : 0 < x) :
    (sectorialFoxH m n p q a α b β x : ℂ) =
      mellinInv c (Complex.foxHKernelGen m n p q a α b β) x := by
  let c₀ : ℝ := Complex.foxHAbscissa m n p q a α b β
  have hc₀ := Complex.foxHAbscissa_mem_inFoxHStrip hvalid.2.2.2.2.2
  obtain ⟨a₀, b₀, ha₀, hb₀, hIoo⟩ := Complex.exists_inFoxHStrip_Ioo_of_mem hc₀ hc
  have hstrip : mellinInv c₀ (Complex.foxHKernelGen m n p q a α b β) x =
      mellinInv c (Complex.foxHKernelGen m n p q a α b β) x :=
    MeasureTheory.mellinInv_eq_of_differentiableOn_strip (a := a₀) (b := b₀)
      ⟨ha₀.trans_le (min_le_left c₀ c), (le_max_left c₀ c).trans_lt hb₀⟩
      ⟨ha₀.trans_le (min_le_right c₀ c), (le_max_right c₀ c).trans_lt hb₀⟩ hx
      ((Complex.differentiableOn_foxHKernelGen hvalid.2.2.1 hvalid.2.2.2.1).mono fun s hs ↦
        hIoo s.re hs)
      (Complex.verticalIntegrable_foxHKernelGen hvalid hc₀)
      (Complex.verticalIntegrable_foxHKernelGen hvalid hc) fun ε hε ↦
      Complex.exists_foxHKernelGen_tail_bound hvalid
        (hIoo _ ⟨ha₀, (min_le_max : min c₀ c ≤ max c₀ c).trans_lt hb₀⟩)
        (hIoo _ ⟨ha₀.trans_le min_le_max, hb₀⟩) hε
  rw [sectorialFoxH_of_valid hvalid hx,
    Complex.ofReal_re_mellinInv_foxHKernelGen _ _ _ _ _ _ _ _ _ hx, hstrip]

/-- Power-law upper bound for `Real.sectorialFoxH` across `(0, ∞)`: for every abscissa `c` inside
`InFoxHStrip`, there exists `M > 0` such that `|Real.sectorialFoxH ... x| ≤ M * x ^ (-c)` for all
`x > 0`. -/
theorem norm_sectorialFoxH_le_rpow {m n p q : ℕ} {a α : Fin p → ℝ} {b β : Fin q → ℝ}
    (hvalid : Complex.FoxHValid m n p q a α b β) {c : ℝ}
    (hc : Complex.InFoxHStrip m n p q a α b β c) :
    ∃ M > 0, ∀ x : ℝ, 0 < x → |sectorialFoxH m n p q a α b β x| ≤ M * x ^ (-c) := by
  let J : ℝ :=
    ∫ t : ℝ, ‖Complex.foxHKernelGen m n p q a α b β ((c : ℂ) + (t : ℂ) * Complex.I)‖
  let M : ℝ := max ((2 * Real.pi)⁻¹ * J) 1
  refine ⟨M, lt_max_of_lt_right zero_lt_one, fun x hx ↦ ?_⟩
  have hnorm : |sectorialFoxH m n p q a α b β x| =
      ‖mellinInv c (Complex.foxHKernelGen m n p q a α b β) x‖ := by
    rw [← sectorialFoxH_eq_mellinInv hvalid hc hx, Complex.norm_real, Real.norm_eq_abs]
  rw [hnorm]
  exact (MeasureTheory.norm_mellinInv_le c _ hx).trans <| (mul_le_mul_of_nonneg_right
    (le_max_left _ _) (Real.rpow_pos_of_pos hx _).le).trans_eq' (by ring)

end Real

namespace Complex

/-- Sectorial complex analyticity of `Complex.sectorialFoxH` on
`{z : ℂ | z ∈ Complex.slitPlane ∧ |z.arg| < θ₀}` for every
`θ₀ < π * foxHDeltaStar / 2` when `FoxHValid` holds. -/
theorem analyticOnNhd_sectorialFoxH_sector {m n p q : ℕ} {a α : Fin p → ℝ}
    {b β : Fin q → ℝ} (hvalid : FoxHValid m n p q a α b β) {θ₀ : ℝ}
    (hθ : θ₀ < Real.pi * foxHDeltaStar m n p q α β / 2) :
    AnalyticOnNhd ℂ (sectorialFoxH m n p q a α b β)
      {z : ℂ | z ∈ Complex.slitPlane ∧ |z.arg| < θ₀} := by
  let c₀ : ℝ := foxHAbscissa m n p q a α b β
  have hc₀ : InFoxHStrip m n p q a α b β c₀ := foxHAbscissa_mem_inFoxHStrip hvalid.2.2.2.2.2
  obtain ⟨M, _, hbd⟩ := exists_norm_foxHKernelGen_le_exp hvalid hc₀ hc₀ hθ
  have hmeas : AEStronglyMeasurable
      (fun t : ℝ ↦ foxHKernelGen m n p q a α b β ((c₀ : ℂ) + (t : ℂ) * I)) volume :=
    ((differentiableOn_foxHKernelGen hvalid.2.2.1 hvalid.2.2.2.1).continuousOn.comp_continuous
      (by fun_prop) fun t ↦ by simpa using hc₀).aestronglyMeasurable
  have ha := MeasureTheory.analyticOnNhd_holomorphicMellinInv_of_exp_decay hmeas
    fun t ↦ hbd c₀ ⟨le_rfl, le_rfl⟩ t
  exact fun z hz ↦ (ha z hz).congr
    (Filter.Eventually.of_forall fun w ↦ (sectorialFoxH_of_valid hvalid w).symm)

/-- Maximal principal-branch sectorial analyticity of `Complex.sectorialFoxH` on
`{z : ℂ | z ∈ Complex.slitPlane ∧ |z.arg| < π * foxHDeltaStar / 2}`. -/
theorem analyticOnNhd_sectorialFoxH_slitPlane {m n p q : ℕ} {a α : Fin p → ℝ}
    {b β : Fin q → ℝ} (hvalid : FoxHValid m n p q a α b β) :
    AnalyticOnNhd ℂ (sectorialFoxH m n p q a α b β)
      {z : ℂ | z ∈ Complex.slitPlane ∧
        |z.arg| < Real.pi * foxHDeltaStar m n p q α β / 2} := by
  intro z ⟨hz_slit, harg⟩
  obtain ⟨θ₀, hθ₁, hθ₂⟩ := exists_between harg
  exact analyticOnNhd_sectorialFoxH_sector hvalid hθ₂ z ⟨hz_slit, hθ₁⟩

/-- Sectorial complex analyticity of `Complex.sectorialFoxH` on the punctured sector
`{z : ℂ | z ≠ 0 ∧ |z.arg| < min (π * foxHDeltaStar / 2) π}`. -/
theorem analyticOnNhd_sectorialFoxH {m n p q : ℕ} {a α : Fin p → ℝ} {b β : Fin q → ℝ}
    (hvalid : FoxHValid m n p q a α b β) :
    AnalyticOnNhd ℂ (sectorialFoxH m n p q a α b β)
      {z : ℂ | z ≠ 0 ∧
        |z.arg| < min (Real.pi * foxHDeltaStar m n p q α β / 2) Real.pi} := by
  intro z ⟨hz0, harg⟩
  have hpi : |z.arg| < Real.pi := harg.trans_le (min_le_right _ _)
  exact analyticOnNhd_sectorialFoxH_slitPlane hvalid z
    ⟨Complex.mem_slitPlane_iff_arg.mpr ⟨((le_abs_self z.arg).trans_lt hpi).ne, hz0⟩,
      harg.trans_le (min_le_left _ _)⟩

private lemma isPreconnected_sector_slitPlane {θ₀ : ℝ} :
    IsPreconnected {z : ℂ | z ∈ Complex.slitPlane ∧ |z.arg| < θ₀} := by
  let φ₀ : ℝ := min θ₀ Real.pi
  have hφ_le : φ₀ ≤ Real.pi := min_le_right _ _
  let S : Set ℂ := {τ : ℂ | -φ₀ < τ.im ∧ τ.im < φ₀}
  have hS_conv : Convex ℝ S := fun u hu v hv a b ha hb hab ↦ by
    simp only [S, Set.mem_ofPred_eq, real_smul, Complex.add_im, Complex.mul_im,
      Complex.ofReal_re, Complex.ofReal_im, zero_mul, add_zero]
    rcases eq_or_lt_of_le ha with rfl | ha_pos
    · have hb1 : b = 1 := by linarith
      subst hb1; exact ⟨by linarith [hv.1], by linarith [hv.2]⟩
    · have hφ : a * φ₀ + b * φ₀ = φ₀ := by rw [← add_mul, hab, one_mul]
      exact ⟨by linarith [mul_lt_mul_of_pos_left hu.1 ha_pos,
          mul_le_mul_of_nonneg_left hv.1.le hb],
        by linarith [mul_lt_mul_of_pos_left hu.2 ha_pos, mul_le_mul_of_nonneg_left hv.2.le hb]⟩
  have himg : Complex.exp '' S = {z : ℂ | z ∈ Complex.slitPlane ∧ |z.arg| < θ₀} := by
    ext z; constructor
    · rintro ⟨τ, hτ, rfl⟩
      have harg : (Complex.exp τ).arg = τ.im := by
        rw [Complex.arg_exp]
        exact (toIocMod_eq_self (hp := Real.two_pi_pos)).mpr (by simpa [sub_neg_eq_add, two_mul]
          using ⟨by linarith [hτ.1, hφ_le], by linarith [hτ.2, hφ_le]⟩)
      exact ⟨Complex.mem_slitPlane_iff_arg.mpr ⟨by rw [harg]; linarith [hτ.2, hφ_le],
          Complex.exp_ne_zero τ⟩,
        by rw [harg]; exact (abs_lt.mpr hτ).trans_le (min_le_left _ _)⟩
    · rintro ⟨hz, harg⟩
      have hpi : |z.arg| < Real.pi := abs_lt.mpr ⟨Complex.neg_pi_lt_arg z,
        (Complex.arg_le_pi z).lt_of_ne (Complex.mem_slitPlane_iff_arg.mp hz).1⟩
      refine ⟨Complex.log z, ?_, Complex.exp_log (Complex.slitPlane_ne_zero hz)⟩
      simp only [S, Set.mem_ofPred_eq, Complex.log_im]; exact abs_lt.mp (lt_min harg hpi)
  rw [← himg]
  exact hS_conv.isPreconnected.image Complex.exp Complex.continuous_exp.continuousOn

/-- Complex abscissa invariance of `Complex.sectorialFoxH`: for admissible parameters, every
abscissa `c` inside `InFoxHStrip`, and `z` in `{z ∈ slitPlane | |z.arg| < π * Δ* / 2}`,
`Complex.sectorialFoxH ... z = holomorphicMellinInv c (Complex.foxHKernelGen ...) z`. -/
theorem sectorialFoxH_eq_holomorphicMellinInv {m n p q : ℕ} {a α : Fin p → ℝ}
    {b β : Fin q → ℝ} (hvalid : FoxHValid m n p q a α b β) {c : ℝ}
    (hc : InFoxHStrip m n p q a α b β c) {z : ℂ} (hz : z ∈ Complex.slitPlane)
    (harg : |z.arg| < Real.pi * foxHDeltaStar m n p q α β / 2) :
    sectorialFoxH m n p q a α b β z =
      MeasureTheory.holomorphicMellinInv c (foxHKernelGen m n p q a α b β) z := by
  let θ₀ : ℝ := (|z.arg| + Real.pi * foxHDeltaStar m n p q α β / 2) / 2
  have hθ₀_pos : 0 < θ₀ := by
    have := hvalid.2.2.2.2.1; dsimp [θ₀]; linarith [abs_nonneg z.arg, Real.pi_pos]
  have hθ₀_lt : θ₀ < Real.pi * foxHDeltaStar m n p q α β / 2 := by dsimp [θ₀]; linarith
  have hf := analyticOnNhd_sectorialFoxH_sector hvalid hθ₀_lt
  obtain ⟨M, _, hbd⟩ := exists_norm_foxHKernelGen_le_exp hvalid hc hc hθ₀_lt
  have hmeas : AEStronglyMeasurable
      (fun t : ℝ ↦ foxHKernelGen m n p q a α b β ((c : ℂ) + (t : ℂ) * I)) volume :=
    ((differentiableOn_foxHKernelGen hvalid.2.2.1 hvalid.2.2.2.1).continuousOn.comp_continuous
      (by fun_prop) fun t ↦ by simpa using hc).aestronglyMeasurable
  have hg := MeasureTheory.analyticOnNhd_holomorphicMellinInv_of_exp_decay hmeas
    fun t ↦ hbd c ⟨le_rfl, le_rfl⟩ t
  have hcl : (1 : ℂ) ∈ closure
      ({w : ℂ | sectorialFoxH m n p q a α b β w =
        MeasureTheory.holomorphicMellinInv c (foxHKernelGen m n p q a α b β) w} \ {1}) := by
    rw [Metric.mem_closure_iff]; intro ε hε
    let δ : ℝ := min (ε / 2) (1 / 2)
    have hδ : 0 < δ := lt_min (half_pos hε) one_half_pos
    refine ⟨((1 + δ : ℝ) : ℂ), ⟨?_, by simp [hδ.ne']⟩, ?_⟩
    · change sectorialFoxH m n p q a α b β ((1 + δ : ℝ) : ℂ) = _
      rw [← ofReal_sectorialFoxH hvalid (by linarith),
        Real.sectorialFoxH_eq_mellinInv hvalid hc (by linarith),
        ← MeasureTheory.holomorphicMellinInv_ofReal_eq_mellinInv c _ (by linarith)]
    · rw [dist_eq_norm,
        show (1 : ℂ) - ((1 + δ : ℝ) : ℂ) = ((-δ : ℝ) : ℂ) by push_cast; ring,
        Complex.norm_real, Real.norm_eq_abs, abs_neg, abs_of_pos hδ]
      exact (min_le_left _ _).trans_lt (half_lt_self hε)
  exact (hf.eqOn_of_preconnected_of_mem_closure hg isPreconnected_sector_slitPlane
    ⟨by simp, by simpa using hθ₀_pos⟩ hcl) ⟨hz, by dsimp [θ₀]; linarith⟩

end Complex

namespace Real

/-- Real analyticity of `Real.sectorialFoxH` on `(0, ∞)` whenever `FoxHValid` holds. -/
theorem analyticOnNhd_sectorialFoxH {m n p q : ℕ} {a α : Fin p → ℝ} {b β : Fin q → ℝ}
    (hvalid : Complex.FoxHValid m n p q a α b β) :
    AnalyticOnNhd ℝ (sectorialFoxH m n p q a α b β) (Ioi 0) := by
  have hc : AnalyticOnNhd ℝ (fun x : ℝ ↦ (sectorialFoxH m n p q a α b β x : ℂ)) (Ioi 0) :=
    MeasureTheory.analyticOnNhd_real_of_analyticOnNhd_complex
      (Complex.analyticOnNhd_sectorialFoxH hvalid)
      (fun x hx ↦ ⟨Complex.ofReal_ne_zero.mpr hx.ne', by
        rw [Complex.arg_ofReal_of_nonneg hx.le, abs_zero]
        exact lt_min (by positivity [Real.pi_pos, hvalid.2.2.2.2.1]) Real.pi_pos⟩)
      fun x hx ↦ Complex.ofReal_sectorialFoxH hvalid hx
  exact fun x hx ↦ (Complex.reCLM.analyticAt _).comp (hc x hx)

/-- Continuity of `Real.sectorialFoxH` on `(0, ∞)` whenever `FoxHValid` holds. -/
theorem continuousOn_sectorialFoxH {m n p q : ℕ} {a α : Fin p → ℝ} {b β : Fin q → ℝ}
    (hvalid : Complex.FoxHValid m n p q a α b β) :
    ContinuousOn (sectorialFoxH m n p q a α b β) (Ioi 0) :=
  (analyticOnNhd_sectorialFoxH hvalid).continuousOn

/-- Borel measurability of `Real.sectorialFoxH` on `ℝ`. -/
@[fun_prop]
theorem measurable_sectorialFoxH (m n p q : ℕ) (a α : Fin p → ℝ) (b β : Fin q → ℝ) :
    Measurable (sectorialFoxH m n p q a α b β) := by
  by_cases hvalid : Complex.FoxHValid m n p q a α b β
  · have hpiece : sectorialFoxH m n p q a α b β =
        Set.piecewise (Ioi 0) (sectorialFoxH m n p q a α b β) 0 := by
      ext x; by_cases hx : 0 < x <;> simp [Set.piecewise, hx,
        fun h ↦ sectorialFoxH_of_nonpos m n p q a α b β (not_lt.mp h)]
    rw [hpiece]
    exact ContinuousOn.measurable_piecewise (continuousOn_sectorialFoxH hvalid)
      continuous_zero.continuousOn measurableSet_Ioi
  · exact (show sectorialFoxH m n p q a α b β = fun _ ↦ 0 from
      funext (sectorialFoxH_of_not_valid hvalid)) ▸ measurable_const

/-- Forward Mellin transform of `Real.sectorialFoxH` on the open convergence strip
`InFoxHStrip m n p q a α b β z.re`: when `FoxHValid` holds,
`HasMellin (fun x ↦ (Real.sectorialFoxH ... x : ℂ)) z (Complex.foxHKernelGen ... z)`. -/
theorem hasMellin_sectorialFoxH {m n p q : ℕ} {a α : Fin p → ℝ} {b β : Fin q → ℝ}
    (hvalid : Complex.FoxHValid m n p q a α b β) {z : ℂ}
    (hz : Complex.InFoxHStrip m n p q a α b β z.re) :
    HasMellin (fun x : ℝ ↦ (sectorialFoxH m n p q a α b β x : ℂ)) z
      (Complex.foxHKernelGen m n p q a α b β z) := by
  let c₀ : ℝ := Complex.foxHAbscissa m n p q a α b β
  have hc₀ := Complex.foxHAbscissa_mem_inFoxHStrip hvalid.2.2.2.2.2
  obtain ⟨a₀, b₀, ha₀, hb₀, hIoo⟩ := Complex.exists_inFoxHStrip_Ioo_of_mem hc₀ hz
  have hm := MeasureTheory.hasMellin_mellinInv_of_strip
    ⟨ha₀.trans_le (min_le_left c₀ z.re), (le_max_left c₀ z.re).trans_lt hb₀⟩
    (ha₀.trans_le (min_le_right c₀ z.re)) ((le_max_right c₀ z.re).trans_lt hb₀)
    ((Complex.differentiableOn_foxHKernelGen hvalid.2.2.1 hvalid.2.2.2.1).mono fun s hs ↦
      hIoo s.re hs)
    (fun σ hσ ↦ Complex.verticalIntegrable_foxHKernelGen hvalid (hIoo σ hσ))
    fun σ₁ σ₂ hσ₁ hσ₂ ε hε ↦ by
      rcases le_or_gt σ₁ σ₂ with hle | hlt
      · exact Complex.exists_foxHKernelGen_tail_bound hvalid
          (hIoo σ₁ ⟨hσ₁, hle.trans_lt hσ₂⟩)
          (hIoo σ₂ ⟨hσ₁.trans_le hle, hσ₂⟩) hε
      · exact ⟨0, fun _ _ σ hσ ↦ (hlt.not_ge (hσ.1.trans hσ.2)).elim⟩
  have hcongr : ∀ x ∈ Ioi (0 : ℝ),
      mellinInv c₀ (Complex.foxHKernelGen m n p q a α b β) x =
        (sectorialFoxH m n p q a α b β x : ℂ) := fun x hx ↦ by
    rw [Complex.ofReal_sectorialFoxH hvalid hx, Complex.sectorialFoxH_of_valid hvalid,
      MeasureTheory.holomorphicMellinInv_ofReal_eq_mellinInv _ _ hx]
  refine ⟨hm.1.congr_fun (fun x hx ↦ congr_arg _ (hcongr x hx)) measurableSet_Ioi, ?_⟩
  rw [← hm.2, mellin, mellin]
  exact setIntegral_congr_fun measurableSet_Ioi fun x hx ↦ congr_arg _ (hcongr x hx).symm

/-- Mellin transform identity $\mathcal{M}[H_{p,q}^{m,n}](z) = \Theta(z)$ on the open
convergence strip `InFoxHStrip m n p q a α b β z.re`. -/
theorem mellin_sectorialFoxH {m n p q : ℕ} {a α : Fin p → ℝ} {b β : Fin q → ℝ}
    (hvalid : Complex.FoxHValid m n p q a α b β) {z : ℂ}
    (hz : Complex.InFoxHStrip m n p q a α b β z.re) :
    mellin (fun x : ℝ ↦ (sectorialFoxH m n p q a α b β x : ℂ)) z =
      Complex.foxHKernelGen m n p q a α b β z :=
  (hasMellin_sectorialFoxH hvalid hz).2

end Real

/-! ### 4. Parameter Transformations (`dual`, `shift`, `scale`) -/

namespace Complex

/-- Invariance of `Complex.foxHDeltaStar` under parameter dualization. -/
theorem foxHDeltaStar_dual (m n p q : ℕ) (α : Fin p → ℝ) (β : Fin q → ℝ) :
    foxHDeltaStar n m q p β α = foxHDeltaStar m n p q α β := by simp only [foxHDeltaStar]; ring

/-- Dual vertical strip characterization: `-σ` lies in the dual convergence strip iff `σ` lies
in `InFoxHStrip m n p q a α b β`. -/
theorem inFoxHStrip_dual_iff (m n p q : ℕ) (a α : Fin p → ℝ) (b β : Fin q → ℝ)
    (σ : ℝ) :
    InFoxHStrip n m q p (fun j ↦ 1 - b j) β (fun i ↦ 1 - a i) α (-σ) ↔
      InFoxHStrip m n p q a α b β σ := by
  simp only [InFoxHStrip, sub_sub_cancel, neg_div, neg_lt_neg_iff, and_comm]
  exact ⟨fun ⟨h₁, h₂⟩ ↦
      ⟨fun j hj ↦ by linarith [h₁ j hj], fun i hi ↦ by linarith [h₂ i hi]⟩,
    fun ⟨h₁, h₂⟩ ↦
      ⟨fun j hj ↦ by linarith [h₁ j hj], fun i hi ↦ by linarith [h₂ i hi]⟩⟩

/-- Straight-line pole separation is preserved under parameter dualization. -/
theorem separatesFoxHPoles_dual_iff (m n p q : ℕ) (a α : Fin p → ℝ) (b β : Fin q → ℝ) :
    SeparatesFoxHPoles n m q p (fun j ↦ 1 - b j) β (fun i ↦ 1 - a i) α ↔
      SeparatesFoxHPoles m n p q a α b β := by
  simp only [SeparatesFoxHPoles, sub_sub_cancel, neg_div]
  exact ⟨fun h j hj i hi ↦ by linarith [h i hi j hj],
    fun h i hi j hj ↦ by linarith [h j hj i hi]⟩

/-- Admissibility `Complex.FoxHValid` is preserved under parameter dualization. -/
theorem foxHValid_dual_iff (m n p q : ℕ) (a α : Fin p → ℝ) (b β : Fin q → ℝ) :
    FoxHValid n m q p (fun j ↦ 1 - b j) β (fun i ↦ 1 - a i) α ↔
      FoxHValid m n p q a α b β := by
  simp only [FoxHValid, foxHDeltaStar_dual, separatesFoxHPoles_dual_iff]; tauto

private lemma image_max'_eq_neg_min' {ι : Type*} (S : Finset ι) (hS : S.Nonempty)
    (f g : ι → ℝ) (hfg : ∀ x, f x = -g x) :
    (S.image f).max' (hS.image _) = -((S.image g).min' (hS.image _)) := by
  refine le_antisymm (Finset.max'_le _ _ _ fun y hy ↦ ?_)
    (neg_le.mp (Finset.le_min' _ _ _ fun y hy ↦ ?_)) <;>
    rcases Finset.mem_image.mp hy with ⟨x, hx, rfl⟩
  · rw [hfg x]; exact neg_le_neg (Finset.min'_le _ _ (Finset.mem_image_of_mem _ hx))
  · exact (neg_le_neg (Finset.le_max' _ _ (Finset.mem_image_of_mem _ hx))).trans_eq
      (by rw [hfg x, neg_neg])

/-- Reflection of `Complex.foxHAbscissa` under parameter dualization. -/
theorem foxHAbscissa_dual (m n p q : ℕ) (a α : Fin p → ℝ) (b β : Fin q → ℝ) :
    foxHAbscissa n m q p (fun j ↦ 1 - b j) β (fun i ↦ 1 - a i) α =
      -foxHAbscissa m n p q a α b β := by
  unfold foxHAbscissa; dsimp only
  set L : Finset (Fin q) := Finset.univ.filter fun j ↦ (j : ℕ) < m
  set R : Finset (Fin p) := Finset.univ.filter fun i ↦ (i : ℕ) < n
  have hf : ∀ i : Fin p, -(1 - a i) / α i = -((1 - a i) / α i) := fun i ↦ neg_div _ _
  have hg : ∀ j : Fin q, -b j / β j = -((1 - (1 - b j)) / β j) := fun j ↦ by
    rw [sub_sub_cancel, neg_div]
  by_cases hL : L.Nonempty <;> by_cases hR : R.Nonempty
  · rw [dite_eq_left hR, dite_eq_left hL, dite_eq_left hL, dite_eq_left hR,
      image_max'_eq_neg_min' R hR _ _ hf, image_max'_eq_neg_min' L hL _ _ hg]; ring
  · rw [dite_eq_right hR, dite_eq_left hL, dite_eq_left hL, dite_eq_right hR,
      image_max'_eq_neg_min' L hL _ _ hg]; ring
  · rw [dite_eq_left hR, dite_eq_right hL, dite_eq_right hL, dite_eq_left hR,
      image_max'_eq_neg_min' R hR _ _ hf]; ring
  · rw [dite_eq_right hR, dite_eq_right hL, dite_eq_right hL, dite_eq_right hR, neg_zero]

/-- Dual kernel reflection identity. -/
theorem foxHKernelGen_dual (m n p q : ℕ) (a α : Fin p → ℝ) (b β : Fin q → ℝ) (s : ℂ) :
    foxHKernelGen n m q p (fun j ↦ 1 - b j) β (fun i ↦ 1 - a i) α s =
      foxHKernelGen m n p q a α b β (-s) := by
  simp only [foxHKernelGen_apply, Complex.ofReal_sub, Complex.ofReal_one]
  simp_rw [show ∀ i : Fin p, 1 - (a i : ℂ) + (α i : ℂ) * s =
      1 - (a i : ℂ) - (α i : ℂ) * (-s) from fun _ ↦ by ring,
    show ∀ j : Fin q, 1 - (1 - (b j : ℂ)) - (β j : ℂ) * s = (b j : ℂ) + (β j : ℂ) * (-s)
      from fun _ ↦ by ring,
    show ∀ i : Fin p, 1 - (1 - (a i : ℂ)) - (α i : ℂ) * s = (a i : ℂ) + (α i : ℂ) * (-s)
      from fun _ ↦ by ring,
    show ∀ j : Fin q, 1 - (b j : ℂ) + (β j : ℂ) * s = 1 - (b j : ℂ) - (β j : ℂ) * (-s)
      from fun _ ↦ by ring]
  rw [mul_comm (∏ j : Fin q, if (j : ℕ) < m then
      Complex.Gamma ((b j : ℂ) + (β j : ℂ) * (-s)) else 1),
    mul_comm (∏ j : Fin q, if m ≤ (j : ℕ) then
      Complex.Gamma (1 - (b j : ℂ) - (β j : ℂ) * (-s)) else 1)]

/-- Reciprocal argument duality $H_{q,p}^{n,m}(z^{-1}) = H_{p,q}^{m,n}(z)$ for
$z \in \mathbb{C} \setminus (-\infty, 0]$. -/
theorem sectorialFoxH_inv (m n p q : ℕ) (a α : Fin p → ℝ) (b β : Fin q → ℝ)
    {z : ℂ} (hz : z ∈ Complex.slitPlane) :
    sectorialFoxH n m q p (fun j ↦ 1 - b j) β (fun i ↦ 1 - a i) α z⁻¹ =
      sectorialFoxH m n p q a α b β z := by
  by_cases hvalid : FoxHValid m n p q a α b β
  · rw [sectorialFoxH_of_valid ((foxHValid_dual_iff m n p q a α b β).mpr hvalid),
      sectorialFoxH_of_valid hvalid, MeasureTheory.holomorphicMellinInv_apply,
      MeasureTheory.holomorphicMellinInv_apply, foxHAbscissa_dual]
    set c₀ : ℝ := foxHAbscissa m n p q a α b β
    let g : ℝ → ℂ := fun u ↦
      Complex.exp (-((c₀ : ℂ) + (u : ℂ) * I) * Complex.log z) •
        foxHKernelGen m n p q a α b β ((c₀ : ℂ) + (u : ℂ) * I)
    have heq : ∀ t : ℝ,
        Complex.exp (-(((-c₀ : ℝ) : ℂ) + (t : ℂ) * I) * Complex.log z⁻¹) •
          foxHKernelGen n m q p (fun j ↦ 1 - b j) β (fun i ↦ 1 - a i) α
            (((-c₀ : ℝ) : ℂ) + (t : ℂ) * I) = g (-t) := fun t ↦ by
      dsimp only [g]
      rw [Complex.log_inv z (Complex.mem_slitPlane_iff_arg.mp hz).1, foxHKernelGen_dual,
        (show -(((-c₀ : ℝ) : ℂ) + (t : ℂ) * I) = (c₀ : ℂ) + ((-t : ℝ) : ℂ) * I by
          push_cast; ring), mul_neg, neg_mul]
    simp_rw [heq]; congr 1; exact MeasureTheory.integral_neg_eq_self g volume
  · rw [sectorialFoxH_of_not_valid (mt (foxHValid_dual_iff m n p q a α b β).mp hvalid),
      sectorialFoxH_of_not_valid hvalid]

end Complex

namespace Real

/-- Reciprocal argument duality for `Real.sectorialFoxH` across all `x : ℝ`. -/
theorem sectorialFoxH_inv (m n p q : ℕ) (a α : Fin p → ℝ) (b β : Fin q → ℝ) (x : ℝ) :
    sectorialFoxH n m q p (fun j ↦ 1 - b j) β (fun i ↦ 1 - a i) α x⁻¹ =
      sectorialFoxH m n p q a α b β x := by
  by_cases hvalid : Complex.FoxHValid m n p q a α b β
  · by_cases hx : 0 < x
    · exact Complex.ofReal_injective <| by
        rw [Complex.ofReal_sectorialFoxH ((Complex.foxHValid_dual_iff _ _ _ _ _ _ _ _).mpr hvalid)
            (inv_pos.mpr hx), Complex.ofReal_sectorialFoxH hvalid hx, Complex.ofReal_inv]
        exact Complex.sectorialFoxH_inv m n p q a α b β (Complex.ofReal_mem_slitPlane.mpr hx)
    · rw [sectorialFoxH_of_nonpos _ _ _ _ _ _ _ _ (inv_nonpos.mpr (not_lt.mp hx)),
        sectorialFoxH_of_nonpos _ _ _ _ _ _ _ _ (not_lt.mp hx)]
  · rw [sectorialFoxH_of_not_valid (mt (Complex.foxHValid_dual_iff m n p q a α b β).mp hvalid),
      sectorialFoxH_of_not_valid hvalid]

end Real

namespace Complex

/-- Vertical convergence strip translation under `a_i ↦ a_i + σ α_i`, `b_j ↦ b_j + σ β_j`. -/
theorem inFoxHStrip_shift_iff {m n p q : ℕ} {a α : Fin p → ℝ} {b β : Fin q → ℝ}
    (hα : ∀ i, α i ≠ 0) (hβ : ∀ j, β j ≠ 0) (σ c : ℝ) :
    InFoxHStrip m n p q (fun i ↦ a i + σ * α i) α (fun j ↦ b j + σ * β j) β (c - σ) ↔
      InFoxHStrip m n p q a α b β c := by
  have hb : ∀ j : Fin q, -(b j + σ * β j) / β j = -b j / β j - σ :=
    fun j ↦ by field_simp [hβ j]; ring
  have ha : ∀ i : Fin p, (1 - (a i + σ * α i)) / α i = (1 - a i) / α i - σ :=
    fun i ↦ by field_simp [hα i]; ring
  simp only [InFoxHStrip, hb, ha, sub_lt_sub_iff_right]

/-- Straight-line pole separation is invariant under real parameter shifts `σ`. -/
theorem separatesFoxHPoles_shift_iff {m n p q : ℕ} {a α : Fin p → ℝ} {b β : Fin q → ℝ}
    (hα : ∀ i, α i ≠ 0) (hβ : ∀ j, β j ≠ 0) (σ : ℝ) :
    SeparatesFoxHPoles m n p q (fun i ↦ a i + σ * α i) α (fun j ↦ b j + σ * β j) β ↔
      SeparatesFoxHPoles m n p q a α b β := by
  have hb : ∀ j : Fin q, -(b j + σ * β j) / β j = -b j / β j - σ :=
    fun j ↦ by field_simp [hβ j]; ring
  have ha : ∀ i : Fin p, (1 - (a i + σ * α i)) / α i = (1 - a i) / α i - σ :=
    fun i ↦ by field_simp [hα i]; ring
  simp only [SeparatesFoxHPoles, hb, ha, sub_lt_sub_iff_right]

/-- Admissibility `Complex.FoxHValid` is invariant under real parameter shifts `σ`. -/
theorem foxHValid_shift_iff (m n p q : ℕ) (a α : Fin p → ℝ) (b β : Fin q → ℝ)
    (σ : ℝ) :
    FoxHValid m n p q (fun i ↦ a i + σ * α i) α (fun j ↦ b j + σ * β j) β ↔
      FoxHValid m n p q a α b β := by
  constructor <;> rintro ⟨hm, hn, hα, hβ, hΔ, hsep⟩ <;>
    refine ⟨hm, hn, hα, hβ, hΔ, ?_⟩
  · exact (separatesFoxHPoles_shift_iff (fun i ↦ (hα i).ne') (fun j ↦ (hβ j).ne') σ).mp hsep
  · exact (separatesFoxHPoles_shift_iff (fun i ↦ (hα i).ne')
      (fun j ↦ (hβ j).ne') σ).mpr hsep

private lemma image_max'_sub_const {ι : Type*} (S : Finset ι) (hS : S.Nonempty)
    (f g : ι → ℝ) (σ : ℝ) (hfg : ∀ x, f x = g x - σ) :
    (S.image f).max' (hS.image _) = (S.image g).max' (hS.image _) - σ := by
  refine le_antisymm (Finset.max'_le _ _ _ fun y hy ↦ ?_)
    (sub_le_iff_le_add.mpr (Finset.max'_le _ _ _ fun y hy ↦ ?_)) <;>
    rcases Finset.mem_image.mp hy with ⟨x, hx, rfl⟩
  · rw [hfg x]; linarith [Finset.le_max' _ _ (Finset.mem_image_of_mem g hx)]
  · linarith [Finset.le_max' _ _ (Finset.mem_image_of_mem f hx), hfg x]

private lemma image_min'_sub_const {ι : Type*} (S : Finset ι) (hS : S.Nonempty)
    (f g : ι → ℝ) (σ : ℝ) (hfg : ∀ x, f x = g x - σ) :
    (S.image f).min' (hS.image _) = (S.image g).min' (hS.image _) - σ := by
  refine le_antisymm (le_sub_iff_add_le.mpr (Finset.le_min' _ _ _ fun y hy ↦ ?_))
    (Finset.le_min' _ _ _ fun y hy ↦ ?_) <;>
    rcases Finset.mem_image.mp hy with ⟨x, hx, rfl⟩
  · linarith [Finset.min'_le _ _ (Finset.mem_image_of_mem f hx), hfg x]
  · rw [hfg x]; linarith [Finset.min'_le _ _ (Finset.mem_image_of_mem g hx)]

/-- Translation of `Complex.foxHAbscissa` under real parameter shifts when `FoxHValid` holds. -/
theorem foxHAbscissa_shift {m n p q : ℕ} {a α : Fin p → ℝ} {b β : Fin q → ℝ}
    (hvalid : FoxHValid m n p q a α b β) (σ : ℝ) :
    foxHAbscissa m n p q (fun i ↦ a i + σ * α i) α (fun j ↦ b j + σ * β j) β =
      foxHAbscissa m n p q a α b β - σ := by
  have hb : ∀ j : Fin q, -(b j + σ * β j) / β j = -b j / β j - σ :=
    fun j ↦ by field_simp [(hvalid.2.2.2.1 j).ne']; ring
  have ha : ∀ i : Fin p, (1 - (a i + σ * α i)) / α i = (1 - a i) / α i - σ :=
    fun i ↦ by field_simp [(hvalid.2.2.1 i).ne']; ring
  unfold foxHAbscissa; dsimp only
  set L : Finset (Fin q) := Finset.univ.filter fun j ↦ (j : ℕ) < m
  set R : Finset (Fin p) := Finset.univ.filter fun i ↦ (i : ℕ) < n
  by_cases hL : L.Nonempty <;> by_cases hR : R.Nonempty
  · rw [dite_eq_left hL, dite_eq_left hR, dite_eq_left hL, dite_eq_left hR,
      image_max'_sub_const L hL _ _ σ hb, image_min'_sub_const R hR _ _ σ ha]; ring
  · rw [dite_eq_left hL, dite_eq_right hR, dite_eq_left hL, dite_eq_right hR,
      image_max'_sub_const L hL _ _ σ hb]; ring
  · rw [dite_eq_right hL, dite_eq_left hR, dite_eq_right hL, dite_eq_left hR,
      image_min'_sub_const R hR _ _ σ ha]; ring
  · exfalso
    have h1 : ∀ j : Fin q, ¬ (j : ℕ) < m := fun j hj ↦ hL ⟨j, by simp [L, hj]⟩
    have h2 : ∀ i : Fin p, ¬ (i : ℕ) < n := fun i hi ↦ hR ⟨i, by simp [R, hi]⟩
    have hΔ : foxHDeltaStar m n p q α β ≤ 0 := add_nonpos
      (Finset.sum_nonpos fun j _ ↦ by simp [h1 j, (hvalid.2.2.2.1 j).le])
      (Finset.sum_nonpos fun i _ ↦ by simp [h2 i, (hvalid.2.2.1 i).le])
    linarith [hvalid.2.2.2.2.1]

/-- Shifted kernel identity: shifting `(a_i, b_j) ↦ (a_i + σ α_i, b_j + σ β_j)` translates
`s ↦ s + σ`. -/
theorem foxHKernelGen_shift (m n p q : ℕ) (a α : Fin p → ℝ) (b β : Fin q → ℝ)
    (σ : ℝ) (s : ℂ) :
    foxHKernelGen m n p q (fun i ↦ a i + σ * α i) α (fun j ↦ b j + σ * β j) β s =
      foxHKernelGen m n p q a α b β (s + (σ : ℂ)) := by
  simp only [foxHKernelGen_apply, Complex.ofReal_add, Complex.ofReal_mul]
  simp_rw [show ∀ j : Fin q, (b j : ℂ) + (σ : ℂ) * (β j : ℂ) + (β j : ℂ) * s =
      (b j : ℂ) + (β j : ℂ) * (s + σ) from fun _ ↦ by ring,
    show ∀ i : Fin p, 1 - ((a i : ℂ) + (σ : ℂ) * (α i : ℂ)) - (α i : ℂ) * s =
      1 - (a i : ℂ) - (α i : ℂ) * (s + σ) from fun _ ↦ by ring,
    show ∀ j : Fin q, 1 - ((b j : ℂ) + (σ : ℂ) * (β j : ℂ)) - (β j : ℂ) * s =
      1 - (b j : ℂ) - (β j : ℂ) * (s + σ) from fun _ ↦ by ring,
    show ∀ i : Fin p, (a i : ℂ) + (σ : ℂ) * (α i : ℂ) + (α i : ℂ) * s =
      (a i : ℂ) + (α i : ℂ) * (s + σ) from fun _ ↦ by ring]

/-- Power-absorption shift $z^\sigma H(z) = H_{\text{shift}}(z)$ for $z \ne 0$. -/
theorem sectorialFoxH_shift (m n p q : ℕ) (a α : Fin p → ℝ) (b β : Fin q → ℝ) (σ : ℝ)
    {z : ℂ} (hz : z ≠ 0) :
    z ^ (σ : ℂ) * sectorialFoxH m n p q a α b β z =
      sectorialFoxH m n p q (fun i ↦ a i + σ * α i) α (fun j ↦ b j + σ * β j) β z := by
  by_cases hvalid : FoxHValid m n p q a α b β
  · rw [sectorialFoxH_of_valid hvalid,
      sectorialFoxH_of_valid ((foxHValid_shift_iff m n p q a α b β σ).mpr hvalid),
      MeasureTheory.holomorphicMellinInv_apply, MeasureTheory.holomorphicMellinInv_apply,
      foxHAbscissa_shift hvalid σ]
    set c₀ : ℝ := foxHAbscissa m n p q a α b β
    have heq : ∀ t : ℝ,
        Complex.exp (-(((c₀ - σ : ℝ) : ℂ) + (t : ℂ) * I) * Complex.log z) •
          foxHKernelGen m n p q (fun i ↦ a i + σ * α i) α (fun j ↦ b j + σ * β j) β
            (((c₀ - σ : ℝ) : ℂ) + (t : ℂ) * I) =
        z ^ (σ : ℂ) • (Complex.exp (-((c₀ : ℂ) + (t : ℂ) * I) * Complex.log z) •
          foxHKernelGen m n p q a α b β ((c₀ : ℂ) + (t : ℂ) * I)) := fun t ↦ by
      rw [foxHKernelGen_shift, smul_eq_mul, smul_eq_mul, smul_eq_mul,
        Complex.cpow_def_of_ne_zero hz, Complex.ofReal_sub,
        show (c₀ : ℂ) - (σ : ℂ) + (t : ℂ) * I + (σ : ℂ) =
          (c₀ : ℂ) + (t : ℂ) * I by ring,
        show -((c₀ : ℂ) - (σ : ℂ) + (t : ℂ) * I) * Complex.log z =
          Complex.log z * (σ : ℂ) + (-((c₀ : ℂ) + (t : ℂ) * I) * Complex.log z) by ring,
        Complex.exp_add, mul_assoc]
    simp_rw [heq]; rw [integral_smul, smul_eq_mul, smul_eq_mul, smul_eq_mul]; ring
  · rw [sectorialFoxH_of_not_valid hvalid, sectorialFoxH_of_not_valid
      (mt (foxHValid_shift_iff m n p q a α b β σ).mp hvalid), mul_zero]

end Complex

namespace Real

/-- Power-absorption shift $x^\sigma H(x) = H_{\text{shift}}(x)$ for all `x : ℝ`. -/
theorem sectorialFoxH_shift (m n p q : ℕ) (a α : Fin p → ℝ) (b β : Fin q → ℝ)
    (σ x : ℝ) :
    x ^ σ * sectorialFoxH m n p q a α b β x =
      sectorialFoxH m n p q (fun i ↦ a i + σ * α i) α (fun j ↦ b j + σ * β j) β x := by
  by_cases hvalid : Complex.FoxHValid m n p q a α b β
  · by_cases hx : 0 < x
    · exact Complex.ofReal_injective <| by
        rw [Complex.ofReal_mul, Complex.ofReal_cpow hx.le, Complex.ofReal_sectorialFoxH hvalid hx,
          Complex.ofReal_sectorialFoxH ((Complex.foxHValid_shift_iff m n p q a α b β σ).mpr
            hvalid) hx]
        exact Complex.sectorialFoxH_shift m n p q a α b β σ (Complex.ofReal_ne_zero.mpr hx.ne')
    · rw [sectorialFoxH_of_nonpos _ _ _ _ _ _ _ _ (not_lt.mp hx),
        sectorialFoxH_of_nonpos _ _ _ _ _ _ _ _ (not_lt.mp hx), mul_zero]
  · rw [sectorialFoxH_of_not_valid hvalid,
      sectorialFoxH_of_not_valid (mt (Complex.foxHValid_shift_iff m n p q a α b β σ).mp hvalid),
      mul_zero]

end Real

namespace Complex

/-- Scaling behavior of `Complex.foxHDeltaStar` under `α ↦ k * α`, `β ↦ k * β`. -/
theorem foxHDeltaStar_scale (m n p q : ℕ) (α : Fin p → ℝ) (β : Fin q → ℝ) (k : ℝ) :
    foxHDeltaStar m n p q (fun i ↦ k * α i) (fun j ↦ k * β j) =
      k * foxHDeltaStar m n p q α β := by
  simp only [foxHDeltaStar, mul_add, Finset.mul_sum]
  congr 1 <;> refine Finset.sum_congr rfl fun _ _ ↦ by split_ifs <;> ring

/-- Vertical convergence strip scaling under `α ↦ k * α`, `β ↦ k * β` for `k > 0`. -/
theorem inFoxHStrip_scale_iff (m n p q : ℕ) (a α : Fin p → ℝ) (b β : Fin q → ℝ)
    {k : ℝ} (hk : 0 < k) (c : ℝ) :
    InFoxHStrip m n p q a (fun i ↦ k * α i) b (fun j ↦ k * β j) (c / k) ↔
      InFoxHStrip m n p q a α b β c := by
  have hb : ∀ j : Fin q, -b j / (k * β j) = (-b j / β j) / k := fun j ↦ by ring
  have ha : ∀ i : Fin p, (1 - a i) / (k * α i) = ((1 - a i) / α i) / k := fun i ↦ by ring
  simp only [InFoxHStrip, hb, ha, div_lt_div_iff_of_pos_right hk]

/-- Straight-line pole separation is invariant under positive weight scaling `k > 0`. -/
theorem separatesFoxHPoles_scale_iff (m n p q : ℕ) (a α : Fin p → ℝ) (b β : Fin q → ℝ)
    {k : ℝ} (hk : 0 < k) :
    SeparatesFoxHPoles m n p q a (fun i ↦ k * α i) b (fun j ↦ k * β j) ↔
      SeparatesFoxHPoles m n p q a α b β := by
  have hb : ∀ j : Fin q, -b j / (k * β j) = (-b j / β j) / k := fun j ↦ by ring
  have ha : ∀ i : Fin p, (1 - a i) / (k * α i) = ((1 - a i) / α i) / k := fun i ↦ by ring
  simp only [SeparatesFoxHPoles, hb, ha, div_lt_div_iff_of_pos_right hk]

/-- Admissibility `Complex.FoxHValid` is invariant under positive weight scaling `k > 0`. -/
theorem foxHValid_scale_iff (m n p q : ℕ) (a α : Fin p → ℝ) (b β : Fin q → ℝ)
    {k : ℝ} (hk : 0 < k) :
    FoxHValid m n p q a (fun i ↦ k * α i) b (fun j ↦ k * β j) ↔
      FoxHValid m n p q a α b β := by
  simp only [FoxHValid, foxHDeltaStar_scale, separatesFoxHPoles_scale_iff m n p q a α b β hk,
    mul_pos_iff_of_pos_left hk]

/-- Scaling kernel identity: scaling `(α, β) ↦ (k α, k β)` scales `s ↦ k * s`. -/
theorem foxHKernelGen_scale (m n p q : ℕ) (a α : Fin p → ℝ) (b β : Fin q → ℝ)
    (k : ℝ) (s : ℂ) :
    foxHKernelGen m n p q a (fun i ↦ k * α i) b (fun j ↦ k * β j) s =
      foxHKernelGen m n p q a α b β ((k : ℂ) * s) := by
  simp only [foxHKernelGen_apply, Complex.ofReal_mul]; simp_rw [mul_assoc, mul_left_comm (k : ℂ)]

/-- Positive exponent scaling `k⁻¹ * H(z) = H_{scale}(z ^ k)` for `k > 0`,
`z ∈ Complex.slitPlane`, `|z.arg| < π * Δ* / 2`, and `k * |z.arg| < π`. -/
theorem sectorialFoxH_scale (m n p q : ℕ) (a α : Fin p → ℝ) (b β : Fin q → ℝ)
    {k : ℝ} (hk : 0 < k) {z : ℂ} (hz : z ∈ Complex.slitPlane)
    (harg : |z.arg| < Real.pi * foxHDeltaStar m n p q α β / 2)
    (hkarg : k * |z.arg| < Real.pi) :
    (k : ℂ)⁻¹ * sectorialFoxH m n p q a α b β z =
      sectorialFoxH m n p q a (fun i ↦ k * α i) b (fun j ↦ k * β j) (z ^ (k : ℂ)) := by
  by_cases hvalid : FoxHValid m n p q a α b β
  · have hvalid_sc := (foxHValid_scale_iff m n p q a α b β hk).mpr hvalid
    set c₀ : ℝ := foxHAbscissa m n p q a α b β
    have hc₀_sc := (inFoxHStrip_scale_iff m n p q a α b β hk c₀).mpr
      (foxHAbscissa_mem_inFoxHStrip hvalid.2.2.2.2.2)
    have hz0 : z ≠ 0 := Complex.slitPlane_ne_zero hz
    have him : (Complex.log z * (k : ℂ)).im = k * z.arg := by simp [Complex.log_im, mul_comm]
    have hkm : -Real.pi < k * z.arg ∧ k * z.arg < Real.pi :=
      abs_lt.mp (by rwa [abs_mul, abs_of_pos hk])
    have hlog_zk : Complex.log (z ^ (k : ℂ)) = Complex.log z * (k : ℂ) := by
      rw [Complex.cpow_def_of_ne_zero hz0]; exact Complex.log_exp (him ▸ hkm.1) (him ▸ hkm.2.le)
    have hzk_arg : (z ^ (k : ℂ)).arg = k * z.arg := by
      rw [Complex.cpow_def_of_ne_zero hz0, Complex.arg_exp, him]
      exact (toIocMod_eq_self (hp := Real.two_pi_pos)).mpr
        (by simpa [sub_neg_eq_add, two_mul] using ⟨hkm.1, hkm.2.le⟩)
    have hzk_slit : z ^ (k : ℂ) ∈ Complex.slitPlane :=
      Complex.mem_slitPlane_iff_arg.mpr ⟨hzk_arg ▸ hkm.2.ne,
        by rw [Complex.cpow_def_of_ne_zero hz0]; exact Complex.exp_ne_zero _⟩
    have hzk_sec : |(z ^ (k : ℂ)).arg| <
        Real.pi * foxHDeltaStar m n p q (fun i ↦ k * α i) (fun j ↦ k * β j) / 2 := by
      rw [hzk_arg, abs_mul, abs_of_pos hk, foxHDeltaStar_scale]; nlinarith
    rw [sectorialFoxH_eq_holomorphicMellinInv hvalid_sc hc₀_sc hzk_slit hzk_sec,
      sectorialFoxH_of_valid hvalid, MeasureTheory.holomorphicMellinInv_apply,
      MeasureTheory.holomorphicMellinInv_apply]
    simp_rw [show ∀ t : ℝ,
        Complex.exp (-(((c₀ / k : ℝ) : ℂ) + (t : ℂ) * I) * Complex.log (z ^ (k : ℂ))) •
          foxHKernelGen m n p q a (fun i ↦ k * α i) b (fun j ↦ k * β j)
            (((c₀ / k : ℝ) : ℂ) + (t : ℂ) * I) =
        Complex.exp (-((c₀ : ℂ) + ((k * t : ℝ) : ℂ) * I) * Complex.log z) •
          foxHKernelGen m n p q a α b β
            ((c₀ : ℂ) + ((k * t : ℝ) : ℂ) * I) from fun t ↦ by
      have harg_eq : (k : ℂ) * (((c₀ / k : ℝ) : ℂ) + (t : ℂ) * I) =
          (c₀ : ℂ) + ((k * t : ℝ) : ℂ) * I := by push_cast; field_simp [hk.ne']
      rw [hlog_zk, foxHKernelGen_scale, harg_eq]; congr 2; rw [← harg_eq]; ring]
    rw [MeasureTheory.Measure.integral_comp_mul_left
      (fun u : ℝ ↦ Complex.exp (-((c₀ : ℂ) + (u : ℂ) * I) * Complex.log z) •
        foxHKernelGen m n p q a α b β ((c₀ : ℂ) + (u : ℂ) * I)) k,
      abs_of_pos (inv_pos.mpr hk), smul_eq_mul, smul_eq_mul, Complex.real_smul, Complex.ofReal_inv]
    ring
  · rw [sectorialFoxH_of_not_valid hvalid, sectorialFoxH_of_not_valid
      (mt (foxHValid_scale_iff m n p q a α b β hk).mp hvalid), mul_zero]

end Complex

namespace Real

/-- Positive real exponent scaling `k⁻¹ * H(x) = H_{scale}(x ^ k)` for `k > 0` and `0 ≤ x`. -/
theorem sectorialFoxH_scale (m n p q : ℕ) (a α : Fin p → ℝ) (b β : Fin q → ℝ)
    {k : ℝ} (hk : 0 < k) {x : ℝ} (hx : 0 ≤ x) :
    k⁻¹ * sectorialFoxH m n p q a α b β x =
      sectorialFoxH m n p q a (fun i ↦ k * α i) b (fun j ↦ k * β j) (x ^ k) := by
  by_cases hvalid : Complex.FoxHValid m n p q a α b β
  · rcases eq_or_lt_of_le hx with rfl | hx_pos
    · rw [Real.zero_rpow hk.ne', sectorialFoxH_of_nonpos _ _ _ _ _ _ _ _ le_rfl,
        sectorialFoxH_of_nonpos _ _ _ _ _ _ _ _ le_rfl, mul_zero]
    · exact Complex.ofReal_injective <| by
        rw [Complex.ofReal_mul, Complex.ofReal_inv, Complex.ofReal_sectorialFoxH hvalid hx_pos,
          Complex.ofReal_sectorialFoxH ((Complex.foxHValid_scale_iff m n p q a α b β hk).mpr
            hvalid) (Real.rpow_pos_of_pos hx_pos k), Complex.ofReal_cpow hx]
        refine Complex.sectorialFoxH_scale m n p q a α b β hk
          (Complex.ofReal_mem_slitPlane.mpr hx_pos) ?_ ?_ <;>
          rw [Complex.arg_ofReal_of_nonneg hx, abs_zero]
        exacts [div_pos (mul_pos Real.pi_pos hvalid.2.2.2.2.1) two_pos, by simpa using Real.pi_pos]
  · rw [sectorialFoxH_of_not_valid hvalid, sectorialFoxH_of_not_valid
      (mt (Complex.foxHValid_scale_iff m n p q a α b β hk).mp hvalid), mul_zero]

end Real
