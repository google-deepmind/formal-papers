module
public import PaperLib.NumberTheory.Analytic.ArithmeticSemigroup.Summation
public import Mathlib.Analysis.Asymptotics.AsymptoticEquivalent
public import Mathlib.Analysis.Complex.Basic
import PaperLib.Analysis.LaplaceTransform.WienerIkehara.Basic
import Mathlib.Analysis.Calculus.ParametricIntegral
import Mathlib.Analysis.Calculus.SmoothSeries
import Mathlib.Analysis.Complex.CauchyIntegral
import Mathlib.Analysis.SpecialFunctions.Complex.LogDeriv
import Mathlib.Analysis.SpecialFunctions.ImproperIntegrals
import Mathlib.Analysis.SpecialFunctions.Integrals.Basic
import Mathlib.Analysis.SpecialFunctions.Pow.Asymptotics
import Mathlib.NumberTheory.EulerProduct.ExpLog
import TauCeti.Analysis.SpecialFunctions.LogIntegral.Basic
import TauCeti.Analysis.SpecialFunctions.LogIntegral.Bounds
import TauCeti.Analysis.SpecialFunctions.LogIntegral.PrincipalValue
import TauCeti.Analysis.SpecialFunctions.LogIntegral.Rpow
import TauCeti.Analysis.SpecialFunctions.LogIntegral.Squaring
import TauCeti.Analysis.SpecialFunctions.LogIntegral.Unoffset
import TauCeti.NumberTheory.LSeries.Nonvanishing
import TauCeti.NumberTheory.LSeries.ThreeFourOne
/-!
# Prime Counting and Generalized Mertens' Estimate on Arithmetic Semigroups
Establishes Knopfmacher's Prime Number Theorem ($\pi_G(x) \sim x^\delta / (\delta \log x)$) and
generalized Mertens' estimate ($\sum_{|p| \le x} |p|^{-\delta} = \log \log x + B_G + O(1/\log x)$)
for any arithmetic semigroup `G` satisfying Axiom A (J. Knopfmacher, *Abstract Analytic Number
Theory*, Ch. VI, Theorem 2.4 & Lemma 2.5).

## Main declarations
- `NumberTheory.ArithmeticSemigroup.exp_tsum_neg_log_one_sub_eq_semigroupZeta`,
  `semigroupZeta_ne_zero`: Euler product and half-plane nonvanishing for `ζ_G`
- `NumberTheory.ArithmeticSemigroup.SatisfiesAxiomA.exp_tsum_neg_log_one_sub_eq_semigroupZeta`,
  `semigroupZeta_ne_zero`, `norm_semigroupZeta_threeFourOne_ge_one`,
  `exists_meromorphicExtension_semigroupZeta`: Euler product, `3-4-1` boundary nonvanishing on
  $\mathrm{Re}(s) \ge \delta$ ($s \ne \delta$), and continuation
- `tendsto_chebyshevPsi_div_rpow`, `tendsto_chebyshevTheta_div_rpow`,
  `primeCount_isEquivalent`, `exists_primeCount_le_mul_rpow_div_log`: Wiener–Ikehara asymptotics
- `ArithmeticSemigroup.mertensConstant`, `exists_abs_sum_vonMangoldt_div_rpow_sub_log_le`,
  `exists_abs_primeSum_log_div_rpow_sub_log_le`, `exists_abs_primeSum_rpow_neg_sub_le`,
  `tendsto_primeSum_rpow_neg_sub_log_log`: Mertens estimates

## References
* Giovanna De Lauri, Dan Fretwell, Jack Ye, *On smooth elements in arithmetic semigroups*,
  arXiv:2609.29748 (2026) (source licensed under CC BY 4.0). -/
public section
namespace NumberTheory
open Asymptotics Complex Filter MeasureTheory Set intervalIntegral
open scoped ENNReal Topology
/-! ### Shared Calculus and Finset Filter Helpers -/
section PrimeCountingHelpers
variable {G : Type*} [CommMonoid G]
private lemma integral_rpow_sub_one_eq {α a b : ℝ} (hα : α ≠ 0) (ha : 0 < a) (hab : a ≤ b) :
    (∫ t : ℝ in a..b, t ^ (α - 1)) = b ^ α / α - a ^ α / α := by
  have hcont : ContinuousOn (fun t : ℝ ↦ t ^ (α - 1)) (Set.uIcc a b) :=
    Set.uIcc_of_le hab ▸ ContinuousOn.rpow_const continuousOn_id
      (fun t ht ↦ Or.inl (ha.trans_le ht.1).ne')
  exact (integral_eq_sub_of_hasDerivAt (f := fun u : ℝ ↦ u ^ α / α)
    (fun t ht ↦ ((Real.hasDerivAt_rpow_const (p := α)
      (Or.inl (ha.trans_le (Set.uIcc_of_le hab ▸ ht).1).ne')).div_const α).congr_deriv
      (by field_simp [hα])) hcont.intervalIntegrable)
private lemma continuousOn_inv_mul_log_sq {a b : ℝ} (ha : 2 ≤ a) (hab : a ≤ b) :
    ContinuousOn (fun t : ℝ ↦ (t * (Real.log t) ^ 2)⁻¹) (Set.uIcc a b) :=
  Set.uIcc_of_le hab ▸ ContinuousOn.inv₀ (continuousOn_id.mul ((Real.continuousOn_log.mono
    fun t ht ↦ (by linarith [ht.1] : t ≠ 0)).pow 2)) fun t ht ↦
    mul_ne_zero (by linarith [ht.1]) (pow_ne_zero 2 (Real.log_pos (by linarith [ht.1])).ne')
private lemma intervalIntegrable_inv_mul_log_sq {a b : ℝ} (ha : 2 ≤ a) (hab : a ≤ b) :
    IntervalIntegrable (fun t : ℝ ↦ (t * (Real.log t) ^ 2)⁻¹) volume a b :=
  (continuousOn_inv_mul_log_sq ha hab).intervalIntegrable
private lemma hasDerivAt_inv_log {t : ℝ} (ht : 2 ≤ t) :
    HasDerivAt (fun u : ℝ ↦ (Real.log u)⁻¹) (-(t * (Real.log t) ^ 2)⁻¹) t :=
  ((Real.hasDerivAt_log (by linarith)).inv (Real.log_pos (by linarith)).ne').congr_deriv
    (by field_simp [(by linarith : t ≠ 0), (Real.log_pos (by linarith)).ne'])
private lemma filter_primeFinset_norm_le (A : ArithmeticSemigroup G) {x t : ℝ} (htx : t ≤ x) :
    (A.primeFinset x).filter (fun p ↦ A.norm p ≤ t) = A.primeFinset t :=
  Finset.ext fun p ↦ by simp only [Finset.mem_filter, A.mem_primeFinset]; exact ⟨fun h ↦
    ⟨h.1.1, h.2⟩, fun h ↦ ⟨⟨h.1, h.2.trans htx⟩, h.2⟩⟩
private lemma filter_elemFinset_norm_le (A : ArithmeticSemigroup G) {x t : ℝ} (htx : t ≤ x) :
    (A.elemFinset x).filter (fun g ↦ A.norm g ≤ t) = A.elemFinset t :=
  Finset.ext fun g ↦ by simp only [Finset.mem_filter, A.mem_elemFinset]; exact ⟨fun h ↦ h.2,
    fun h ↦ ⟨h.trans htx, h⟩⟩
private lemma primeFinset_filter_gt_two (A : ArithmeticSemigroup G) (x : ℝ) :
    (A.primeFinset x).filter (fun p ↦ 2 < A.norm p ∧ A.norm p ≤ x) =
      (A.primeFinset x).filter (fun p ↦ 2 < A.norm p) :=
  Finset.ext fun p ↦ by simp only [Finset.mem_filter, A.mem_primeFinset]; tauto
private lemma abel_sum_inv_log_Ioc (A : ArithmeticSemigroup G) (w : G → ℝ) {x : ℝ} (hx : 2 ≤ x) :
    (∑ p ∈ A.primeFinset x with 2 < A.norm p ∧ A.norm p ≤ x, w p * (Real.log (A.norm p))⁻¹) =
      (Real.log x)⁻¹ * (∑ p ∈ A.primeFinset x with A.norm p ≤ x, w p) -
      (Real.log 2)⁻¹ * (∑ p ∈ A.primeFinset x with A.norm p ≤ 2, w p) +
      ∫ t : ℝ in (2 : ℝ)..x,
        (t * (Real.log t) ^ 2)⁻¹ * ∑ p ∈ A.primeFinset x with A.norm p ≤ t, w p := by
  rw [NumberTheory.abel_sum_rpow_norm_Ioc (S := A.primeFinset x) (n := A.norm)
      (w := w) hx (g := fun t : ℝ ↦ (Real.log t)⁻¹)
      (fun t ht ↦ (hasDerivAt_inv_log ht.1).differentiableAt)
      ((intervalIntegrable_inv_mul_log_sq le_rfl hx).neg.congr fun t ht ↦ by
        rw [Set.uIoc_of_le hx] at ht; exact (hasDerivAt_inv_log ht.1.le).deriv.symm),
    show (∫ t : ℝ in (2 : ℝ)..x,
        deriv (fun u : ℝ ↦ (Real.log u)⁻¹) t * ∑ p ∈ A.primeFinset x with A.norm p ≤ t, w p) =
      -(∫ t : ℝ in (2 : ℝ)..x,
        (t * (Real.log t) ^ 2)⁻¹ * ∑ p ∈ A.primeFinset x with A.norm p ≤ t, w p) by
      rw [← intervalIntegral.integral_neg, intervalIntegral.integral_of_le hx,
        intervalIntegral.integral_of_le hx]
      exact setIntegral_congr_fun measurableSet_Ioc fun t ht ↦ by
        rw [(hasDerivAt_inv_log ht.1.le).deriv]; ring, sub_neg_eq_add]

private lemma abel_sum_elemFinset_Ioc_one (A : ArithmeticSemigroup G) (w : G → ℝ) {x : ℝ}
    (hx : 1 ≤ x) {g g' : ℝ → ℝ} (hg : ∀ t ∈ Set.Icc 1 x, HasDerivAt g (g' t) t)
    (hg' : IntervalIntegrable g' volume 1 x) :
    (∑ p ∈ A.elemFinset x with 1 < A.norm p ∧ A.norm p ≤ x, w p * g (A.norm p)) =
      g x * (∑ p ∈ A.elemFinset x with A.norm p ≤ x, w p) -
      g 1 * (∑ p ∈ A.elemFinset x with A.norm p ≤ 1, w p) -
      ∫ t : ℝ in (1 : ℝ)..x, g' t * ∑ p ∈ A.elemFinset x with A.norm p ≤ t, w p := by
  rw [NumberTheory.abel_sum_rpow_norm_Ioc (S := A.elemFinset x) (n := A.norm)
      (w := w) hx (g := g) (fun t ht ↦ (hg t ht).differentiableAt)
      (hg'.congr fun t ht ↦ by
        rw [Set.uIoc_of_le hx] at ht; exact (hg t ⟨ht.1.le, ht.2⟩).deriv.symm),
    intervalIntegral.integral_of_le hx, intervalIntegral.integral_of_le hx]
  congr 1; exact setIntegral_congr_fun measurableSet_Ioc fun t ht ↦ by
    rw [(hg t ⟨ht.1.le, ht.2⟩).deriv]

private lemma integral_rpow_sub_one_mul_le {f : ℝ → ℝ} {C α a b : ℝ} (hC : 0 ≤ C) (hα : 0 < α)
    (ha : 0 < a) (hab : a ≤ b) (hf_int : IntervalIntegrable f volume a b)
    (hf_le : ∀ t ∈ Set.Icc a b, f t ≤ C * t ^ (α - 1)) :
    (∫ t : ℝ in a..b, f t) ≤ (C / α) * b ^ α := by
  have hmono := intervalIntegral.integral_mono_on hab hf_int
    (ContinuousOn.intervalIntegrable (Set.uIcc_of_le hab ▸ continuousOn_const.mul
      (ContinuousOn.rpow_const continuousOn_id (fun t ht ↦ Or.inl (ha.trans_le ht.1).ne')))) hf_le
  rw [intervalIntegral.integral_const_mul, integral_rpow_sub_one_eq hα.ne' ha hab] at hmono
  have ha_nn : 0 ≤ a ^ α / α := by positivity
  nlinarith [show C * (b ^ α / α) = (C / α) * b ^ α by ring]

private lemma exists_bdd_mul_rpow_of_tendsto_div {f : ℝ → ℝ} {a δ L : ℝ} (ha : 0 < a) (hδ : 0 < δ)
    (hf_mono : MonotoneOn f (Set.Ici a))
    (hf_tendsto : Tendsto (fun x : ℝ ↦ f x / x ^ δ) atTop (𝓝 L)) :
    ∃ C : ℝ, 0 < C ∧ ∀ x : ℝ, a ≤ x → f x ≤ C * x ^ δ := by
  obtain ⟨X₁, hX₁⟩ := Metric.tendsto_atTop.mp hf_tendsto 1 zero_lt_one
  let X₂ : ℝ := max X₁ a
  let C_init : ℝ := max 0 (f X₂ / a ^ δ) + 1
  refine ⟨max (|L| + 1) C_init, lt_max_of_lt_left (by positivity), fun x hx ↦ ?_⟩
  have hx_pos : 0 < x := ha.trans_le hx
  by_cases hxX₂ : x ≤ X₂
  · have h1 := hf_mono hx (le_max_right X₁ a) hxX₂
    have h2 := Real.rpow_le_rpow ha.le hx hδ.le
    have h0 : 0 ≤ max 0 (f X₂ / a ^ δ) := le_max_left _ _
    have h3 : f X₂ ≤ max 0 (f X₂ / a ^ δ) * a ^ δ := by
      rw [← div_le_iff₀ (Real.rpow_pos_of_pos ha δ)]; exact le_max_right _ _
    have h4 : max 0 (f X₂ / a ^ δ) * a ^ δ ≤ C_init * x ^ δ := by
      dsimp [C_init]; nlinarith [Real.rpow_pos_of_pos hx_pos δ]
    exact (h1.trans (h3.trans h4)).trans
      (mul_le_mul_of_nonneg_right (le_max_right _ _) (Real.rpow_nonneg hx_pos.le _))
  · push Not at hxX₂
    have hdist := abs_lt.mp (Real.dist_eq _ _ ▸ hX₁ x ((le_max_left X₁ a).trans hxX₂.le))
    have hdiv : f x / x ^ δ ≤ |L| + 1 := by linarith [hdist.2, le_abs_self L]
    rw [div_le_iff₀ (Real.rpow_pos_of_pos hx_pos δ)] at hdiv
    exact hdiv.trans (mul_le_mul_of_nonneg_right (le_max_left _ _) (Real.rpow_nonneg hx_pos.le _))

private lemma chebyshevTheta_mono (A : ArithmeticSemigroup G) {x y : ℝ} (hxy : x ≤ y) :
    A.chebyshevTheta x ≤ A.chebyshevTheta y :=
  Finset.sum_le_sum_of_subset_of_nonneg
    (fun _ hp ↦ A.mem_primeFinset.mpr
      ⟨(A.mem_primeFinset.mp hp).1, (A.mem_primeFinset.mp hp).2.trans hxy⟩)
    (fun _ hp _ ↦ Real.log_nonneg (A.one_lt_norm_prime (A.mem_primeFinset.mp hp).1).le)

end PrimeCountingHelpers
/-! ### Euler Product and `3-4-1` Boundary Nonvanishing -/
section EulerProductAndNonvanishing
variable {G : Type*} [CommMonoid G]
private lemma summable_prime_norm_cpow_neg {A : ArithmeticSemigroup G} {A₀ δ η : ℝ}
    (h : A.SatisfiesAxiomA A₀ δ η) {s : ℂ} (hs : δ < s.re) :
    Summable fun p : A.primes ↦ (A.norm p.val : ℂ) ^ (-s) :=
  (h.summable_norm_cpow_neg hs).comp_injective Subtype.val_injective
private lemma summable_neg_log_one_sub_prime {A : ArithmeticSemigroup G} {A₀ δ η : ℝ}
    (h : A.SatisfiesAxiomA A₀ δ η) {s : ℂ} (hs : δ < s.re) :
    Summable fun p : A.primes ↦ -Complex.log (1 - (A.norm p.val : ℂ) ^ (-s)) :=
  (summable_prime_norm_cpow_neg h hs).clog_one_sub.neg
private lemma prime_norm_cpow_norm_lt_one (A : ArithmeticSemigroup G) {s : ℂ} (hs : 0 < s.re)
    (p : A.primes) : ‖(A.norm p.val : ℂ) ^ (-s)‖ < 1 := by
  rw [Complex.norm_cpow_eq_rpow_re_of_pos (A.norm_pos p.val), Complex.neg_re]
  exact Real.rpow_lt_one_of_one_lt_of_neg (A.one_lt_norm_prime p.property) (by linarith)
private noncomputable def finsetPrimeSubElem (A : ArithmeticSemigroup G) (F : Finset A.primes)
    (f : F → ℕ) : G :=
  ∏ p ∈ F.attach, (p.val.val : G) ^ (f p)
private lemma primeExponent_finsetPrimeSubElem (A : ArithmeticSemigroup G) (F : Finset A.primes)
    (f : F → ℕ) (p : F) : A.primeExponent (finsetPrimeSubElem A F f) p.val = f p := by
  classical
  dsimp only [finsetPrimeSubElem]
  have hprod : ∀ (S : Finset F), A.primeExponent (∏ q ∈ S, (q.val.val : G) ^ (f q)) p.val =
      ∑ q ∈ S, f q * (if q = p then 1 else 0) := by
    intro S; induction S using Finset.induction_on with
    | empty => simp
    | insert q S hq ih =>
      rw [Finset.prod_insert hq, Finset.sum_insert hq, A.primeExponent_mul,
        A.primeExponent_pow, A.primeExponent_single q.val.property, ih]
      have hiff : (q.val = p.val) ↔ (q = p) := Subtype.ext_iff.symm
      simp only [hiff]
  rw [hprod, Finset.sum_eq_single p]
  · simp
  · intro q _ hq; simp [hq]
  · intro hnot; exact False.elim (hnot (Finset.mem_attach F p))

private lemma finsetPrimeSubElem_injective (A : ArithmeticSemigroup G) (F : Finset A.primes) :
    Function.Injective (finsetPrimeSubElem A F) := by
  intro f₁ f₂ heq; ext p
  rw [← primeExponent_finsetPrimeSubElem A F f₁ p, ← primeExponent_finsetPrimeSubElem A F f₂ p,
    heq]

private lemma norm_prime_pow_cpow_neg (A : ArithmeticSemigroup G) (s : ℂ) (p : A.primes) (k : ℕ) :
    (A.norm (p.val ^ k) : ℂ) ^ (-s) = ((A.norm p.val : ℂ) ^ (-s)) ^ k := by
  have h1 : -Real.pi < ((A.norm p.val : ℂ).log * (k : ℂ)).im := by
    rw [← Complex.ofReal_log (A.norm_pos p.val).le]; simp [Real.pi_pos]
  have h2 : ((A.norm p.val : ℂ).log * (k : ℂ)).im ≤ Real.pi := by
    rw [← Complex.ofReal_log (A.norm_pos p.val).le]; simp [Real.pi_pos.le]
  rw [A.norm_pow, Complex.ofReal_pow, ← Complex.cpow_natCast,
    ← Complex.cpow_mul (x := (A.norm p.val : ℂ)) (y := (k : ℂ)) (z := -s) h1 h2,
    Complex.cpow_nat_mul]

private lemma prod_one_sub_inv_hasSum (A : ArithmeticSemigroup G) {s : ℂ} (hs : 0 < s.re)
    (hsum_zeta : Summable fun g : G ↦ (A.norm g : ℂ) ^ (-s)) (F : Finset A.primes) :
    Summable (fun f : F → ℕ ↦ ‖(A.norm (finsetPrimeSubElem A F f) : ℂ) ^ (-s)‖) ∧
      HasSum (fun f : F → ℕ ↦ (A.norm (finsetPrimeSubElem A F f) : ℂ) ^ (-s))
        (∏ p ∈ F, (1 - (A.norm p.val : ℂ) ^ (-s))⁻¹) := by
  classical
  have hnorm_mul : ∀ f g : G,
      (A.norm (f * g) : ℂ) ^ (-s) = (A.norm f : ℂ) ^ (-s) * (A.norm g : ℂ) ^ (-s) := fun f g ↦ by
    rw [A.norm_mul, Complex.ofReal_mul,
      Complex.ofReal_mul_cpow (A.norm_pos f).le _ (-s)]
  induction F using Finset.induction_on with
  | empty =>
    rw [Finset.prod_empty]; refine ⟨Summable.of_finite, ?_⟩
    simp_rw [show ∀ f : (∅ : Finset A.primes) → ℕ,
      (A.norm (finsetPrimeSubElem A ∅ f) : ℂ) ^ (-s) = 1 from
      fun _ ↦ by simp [finsetPrimeSubElem, A.norm_one]]
    exact hasSum_unique 1
  | insert p F hp ih =>
    rw [Finset.prod_insert hp]
    let e : (ℕ × (F → ℕ)) ≃ (↥(insert p F) → ℕ) :=
      { toFun := fun ⟨k, f⟩ q ↦
          if hqp : q.val = p then k else f ⟨q.val, (Finset.mem_insert.mp q.prop).resolve_left hqp⟩
        invFun := fun g ↦ (g ⟨p, Finset.mem_insert_self p F⟩,
          fun q ↦ g ⟨q.val, Finset.mem_insert_of_mem q.property⟩)
        left_inv := fun ⟨k, f⟩ ↦ by
          ext
          · simp
          · rename_i q; have hne : q.val ≠ p := fun h ↦ hp (h ▸ q.property); simp [hne]
        right_inv := fun g ↦ by
          ext q; by_cases hqp : q.val = p
          · have hq_eq : q = ⟨p, Finset.mem_insert_self p F⟩ := Subtype.ext hqp; subst hq_eq; simp
          · simp [hqp] }
    have hsplit : ∀ kf : ℕ × (F → ℕ), finsetPrimeSubElem A (insert p F) (e kf) =
        (p.val : G) ^ kf.1 * finsetPrimeSubElem A F kf.2 := by
      rintro ⟨k, f⟩; dsimp only [finsetPrimeSubElem]
      have hatt : (insert p F).attach = insert ⟨p, Finset.mem_insert_self p F⟩
          (F.attach.image fun q ↦ ⟨q.val, Finset.mem_insert_of_mem q.property⟩) := by
        ext ⟨q, hq⟩
        simp only [Finset.mem_attach, true_iff, Finset.mem_insert, Subtype.mk.injEq,
          Finset.mem_image]
        exact (Finset.mem_insert.mp hq).elim Or.inl fun hqF ↦ Or.inr ⟨⟨q, hqF⟩, trivial, rfl⟩
      have hnot_mem : (⟨p, Finset.mem_insert_self p F⟩ : ↥(insert p F)) ∉
          F.attach.image fun q ↦ ⟨q.val, Finset.mem_insert_of_mem q.property⟩ := by simp [hp]
      rw [hatt, Finset.prod_insert hnot_mem,
        Finset.prod_image (fun a _ b _ h ↦ Subtype.ext (Subtype.mk.inj h))]
      congr 1
      · simp [e]
      · refine Finset.prod_congr rfl fun q _ ↦ ?_
        have hne : q.val ≠ p := fun h ↦ hp (h ▸ q.property); simp [e, hne]
    have hgeom : HasSum (fun k : ℕ ↦ (A.norm (p.val ^ k) : ℂ) ^ (-s))
        (1 - (A.norm p.val : ℂ) ^ (-s))⁻¹ := by
      simp_rw [norm_prime_pow_cpow_neg]
      exact hasSum_geometric_of_norm_lt_one (prime_norm_cpow_norm_lt_one A hs p)
    have hgeom_norm : Summable (fun k : ℕ ↦ ‖(A.norm (p.val ^ k) : ℂ) ^ (-s)‖) := by
      refine hsum_zeta.norm.comp_injective fun k₁ k₂ heq ↦ ?_
      have h1 := congrArg (fun g ↦ A.primeExponent g p) heq
      simp only [A.primeExponent_pow, A.primeExponent_single p.property, ↓reduceIte, mul_one] at h1
      exact h1
    have hprod_has := hgeom.mul ih.2 (summable_mul_of_summable_norm hgeom_norm ih.1)
    rw [← e.hasSum_iff]; refine ⟨?_, ?_⟩
    · rw [← e.summable_iff]
      refine (Summable.mul_of_nonneg hgeom_norm ih.1 (fun _ ↦ norm_nonneg _)
        (fun _ ↦ norm_nonneg _)).congr fun kf ↦ ?_
      dsimp only [Function.comp_def]; rw [hsplit, hnorm_mul, Complex.norm_mul]
    · refine hprod_has.congr_fun fun kf ↦ ?_
      dsimp only [Function.comp_def]; rw [hsplit, hnorm_mul]

private lemma prod_one_sub_inv_eq_tsum (A : ArithmeticSemigroup G) {s : ℂ} (hs : 0 < s.re)
    (hsum_zeta : Summable fun g : G ↦ (A.norm g : ℂ) ^ (-s)) (F : Finset A.primes) :
    (∏ p ∈ F, (1 - (A.norm p.val : ℂ) ^ (-s))⁻¹) =
      ∑' f : F → ℕ, (A.norm (finsetPrimeSubElem A F f) : ℂ) ^ (-s) :=
  (prod_one_sub_inv_hasSum A hs hsum_zeta F).2.tsum_eq.symm

/-- **Euler product in exponential-logarithmic form**: for `Re s > 0` in the convergence
half-plane of `ζ_G(s)`, `exp (∑' p : A.primes, -log (1 - |p|^{-s})) = ζ_G(s)`. -/
theorem ArithmeticSemigroup.exp_tsum_neg_log_one_sub_eq_semigroupZeta
    (A : ArithmeticSemigroup G) {s : ℂ} (hs0 : 0 < s.re)
    (hsum_zeta : Summable fun g : G ↦ (A.norm g : ℂ) ^ (-s)) :
    Complex.exp (∑' p : A.primes, -Complex.log (1 - (A.norm p.val : ℂ) ^ (-s))) =
      semigroupZeta A s := by
  classical
  have hsum_prime : Summable fun p : A.primes ↦ (A.norm p.val : ℂ) ^ (-s) :=
    hsum_zeta.comp_injective Subtype.val_injective
  have hsum_log : Summable fun p : A.primes ↦ -Complex.log (1 - (A.norm p.val : ℂ) ^ (-s)) :=
    hsum_prime.clog_one_sub.neg
  have htendsto_exp : Tendsto
      (fun F : Finset A.primes ↦ ∏ p ∈ F, (1 - (A.norm p.val : ℂ) ^ (-s))⁻¹)
      atTop (𝓝 (Complex.exp (∑' p : A.primes, -Complex.log (1 - (A.norm p.val : ℂ) ^ (-s))))) := by
    have h1 := (Complex.continuous_exp.tendsto _).comp hsum_log.hasSum
    refine h1.congr fun F ↦ ?_
    dsimp only [Function.comp_def]; rw [Complex.exp_sum]
    refine Finset.prod_congr rfl fun p _ ↦ ?_
    have hne : 1 - (A.norm p.val : ℂ) ^ (-s) ≠ 0 := by
      intro h0
      have hnorm_lt := prime_norm_cpow_norm_lt_one A hs0 p
      rw [← sub_eq_zero.mp h0] at hnorm_lt; simp at hnorm_lt
    rw [Complex.exp_neg, Complex.exp_log hne]
  have htendsto_zeta : Tendsto
      (fun F : Finset A.primes ↦ ∏ p ∈ F, (1 - (A.norm p.val : ℂ) ^ (-s))⁻¹)
      atTop (𝓝 (semigroupZeta A s)) := by
    rw [Metric.tendsto_atTop]; intro ε hε
    have hsum_norm : Summable fun g : G ↦ ‖(A.norm g : ℂ) ^ (-s)‖ := hsum_zeta.norm
    obtain ⟨S, hS⟩ := Metric.tendsto_atTop.mp hsum_norm.hasSum (ε / 2) (half_pos hε)
    have hS_bound :
        ∑' g : G, ‖(A.norm g : ℂ) ^ (-s)‖ - ∑ g ∈ S, ‖(A.norm g : ℂ) ^ (-s)‖ < ε / 2 := by
      have h1 := hS S le_rfl
      rw [Real.dist_eq, abs_of_nonpos (sub_nonpos.mpr
        (hsum_norm.sum_le_tsum S (fun _ _ ↦ norm_nonneg _)))] at h1; linarith
    let F₀ : Finset A.primes := S.biUnion fun g ↦ (A.factorization g).support
    refine ⟨F₀, fun F hF ↦ ?_⟩
    rw [prod_one_sub_inv_eq_tsum A hs0 hsum_zeta F, semigroupZeta_def, dist_eq_norm]
    have hsub_range : (S : Set G) ⊆ Set.range (finsetPrimeSubElem A F) := by
      intro g hg
      refine ⟨fun p ↦ A.primeExponent g p.val, ?_⟩
      dsimp only [finsetPrimeSubElem]
      have hsupp : (A.factorization g).support ⊆ F := fun q hq ↦
        hF (Finset.mem_biUnion.mpr ⟨g, Finset.mem_coe.mp hg, hq⟩)
      conv_rhs => rw [← A.prod_prime_pow_primeExponent g]
      rw [Finset.prod_attach F (fun q : A.primes ↦ (q.val : G) ^ A.primeExponent g q)]
      refine (Finset.prod_subset hsupp fun q _ hq_not ↦ ?_).symm
      rw [ArithmeticSemigroup.primeExponent_def, Finsupp.notMem_support_iff.mp hq_not, pow_zero]
    rw [show (∑' f : F → ℕ, (A.norm (finsetPrimeSubElem A F f) : ℂ) ^ (-s)) =
      ∑' g : G, (Set.range (finsetPrimeSubElem A F)).indicator
        (fun g ↦ (A.norm g : ℂ) ^ (-s)) g by
      rw [← (finsetPrimeSubElem_injective A F).tsum_eq
        (f := (Set.range (finsetPrimeSubElem A F)).indicator fun g ↦ (A.norm g : ℂ) ^ (-s))]
      · congr 1; ext f
        exact (Set.indicator_of_mem (Set.mem_range_self f)
          (fun g : G ↦ (A.norm g : ℂ) ^ (-s))).symm
      · intro g hg; by_contra hnot
        exact hg (Set.indicator_of_notMem hnot (fun g : G ↦ (A.norm g : ℂ) ^ (-s)))]
    have hind_sum : Summable fun g : G ↦
        (Set.range (finsetPrimeSubElem A F)).indicator (fun g ↦ (A.norm g : ℂ) ^ (-s)) g :=
      hsum_zeta.indicator _
    rw [← hind_sum.tsum_sub hsum_zeta]
    have hdiff_bound : ‖∑' g : G,
        ((Set.range (finsetPrimeSubElem A F)).indicator (fun g ↦ (A.norm g : ℂ) ^ (-s)) g -
          (A.norm g : ℂ) ^ (-s))‖ ≤
        ∑' g : G, ‖(A.norm g : ℂ) ^ (-s)‖ - ∑ g ∈ S, ‖(A.norm g : ℂ) ^ (-s)‖ := by
      have hsub_sum : Summable fun g : G ↦
          ‖(Set.range (finsetPrimeSubElem A F)).indicator (fun g ↦ (A.norm g : ℂ) ^ (-s)) g -
            (A.norm g : ℂ) ^ (-s)‖ := (hind_sum.sub hsum_zeta).norm
      refine (norm_tsum_le_tsum_norm hsub_sum).trans ?_
      have hrest : Summable fun g : G ↦ if g ∈ S then 0 else ‖(A.norm g : ℂ) ^ (-s)‖ :=
        hsum_norm.of_nonneg_of_le (fun _ ↦ by split_ifs <;> positivity)
          fun g ↦ by split_ifs <;> simp [norm_nonneg]
      refine (hsub_sum.tsum_le_tsum (fun g ↦ ?_) hrest).trans_eq ?_
      · by_cases hgS : g ∈ S
        · simp [hgS, Set.indicator_of_mem (hsub_range (Finset.mem_coe.mpr hgS))]
        · simp only [hgS, ↓reduceIte]
          by_cases hgR : g ∈ Set.range (finsetPrimeSubElem A F) <;>
            simp [Set.indicator_of_mem, Set.indicator_of_notMem, hgR]
      · have hadd := hsum_norm.sum_add_tsum_compl (s := S)
        have hcompl : (∑' x : ↥(S : Set G)ᶜ, ‖(A.norm x.val : ℂ) ^ (-s)‖) =
            ∑' g : G, if g ∈ S then 0 else ‖(A.norm g : ℂ) ^ (-s)‖ := by
          rw [tsum_subtype (S : Set G)ᶜ fun g ↦ ‖(A.norm g : ℂ) ^ (-s)‖]
          congr 1; ext g; simp [Set.indicator_apply]
        linarith
    linarith
  exact tendsto_nhds_unique htendsto_exp htendsto_zeta

/-- For `Re s > 0` in the convergence half-plane of `ζ_G(s)`, `ζ_G(s) ≠ 0`. -/
theorem ArithmeticSemigroup.semigroupZeta_ne_zero (A : ArithmeticSemigroup G) {s : ℂ}
    (hs0 : 0 < s.re) (hsum_zeta : Summable fun g : G ↦ (A.norm g : ℂ) ^ (-s)) :
    semigroupZeta A s ≠ 0 := by
  rw [← A.exp_tsum_neg_log_one_sub_eq_semigroupZeta hs0 hsum_zeta]; exact Complex.exp_ne_zero _

/-- **Euler product in exponential-logarithmic form**: for `Re s > δ`,
`exp (∑' p : A.primes, -log (1 - |p|^{-s})) = ζ_G(s)`. -/
theorem ArithmeticSemigroup.SatisfiesAxiomA.exp_tsum_neg_log_one_sub_eq_semigroupZeta
    {A : ArithmeticSemigroup G} {A₀ δ η : ℝ}
    (h : A.SatisfiesAxiomA A₀ δ η) {s : ℂ} (hs : δ < s.re) :
    Complex.exp (∑' p : A.primes, -Complex.log (1 - (A.norm p.val : ℂ) ^ (-s))) =
      semigroupZeta A s :=
  A.exp_tsum_neg_log_one_sub_eq_semigroupZeta (h.2.1.trans hs) (h.summable_norm_cpow_neg hs)

/-- For `Re s > δ`, `ζ_G(s) ≠ 0`. -/
theorem ArithmeticSemigroup.SatisfiesAxiomA.semigroupZeta_ne_zero
    {A : ArithmeticSemigroup G} {A₀ δ η : ℝ}
    (h : A.SatisfiesAxiomA A₀ δ η) {s : ℂ} (hs : δ < s.re) : semigroupZeta A s ≠ 0 :=
  A.semigroupZeta_ne_zero (h.2.1.trans hs) (h.summable_norm_cpow_neg hs)

/-- **The `3-4-1` inequality for `ζ_G`**: under Axiom A with exponent `δ > 0`, for every real
`σ > δ` and `t : ℝ`, `1 ≤ ‖ζ_G(σ)^3 * ζ_G(σ + it)^4 * ζ_G(σ + 2it)‖`. -/
theorem ArithmeticSemigroup.SatisfiesAxiomA.norm_semigroupZeta_threeFourOne_ge_one
    {A : ArithmeticSemigroup G} {A₀ δ η : ℝ} (h : A.SatisfiesAxiomA A₀ δ η)
    {σ : ℝ} (hσ : δ < σ) (t : ℝ) :
    1 ≤ ‖semigroupZeta A (σ : ℂ) ^ 3 * semigroupZeta A ((σ : ℂ) + Complex.I * t) ^ 4 *
      semigroupZeta A ((σ : ℂ) + 2 * Complex.I * t)‖ := by
  have hσ₀ : 0 < σ := h.2.1.trans hσ
  have hs₀ : δ < (σ : ℂ).re := by simpa using hσ
  have hs₁ : δ < ((σ : ℂ) + Complex.I * t).re := by simp [hσ]
  have hs₂ : δ < ((σ : ℂ) + 2 * Complex.I * t).re := by simp [hσ]
  rw [← h.exp_tsum_neg_log_one_sub_eq_semigroupZeta hs₀,
    ← h.exp_tsum_neg_log_one_sub_eq_semigroupZeta hs₁,
    ← h.exp_tsum_neg_log_one_sub_eq_semigroupZeta hs₂,
    ← exp_natCast_mul, ← exp_natCast_mul, ← Complex.exp_add, ← Complex.exp_add,
    Complex.norm_exp, Real.one_le_exp_iff]
  have hL₀ := summable_neg_log_one_sub_prime h hs₀
  have hL₁ := summable_neg_log_one_sub_prime h hs₁
  have hL₂ := summable_neg_log_one_sub_prime h hs₂
  have hL_comb := ((hL₀.mul_left ((3 : ℕ) : ℂ)).add (hL₁.mul_left ((4 : ℕ) : ℂ))).add hL₂
  rw [← hL₀.tsum_mul_left ((3 : ℕ) : ℂ), ← hL₁.tsum_mul_left ((4 : ℕ) : ℂ),
    ← (hL₀.mul_left ((3 : ℕ) : ℂ)).tsum_add (hL₁.mul_left ((4 : ℕ) : ℂ)),
    ← ((hL₀.mul_left ((3 : ℕ) : ℂ)).add (hL₁.mul_left ((4 : ℕ) : ℂ))).tsum_add hL₂,
    Complex.re_tsum hL_comb]
  refine tsum_nonneg fun p ↦ ?_
  rw [Complex.add_re, Complex.add_re, Nat.cast_ofNat, Nat.cast_ofNat]
  simp only [Complex.mul_re, re_ofNat, im_ofNat, zero_mul, sub_zero]
  set a : ℝ := (A.norm p.val) ^ (-σ)
  set z : ℂ := (A.norm p.val : ℂ) ^ (-(Complex.I * t))
  have ha₀ : 0 ≤ a := Real.rpow_nonneg (A.norm_pos p.val).le _
  have ha₁ : a < 1 := Real.rpow_lt_one_of_one_lt_of_neg (A.one_lt_norm_prime p.prop) (by linarith)
  have hz_norm : ‖z‖ ≤ 1 := by rw [Complex.norm_cpow_eq_rpow_re_of_pos (A.norm_pos p.val)]; simp
  have hne : (A.norm p.val : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr (A.norm_pos p.val).ne'
  rw [show (A.norm p.val : ℂ) ^ (-(σ : ℂ)) = (a : ℂ) by
      rw [Complex.ofReal_cpow (A.norm_pos p.val).le]; push_cast; ring_nf,
    show (A.norm p.val : ℂ) ^ (-((σ : ℂ) + Complex.I * t)) = (a : ℂ) * z by
      rw [Complex.ofReal_cpow
          (A.norm_pos p.val).le, ← Complex.cpow_add _ _ hne]; push_cast; ring_nf,
    show (A.norm p.val : ℂ) ^ (-((σ : ℂ) + 2 * Complex.I * t)) = (a : ℂ) * z ^ 2 by
      rw [Complex.ofReal_cpow (A.norm_pos p.val).le, ← Complex.cpow_nat_mul,
        ← Complex.cpow_add _ _ hne]; push_cast; ring_nf]
  exact TauCeti.LSeries.threeFourOne_re_neg_log_one_sub_nonneg ha₀ ha₁ hz_norm

/-- **Meromorphic continuation and `3-4-1` boundary nonvanishing**: under Axiom A, there exists a
function `Z : ℂ → ℂ` holomorphic on `{s | η < s.re} \ {δ}`, agreeing with `ζ_G(s)` on
`{s | δ < s.re}`, having a simple pole of residue `A₀ * δ` at `s = δ`, and satisfying `Z(s) ≠ 0`
for all `s` with `Re s ≥ δ` (`s ≠ δ`). -/
theorem ArithmeticSemigroup.SatisfiesAxiomA.exists_meromorphicExtension_semigroupZeta
    {A : ArithmeticSemigroup G} {A₀ δ η : ℝ} (h : A.SatisfiesAxiomA A₀ δ η) : ∃ Z : ℂ → ℂ,
      DifferentiableOn ℂ Z ({s : ℂ | η < s.re} \ {(δ : ℂ)}) ∧
      (∀ s : ℂ, δ < s.re → Z s = semigroupZeta A s) ∧
      (∃ H : ℂ → ℂ, DifferentiableOn ℂ H {s : ℂ | η < s.re} ∧
        ∀ s : ℂ, Z s = H s + ((A₀ * δ : ℝ) : ℂ) / (s - (δ : ℂ))) ∧
      (∀ s : ℂ, δ ≤ s.re → s ≠ (δ : ℂ) → Z s ≠ 0) := by
  have ⟨hA₀, hδ, _, hηδ, _⟩ := h
  obtain ⟨H, hH_diff, hH_eq⟩ := h.exists_differentiableOn_semigroupZeta_sub
  let Z : ℂ → ℂ := fun s ↦ H s + ((A₀ * δ : ℝ) : ℂ) / (s - (δ : ℂ))
  have hZ_diff : DifferentiableOn ℂ Z ({s : ℂ | η < s.re} \ {(δ : ℂ)}) :=
    (hH_diff.mono Set.sdiff_subset).add ((differentiableOn_const _).div
      (differentiableOn_id.sub (differentiableOn_const _)) fun _ hs ↦ sub_ne_zero.mpr hs.2)
  have hZ_eq : ∀ s : ℂ, δ < s.re → Z s = semigroupZeta A s := fun s hs ↦ by
    dsimp only [Z]; rw [hH_eq s hs]; ring
  refine ⟨Z, hZ_diff, hZ_eq, ⟨H, hH_diff, fun _ ↦ rfl⟩, fun s hs_re hs_ne ↦ ?_⟩
  rcases lt_or_eq_of_le hs_re with hlt | heq
  · rw [hZ_eq s hlt]; exact h.semigroupZeta_ne_zero hlt
  · have him_ne : s.im ≠ 0 := fun him0 ↦ hs_ne (Complex.ext (by simpa using heq.symm) him0)
    let t : ℝ := s.im / δ
    have ht_ne : t ≠ 0 := div_ne_zero him_ne hδ.ne'
    have hs_form : s = (δ : ℂ) * ((1 : ℂ) + Complex.I * (t : ℂ)) :=
      Complex.ext (by simp [heq]) (by dsimp only [t]; simp [mul_div_cancel₀ _ hδ.ne'])
    let f : ℂ → ℂ := fun z ↦ Z ((δ : ℂ) * z)
    have hopen : IsOpen ({w : ℂ | η < w.re} \ {(δ : ℂ)}) :=
      (isOpen_lt continuous_const Complex.continuous_re).sdiff isClosed_singleton
    have hmem1 : (δ : ℂ) * ((1 : ℂ) + Complex.I * (t : ℂ)) ∈
        {w : ℂ | η < w.re} \ {(δ : ℂ)} := by
      rw [← hs_form]; exact ⟨by change η < s.re; linarith, hs_ne⟩
    have hmem2 : (δ : ℂ) * ((1 : ℂ) + 2 * Complex.I * (t : ℂ)) ∈
        {w : ℂ | η < w.re} \ {(δ : ℂ)} := by
      have hre2 : ((δ : ℂ) * ((1 : ℂ) + 2 * Complex.I * (t : ℂ))).re = δ := by
        simp [Complex.mul_re, Complex.add_re]
      refine ⟨by change η < ((δ : ℂ) * _).re; linarith, fun h0 ↦ ?_⟩
      have him2 := congrArg Complex.im h0
      simp only [Complex.mul_im, Complex.ofReal_re, Complex.ofReal_im, Complex.add_im,
        Complex.one_im, Complex.mul_re, Complex.I_re, Complex.I_im, re_ofNat, im_ofNat,
        zero_mul, sub_zero, add_zero, zero_add, mul_zero, mul_one] at him2
      exact mul_ne_zero (mul_ne_zero two_ne_zero hδ.ne') ht_ne (by linarith)
    have hf₁ : DifferentiableAt ℝ f ((1 : ℂ) + Complex.I * (t : ℂ)) :=
      ((hZ_diff.differentiableAt (hopen.mem_nhds hmem1)).comp _
        ((differentiable_id.const_mul (δ : ℂ)).differentiableAt)).restrictScalars ℝ
    have hf₂ : ContinuousAt f ((1 : ℂ) + 2 * Complex.I * (t : ℂ)) :=
      (hZ_diff.differentiableAt (hopen.mem_nhds hmem2)).continuousAt.comp
        (continuous_const.mul continuous_id).continuousAt
    have hf₀ : (fun σ : ℝ ↦ f (σ : ℂ)) =O[𝓝[>] (1 : ℝ)] fun σ : ℝ ↦ (σ - 1)⁻¹ := by
      have hH_cont : ContinuousAt (fun σ : ℝ ↦ H ((δ : ℂ) * (σ : ℂ))) 1 :=
        (hH_diff.differentiableAt ((isOpen_lt continuous_const Complex.continuous_re).mem_nhds
          (by simp [hηδ]))).continuousAt.comp
          (continuous_const.mul Complex.continuous_ofReal).continuousAt
      refine (((hH_cont.tendsto.mono_left nhdsWithin_le_nhds).isBigO_one ℝ).trans
        (IsBigO.of_bound 1 ?_)).add (IsBigO.of_bound |A₀| ?_)
      · filter_upwards [Ioo_mem_nhdsGT (by norm_num : (1 : ℝ) < 2)] with σ hσ
        rw [Set.mem_Ioo] at hσ
        rw [Real.norm_of_nonneg (inv_nonneg.mpr (by linarith [hσ.1])), one_mul,
          Real.norm_of_nonneg zero_le_one]
        exact (one_le_inv₀ (by linarith [hσ.1])).mpr (by linarith [hσ.2])
      · filter_upwards [self_mem_nhdsWithin] with σ (hσ : 1 < σ)
        have heq_pole : ((A₀ * δ : ℝ) : ℂ) / ((δ : ℂ) * (σ : ℂ) - (δ : ℂ)) =
            ((A₀ * (σ - 1)⁻¹ : ℝ) : ℂ) := by
          push_cast; field_simp [hδ.ne', sub_ne_zero.mpr hσ.ne']
        rw [heq_pole, Complex.norm_real, Real.norm_eq_abs, abs_mul, Real.norm_eq_abs,
          abs_of_nonneg (inv_nonneg.mpr (sub_nonneg.mpr hσ.le))]
    have hbound : ∀ᶠ σ : ℝ in 𝓝[>] (1 : ℝ),
        1 ≤ ‖f (σ : ℂ) ^ 3 * f ((σ : ℂ) + Complex.I * (t : ℂ)) ^ 4 *
          f ((σ : ℂ) + 2 * Complex.I * (t : ℂ))‖ := by
      filter_upwards [self_mem_nhdsWithin] with σ (hσ : 1 < σ)
      have hre : δ < δ * σ := by nlinarith
      have h0 : (δ : ℂ) * (σ : ℂ) = ((δ * σ : ℝ) : ℂ) := by push_cast; ring
      have h1 : (δ : ℂ) * ((σ : ℂ) + Complex.I * (t : ℂ)) =
          ((δ * σ : ℝ) : ℂ) + Complex.I * (δ * t : ℝ) := by push_cast; ring
      have h2 : (δ : ℂ) * ((σ : ℂ) + 2 * Complex.I * (t : ℂ)) =
          ((δ * σ : ℝ) : ℂ) + 2 * Complex.I * (δ * t : ℝ) := by push_cast; ring
      dsimp only [f]
      rw [hZ_eq _ (by rw [h0]; simpa using hre), hZ_eq _ (by rw [h1]; simp [hre]),
        hZ_eq _ (by rw [h2]; simp [hre]), h0, h1, h2]
      exact h.norm_semigroupZeta_threeFourOne_ge_one hre (δ * t)
    rw [hs_form]; exact TauCeti.LSeries.ne_zero_of_threeFourOne hbound hf₀ hf₁ hf₂

end EulerProductAndNonvanishing

/-! ### Wiener--Ikehara Asymptotic and Knopfmacher's Prime Number Theorem -/

section PrimeNumberTheorem

variable {G : Type*} [CommMonoid G]

private lemma complex_exp_neg_mul_log_norm' (A : ArithmeticSemigroup G) {s : ℂ} (g : G) :
    Complex.exp (-s * (Real.log (A.norm g) : ℂ)) = (A.norm g : ℂ) ^ (-s) := by
  have hpos := A.norm_pos g
  rw [Complex.cpow_def_of_ne_zero (Complex.ofReal_ne_zero.mpr hpos.ne'),
    ← Complex.ofReal_log hpos.le, mul_comm (-s)]

private lemma hasDerivAt_tsum_neg_log_one_sub {A : ArithmeticSemigroup G} {A₀ δ η : ℝ}
    (h : A.SatisfiesAxiomA A₀ δ η) {s : ℂ} (hs : δ < s.re) : HasDerivAt
      (fun z : ℂ ↦ ∑' p : A.primes, -Complex.log (1 - (A.norm p.val : ℂ) ^ (-z)))
      (-(∑' g : G, (A.vonMangoldt g : ℂ) * (A.norm g : ℂ) ^ (-s))) s := by
  classical
  have hδ : 0 < δ := h.2.1
  set σ₀ : ℝ := (δ + s.re) / 2
  have hδσ₀ : δ < σ₀ := by dsimp [σ₀]; linarith
  have hσ₀s : σ₀ < s.re := by dsimp [σ₀]; linarith
  have hσ₀_pos : 0 < σ₀ := hδ.trans hδσ₀
  obtain ⟨q₀, hq₀1, hq₀_low⟩ := ArithmeticSemigroup.SatisfiesAxiomA.exists_lower_prime_norm A h
  have hq₀_pos : 0 < q₀ := zero_lt_one.trans hq₀1
  have hq₀_rpow_lt : q₀ ^ (-σ₀) < 1 := Real.rpow_lt_one_of_one_lt_of_neg hq₀1 (by linarith)
  have hden_pos : 0 < 1 - q₀ ^ (-σ₀) := sub_pos.mpr hq₀_rpow_lt
  let U : Set ℂ := {z : ℂ | σ₀ < z.re}
  have hU_open : IsOpen U := isOpen_lt continuous_const Complex.continuous_re
  have hU_conn : IsPreconnected U := Convex.isPreconnected fun x hx y hy a b ha hb hab ↦ by
    change σ₀ < (a • x + b • y).re; change σ₀ < x.re at hx; change σ₀ < y.re at hy
    simp only [Complex.add_re, Complex.real_smul, Complex.mul_re, Complex.ofReal_re,
      Complex.ofReal_im, zero_mul, sub_zero]
    by_cases ha0 : a = 0
    · subst ha0; simp only [zero_add] at hab; subst hab; simpa using hy
    · have ha_pos : 0 < a := lt_of_le_of_ne ha (Ne.symm ha0)
      nlinarith [show a * σ₀ + b * σ₀ = σ₀ by linear_combination σ₀ * hab]
  let g : A.primes → ℂ → ℂ := fun p z ↦ -Complex.log (1 - (A.norm p.val : ℂ) ^ (-z))
  let g' : A.primes → ℂ → ℂ := fun p z ↦
    -((Real.log (A.norm p.val) : ℂ) * (A.norm p.val : ℂ) ^ (-z) / (1 - (A.norm p.val : ℂ) ^ (-z)))
  let u : A.primes → ℝ :=
      fun p ↦ (1 - q₀ ^ (-σ₀))⁻¹ * (A.vonMangoldt p.val * (A.norm p.val) ^ (-σ₀))
  have hu_sum : Summable u := by
    refine (((h.summable_vonMangoldt_mul_norm_cpow_neg (s := (σ₀ : ℂ))
      (by simpa using hδσ₀)).norm.comp_injective Subtype.val_injective).mul_left
      (1 - q₀ ^ (-σ₀))⁻¹).congr fun p ↦ ?_
    dsimp only [Function.comp_def, u]
    rw [Complex.norm_mul, Complex.norm_real, Real.norm_of_nonneg (A.vonMangoldt_nonneg p.val),
      Complex.norm_cpow_eq_rpow_re_of_pos (A.norm_pos p.val), Complex.neg_re, Complex.ofReal_re]
  have hg_deriv : ∀ (p : A.primes) (z : ℂ), z ∈ U → HasDerivAt (g p) (g' p z) z := by
    intro p z hz
    have hlt1 : ‖(A.norm p.val : ℂ) ^ (-z)‖ < 1 :=
        prime_norm_cpow_norm_lt_one A (hσ₀_pos.trans hz) p
    have hslit : 1 - (A.norm p.val : ℂ) ^ (-z) ∈ Complex.slitPlane := by
      rw [Complex.mem_slitPlane_iff]; refine Or.inl ?_
      have hre := (Complex.abs_re_le_norm ((A.norm p.val : ℂ) ^ (-z))).trans_lt hlt1
      simp only [Complex.sub_re, Complex.one_re]; linarith [(abs_lt.mp hre).2]
    have hpow_deriv : HasDerivAt (fun w : ℂ ↦ (A.norm p.val : ℂ) ^ (-w))
        (-(Real.log (A.norm p.val) : ℂ) * (A.norm p.val : ℂ) ^ (-z)) z := by
      have h1 : HasDerivAt (fun w : ℂ ↦ -w * (Real.log (A.norm p.val) : ℂ))
          (-(Real.log (A.norm p.val) : ℂ)) z := by
        simpa using (hasDerivAt_id z).neg.mul_const (Real.log (A.norm p.val) : ℂ)
      exact (((Complex.hasDerivAt_exp (-z * (Real.log (A.norm p.val) : ℂ))).comp z h1).congr_deriv
        (by rw [complex_exp_neg_mul_log_norm']; ring)).congr_of_eventuallyEq
        (Eventually.of_forall fun w ↦ (complex_exp_neg_mul_log_norm' A p.val).symm)
    have hsub_deriv : HasDerivAt (fun w : ℂ ↦ 1 - (A.norm p.val : ℂ) ^ (-w))
        ((Real.log (A.norm p.val) : ℂ) * (A.norm p.val : ℂ) ^ (-z)) z :=
      ((hpow_deriv.neg.add_const (1 : ℂ)).congr_of_eventuallyEq
        (Eventually.of_forall fun w ↦ sub_eq_neg_add (1 : ℂ) _)).congr_deriv (by ring)
    convert ((Complex.hasDerivAt_log hslit).comp z hsub_deriv).neg using 1
    · rfl
    · dsimp only [g']; ring
  have hg_bound : ∀ (p : A.primes) (z : ℂ), z ∈ U → ‖g' p z‖ ≤ u p := by
    intro p z hz; have hz_gt : σ₀ < z.re := hz
    have hvm : A.vonMangoldt p.val = Real.log (A.norm p.val) := by
      simpa using A.vonMangoldt_prime_pow p.property le_rfl
    have hnorm_p : ‖(A.norm p.val : ℂ) ^ (-z)‖ ≤ (A.norm p.val) ^ (-σ₀) := by
      rw [Complex.norm_cpow_eq_rpow_re_of_pos (A.norm_pos p.val), Complex.neg_re]
      exact Real.rpow_le_rpow_of_exponent_le (A.one_lt_norm_prime p.property).le (by linarith)
    have hp_le_q₀ : (A.norm p.val) ^ (-σ₀) ≤ q₀ ^ (-σ₀) :=
      Real.rpow_le_rpow_of_nonpos hq₀_pos (hq₀_low p.val p.property).le (by linarith)
    have hden_ge : 1 - q₀ ^ (-σ₀) ≤ ‖1 - (A.norm p.val : ℂ) ^ (-z)‖ := by
      have htri := norm_sub_norm_le (1 : ℂ) ((A.norm p.val : ℂ) ^ (-z))
      rw [norm_one] at htri; linarith
    dsimp [g', u]
    rw [norm_neg, norm_div, norm_mul, Complex.norm_real, Real.norm_of_nonneg
      (Real.log_nonneg (A.one_lt_norm_prime p.property).le), ← hvm, mul_comm (1 - q₀ ^ (-σ₀))⁻¹]
    exact div_le_div₀ (mul_nonneg (A.vonMangoldt_nonneg p.val)
      (Real.rpow_nonneg (A.norm_pos p.val).le _))
      (mul_le_mul_of_nonneg_left hnorm_p (A.vonMangoldt_nonneg p.val)) hden_pos hden_ge
  refine (hasDerivAt_tsum_of_isPreconnected hu_sum hU_open hU_conn hg_deriv hg_bound
    hσ₀s (summable_neg_log_one_sub_prime h hs) hσ₀s).congr_deriv ?_
  have hs0 : 0 < s.re := hδ.trans hs
  have hsum_vm := h.summable_vonMangoldt_mul_norm_cpow_neg hs
  let embed : A.primes × ℕ → G := fun pk ↦ pk.1.val ^ (pk.2 + 1)
  have hembed_inj : Function.Injective embed := by
    rintro ⟨p₁, k₁⟩ ⟨p₂, k₂⟩ heq
    have hp_eq : p₁ = p₂ := by
      by_contra hne; have h1 := congrArg (fun g ↦ A.primeExponent g p₁) heq
      simp only [embed, A.primeExponent_pow, A.primeExponent_single p₁.property,
        A.primeExponent_single p₂.property, ↓reduceIte, mul_one, mul_zero, Ne.symm hne] at h1; omega
    subst hp_eq; have h1 := congrArg (fun g ↦ A.primeExponent g p₁) heq
    simp only [embed, A.primeExponent_pow, A.primeExponent_single p₁.property, ↓reduceIte,
        mul_one] at h1
    exact Prod.ext rfl (by omega)
  rw [show (∑' g : G, (A.vonMangoldt g : ℂ) * (A.norm g : ℂ) ^ (-s)) =
      ∑' pk : A.primes × ℕ,
        ((fun g : G ↦ (A.vonMangoldt g : ℂ) * (A.norm g : ℂ) ^ (-s)) ∘ embed) pk from (by
    symm; dsimp only [Function.comp_def]
    rw [hembed_inj.tsum_eq (f := fun g : G ↦ (A.vonMangoldt g : ℂ) * (A.norm g : ℂ) ^ (-s))]
    intro g hg
    have hvm_ne : A.vonMangoldt g ≠ 0 := fun h0 ↦ by simp [h0] at hg
    obtain ⟨p, hp, m, hm, rfl⟩ : ∃ p ∈ A.primes, ∃ m : ℕ, 1 ≤ m ∧ p ^ m = g := by
      by_contra hno; exact hvm_ne (A.vonMangoldt_eq_zero_of_not_prime_pow hno)
    obtain ⟨k, rfl⟩ := Nat.exists_eq_succ_of_ne_zero (Nat.pos_iff_ne_zero.mp hm)
    exact ⟨((⟨p, hp⟩ : A.primes), k), rfl⟩),
    (hsum_vm.comp_injective hembed_inj).tsum_prod, ← tsum_neg]
  refine tsum_congr fun p ↦ ?_; dsimp [g', embed]
  simp_rw [show ∀ k : ℕ, (A.vonMangoldt (p.val ^ (k + 1)) : ℂ) * (A.norm (p.val ^ (k +
      1)) : ℂ) ^ (-s) =
      ((Real.log (A.norm p.val) : ℂ) * (A.norm p.val : ℂ) ^ (-s)) * ((A.norm p.val : ℂ) ^ (-s)) ^ k
      from fun k ↦ by
    rw [A.vonMangoldt_prime_pow p.prop (Nat.succ_pos k), norm_prime_pow_cpow_neg, pow_succ']; ring]
  rw [((hasSum_geometric_of_norm_lt_one (prime_norm_cpow_norm_lt_one A hs0 p)).mul_left
    ((Real.log (A.norm p.val) : ℂ) * (A.norm p.val : ℂ) ^ (-s))).tsum_eq, div_eq_mul_inv]

/-- **Wiener--Ikehara asymptotic for `ψ_G`**: under Axiom A with exponent `δ > 0`,
`ψ_G(x) / x ^ δ → 1 / δ` as `x → ∞`. -/
theorem ArithmeticSemigroup.SatisfiesAxiomA.tendsto_chebyshevPsi_div_rpow
    {A : ArithmeticSemigroup G} {A₀ δ η : ℝ} (h : A.SatisfiesAxiomA A₀ δ η) :
    Tendsto (fun x : ℝ ↦ A.chebyshevPsi x / x ^ δ) atTop (𝓝 (1 / δ)) := by
  have ⟨hA₀, hδ, _, hηδ, _⟩ := h
  obtain ⟨Z, hZ_diff, hZ_eq, ⟨H, hH_diff, hZ_H⟩, hZ_ne⟩ :=
    h.exists_meromorphicExtension_semigroupZeta
  let W : ℂ → ℂ := fun s ↦ (s - (δ : ℂ)) * H s + ((A₀ * δ : ℝ) : ℂ)
  have hopen_η : IsOpen {s : ℂ | η < s.re} := isOpen_lt continuous_const Complex.continuous_re
  have hW_diff : DifferentiableOn ℂ W {s : ℂ | η < s.re} :=
    ((differentiableOn_id.sub (differentiableOn_const _)).mul hH_diff).add
      (differentiableOn_const _)
  have hW_deriv_cont : ContinuousOn (deriv W) {s : ℂ | η < s.re} :=
    (hW_diff.deriv hopen_η).continuousOn
  have hW_eq_mul : ∀ s : ℂ, s ≠ (δ : ℂ) → W s = (s - (δ : ℂ)) * Z s := fun s hs_ne ↦ by
    dsimp [W]; rw [hZ_H s]; field_simp [sub_ne_zero.mpr hs_ne]
  have hW_ne : ∀ s : ℂ, δ ≤ s.re → W s ≠ 0 := fun s hs_re ↦ by
    by_cases hsd : s = (δ : ℂ)
    · subst hsd; dsimp [W]; simp [hA₀.ne', hδ.ne']
    · rw [hW_eq_mul s hsd]; exact mul_ne_zero (sub_ne_zero.mpr hsd) (hZ_ne s hs_re hsd)
  let g : ℂ → ℂ := fun s ↦ -((1 : ℂ) / ((δ : ℂ) * s) + deriv W s / (s * W s))
  have hg_cont : ContinuousOn g {s : ℂ | δ ≤ s.re ∧ s.re ≤ δ + 1} := by
    have hsub : {s : ℂ | δ ≤ s.re ∧ s.re ≤ δ + 1} ⊆ {s : ℂ | η < s.re} :=
      fun _ hs ↦ hηδ.trans_le hs.1
    have hs_ne0 : ∀ s ∈ {s : ℂ | δ ≤ s.re ∧ s.re ≤ δ + 1}, s ≠ 0 :=
      fun s hs h0 ↦ by simp [h0] at hs; linarith
    refine ContinuousOn.neg (ContinuousOn.add
      (continuousOn_const.div (continuousOn_const.mul continuousOn_id) fun s hs ↦
        mul_ne_zero (Complex.ofReal_ne_zero.mpr hδ.ne') (hs_ne0 s hs))
      ((hW_deriv_cont.mono hsub).div (continuousOn_id.mul (hW_diff.continuousOn.mono hsub))
        fun s hs ↦ mul_ne_zero (hs_ne0 s hs) (hW_ne s hs.1)))
  have hg_eq : ∀ s : ℂ, δ < s.re → s.re ≤ δ + 1 →
      (∫ u : ℝ in Ioi (0 : ℝ), (A.chebyshevPsi (Real.exp u) : ℂ) * Complex.exp (-s * (u : ℂ))) -
        ((1 / δ : ℝ) : ℂ) / (s - (δ : ℂ)) = g s := by
    intro s hs _
    have hs0 : s ≠ 0 := fun h0 ↦ by simp [h0] at hs; linarith
    have hsd : s ≠ (δ : ℂ) := fun h0 ↦ by have := congrArg Complex.re h0; simp at this; linarith
    have hopen_δ : IsOpen {z : ℂ | δ < z.re} := isOpen_lt continuous_const Complex.continuous_re
    have hzeta_deriv : HasDerivAt (semigroupZeta A)
        (-semigroupZeta A s * ∑' g : G, (A.vonMangoldt g : ℂ) * (A.norm g : ℂ) ^ (-s)) s := by
      have h1 := (Complex.hasDerivAt_exp _).comp s (hasDerivAt_tsum_neg_log_one_sub h hs)
      have heq_fun : (fun z : ℂ ↦ Complex.exp (∑' p : A.primes,
          -Complex.log (1 - (A.norm p.val : ℂ) ^ (-z)))) =ᶠ[𝓝 s] semigroupZeta A :=
        Filter.eventually_of_mem (hopen_δ.mem_nhds hs)
          fun _ hz ↦ h.exp_tsum_neg_log_one_sub_eq_semigroupZeta hz
      have h1' : HasDerivAt (semigroupZeta A) _ s := h1.congr_of_eventuallyEq heq_fun.symm
      rw [h.exp_tsum_neg_log_one_sub_eq_semigroupZeta hs] at h1'; exact h1'.congr_deriv (by ring)
    have hZ_deriv : HasDerivAt Z
        (-Z s * ∑' g : G, (A.vonMangoldt g : ℂ) * (A.norm g : ℂ) ^ (-s)) s := by
      rw [hZ_eq s hs]; exact hzeta_deriv.congr_of_eventuallyEq
        (Filter.eventually_of_mem (hopen_δ.mem_nhds hs) fun _ hz ↦ hZ_eq _ hz)
    have hW_deriv : HasDerivAt W (Z s + (s - (δ : ℂ)) *
        (-Z s * ∑' g : G, (A.vonMangoldt g : ℂ) * (A.norm g : ℂ) ^ (-s))) s := by
      have h1 := ((hasDerivAt_id s).sub_const (δ : ℂ)).mul hZ_deriv
      have heq_fun : ((fun z : ℂ ↦ id z - (δ : ℂ)) * Z) =ᶠ[𝓝 s] W :=
        Filter.eventually_of_mem (hopen_δ.mem_nhds hs) fun z (hz : δ < z.re) ↦
          (hW_eq_mul z fun h0 ↦ by have := congrArg Complex.re h0; simp at this; linarith).symm
      exact (h1.congr_of_eventuallyEq heq_fun.symm).congr_deriv (by simp)
    dsimp only [g]
    rw [h.integral_chebyshevPsi_exp_eq hs, hW_deriv.deriv, hW_eq_mul s hsd]
    push_cast; field_simp [hδ.ne', hs0, sub_ne_zero.mpr hsd, hZ_ne s hs.le hsd]; ring
  have hS_int : ∀ σ ∈ Ioo δ (δ + 1),
      IntegrableOn (fun u : ℝ ↦ Real.exp (-σ * u) * A.chebyshevPsi (Real.exp u)) (Ioi (0 : ℝ)) := by
    intro σ hσ
    obtain ⟨C₀, _, hbound⟩ := ArithmeticSemigroup.SatisfiesAxiomA.exists_elemCount_le_mul_rpow A h
    have hε : 0 < (σ - δ) / 2 := by linarith [hσ.1]
    refine ((integrableOn_exp_mul_Ioi (a := -((σ - δ) / 2)) (by linarith) 0).const_mul
      (C₀ / ((σ - δ) / 2))).mono' ((Continuous.aestronglyMeasurable (by fun_prop)).mul
        ((Monotone.measurable fun _ _ hu ↦
          A.chebyshevPsi_mono (Real.exp_le_exp.mpr hu)).aestronglyMeasurable)) ?_
    filter_upwards [ae_restrict_mem measurableSet_Ioi] with u (hu : 0 < u)
    rw [Real.norm_of_nonneg (mul_nonneg (Real.exp_pos _).le (A.chebyshevPsi_nonneg _))]
    have hpsi_le : A.chebyshevPsi (Real.exp u) ≤ u * (A.elemCount (Real.exp u) : ℝ) := by
      rw [ArithmeticSemigroup.chebyshevPsi_def]
      calc ∑ g ∈ A.elemFinset (Real.exp u), A.vonMangoldt g
          ≤ ∑ _g ∈ A.elemFinset (Real.exp u), u := Finset.sum_le_sum fun g hg ↦
            (A.vonMangoldt_le_log_norm g).trans
              ((Real.log_le_log (A.norm_pos g) (A.mem_elemFinset.mp hg)).trans_eq (Real.log_exp u))
        _ = u * (A.elemCount (Real.exp u) : ℝ) := by
            rw [Finset.sum_const, ArithmeticSemigroup.elemCount_def, nsmul_eq_mul, mul_comm]
    have hcount_le : (A.elemCount (Real.exp u) : ℝ) ≤ C₀ * Real.exp (δ * u) := by
      have h1 := hbound (Real.exp u) (Real.one_le_exp hu.le)
      rwa [← Real.exp_mul, mul_comm u δ] at h1
    have hu_le : u ≤ (1 / ((σ - δ) / 2)) * Real.exp (((σ - δ) / 2) * u) := by
      have h1 := Real.add_one_le_exp (((σ - δ) / 2) * u)
      rw [one_div, inv_mul_eq_div, le_div_iff₀ hε, mul_comm]; linarith
    have hexp : Real.exp (-σ * u) * (Real.exp (((σ - δ) / 2) * u) * Real.exp (δ * u)) =
        Real.exp (-((σ - δ) / 2) * u) := by rw [← Real.exp_add, ← Real.exp_add]; congr 1; ring
    calc Real.exp (-σ * u) * A.chebyshevPsi (Real.exp u)
        ≤ Real.exp (-σ * u) * (u * (C₀ * Real.exp (δ * u))) :=
          mul_le_mul_of_nonneg_left (hpsi_le.trans (mul_le_mul_of_nonneg_left hcount_le hu.le))
            (Real.exp_pos _).le
      _ ≤ Real.exp (-σ * u) *
            (((1 / ((σ - δ) / 2)) * Real.exp (((σ - δ) / 2) * u)) * (C₀ * Real.exp (δ * u))) :=
          mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right hu_le (by positivity))
            (Real.exp_pos _).le
      _ = (C₀ / ((σ - δ) / 2)) * Real.exp (-((σ - δ) / 2) * u) := by rw [← hexp]; ring
  exact (LaplaceTransform.wiener_ikehara_monotoneOn
    (S := fun u : ℝ ↦ A.chebyshevPsi (Real.exp u)) (a := δ) (δ := 1) (A := 1 / δ) (g := g)
    hδ zero_lt_one (fun u _ ↦ A.chebyshevPsi_nonneg _)
    (fun u₁ _ u₂ _ hu ↦ A.chebyshevPsi_mono (Real.exp_le_exp.mpr hu))
    hS_int hg_cont hg_eq |>.comp Real.tendsto_log_atTop).congr' (by
    filter_upwards [eventually_gt_atTop (0 : ℝ)] with x hx; dsimp only [Function.comp_def]
    rw [Real.exp_log hx, Real.rpow_def_of_pos hx, div_eq_mul_inv, ← Real.exp_neg, mul_comm]
    ring_nf)

/-- Under Axiom A with exponent `δ > 0`, `ϑ_G(x) / x ^ δ → 1 / δ` as `x → ∞`. -/
theorem ArithmeticSemigroup.SatisfiesAxiomA.tendsto_chebyshevTheta_div_rpow
    {A : ArithmeticSemigroup G} {A₀ δ η : ℝ} (h : A.SatisfiesAxiomA A₀ δ η) :
    Tendsto (fun x : ℝ ↦ A.chebyshevTheta x / x ^ δ) atTop (𝓝 (1 / δ)) := by
  have hδ : 0 < δ := h.2.1
  obtain ⟨C₀, _, hbound⟩ := ArithmeticSemigroup.SatisfiesAxiomA.exists_elemCount_le_mul_rpow A h
  obtain ⟨q₀, hq₀1, hq₀_low⟩ := ArithmeticSemigroup.SatisfiesAxiomA.exists_lower_prime_norm A h
  have hlogq₀ : 0 < Real.log q₀ := Real.log_pos hq₀1
  have hdiff_zero : Tendsto
      (fun x : ℝ ↦ (A.chebyshevPsi x - A.chebyshevTheta x) / x ^ δ) atTop (𝓝 0) := by
    refine tendsto_zero_iff_norm_tendsto_zero.mpr (squeeze_zero_norm' (a := fun x : ℝ ↦
      (C₀ / Real.log q₀) * ((Real.log x) ^ 2 / x ^ (δ / 2))) ?_ ?_)
    · filter_upwards [eventually_ge_atTop (4 : ℝ)] with x hx
      have hx_pos : 0 < x := by linarith
      have hdiff := A.chebyshevPsi_sub_chebyshevTheta_le hq₀1
        (fun p hp ↦ (hq₀_low p hp).le) (by linarith)
      have hprime_le : (A.primeCount (Real.sqrt x) : ℝ) ≤ (A.elemCount (Real.sqrt x) : ℝ) := by
        exact_mod_cast A.primeCount_le_elemCount (Real.sqrt x)
      have hsqrt_le : (A.elemCount (Real.sqrt x) : ℝ) ≤ C₀ * (Real.sqrt x) ^ δ :=
        hbound (Real.sqrt x) (Real.one_le_sqrt.mpr (by linarith))
      have hsqrt_pow : (Real.sqrt x) ^ δ = x ^ (δ / 2) := by
        rw [Real.sqrt_eq_rpow, ← Real.rpow_mul hx_pos.le]; congr 1; ring
      have hsplit : x ^ δ = x ^ (δ / 2) * x ^ (δ / 2) := by
        rw [← Real.rpow_add hx_pos]; congr 1; ring
      rw [norm_norm, Real.norm_eq_abs, abs_of_nonneg (div_nonneg
        (sub_nonneg.mpr (A.chebyshevTheta_le_chebyshevPsi x)) (Real.rpow_nonneg hx_pos.le _))]
      calc (A.chebyshevPsi x - A.chebyshevTheta x) / x ^ δ
          ≤ ((Real.log x / Real.log q₀) * Real.log x *
              (A.primeCount (Real.sqrt x) : ℝ)) / x ^ δ := by gcongr
        _ ≤ ((Real.log x / Real.log q₀) * Real.log x * (C₀ * x ^ (δ / 2))) /
              (x ^ (δ / 2) * x ^ (δ / 2)) := by
            have hcoeff_nn : 0 ≤ (Real.log x / Real.log q₀) * Real.log x :=
              mul_nonneg (div_nonneg (Real.log_nonneg (by linarith)) hlogq₀.le)
                (Real.log_nonneg (by linarith))
            conv_lhs => rw [hsplit]
            rw [← hsqrt_pow]
            exact div_le_div_of_nonneg_right
              (mul_le_mul_of_nonneg_left (hprime_le.trans hsqrt_le) hcoeff_nn)
              (mul_nonneg (Real.rpow_nonneg (Real.sqrt_nonneg x) _)
                (Real.rpow_nonneg (Real.sqrt_nonneg x) _))
        _ = (C₀ / Real.log q₀) * ((Real.log x) ^ 2 / x ^ (δ / 2)) := by
            have hne : x ^ (δ / 2) ≠ 0 := (Real.rpow_pos_of_pos hx_pos _).ne'
            field_simp [hlogq₀.ne', hne]
    · have h0 := (isLittleO_log_rpow_atTop (by linarith : 0 < δ / 4)).tendsto_div_nhds_zero
      have hsq : Tendsto (fun x : ℝ ↦ (Real.log x) ^ 2 / x ^ (δ / 2)) atTop (𝓝 0) := by
        have hmul := h0.mul h0; rw [mul_zero] at hmul; refine hmul.congr' ?_
        filter_upwards [eventually_gt_atTop (0 : ℝ)] with x hx
        change (Real.log x / x ^ (δ / 4)) * (Real.log x / x ^ (δ / 4)) = _
        rw [div_mul_div_comm, ← sq, ← Real.rpow_add hx]; congr 2; ring
      simpa using hsq.const_mul (C₀ / Real.log q₀)
  have hsub := h.tendsto_chebyshevPsi_div_rpow.sub hdiff_zero
  rw [sub_zero] at hsub; exact hsub.congr fun x ↦ by ring

/-- **Knopfmacher's Prime Number Theorem (limit form)**: under Axiom A with exponent `δ > 0`,
`π_G(x) * log x / x ^ δ → 1 / δ` as `x → ∞`. -/
theorem ArithmeticSemigroup.SatisfiesAxiomA.tendsto_primeCount_mul_log_div_rpow
    {A : ArithmeticSemigroup G} {A₀ δ η : ℝ} (h : A.SatisfiesAxiomA A₀ δ η) :
    Tendsto (fun x : ℝ ↦ (A.primeCount x : ℝ) * Real.log x / x ^ δ) atTop (𝓝 (1 / δ)) := by
  have hδ : 0 < δ := h.2.1
  obtain ⟨C_θ, hCθ_pos, hCθ⟩ := exists_bdd_mul_rpow_of_tendsto_div zero_lt_two hδ
    (fun _ _ _ _ ht12 ↦ chebyshevTheta_mono A ht12) h.tendsto_chebyshevTheta_div_rpow
  let C_init : ℝ := (A.primeCount 2 : ℝ) - A.chebyshevTheta 2 / Real.log 2
  have hrem_zero : Tendsto
      (fun x : ℝ ↦ C_init * (Real.log x / x ^ δ) + (Real.log x / x ^ δ) *
        ∫ t : ℝ in (2 : ℝ)..x, A.chebyshevTheta t / (t * (Real.log t) ^ 2)) atTop (𝓝 0) := by
    have hlog2 : 0 < Real.log 2 := Real.log_pos one_lt_two
    have h1 : Tendsto (fun x : ℝ ↦ C_init * (Real.log x / x ^ δ)) atTop (𝓝 0) := by
      simpa using ((isLittleO_log_rpow_atTop hδ).tendsto_div_nhds_zero).const_mul C_init
    have h2 : Tendsto
        (fun x : ℝ ↦ (Real.log x / x ^ δ) *
          ∫ t : ℝ in (2 : ℝ)..x, A.chebyshevTheta t / (t * (Real.log t) ^ 2)) atTop (𝓝 0) := by
      refine tendsto_zero_iff_norm_tendsto_zero.mpr (squeeze_zero_norm' (a := fun x : ℝ ↦
        C_θ * ((1 / (δ * (Real.log 2) ^ 2)) * (Real.log x / x ^ (δ / 2)) +
          (4 / δ) * (1 / Real.log x))) ?_ ?_)
      · filter_upwards [eventually_ge_atTop (4 : ℝ)] with x hx
        have h2x : (2 : ℝ) ≤ x := by linarith
        have hx_pos : 0 < x := by linarith
        have hlogx : 0 < Real.log x := Real.log_pos (by linarith)
        have h2_sq : (2 : ℝ) ≤ Real.sqrt x := by
          rw [← Real.sqrt_sq zero_le_two]; exact Real.sqrt_le_sqrt (by linarith)
        have hsqrt_x : Real.sqrt x ≤ x := by nlinarith [Real.sq_sqrt hx_pos.le, Real.sqrt_nonneg x]
        have htheta_int : IntervalIntegrable
            (fun t : ℝ ↦ A.chebyshevTheta t / (t * (Real.log t) ^ 2)) volume 2 x := by
          simpa only [div_eq_mul_inv] using (MonotoneOn.intervalIntegrable (a := 2) (b := x)
            (fun _ _ _ _ ht12 ↦ chebyshevTheta_mono A ht12)).mul_continuousOn
            (continuousOn_inv_mul_log_sq le_rfl h2x)
        have hmaj_int : IntervalIntegrable (fun t : ℝ ↦ t ^ (δ - 1) / (Real.log t) ^ 2)
            volume 2 x :=
          ContinuousOn.intervalIntegrable (Set.uIcc_of_le h2x ▸ ContinuousOn.div
            (ContinuousOn.rpow_const continuousOn_id fun t ht ↦ Or.inl (by linarith [ht.1]))
            ((Real.continuousOn_log.mono fun t ht ↦ (by linarith [ht.1] : t ≠ 0)).pow 2)
            fun t ht ↦ pow_ne_zero 2 (Real.log_pos (by linarith [ht.1])).ne')
        have hint_le1 : (∫ t : ℝ in (2 : ℝ)..x, A.chebyshevTheta t / (t * (Real.log t) ^ 2)) ≤
            C_θ * ∫ t : ℝ in (2 : ℝ)..x, t ^ (δ - 1) / (Real.log t) ^ 2 := by
          rw [← intervalIntegral.integral_const_mul]
          refine intervalIntegral.integral_mono_on h2x htheta_int
            (hmaj_int.const_mul C_θ) fun t ht ↦ ?_
          have ht0 : 0 < t := by linarith [ht.1]
          have hsp : t ^ δ = t ^ (δ - 1) * t := by
            conv_lhs => rw [← sub_add_cancel δ 1, Real.rpow_add ht0, Real.rpow_one]
          calc A.chebyshevTheta t / (t * (Real.log t) ^ 2)
              ≤ (C_θ * t ^ δ) / (t * (Real.log t) ^ 2) := by gcongr; exact hCθ t ht.1
            _ = C_θ * (t ^ (δ - 1) / (Real.log t) ^ 2) := by rw [hsp]; field_simp [ht0.ne']
        have hmaj_l := hmaj_int.mono_set
          (Set.uIcc_of_le h2_sq ▸ Set.uIcc_of_le h2x ▸ Set.Icc_subset_Icc_right hsqrt_x)
        have hmaj_r := hmaj_int.mono_set
          (Set.uIcc_of_le hsqrt_x ▸ Set.uIcc_of_le h2x ▸ Set.Icc_subset_Icc_left h2_sq)
        have hleft_le : (∫ t : ℝ in (2 : ℝ)..Real.sqrt x, t ^ (δ - 1) / (Real.log t) ^ 2) ≤
            (1 / (δ * (Real.log 2) ^ 2)) * x ^ (δ / 2) := by
          have h1 := integral_rpow_sub_one_mul_le (inv_nonneg.mpr (sq_nonneg (Real.log 2))) hδ
            zero_lt_two h2_sq hmaj_l fun t ht ↦ by
              rw [div_eq_mul_inv, mul_comm]
              exact mul_le_mul_of_nonneg_right (inv_anti₀ (sq_pos_of_pos hlog2)
                (sq_le_sq' (by linarith [Real.log_nonneg (by linarith [ht.1] : 1 ≤ t)])
                  (Real.log_le_log zero_lt_two ht.1))) (Real.rpow_nonneg (by linarith [ht.1]) _)
          rw [Real.sqrt_eq_rpow] at h1 ⊢
          rw [← Real.rpow_mul hx_pos.le, show (1 / 2 : ℝ) * δ = δ / 2 by ring] at h1
          exact h1.trans_eq (by ring)
        have hright_le : (∫ t : ℝ in Real.sqrt x..x, t ^ (δ - 1) / (Real.log t) ^ 2) ≤
            (4 / δ) * (x ^ δ / (Real.log x) ^ 2) := by
          have hlog_sqrt : Real.log (Real.sqrt x) = Real.log x / 2 := by
            rw [Real.sqrt_eq_rpow, Real.log_rpow hx_pos]; ring
          have h1 := integral_rpow_sub_one_mul_le (by positivity : 0 ≤ 4 / (Real.log x) ^ 2) hδ
            (Real.sqrt_pos.mpr hx_pos) hsqrt_x hmaj_r fun t ht ↦ by
              rw [div_eq_mul_inv, mul_comm]
              refine mul_le_mul_of_nonneg_right ?_
                (Real.rpow_nonneg ((Real.sqrt_pos.mpr hx_pos).trans_le ht.1).le _)
              have hlt : Real.log x / 2 ≤ Real.log t :=
                hlog_sqrt ▸ Real.log_le_log (Real.sqrt_pos.mpr hx_pos) ht.1
              have hsq : (Real.log x) ^ 2 / 4 ≤ (Real.log t) ^ 2 := by nlinarith
              rw [div_eq_mul_inv,
                inv_le_comm₀ (sq_pos_of_pos (Real.log_pos (by linarith [h2_sq.trans ht.1])))
                  (by positivity), mul_inv, inv_inv, mul_comm (4⁻¹ : ℝ), ← div_eq_mul_inv]
              exact hsq
          exact h1.trans_eq (by ring)
        have hsplit_x : x ^ δ = x ^ (δ / 2) * x ^ (δ / 2) := by
          rw [← Real.rpow_add hx_pos]; congr 1; ring
        have hint_nn : 0 ≤ ∫ t : ℝ in (2 : ℝ)..x, A.chebyshevTheta t / (t * (Real.log t) ^ 2) :=
          intervalIntegral.integral_nonneg h2x fun t ht ↦
            div_nonneg (A.chebyshevTheta_nonneg _) (mul_nonneg (by linarith [ht.1]) (sq_nonneg _))
        rw [norm_norm, Real.norm_eq_abs, abs_of_nonneg
          (mul_nonneg (div_nonneg hlogx.le (Real.rpow_nonneg hx_pos.le _)) hint_nn)]
        have hmaj_split : (∫ t : ℝ in (2 : ℝ)..x, t ^ (δ - 1) / (Real.log t) ^ 2) =
            (∫ t : ℝ in (2 : ℝ)..Real.sqrt x, t ^ (δ - 1) / (Real.log t) ^ 2) +
              ∫ t : ℝ in Real.sqrt x..x, t ^ (δ - 1) / (Real.log t) ^ 2 :=
          (intervalIntegral.integral_add_adjacent_intervals hmaj_l hmaj_r).symm
        calc (Real.log x / x ^ δ) *
              ∫ t : ℝ in (2 : ℝ)..x, A.chebyshevTheta t / (t * (Real.log t) ^ 2)
            ≤ (Real.log x / x ^ δ) *
                (C_θ * ((1 / (δ * (Real.log 2) ^ 2)) * x ^ (δ / 2) +
                  (4 / δ) * (x ^ δ / (Real.log x) ^ 2))) := by
              gcongr; exact hint_le1.trans (mul_le_mul_of_nonneg_left
                (hmaj_split.trans_le (add_le_add hleft_le hright_le)) hCθ_pos.le)
          _ = C_θ * ((1 / (δ * (Real.log 2) ^ 2)) * (Real.log x / x ^ (δ / 2)) +
                (4 / δ) * (1 / Real.log x)) := by
              have hne1 : x ^ (δ / 2) ≠ 0 := (Real.rpow_pos_of_pos hx_pos _).ne'
              rw [hsplit_x]; field_simp [hne1, hlogx.ne']
      · have h1' := (isLittleO_log_rpow_atTop (by linarith : 0 < δ / 2)).tendsto_div_nhds_zero
        have h2' : Tendsto (fun x : ℝ ↦ (1 : ℝ) / Real.log x) atTop (𝓝 0) :=
          tendsto_const_nhds.div_atTop Real.tendsto_log_atTop
        convert ((h1'.const_mul (1 / (δ * (Real.log 2) ^ 2))).add
          (h2'.const_mul (4 / δ))).const_mul C_θ using 2; ring
    simpa using h1.add h2
  have hsum := h.tendsto_chebyshevTheta_div_rpow.add hrem_zero
  rw [add_zero] at hsum; refine hsum.congr' ?_
  filter_upwards [eventually_ge_atTop (2 : ℝ)] with x hx
  have hx_pos : 0 < x := by linarith
  have hlogx : Real.log x ≠ 0 := (Real.log_pos (by linarith)).ne'
  have habel := abel_sum_inv_log_Ioc A (fun p ↦ Real.log (A.norm p)) hx
  have hsplit_count : (A.primeCount x : ℝ) = (A.primeCount 2 : ℝ) +
      ∑ p ∈ A.primeFinset x with 2 < A.norm p ∧ A.norm p ≤ x,
        Real.log (A.norm p) * (Real.log (A.norm p))⁻¹ := by
    have hpart := Finset.card_filter_add_card_filter_not
      (p := fun p ↦ 2 < A.norm p) (s := A.primeFinset x)
    have hle2 : (A.primeFinset x).filter (fun p ↦ ¬ 2 < A.norm p) = A.primeFinset 2 := by
      convert filter_primeFinset_norm_le A hx using 2; simp only [not_lt]
    rw [hle2, ← ArithmeticSemigroup.primeCount_def, ← ArithmeticSemigroup.primeCount_def,
      add_comm] at hpart
    rw [primeFinset_filter_gt_two, Finset.sum_congr rfl (fun p hp ↦ mul_inv_cancel₀
        (Real.log_pos (A.one_lt_norm_prime
          (A.mem_primeFinset.mp (Finset.mem_filter.mp hp).1).1)).ne'),
      Finset.sum_const, nsmul_eq_mul, mul_one]
    exact_mod_cast hpart.symm
  have hsb : (∑ p ∈ A.primeFinset x with A.norm p ≤ x, Real.log (A.norm p)) =
      A.chebyshevTheta x := by
    rw [filter_primeFinset_norm_le A le_rfl, ← ArithmeticSemigroup.chebyshevTheta_def]
  have hsa : (∑ p ∈ A.primeFinset x with A.norm p ≤ 2, Real.log (A.norm p)) =
      A.chebyshevTheta 2 := by
    rw [filter_primeFinset_norm_le A hx, ← ArithmeticSemigroup.chebyshevTheta_def]
  have hint_eq : (∫ t : ℝ in (2 : ℝ)..x,
      (t * (Real.log t) ^ 2)⁻¹ * ∑ p ∈ A.primeFinset x with A.norm p ≤ t, Real.log (A.norm p)) =
      ∫ t : ℝ in (2 : ℝ)..x, A.chebyshevTheta t / (t * (Real.log t) ^ 2) := by
    rw [intervalIntegral.integral_of_le hx, intervalIntegral.integral_of_le hx]
    exact setIntegral_congr_fun measurableSet_Ioc fun t ht ↦ by
      rw [filter_primeFinset_norm_le A ht.2, ← ArithmeticSemigroup.chebyshevTheta_def,
        div_eq_mul_inv, mul_comm]
  rw [hsb, hsa, hint_eq] at habel
  have hprime_eq : (A.primeCount x : ℝ) =
      C_init + (Real.log x)⁻¹ * A.chebyshevTheta x +
        ∫ t : ℝ in (2 : ℝ)..x, A.chebyshevTheta t / (t * (Real.log t) ^ 2) := by
    dsimp only [C_init]; rw [div_eq_mul_inv, mul_comm (A.chebyshevTheta 2)] at *; linarith
  rw [hprime_eq]
  have hx_pow_ne : x ^ δ ≠ 0 := (Real.rpow_pos_of_pos hx_pos δ).ne'
  field_simp [hlogx, hx_pow_ne]; ring

/-- **Knopfmacher's Prime Number Theorem (asymptotic equivalence)**: under Axiom A with
exponent `δ > 0`, `π_G(x) ~ x ^ δ / (δ * log x)` as `x → ∞`. -/
theorem ArithmeticSemigroup.SatisfiesAxiomA.primeCount_isEquivalent
    {A : ArithmeticSemigroup G} {A₀ δ η : ℝ} (h : A.SatisfiesAxiomA A₀ δ η) :
    (fun x : ℝ ↦ (A.primeCount x : ℝ)) ~[atTop] fun x : ℝ ↦ x ^ δ / (δ * Real.log x) := by
  have hδ : 0 < δ := h.2.1
  rw [IsEquivalent, isLittleO_iff_tendsto']
  · have hsub := (h.tendsto_primeCount_mul_log_div_rpow.mul_const δ).sub
      (tendsto_const_nhds (x := (1 : ℝ)))
    rw [div_mul_cancel₀ _ hδ.ne', sub_self] at hsub; refine hsub.congr' ?_
    filter_upwards [eventually_ge_atTop (2 : ℝ)] with x hx
    have hlogx : Real.log x ≠ 0 := (Real.log_pos (by linarith)).ne'
    have hxpow : x ^ δ ≠ 0 := (Real.rpow_pos_of_pos (by linarith : 0 < x) δ).ne'
    dsimp only [Pi.sub_apply]; field_simp [hδ.ne', hlogx, hxpow]
  · filter_upwards [eventually_ge_atTop (2 : ℝ)] with x hx h0
    exact absurd h0 (div_pos (Real.rpow_pos_of_pos (by linarith : 0 < x) δ)
      (mul_pos hδ (Real.log_pos (by linarith)))).ne'

/-- Under Axiom A with exponent `δ > 0`, `π_G(x) = O(x ^ δ / log x)` as `x → ∞`. -/
theorem ArithmeticSemigroup.SatisfiesAxiomA.primeCount_isBigO_rpow_div_log
    {A : ArithmeticSemigroup G} {A₀ δ η : ℝ} (h : A.SatisfiesAxiomA A₀ δ η) :
    (fun x : ℝ ↦ (A.primeCount x : ℝ)) =O[atTop] fun x : ℝ ↦ x ^ δ / Real.log x := by
  have hδ : 0 < δ := h.2.1
  refine (h.primeCount_isEquivalent.isBigO).trans (IsBigO.of_bound (1 / δ) ?_)
  filter_upwards [eventually_ge_atTop (2 : ℝ)] with x hx
  have hx_pos : 0 < x := by linarith
  have hlogx : 0 < Real.log x := Real.log_pos (by linarith)
  rw [Real.norm_of_nonneg (div_nonneg (Real.rpow_nonneg hx_pos.le _) (mul_nonneg hδ.le hlogx.le)),
    Real.norm_of_nonneg (div_nonneg (Real.rpow_nonneg hx_pos.le _) hlogx.le)]
  exact (by ring : x ^ δ / (δ * Real.log x) = (1 / δ) * (x ^ δ / Real.log x)).le

/-- Explicit global Chebyshev-type upper bound `π_G(x) ≤ C * (x ^ δ / log x)` for all `x ≥ 2`
under Axiom A with exponent `δ > 0`. -/
theorem ArithmeticSemigroup.SatisfiesAxiomA.exists_primeCount_le_mul_rpow_div_log
    {A : ArithmeticSemigroup G} {A₀ δ η : ℝ} (h : A.SatisfiesAxiomA A₀ δ η) :
    ∃ C : ℝ, 0 < C ∧ ∀ x : ℝ, 2 ≤ x →
      (A.primeCount x : ℝ) ≤ C * (x ^ δ / Real.log x) := by
  have hδ : 0 < δ := h.2.1
  obtain ⟨C₀, _, hO⟩ := h.primeCount_isBigO_rpow_div_log.exists_pos
  rw [isBigOWith_iff, eventually_atTop] at hO; obtain ⟨X₀, hX₀⟩ := hO
  let X₁ : ℝ := max X₀ 2
  have hlogX₁_pos : 0 < Real.log X₁ := Real.log_pos (by linarith [le_max_right X₀ 2])
  let C_init : ℝ := (A.primeCount X₁ : ℝ) * Real.log X₁ / (2 ^ δ)
  have hCinit0 : 0 ≤ C_init := by dsimp [C_init]; positivity
  refine ⟨max C₀ (C_init + 1), lt_max_of_lt_left (by positivity), fun x hx ↦ ?_⟩
  have hx_pos : 0 < x := by linarith
  have hlogx : 0 < Real.log x := Real.log_pos (by linarith)
  by_cases hxX₁ : x ≤ X₁
  · have hdiv_le : (2 : ℝ) ^ δ / Real.log X₁ ≤ x ^ δ / Real.log x :=
      div_le_div₀ (Real.rpow_nonneg hx_pos.le _) (Real.rpow_le_rpow zero_le_two hx hδ.le)
        hlogx (Real.log_le_log hx_pos hxX₁)
    calc (A.primeCount x : ℝ) ≤ (A.primeCount X₁ : ℝ) := Nat.cast_le.mpr (A.primeCount_mono hxX₁)
      _ = C_init * ((2 : ℝ) ^ δ / Real.log X₁) := by
          dsimp [C_init]; field_simp [hlogX₁_pos.ne', (Real.rpow_pos_of_pos zero_lt_two δ).ne']
      _ ≤ (C_init + 1) * (x ^ δ / Real.log x) := by
          nlinarith [div_pos (Real.rpow_pos_of_pos hx_pos δ) hlogx]
      _ ≤ max C₀ (C_init + 1) * (x ^ δ / Real.log x) :=
          mul_le_mul_of_nonneg_right (le_max_right _ _) (by positivity)
  · push Not at hxX₁
    have hbound := hX₀ x ((le_max_left X₀ 2).trans hxX₁.le)
    rw [Real.norm_of_nonneg (Nat.cast_nonneg _),
      Real.norm_of_nonneg (div_nonneg (Real.rpow_nonneg hx_pos.le _) hlogx.le)] at hbound
    exact hbound.trans (mul_le_mul_of_nonneg_right (le_max_left _ _) (by positivity))

end PrimeNumberTheorem

/-! ### Generalized Mertens' Estimate under Axiom A -/
section GeneralizedMertens
variable {G : Type*} [CommMonoid G]

/-- **Mertens' first theorem (von Mangoldt form)**: under Axiom A with exponent `δ > 0`,
there exists `C₀ ≥ 0` such that `|∑_{|g| ≤ x} Λ_G(g) |g|^{-δ} - log x| ≤ C₀` for all `x ≥ 2`. -/
theorem ArithmeticSemigroup.SatisfiesAxiomA.exists_abs_sum_vonMangoldt_div_rpow_sub_log_le
    {A : ArithmeticSemigroup G} {A₀ δ η : ℝ} (h : A.SatisfiesAxiomA A₀ δ η) :
    ∃ C₀ : ℝ, 0 ≤ C₀ ∧ ∀ x : ℝ, 2 ≤ x →
      |(∑ g ∈ A.elemFinset x, A.vonMangoldt g * (A.norm g) ^ (-δ)) - Real.log x| ≤ C₀ := by
  have ⟨hA₀, hδ, hη0, hηδ, _⟩ := h; set α : ℝ := δ - η; have hα : 0 < α := by dsimp [α]; linarith
  obtain ⟨C_A, _, hCA⟩ := ArithmeticSemigroup.SatisfiesAxiomA.exists_abs_elemCount_sub_le A h
  obtain ⟨C_ψ, hCψ_pos, hCψ⟩ := exists_bdd_mul_rpow_of_tendsto_div zero_lt_one hδ
    (fun _ _ _ _ ht12 ↦ A.chebyshevPsi_mono ht12) h.tendsto_chebyshevPsi_div_rpow
  let C₀ : ℝ := ((A₀ + C_A) / δ + C_A / α + C_A * C_ψ * (1 + η / α)) / A₀
  refine ⟨C₀, by positivity, fun x hx ↦ ?_⟩
  have hx1 : 1 ≤ x := by linarith
  have hx_pos : 0 < x := by linarith
  have habel_log := abel_sum_elemFinset_Ioc_one A (fun _ ↦ (1 : ℝ)) hx1
    (g := Real.log) (g' := fun t ↦ t⁻¹)
    (fun t ht ↦ Real.hasDerivAt_log (zero_lt_one.trans_le ht.1).ne')
    (ContinuousOn.intervalIntegrable (Set.uIcc_of_le hx1 ▸ continuousOn_id.inv₀
      fun t ht ↦ (zero_lt_one.trans_le ht.1).ne'))
  rw [show (∑ g ∈ A.elemFinset x with 1 < A.norm g ∧ A.norm g ≤ x, (1 : ℝ) * Real.log (A.norm g)) =
      ∑ g ∈ A.elemFinset x, Real.log (A.norm g) by
      rw [Finset.sum_filter]; exact Finset.sum_congr rfl fun g hg ↦ by
        rcases eq_or_lt_of_le (A.one_le_norm g) with h1 | hgt
        · simp [← h1]
        · simp [hgt, A.mem_elemFinset.mp hg],
    show (∑ g ∈ A.elemFinset x with A.norm g ≤ x, (1 : ℝ)) = (A.elemCount x : ℝ) by
      rw [filter_elemFinset_norm_le A le_rfl, Finset.sum_const, ArithmeticSemigroup.elemCount_def]
      simp,
    show (∫ t : ℝ in (1 : ℝ)..x, t⁻¹ * ∑ g ∈ A.elemFinset x with A.norm g ≤ t, (1 : ℝ)) =
      ∫ t : ℝ in (1 : ℝ)..x, (A.elemCount t : ℝ) * t⁻¹ by
      rw [intervalIntegral.integral_of_le hx1, intervalIntegral.integral_of_le hx1]
      exact setIntegral_congr_fun measurableSet_Ioc fun t ht ↦ by
        rw [filter_elemFinset_norm_le A ht.2, Finset.sum_const, ArithmeticSemigroup.elemCount_def]
        simp [mul_comm],
    Real.log_one, zero_mul, sub_zero] at habel_log
  have hint_log_nn : 0 ≤ ∫ t : ℝ in (1 : ℝ)..x, (A.elemCount t : ℝ) * t⁻¹ :=
    intervalIntegral.integral_nonneg hx1 fun t ht ↦
      mul_nonneg (Nat.cast_nonneg _) (inv_nonneg.mpr (zero_lt_one.trans_le ht.1).le)
  have hint_log_le : (∫ t : ℝ in (1 : ℝ)..x, (A.elemCount t : ℝ) * t⁻¹) ≤
      ((A₀ + C_A) / δ) * x ^ δ := by
    have h1 : IntervalIntegrable (fun t : ℝ ↦ (A.elemCount t : ℝ) * t⁻¹) volume 1 x :=
      (MonotoneOn.intervalIntegrable (a := 1) (b := x)
        (fun _ _ _ _ ht12 ↦ Nat.cast_le.mpr (A.elemCount_mono ht12))).mul_continuousOn
        (Set.uIcc_of_le hx1 ▸ continuousOn_id.inv₀ fun t ht ↦ (zero_lt_one.trans_le ht.1).ne')
    refine integral_rpow_sub_one_mul_le (by linarith) hδ zero_lt_one hx1 h1 fun t ht ↦ ?_
    have ht0 : 0 < t := zero_lt_one.trans_le ht.1
    have hcount := (abs_le.mp (hCA t ht.1)).2
    have hηδ_t := Real.rpow_le_rpow_of_exponent_le ht.1 hηδ.le
    have hsp : t ^ δ * t⁻¹ = t ^ (δ - 1) := by
      rw [← Real.rpow_neg_one, ← Real.rpow_add ht0]; ring_nf
    calc (A.elemCount t : ℝ) * t⁻¹ ≤ (A₀ * t ^ δ + C_A * t ^ δ) * t⁻¹ := by gcongr; nlinarith
      _ = (A₀ + C_A) * t ^ (δ - 1) := by rw [← hsp]; ring
  have habel_vm := abel_sum_elemFinset_Ioc_one A A.vonMangoldt hx1
    (g := fun t : ℝ ↦ t ^ (-η)) (g' := fun t : ℝ ↦ -η * t ^ (-η - 1))
    (fun t ht ↦ Real.hasDerivAt_rpow_const (p := -η) (Or.inl (zero_lt_one.trans_le ht.1).ne'))
    (ContinuousOn.intervalIntegrable (Set.uIcc_of_le hx1 ▸ continuousOn_const.mul
      (ContinuousOn.rpow_const (continuousOn_id (s := Set.Icc 1 x))
        fun t ht ↦ Or.inl (zero_lt_one.trans_le ht.1).ne')))
  have hlow_zero : (∑ g ∈ A.elemFinset x with A.norm g ≤ 1, A.vonMangoldt g) = 0 :=
    Finset.sum_eq_zero fun g hg ↦ by
      have hg1 : g = 1 := (A.norm_eq_one_iff g).mp
        (le_antisymm (Finset.mem_filter.mp hg).2 (A.one_le_norm g))
      subst hg1; exact A.vonMangoldt_one
  rw [show (∑ g ∈ A.elemFinset x with 1 < A.norm g ∧ A.norm g ≤ x,
      A.vonMangoldt g * (A.norm g) ^ (-η)) =
      ∑ g ∈ A.elemFinset x, A.vonMangoldt g * (A.norm g) ^ (-η) by
      rw [Finset.sum_filter]; exact Finset.sum_congr rfl fun g hg ↦ by
        rcases eq_or_lt_of_le (A.one_le_norm g) with h1 | hgt
        · have hg1 : g = 1 := (A.norm_eq_one_iff g).mp h1.symm; subst hg1; simp [A.vonMangoldt_one]
        · simp [hgt, A.mem_elemFinset.mp hg],
    show (∑ g ∈ A.elemFinset x with A.norm g ≤ x, A.vonMangoldt g) = A.chebyshevPsi x by
      rw [filter_elemFinset_norm_le A le_rfl, ← ArithmeticSemigroup.chebyshevPsi_def],
    hlow_zero, mul_zero,
    show (∫ t : ℝ in (1 : ℝ)..x,
        (-η * t ^ (-η - 1)) * ∑ g ∈ A.elemFinset x with A.norm g ≤ t, A.vonMangoldt g) =
      -(η * ∫ t : ℝ in (1 : ℝ)..x, A.chebyshevPsi t * t ^ (-η - 1)) by
      rw [← intervalIntegral.integral_const_mul, ← intervalIntegral.integral_neg,
        intervalIntegral.integral_of_le hx1, intervalIntegral.integral_of_le hx1]
      exact setIntegral_congr_fun measurableSet_Ioc fun t ht ↦ by
        rw [filter_elemFinset_norm_le A ht.2]
        change (-η * t ^ (-η - 1)) * A.chebyshevPsi t = _; ring,
    sub_zero, sub_neg_eq_add] at habel_vm
  have hsum_vm_η_le : (∑ g ∈ A.elemFinset x, A.vonMangoldt g * (A.norm g) ^ (-η)) ≤
      C_ψ * (1 + η / α) * x ^ α := by
    have hint_vm_le : (∫ t : ℝ in (1 : ℝ)..x, A.chebyshevPsi t * t ^ (-η - 1)) ≤
        (C_ψ / α) * x ^ α := by
      have h1 : IntervalIntegrable (fun t : ℝ ↦ A.chebyshevPsi t * t ^ (-η - 1)) volume 1 x :=
        (MonotoneOn.intervalIntegrable (a := 1) (b := x)
          (fun _ _ _ _ ht12 ↦ A.chebyshevPsi_mono ht12)).mul_continuousOn
          (Set.uIcc_of_le hx1 ▸ ContinuousOn.rpow_const (continuousOn_id (s := Set.Icc 1 x))
            fun t ht ↦ Or.inl (zero_lt_one.trans_le ht.1).ne')
      refine integral_rpow_sub_one_mul_le hCψ_pos.le hα zero_lt_one hx1 h1 fun t ht ↦ ?_
      have ht0 : 0 < t := zero_lt_one.trans_le ht.1
      have hsp : t ^ δ * t ^ (-η - 1) = t ^ (α - 1) := by
        rw [← Real.rpow_add ht0]; congr 1; dsimp [α]; ring
      calc A.chebyshevPsi t * t ^ (-η - 1) ≤ (C_ψ * t ^ δ) * t ^ (-η - 1) :=
            mul_le_mul_of_nonneg_right (hCψ t ht.1) (Real.rpow_nonneg ht0.le _)
        _ = C_ψ * t ^ (α - 1) := by rw [mul_assoc, hsp]
    have hpsi_x : x ^ (-η) * A.chebyshevPsi x ≤ C_ψ * x ^ α := by
      have hsp : x ^ (-η) * x ^ δ = x ^ α := by
        rw [← Real.rpow_add hx_pos]; congr 1; dsimp [α]; ring
      calc x ^ (-η) * A.chebyshevPsi x ≤ x ^ (-η) * (C_ψ * x ^ δ) :=
            mul_le_mul_of_nonneg_left (hCψ x hx1) (Real.rpow_nonneg hx_pos.le _)
        _ = C_ψ * x ^ α := by rw [← mul_assoc, mul_comm (x ^ (-η)), mul_assoc, hsp]
    have hmul_η := mul_le_mul_of_nonneg_left hint_vm_le hη0
    rw [habel_vm]; linarith [show η * (C_ψ / α * x ^ α) = C_ψ * (η / α) * x ^ α by ring,
      show C_ψ * x ^ α + C_ψ * (η / α) * x ^ α = C_ψ * (1 + η / α) * x ^ α by ring]
  have hcheb := A.sum_log_norm_eq_sum_vonMangoldt_mul_elemCount x
  have hsp_x : x ^ η * x ^ α = x ^ δ := by rw [← Real.rpow_add hx_pos]; congr 1; dsimp [α]; ring
  have hrhs_err : |(∑ g ∈ A.elemFinset x, A.vonMangoldt g * (A.elemCount (x / A.norm g) : ℝ)) -
      A₀ * x ^ δ * ∑ g ∈ A.elemFinset x, A.vonMangoldt g * (A.norm g) ^ (-δ)| ≤
      (C_A * C_ψ * (1 + η / α)) * x ^ δ := by
    rw [show (∑ g ∈ A.elemFinset x, A.vonMangoldt g * (A.elemCount (x / A.norm g) : ℝ)) -
        A₀ * x ^ δ * ∑ g ∈ A.elemFinset x, A.vonMangoldt g * (A.norm g) ^ (-δ) =
        ∑ g ∈ A.elemFinset x,
          A.vonMangoldt g * ((A.elemCount (x / A.norm g) : ℝ) - A₀ * (x / A.norm g) ^ δ) by
      rw [Finset.mul_sum, ← Finset.sum_sub_distrib]; exact Finset.sum_congr rfl fun g _ ↦ by
        rw [Real.div_rpow hx_pos.le (A.norm_pos g).le, Real.rpow_neg (A.norm_pos g).le δ]; ring]
    calc |∑ g ∈ A.elemFinset x,
          A.vonMangoldt g * ((A.elemCount (x / A.norm g) : ℝ) - A₀ * (x / A.norm g) ^ δ)|
        ≤ ∑ g ∈ A.elemFinset x,
            |A.vonMangoldt g * ((A.elemCount (x / A.norm g) : ℝ) - A₀ * (x / A.norm g) ^ δ)| :=
          Finset.abs_sum_le_sum_abs _ _
      _ ≤ ∑ g ∈ A.elemFinset x, (C_A * x ^ η) * (A.vonMangoldt g * (A.norm g) ^ (-η)) := by
          refine Finset.sum_le_sum fun g hg ↦ ?_
          rw [abs_mul, abs_of_nonneg (A.vonMangoldt_nonneg g)]
          have h1 := (hCA (x / A.norm g) ((one_le_div (A.norm_pos g)).mpr
            (A.mem_elemFinset.mp hg))).trans_eq (by rw [Real.div_rpow hx_pos.le
              (A.norm_pos g).le, div_eq_mul_inv, ← Real.rpow_neg (A.norm_pos g).le])
          exact (mul_le_mul_of_nonneg_left h1 (A.vonMangoldt_nonneg g)).trans_eq (by ring)
      _ = (C_A * x ^ η) * ∑ g ∈ A.elemFinset x, A.vonMangoldt g * (A.norm g) ^ (-η) :=
          (Finset.mul_sum _ _ _).symm
      _ ≤ (C_A * x ^ η) * (C_ψ * (1 + η / α) * x ^ α) := by gcongr
      _ = (C_A * C_ψ * (1 + η / α)) * x ^ δ := by rw [← hsp_x]; ring
  have hlog_le_rpow : Real.log x ≤ (1 / α) * x ^ α := by
    have h1 := Real.log_le_sub_one_of_pos (Real.rpow_pos_of_pos hx_pos α)
    rw [Real.log_rpow hx_pos, one_div, inv_mul_eq_div, le_div_iff₀ hα, mul_comm] at *; linarith
  have hcount_err : |((A.elemCount x : ℝ) - A₀ * x ^ δ) * Real.log x| ≤ (C_A / α) * x ^ δ := by
    rw [abs_mul, abs_of_nonneg (Real.log_nonneg hx1)]
    calc |(A.elemCount x : ℝ) - A₀ * x ^ δ| * Real.log x ≤ (C_A * x ^ η) * ((1 / α) * x ^ α) :=
          mul_le_mul (hCA x hx1) hlog_le_rpow (Real.log_nonneg hx1) (by positivity)
      _ = (C_A / α) * x ^ δ := by rw [← hsp_x]; ring
  have hpos : 0 < A₀ * x ^ δ := mul_pos hA₀ (Real.rpow_pos_of_pos hx_pos δ)
  have hmain_num : |A₀ * x ^ δ * ((∑ g ∈ A.elemFinset x, A.vonMangoldt g * (A.norm g) ^ (-δ)) -
      Real.log x)| ≤ (C₀ * A₀) * x ^ δ := by
    have hid : A₀ * x ^ δ *
        ((∑ g ∈ A.elemFinset x, A.vonMangoldt g * (A.norm g) ^ (-δ)) - Real.log x) =
        ((A₀ * x ^ δ * ∑ g ∈ A.elemFinset x, A.vonMangoldt g * (A.norm g) ^ (-δ)) -
          ∑ g ∈ A.elemFinset x, A.vonMangoldt g * (A.elemCount (x / A.norm g) : ℝ)) +
        ((∑ g ∈ A.elemFinset x, Real.log (A.norm g)) - (A.elemCount x : ℝ) * Real.log x) +
        (((A.elemCount x : ℝ) - A₀ * x ^ δ) * Real.log x) := by rw [hcheb]; ring
    have hC₀A₀ : C₀ * A₀ = (A₀ + C_A) / δ + C_A / α + C_A * C_ψ * (1 + η / α) := by
      dsimp [C₀]; field_simp [hA₀.ne']
    rw [hid, hC₀A₀]
    have h1 : |A₀ * x ^ δ * ∑ g ∈ A.elemFinset x, A.vonMangoldt g * (A.norm g) ^ (-δ) -
        ∑ g ∈ A.elemFinset x, A.vonMangoldt g * (A.elemCount (x / A.norm g) : ℝ)| ≤
        (C_A * C_ψ * (1 + η / α)) * x ^ δ := by
      simpa only [abs_sub_comm] using hrhs_err
    have h2 : |∑ g ∈ A.elemFinset x, Real.log (A.norm g) - (A.elemCount x : ℝ) * Real.log x| ≤
        ((A₀ + C_A) / δ) * x ^ δ := by
      rw [show (∑ g ∈ A.elemFinset x, Real.log (A.norm g)) - (A.elemCount x : ℝ) * Real.log x =
        -(∫ t : ℝ in (1 : ℝ)..x, (A.elemCount t : ℝ) * t⁻¹) by rw [habel_log]; ring,
        abs_neg, abs_of_nonneg hint_log_nn]; exact hint_log_le
    exact ((abs_add_le _ _).trans (add_le_add (abs_add_le _ _) hcount_err)).trans
      (by linarith [h1, h2])
  rw [abs_mul, abs_of_pos hpos, ← le_div_iff₀' hpos] at hmain_num
  exact hmain_num.trans_eq (by field_simp [hpos.ne'])

/-- **Mertens' first theorem (prime form)**: under Axiom A with exponent `δ > 0`, there exists
`C₁ ≥ 0` such that `|∑_{|p| ≤ x} (log |p|) / |p|^δ - log x| ≤ C₁` for all `x ≥ 2`. -/
theorem ArithmeticSemigroup.SatisfiesAxiomA.exists_abs_primeSum_log_div_rpow_sub_log_le
    {A : ArithmeticSemigroup G} {A₀ δ η : ℝ} (h : A.SatisfiesAxiomA A₀ δ η) :
    ∃ C₁ : ℝ, 0 ≤ C₁ ∧ ∀ x : ℝ, 2 ≤ x →
      |(∑ p ∈ A.primeFinset x, Real.log (A.norm p) / (A.norm p) ^ δ) - Real.log x| ≤ C₁ := by
  classical
  have ⟨_, hδ, _, _, _⟩ := h
  obtain ⟨C₀, hC₀, hvm_log⟩ := h.exists_abs_sum_vonMangoldt_div_rpow_sub_log_le
  obtain ⟨q₀, hq₀1, hq₀_low⟩ := ArithmeticSemigroup.SatisfiesAxiomA.exists_lower_prime_norm A h
  have hq₀_pos : 0 < q₀ := zero_lt_one.trans hq₀1
  have hq₀_lt1 : q₀ ^ (-δ) < 1 := Real.rpow_lt_one_of_one_lt_of_neg hq₀1 (by linarith)
  have hden_pos : 0 < 1 - q₀ ^ (-δ) := sub_pos.mpr hq₀_lt1
  have hsum2δ : Summable fun p : A.primes ↦ Real.log (A.norm p.val) * (A.norm p.val) ^
      (-(2 * δ)) := by
    refine ((h.summable_vonMangoldt_mul_norm_cpow_neg (s := ((2 * δ : ℝ) : ℂ))
      (by simpa using show δ < 2 * δ by linarith)).norm.comp_injective Subtype.val_injective).congr
      fun p ↦ ?_
    have hvm : A.vonMangoldt p.val = Real.log (A.norm p.val) := by
      simpa using A.vonMangoldt_prime_pow p.property le_rfl
    dsimp only [Function.comp_def]
    rw [Complex.norm_mul, Complex.norm_real, Real.norm_of_nonneg (A.vonMangoldt_nonneg p.val), hvm,
      Complex.norm_cpow_eq_rpow_re_of_pos (A.norm_pos p.val), Complex.neg_re, Complex.ofReal_re]
  let C_hi : ℝ := (1 - q₀ ^ (-δ))⁻¹ *
    ∑' p : A.primes, Real.log (A.norm p.val) * (A.norm p.val) ^ (-(2 * δ))
  have hC_hi_nn : 0 ≤ C_hi := mul_nonneg (inv_nonneg.mpr hden_pos.le)
    (tsum_nonneg fun p ↦ mul_nonneg (Real.log_nonneg (A.one_lt_norm_prime p.property).le)
      (Real.rpow_nonneg (A.norm_pos p.val).le _))
  refine ⟨C₀ + C_hi, add_nonneg hC₀ hC_hi_nn, fun x hx ↦ ?_⟩
  have hsub : A.primeFinset x ⊆ A.elemFinset x :=
    fun p hp ↦ A.mem_elemFinset.mpr (A.mem_primeFinset.mp hp).2
  have hprime_eq : (∑ p ∈ A.primeFinset x, Real.log (A.norm p) / (A.norm p) ^ δ) =
      ∑ p ∈ A.primeFinset x, A.vonMangoldt p * (A.norm p) ^ (-δ) := by
    refine Finset.sum_congr rfl fun p hp ↦ ?_
    have hvm : A.vonMangoldt p = Real.log (A.norm p) := by
      simpa using A.vonMangoldt_prime_pow (A.mem_primeFinset.mp hp).1 le_rfl
    rw [hvm, div_eq_mul_inv, ← Real.rpow_neg (A.norm_pos p).le]
  have hsub_ge : (∑ p ∈ A.primeFinset x, Real.log (A.norm p) / (A.norm p) ^ δ) ≤
      ∑ g ∈ A.elemFinset x, A.vonMangoldt g * (A.norm g) ^ (-δ) := by
    rw [hprime_eq]; exact Finset.sum_le_sum_of_subset_of_nonneg hsub fun g _ _ ↦
      mul_nonneg (A.vonMangoldt_nonneg g) (Real.rpow_nonneg (A.norm_pos g).le _)
  have hdiff_le : (∑ g ∈ A.elemFinset x, A.vonMangoldt g * (A.norm g) ^ (-δ)) -
      (∑ p ∈ A.primeFinset x, Real.log (A.norm p) / (A.norm p) ^ δ) ≤ C_hi := by
    rw [hprime_eq, ← Finset.sum_sdiff hsub, add_sub_cancel_right]
    let F : Finset A.primes := (A.primeFinset x).attach.map
      ⟨fun p ↦ ⟨p.val, (A.mem_primeFinset.mp p.property).1⟩, fun a b h ↦ Subtype.ext
          (Subtype.mk.inj h)⟩
    let K : ℕ := ⌊Real.log x / Real.log q₀⌋₊ + 2
    let embed : A.primes × ℕ → G := fun pk ↦ pk.1.val ^ pk.2
    have hsub_img :
        ((A.elemFinset x) \ (A.primeFinset x)).filter (fun g ↦ A.vonMangoldt g ≠ 0) ⊆
        (F ×ˢ Finset.Icc 2 K).image embed := by
      intro g hg; obtain ⟨hg_diff, hvm_ne⟩ := Finset.mem_filter.mp hg
      obtain ⟨hg_elem, hg_not_prime⟩ := Finset.mem_sdiff.mp hg_diff
      obtain ⟨p, hp, k, _, rfl⟩ : ∃ p ∈ A.primes, ∃ k : ℕ, 1 ≤ k ∧ p ^ k = g := by
        by_contra hno; exact hvm_ne (A.vonMangoldt_eq_zero_of_not_prime_pow hno)
      have hk2 : 2 ≤ k := by
        by_contra hlt; have hk_eq1 : k = 1 := by omega
        subst hk_eq1; rw [pow_one] at hg_elem hg_not_prime
        exact hg_not_prime (A.mem_primeFinset.mpr ⟨hp, A.mem_elemFinset.mp hg_elem⟩)
      have hp_le_x : A.norm p ≤ x :=
        (A.norm_pow p k ▸ le_self_pow₀ (A.one_lt_norm_prime hp).le (by omega)).trans
          (A.mem_elemFinset.mp hg_elem)
      have hk_le_K : k ≤ K := by
        have hq₀k : q₀ ^ k ≤ x := (pow_le_pow_left₀ hq₀_pos.le (hq₀_low p hp).le k).trans
          ((A.norm_pow p k).symm.le.trans (A.mem_elemFinset.mp hg_elem))
        have hkx : (k : ℝ) ≤ Real.log x / Real.log q₀ := by
          rw [le_div_iff₀ (Real.log_pos hq₀1), ← Real.log_pow]
          exact Real.log_le_log (pow_pos hq₀_pos k) hq₀k
        exact (Nat.le_floor hkx).trans (Nat.le_add_right _ 2)
      exact Finset.mem_image.mpr ⟨(⟨p, hp⟩, k), Finset.mem_product.mpr ⟨Finset.mem_map.mpr
        ⟨⟨p, A.mem_primeFinset.mpr ⟨hp, hp_le_x⟩⟩, Finset.mem_attach _ _, rfl⟩,
        Finset.mem_Icc.mpr ⟨hk2, hk_le_K⟩⟩, rfl⟩
    rw [show (∑ g ∈ (A.elemFinset x) \ (A.primeFinset x), A.vonMangoldt g * (A.norm g) ^ (-δ)) =
      ∑ g ∈ ((A.elemFinset x) \ (A.primeFinset x)).filter (fun g ↦ A.vonMangoldt g ≠ 0),
        A.vonMangoldt g * (A.norm g) ^ (-δ) by
      rw [Finset.sum_filter]; exact Finset.sum_congr rfl fun g _ ↦ by
        by_cases h0 : A.vonMangoldt g = 0 <;> simp [h0]]
    calc (∑ g ∈ ((A.elemFinset x) \ (A.primeFinset x)).filter (fun g ↦ A.vonMangoldt g ≠ 0),
            A.vonMangoldt g * (A.norm g) ^ (-δ))
        ≤ ∑ g ∈ (F ×ˢ Finset.Icc 2 K).image embed, A.vonMangoldt g * (A.norm g) ^ (-δ) :=
          Finset.sum_le_sum_of_subset_of_nonneg hsub_img fun g _ _ ↦
            mul_nonneg (A.vonMangoldt_nonneg g) (Real.rpow_nonneg (A.norm_pos g).le _)
      _ ≤ ∑ pk ∈ F ×ˢ Finset.Icc 2 K, A.vonMangoldt (embed pk) * (A.norm (embed pk)) ^ (-δ) :=
          Finset.sum_image_le_of_nonneg fun pk _ ↦
            mul_nonneg (A.vonMangoldt_nonneg _) (Real.rpow_nonneg (A.norm_pos _).le _)
      _ = ∑ p ∈ F, Real.log (A.norm p.val) * ∑ k ∈ Finset.Icc 2 K, ((A.norm p.val) ^ (-δ)) ^ k := by
          rw [Finset.sum_product]; refine Finset.sum_congr rfl fun p _ ↦ ?_
          rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun k hk ↦ ?_
          have hk1 : 1 ≤ k := (by omega : 1 ≤ 2).trans (Finset.mem_Icc.mp hk).1
          dsimp [embed]; rw [A.vonMangoldt_prime_pow p.property hk1, A.norm_pow,
            ← Real.rpow_natCast (A.norm p.val), ← Real.rpow_mul (A.norm_pos p.val).le,
            ← Real.rpow_natCast ((A.norm p.val) ^ (-δ)), ← Real.rpow_mul (A.norm_pos p.val).le]
          congr 2; ring
      _ ≤ ∑ p ∈ F, (1 - q₀ ^ (-δ))⁻¹ * (Real.log (A.norm p.val) * (A.norm p.val) ^ (-(2 * δ))) := by
          refine Finset.sum_le_sum fun p _ ↦ ?_
          set r : ℝ := (A.norm p.val) ^ (-δ)
          have hr0 : 0 ≤ r := Real.rpow_nonneg (A.norm_pos p.val).le _
          have hr1 : r < 1 := (Real.rpow_le_rpow_of_nonpos hq₀_pos
            (hq₀_low p.val p.property).le (by linarith)).trans_lt hq₀_lt1
          have hgeom_le : (∑ k ∈ Finset.Icc 2 K, r ^ k) ≤ r ^ 2 * (1 - r)⁻¹ := by
            calc ∑ k ∈ Finset.Icc 2 K, r ^ k
                ≤ ∑ k ∈ (Finset.range (K + 1)).image (· + 2), r ^ k :=
                  Finset.sum_le_sum_of_subset_of_nonneg (fun k hk ↦ Finset.mem_image.mpr ⟨k - 2,
                    Finset.mem_range.mpr (by have := (Finset.mem_Icc.mp hk).2; omega),
                    by have := (Finset.mem_Icc.mp hk).1; omega⟩) fun _ _ _ ↦ pow_nonneg hr0 _
              _ = r ^ 2 * ∑ j ∈ Finset.range (K + 1), r ^ j := by
                  rw [Finset.sum_image (fun a _ b _ h ↦ by omega), Finset.mul_sum]
                  exact Finset.sum_congr rfl fun j _ ↦ by ring
              _ ≤ r ^ 2 * (1 - r)⁻¹ := by
                  gcongr; exact ((hasSum_geometric_of_lt_one hr0 hr1).summable.sum_le_tsum _
                    (fun _ _ ↦ pow_nonneg hr0 _)).trans_eq (tsum_geometric_of_lt_one hr0 hr1)
          have hr2 : r ^ 2 = (A.norm p.val) ^ (-(2 * δ)) := by
            dsimp [r]; rw [← Real.rpow_natCast, ← Real.rpow_mul
                (A.norm_pos p.val).le]; congr 1; ring
          have hr_le : r ≤ q₀ ^ (-δ) :=
            Real.rpow_le_rpow_of_nonpos hq₀_pos (hq₀_low p.val p.property).le (by linarith)
          have hinv_le : (1 - r)⁻¹ ≤ (1 - q₀ ^ (-δ))⁻¹ := inv_anti₀ hden_pos (by linarith)
          have hlogp : 0 ≤ Real.log (A.norm p.val) :=
            Real.log_nonneg (A.one_lt_norm_prime p.prop).le
          calc Real.log (A.norm p.val) * ∑ k ∈ Finset.Icc 2 K, r ^ k
              ≤ Real.log (A.norm p.val) * ((A.norm p.val) ^ (-(2 * δ)) * (1 - q₀ ^ (-δ))⁻¹) :=
                mul_le_mul_of_nonneg_left (hgeom_le.trans (by
                  rw [hr2]; exact mul_le_mul_of_nonneg_left hinv_le
                    (Real.rpow_nonneg (A.norm_pos p.val).le _))) hlogp
            _ = (1 - q₀ ^ (-δ))⁻¹ * (Real.log (A.norm p.val) * (A.norm p.val) ^ (-(2 * δ))) := by
                ring
      _ ≤ C_hi := by
          rw [← Finset.mul_sum]; dsimp [C_hi]; gcongr
          exact hsum2δ.sum_le_tsum F fun p _ ↦ mul_nonneg
            (Real.log_nonneg (A.one_lt_norm_prime p.property).le) (Real.rpow_nonneg
                (A.norm_pos p.val).le _)
  have h0 := abs_le.mp (hvm_log x hx); rw [abs_le]; exact ⟨by linarith [h0.1], by linarith [h0.2]⟩

/-- **Generalized Mertens constant `B_G`**: the constant term in
`∑_{|p| ≤ x} |p|^{-δ} = log log x + B_G + O(1 / log x)` for an arithmetic semigroup `G`
satisfying Axiom A with exponent `δ > 0`. -/
noncomputable def ArithmeticSemigroup.mertensConstant (A : ArithmeticSemigroup G) (δ : ℝ) : ℝ :=
  (∑ p ∈ A.primeFinset 2, (A.norm p) ^ (-δ)) - Real.log (Real.log 2) -
    ((∑ p ∈ A.primeFinset 2, Real.log (A.norm p) / (A.norm p) ^ δ) - Real.log 2) / Real.log 2 +
    ∫ t : ℝ in Ioi (2 : ℝ),
      ((∑ p ∈ A.primeFinset t, Real.log (A.norm p) / (A.norm p) ^ δ) - Real.log t) /
        (t * (Real.log t) ^ 2)

/-- **Generalized Mertens' estimate (explicit bound)**: under Axiom A with exponent `δ > 0`,
there exists `C ≥ 0` such that `|∑_{|p| ≤ x} |p|^{-δ} - (log log x + B_G)| ≤ C / log x` for all
`x ≥ 2`. -/
theorem ArithmeticSemigroup.SatisfiesAxiomA.exists_abs_primeSum_rpow_neg_sub_le
    {A : ArithmeticSemigroup G} {A₀ δ η : ℝ} (h : A.SatisfiesAxiomA A₀ δ η) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ x : ℝ, 2 ≤ x →
      |(∑ p ∈ A.primeFinset x, (A.norm p) ^ (-δ)) -
        (Real.log (Real.log x) + A.mertensConstant δ)| ≤ C / Real.log x := by
  obtain ⟨C₁, hC₁, hR⟩ := h.exists_abs_primeSum_log_div_rpow_sub_log_le
  let S₁ : ℝ → ℝ := fun t ↦ ∑ p ∈ A.primeFinset t, Real.log (A.norm p) / (A.norm p) ^ δ
  let R : ℝ → ℝ := fun t ↦ S₁ t - Real.log t
  let f_dom : ℝ → ℝ := fun t ↦ (t * (Real.log t) ^ 2)⁻¹
  have hlog2 : 0 < Real.log 2 := Real.log_pos one_lt_two
  have hf_dom_interval : ∀ a b : ℝ, 2 ≤ a → a ≤ b →
      (∫ t : ℝ in a..b, f_dom t) = (Real.log a)⁻¹ - (Real.log b)⁻¹ := fun a b ha hab ↦ by
    rw [integral_eq_sub_of_hasDerivAt (f := fun u : ℝ ↦ -(Real.log u)⁻¹)
      (fun t ht ↦ (hasDerivAt_inv_log (ha.trans (Set.uIcc_of_le hab ▸ ht).1)).neg.congr_deriv
        (neg_neg _)) (intervalIntegrable_inv_mul_log_sq ha hab)]; ring
  have hf_dom_int : IntegrableOn f_dom (Ioi (2 : ℝ)) := by
    refine integrableOn_Ioi_of_intervalIntegral_norm_bounded (I := (Real.log 2)⁻¹)
      (a := 2) (b := fun n : ℕ ↦ (n + 2 : ℝ)) (l := atTop)
      (fun n ↦ (intervalIntegrable_iff_integrableOn_Ioc_of_le (by linarith : (2 : ℝ) ≤ n + 2)).mp
        (intervalIntegrable_inv_mul_log_sq le_rfl (by linarith : (2 : ℝ) ≤ n + 2)))
      (tendsto_natCast_atTop_atTop.atTop_add tendsto_const_nhds) ?_
    filter_upwards with n; have hn : (2 : ℝ) ≤ n + 2 := by linarith
    rw [intervalIntegral.integral_congr fun t ht ↦ Real.norm_of_nonneg
        (by have ht2 : 2 ≤ t := (Set.uIcc_of_le hn ▸ ht).1; dsimp only [f_dom]; positivity),
      hf_dom_interval 2 (n + 2) le_rfl hn]
    linarith [inv_nonneg.mpr (Real.log_pos (by linarith : (1 : ℝ) < n + 2)).le]
  have hf_dom_tail : ∀ x : ℝ, 2 ≤ x → (∫ t : ℝ in Ioi x, f_dom t) = (Real.log x)⁻¹ := fun x hx ↦ by
    have hlim : Tendsto (fun t : ℝ ↦ -(Real.log t)⁻¹) atTop (𝓝 0) := by
      simpa [one_div] using
        ((tendsto_const_nhds (x := (1 : ℝ))).div_atTop Real.tendsto_log_atTop).neg
    rw [integral_Ioi_of_hasDerivAt_of_tendsto (f := fun u : ℝ ↦ -(Real.log u)⁻¹)
      (((Real.continuousAt_log (by linarith : x ≠ 0)).inv₀
        (Real.log_pos (by linarith)).ne').neg).continuousWithinAt
      (fun t ht ↦ (hasDerivAt_inv_log (hx.trans ht.le)).neg.congr_deriv (neg_neg _))
      (hf_dom_int.mono_set (Ioi_subset_Ioi hx)) hlim]; ring
  have hS₁_mono : Monotone S₁ := fun t₁ t₂ ht12 ↦ Finset.sum_le_sum_of_subset_of_nonneg
    (fun p hp ↦ A.mem_primeFinset.mpr
      ⟨(A.mem_primeFinset.mp hp).1, (A.mem_primeFinset.mp hp).2.trans ht12⟩)
    (fun p _ _ ↦ div_nonneg (Real.log_nonneg (A.one_le_norm p))
      (Real.rpow_nonneg (A.norm_pos p).le _))
  have hR_norm : ∀ {a : ℝ}, 2 ≤ a → ∀ t ∈ Set.Ioi a,
      ‖R t / (t * (Real.log t) ^ 2)‖ ≤ C₁ * f_dom t := by
    intro a ha t (ht : a < t)
    have ht2 : 2 < t := ha.trans_lt ht
    have hden : 0 < t * (Real.log t) ^ 2 :=
      mul_pos (by linarith) (sq_pos_of_pos (Real.log_pos (by linarith)))
    dsimp only [f_dom, R]
    rw [Real.norm_eq_abs, abs_div, abs_of_pos hden, div_eq_mul_inv]
    exact mul_le_mul_of_nonneg_right (hR t ht2.le) (inv_nonneg.mpr hden.le)
  have hR_int : IntegrableOn (fun t : ℝ ↦ R t / (t * (Real.log t) ^ 2)) (Ioi (2 : ℝ)) :=
    (hf_dom_int.const_mul C₁).mono'
      (((hS₁_mono.measurable.sub Real.measurable_log).div
        (measurable_id.mul (Real.measurable_log.pow_const 2))).aestronglyMeasurable)
      (eventually_of_mem (ae_restrict_mem measurableSet_Ioi) (hR_norm le_rfl))
  refine ⟨2 * C₁, by positivity, fun x hx ↦ ?_⟩
  have hlogx : 0 < Real.log x := Real.log_pos (by linarith)
  have habel := abel_sum_inv_log_Ioc A (fun p ↦ Real.log (A.norm p) / (A.norm p) ^ δ) hx
  have hsplit_sum : (∑ p ∈ A.primeFinset x, (A.norm p) ^ (-δ)) =
      (∑ p ∈ A.primeFinset 2, (A.norm p) ^ (-δ)) +
      ∑ p ∈ A.primeFinset x with 2 < A.norm p ∧ A.norm p ≤ x,
        (Real.log (A.norm p) / (A.norm p) ^ δ) * (Real.log (A.norm p))⁻¹ := by
    have hpart := Finset.sum_filter_add_sum_filter_not
      (A.primeFinset x) (fun p ↦ 2 < A.norm p) (fun p ↦ (A.norm p) ^ (-δ))
    have hle2 : (A.primeFinset x).filter (fun p ↦ ¬ 2 < A.norm p) = A.primeFinset 2 := by
      convert filter_primeFinset_norm_le A hx using 2; simp only [not_lt]
    rw [hle2, add_comm] at hpart; rw [primeFinset_filter_gt_two, ← hpart, add_left_cancel_iff]
    refine Finset.sum_congr rfl fun p hp ↦ ?_
    have hlogp : Real.log (A.norm p) ≠ 0 := (Real.log_pos (A.one_lt_norm_prime
      (A.mem_primeFinset.mp (Finset.mem_filter.mp hp).1).1)).ne'
    rw [Real.rpow_neg (A.norm_pos p).le, div_eq_mul_inv]; field_simp [hlogp]
  have hint_abel : (∫ t : ℝ in (2 : ℝ)..x,
      (t * (Real.log t) ^ 2)⁻¹ *
        ∑ p ∈ A.primeFinset x with A.norm p ≤ t, Real.log (A.norm p) / (A.norm p) ^ δ) =
      (∫ t : ℝ in (2 : ℝ)..x, R t / (t * (Real.log t) ^ 2)) +
        (Real.log (Real.log x) - Real.log (Real.log 2)) := by
    have hcont_ll : ContinuousOn (fun t : ℝ ↦ (t * Real.log t)⁻¹) (Set.uIcc 2 x) :=
      Set.uIcc_of_le hx ▸ ContinuousOn.inv₀ (continuousOn_id.mul (Real.continuousOn_log.mono
        fun t ht ↦ (by linarith [ht.1] : t ≠ 0)))
        fun t ht ↦ mul_ne_zero (by linarith [ht.1]) (Real.log_pos (by linarith [ht.1])).ne'
    have hloglog : (∫ t : ℝ in (2 : ℝ)..x, (t * Real.log t)⁻¹) =
        Real.log (Real.log x) - Real.log (Real.log 2) :=
      integral_eq_sub_of_hasDerivAt (f := fun u : ℝ ↦ Real.log (Real.log u)) (fun t ht ↦ by
        have ht2 : 2 ≤ t := (Set.uIcc_of_le hx ▸ ht).1
        have hlt : 0 < Real.log t := Real.log_pos (by linarith)
        exact ((Real.hasDerivAt_log hlt.ne').comp t
          (Real.hasDerivAt_log (by linarith))).congr_deriv
          (by field_simp [(by linarith : t ≠ 0), hlt.ne'])) hcont_ll.intervalIntegrable
    have hpoint : EqOn
        (fun t : ℝ ↦ (t * (Real.log t) ^ 2)⁻¹ *
          ∑ p ∈ A.primeFinset x with A.norm p ≤ t, Real.log (A.norm p) / (A.norm p) ^ δ)
        (fun t : ℝ ↦ R t / (t * (Real.log t) ^ 2) + (t * Real.log t)⁻¹) (Set.Ioc 2 x) := by
      intro t ht; have hlogt : Real.log t ≠ 0 := (Real.log_pos (by linarith [ht.1])).ne'
      dsimp only; rw [filter_primeFinset_norm_le A ht.2]; change f_dom t * S₁ t = _
      dsimp [f_dom, R]; field_simp [(by linarith [ht.1] : t ≠ 0), hlogt]; ring
    rw [intervalIntegral.integral_of_le hx, setIntegral_congr_fun measurableSet_Ioc hpoint,
      ← intervalIntegral.integral_of_le hx, intervalIntegral.integral_add
        ((intervalIntegrable_iff_integrableOn_Ioc_of_le hx).mpr
          (hR_int.mono_set Set.Ioc_subset_Ioi_self)) hcont_ll.intervalIntegrable, hloglog]
  rw [show (∑ p ∈ A.primeFinset x with A.norm p ≤ x, Real.log (A.norm p) / (A.norm p) ^ δ) =
      R x + Real.log x by dsimp [R, S₁]; rw [filter_primeFinset_norm_le A le_rfl]; ring,
    show (∑ p ∈ A.primeFinset x with A.norm p ≤ 2, Real.log (A.norm p) / (A.norm p) ^ δ) =
      R 2 + Real.log 2 by dsimp [R, S₁]; rw [filter_primeFinset_norm_le A hx]; ring,
    hint_abel] at habel
  have hsplit_int : (∫ t : ℝ in Ioi (2 : ℝ), R t / (t * (Real.log t) ^ 2)) =
      (∫ t : ℝ in (2 : ℝ)..x, R t / (t * (Real.log t) ^ 2)) +
        ∫ t : ℝ in Ioi x, R t / (t * (Real.log t) ^ 2) := by
    rw [← Ioc_union_Ioi_eq_Ioi hx, MeasureTheory.setIntegral_union Ioc_disjoint_Ioi_same
      measurableSet_Ioi (hR_int.mono_set Set.Ioc_subset_Ioi_self)
      (hR_int.mono_set (Ioi_subset_Ioi hx)), intervalIntegral.integral_of_le hx]
  rw [show (∑ p ∈ A.primeFinset x, (A.norm p) ^ (-δ)) -
      (Real.log (Real.log x) + A.mertensConstant δ) =
      R x / Real.log x - ∫ t : ℝ in Ioi x, R t / (t * (Real.log t) ^ 2) by
    rw [ArithmeticSemigroup.mertensConstant, hsplit_sum, habel,
      show (Real.log x)⁻¹ * (R x + Real.log x) = R x / Real.log x + 1 by field_simp [hlogx.ne'],
      show (Real.log 2)⁻¹ * (R 2 + Real.log 2) = R 2 / Real.log 2 + 1 by field_simp [hlog2.ne'],
      hsplit_int]; dsimp only [S₁, R] at *; ring]
  calc |R x / Real.log x - ∫ t : ℝ in Ioi x, R t / (t * (Real.log t) ^ 2)|
      ≤ |R x / Real.log x| + |∫ t : ℝ in Ioi x, R t / (t * (Real.log t) ^ 2)| := abs_sub _ _
    _ ≤ C₁ / Real.log x + C₁ / Real.log x := add_le_add
        (by rw [abs_div, abs_of_pos hlogx]; exact div_le_div_of_nonneg_right (hR x hx) hlogx.le)
        ((Real.norm_eq_abs _).symm ▸ (MeasureTheory.norm_integral_le_of_norm_le
          ((hf_dom_int.mono_set (Ioi_subset_Ioi hx)).const_mul C₁)
          (eventually_of_mem (ae_restrict_mem measurableSet_Ioi) (hR_norm hx))).trans_eq
          (by rw [MeasureTheory.integral_const_mul, hf_dom_tail x hx, div_eq_mul_inv]))
    _ = (2 * C₁) / Real.log x := by ring

/-- **Generalized Mertens' estimate (`O(1 / log x)`)**: under Axiom A with `δ > 0`,
`∑_{|p| ≤ x} |p|^{-δ} - (log log x + B_G) = O(1 / log x)` as `x → ∞`. -/
theorem ArithmeticSemigroup.SatisfiesAxiomA.primeSum_rpow_neg_sub_log_log_isBigO
    {A : ArithmeticSemigroup G} {A₀ δ η : ℝ} (h : A.SatisfiesAxiomA A₀ δ η) :
    (fun x : ℝ ↦ (∑ p ∈ A.primeFinset x, (A.norm p) ^ (-δ)) -
      (Real.log (Real.log x) + A.mertensConstant δ)) =O[atTop] fun x ↦ (1 : ℝ) / Real.log x :=
  have ⟨C, _, hC⟩ := h.exists_abs_primeSum_rpow_neg_sub_le
  IsBigO.of_bound C (eventually_ge_atTop (2 : ℝ) |>.mono fun x hx ↦ by
    have hlogx : 0 < Real.log x := Real.log_pos (by linarith)
    rw [Real.norm_eq_abs, Real.norm_of_nonneg (by positivity)]; exact (hC x hx).trans_eq (by ring))

/-- **Generalized Mertens' estimate (limit form)**: under Axiom A with `δ > 0`,
`∑_{|p| ≤ x} |p|^{-δ} - log log x → A.mertensConstant δ` as `x → ∞`. -/
theorem ArithmeticSemigroup.SatisfiesAxiomA.tendsto_primeSum_rpow_neg_sub_log_log
    {A : ArithmeticSemigroup G} {A₀ δ η : ℝ} (h : A.SatisfiesAxiomA A₀ δ η) :
    Tendsto (fun x : ℝ ↦ (∑ p ∈ A.primeFinset x, (A.norm p) ^ (-δ)) - Real.log (Real.log x))
      atTop (𝓝 (A.mertensConstant δ)) := by
  have h0 : Tendsto (fun x : ℝ ↦ (1 : ℝ) / Real.log x) atTop (𝓝 0) :=
    tendsto_const_nhds.div_atTop Real.tendsto_log_atTop
  simpa [sub_add_eq_sub_sub, sub_zero] using
    (h.primeSum_rpow_neg_sub_log_log_isBigO.trans_tendsto h0).add_const (A.mertensConstant δ)

end GeneralizedMertens
end NumberTheory
