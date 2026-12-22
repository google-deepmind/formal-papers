module

public import PaperLib.GroupTheory.Geometric.RapidDecay.Basic

/-!
# Group Sobolev Spaces in $C^*_r(G)$ and Lafforgue's Banach Subalgebra Theorem

This module constructs the group Sobolev spaces $H^s(G, S) \subseteq C^*_r(G)$ inside the reduced
group $C^*$-algebra via the faithful $\ell^2(G)$-vector map $x \mapsto x(\delta_1)$ and proves
Lafforgue's Banach $*$-subalgebra inequality:

1. **Faithful $\ell^2(G)$-vector map on $C^*_r(G)$**: `PaperLib.ReducedGroupCStar.toEll2`, its
   injectivity via faithfulness of the canonical tracial state, involution formula
   `(toEll2 (star x)) g = star (toEll2 x g⁻¹)`, operator-norm bound, and pointwise left-convolution
   series `PaperLib.ReducedGroupCStar.toEll2_mul`.
2. **Sobolev spaces $H^s(G, S) \subseteq C^*_r(G)$**: `PaperLib.ReducedGroupCStar.MemSobolevRD`,
   `PaperLib.ReducedGroupCStar.sobolevRDNorm`, operator-norm domination under Property RD, ball
   truncation `PaperLib.ReducedGroupCStar.ballTruncateAlg` with $(1 + n)^{-1} \|x\|_{H^{s+1}}$
   decay, and Cauchy completeness `PaperLib.ReducedGroupCStar.exists_memSobolevRD_limit_of_cauchy`.
3. **Lafforgue's Banach $*$-subalgebra theorem**: for $s \ge s_0$ under
   `PaperLib.Group.IsRapidDecayConstantPair S C s₀` and $\langle S \rangle = G$, $H^s(G, S)$ is
   closed under multiplication with $\|x y\|_{H^s} \le 2^{s + 1} C \|x\|_{H^s} \|y\|_{H^s}$
   (`PaperLib.ReducedGroupCStar.sobolevRDNorm_mul_le`,
   `PaperLib.ReducedGroupCStar.sobolevRDSubalgebra`).

## Main definitions

* `PaperLib.ReducedGroupCStar.toEll2`: canonical $\ell^2(G, \mathbb{C})$ vector $x(\delta_1)$
  attached to $x \in C^*_r(G)$.
* `PaperLib.ReducedGroupCStar.MemSobolevRD`: membership of $x \in C^*_r(G)$ in the order-$s$
  Sobolev space $H^s(G, S)$.
* `PaperLib.ReducedGroupCStar.sobolevRDNorm`: order-$s$ Sobolev norm $\|x\|_{2, s, S}$ on
  $C^*_r(G)$.
* `PaperLib.ReducedGroupCStar.ballTruncateAlg`: finite word-ball truncation $\Pi_{\le n}(x) \in
  \mathbb{C}[G]$ with respect to a finite symmetric generating set $S$.
* `PaperLib.ReducedGroupCStar.sobolevRDSubalgebra`: Lafforgue's Sobolev $*$-subalgebra
  $H^s(G, S) \subseteq C^*_r(G)$ for $s \ge s_0$.

## Main results

* `PaperLib.ReducedGroupCStar.toEll2_def`, `PaperLib.ReducedGroupCStar.toEll2_zero`,
  `PaperLib.ReducedGroupCStar.toEll2_one`, `PaperLib.ReducedGroupCStar.toEll2_add`,
  `PaperLib.ReducedGroupCStar.toEll2_sub`, `PaperLib.ReducedGroupCStar.toEll2_neg`,
  `PaperLib.ReducedGroupCStar.toEll2_smul`, `PaperLib.ReducedGroupCStar.toEll2_leftRegular`,
  `PaperLib.ReducedGroupCStar.toEll2_groupAlgebraToReducedGroupCStar`,
  `PaperLib.ReducedGroupCStar.toEll2_injective`,
  `PaperLib.ReducedGroupCStar.apply_ell2Basis_eq_rightRegular_toEll2`,
  `PaperLib.ReducedGroupCStar.toEll2_star`, `PaperLib.ReducedGroupCStar.norm_toEll2_le`,
  `PaperLib.ReducedGroupCStar.apply_eq_tsum_toEll2`, `PaperLib.ReducedGroupCStar.toEll2_mul`:
  API, injectivity, involution, norm bound, and convolution formula for `toEll2`.
* `PaperLib.ReducedGroupCStar.memSobolevRD_def`, `PaperLib.ReducedGroupCStar.memSobolevRD_iff`,
  `PaperLib.ReducedGroupCStar.sobolevRDNorm_def`,
  `PaperLib.ReducedGroupCStar.sobolevRDNorm_nonneg`,
  `PaperLib.ReducedGroupCStar.sobolevRDNorm_sq`,
  `PaperLib.ReducedGroupCStar.memSobolevRD_groupAlgebraToReducedGroupCStar`,
  `PaperLib.ReducedGroupCStar.sobolevRDNorm_groupAlgebraToReducedGroupCStar`,
  `PaperLib.ReducedGroupCStar.memSobolevRD_zero`, `PaperLib.ReducedGroupCStar.sobolevRDNorm_zero`,
  `PaperLib.ReducedGroupCStar.memSobolevRD_one`, `PaperLib.ReducedGroupCStar.sobolevRDNorm_one`,
  `PaperLib.ReducedGroupCStar.MemSobolevRD.smul`, `PaperLib.ReducedGroupCStar.sobolevRDNorm_smul`,
  `PaperLib.ReducedGroupCStar.MemSobolevRD.neg`, `PaperLib.ReducedGroupCStar.sobolevRDNorm_neg`,
  `PaperLib.ReducedGroupCStar.MemSobolevRD.star`, `PaperLib.ReducedGroupCStar.memSobolevRD_star`,
  `PaperLib.ReducedGroupCStar.sobolevRDNorm_star`, `PaperLib.ReducedGroupCStar.MemSobolevRD.mono`,
  `PaperLib.ReducedGroupCStar.sobolevRDNorm_mono`, `PaperLib.ReducedGroupCStar.MemSobolevRD.add`,
  `PaperLib.ReducedGroupCStar.MemSobolevRD.sub`, `PaperLib.ReducedGroupCStar.sobolevRDNorm_add_le`:
  Sobolev membership and normed $*$-vector-space API.
* `PaperLib.ReducedGroupCStar.exists_reducedGroupCStar_of_summable_sobolev`,
  `PaperLib.ReducedGroupCStar.hasSum_leftRegular_of_memSobolevRD`,
  `PaperLib.ReducedGroupCStar.norm_le_of_memSobolevRD`,
  `PaperLib.ReducedGroupCStar.exists_memSobolevRD_limit_of_cauchy`,
  `PaperLib.ReducedGroupCStar.ballTruncateAlg_def`,
  `PaperLib.ReducedGroupCStar.coeff_ballTruncateAlg`,
  `PaperLib.ReducedGroupCStar.sobolevRDNorm_sub_ballTruncateAlg_le`: unconditional summation,
  operator-norm domination, Cauchy completeness, and quantitative ball-truncation decay.
* `PaperLib.ReducedGroupCStar.MemSobolevRD.mul`, `PaperLib.ReducedGroupCStar.sobolevRDNorm_mul_le`,
  `PaperLib.ReducedGroupCStar.sobolevRDSubalgebra_def`,
  `PaperLib.ReducedGroupCStar.mem_sobolevRDSubalgebra_iff`: Lafforgue's Banach $*$-subalgebra
  closure and multiplicative Sobolev inequality.

## References

* P. Jolissaint, *Rapidly decreasing functions in reduced $C^*$-algebras of groups*, Trans. Amer.
  Math. Soc. 317 (1990), 167–196, `doi:10.2307/2001458`.
* V. Lafforgue, *K-théorie bivariante pour les algèbres de Banach et conjecture de Baum–Connes*,
  Invent. Math. 149 (2002), 1–95, `doi:10.1007/s002220200213`.
* I. Chatterji, *Introduction to the rapid decay property*, Contemporary Mathematics, vol. 691,
  Amer. Math. Soc., Providence, RI, 2017, `doi:10.1090/conm/691/13893`.
* N. P. Brown and N. Ozawa, *$C^*$-Algebras and Finite-Dimensional Approximations*, Graduate
  Studies in Mathematics, vol. 88, Amer. Math. Soc., Providence, RI, 2008, `doi:10.1090/gsm/088`.
* Isaac Goldbring, *Computable presentations of reduced group C*-algebras of groups with the
  rapid decay property*, arXiv:2610.05990 (2026) (source licensed under CC BY 4.0).
-/

public section

open scoped ENNReal GroupStarAlgebra InnerProductSpace Pointwise Topology

namespace PaperLib

/-! ### 3. Sobolev Spaces $H^s(G) \subseteq C^*_r(G)$ and Lafforgue's Banach Subalgebra Theorem -/

section LpTwoHelpers

private lemma memℓp_two_of_norm_le_lp {ι : Type*} {g : ι → ℂ} (ξ : lp (fun _ : ι ↦ ℂ) 2)
    (hg : ∀ x, ‖g x‖ ≤ ‖ξ x‖) : Memℓp g 2 := by
  rw [memℓp_gen_iff (by norm_num)]
  exact Summable.of_nonneg_of_le (fun _ ↦ by positivity)
    (fun x ↦ Real.rpow_le_rpow (norm_nonneg _) (hg x) (by norm_num))
    ((lp.memℓp ξ).summable (by norm_num))

private lemma memℓp_two_of_summable_sq {ι : Type*} {g : ι → ℂ}
    (hg : Summable fun x : ι ↦ ‖g x‖ ^ 2) : Memℓp g 2 := by
  rw [memℓp_gen_iff (by norm_num)]
  exact hg.congr fun x ↦ by rw [ENNReal.toReal_ofNat, Real.rpow_two]

private lemma lp2_hasSum_norm_sq_type {ι : Type*} (ξ : lp (fun _ : ι ↦ ℂ) 2) :
    HasSum (fun x : ι ↦ ‖ξ x‖ ^ 2) (‖ξ‖ ^ 2) := by
  simpa [ENNReal.toReal_ofNat, Real.rpow_two] using
    lp.hasSum_norm (p := (2 : ℝ≥0∞)) (by norm_num) ξ

end LpTwoHelpers

namespace ReducedGroupCStar

section SobolevRD

variable {G : Type*} [Group G]

/-- Canonical $\ell^2(G, \mathbb{C})$ vector $x(\delta_1)$ attached to an element
$x \in C^*_r(G)$. -/
noncomputable def toEll2 (x : PaperLib.ReducedGroupCStar G) : lp (fun _ : G ↦ ℂ) 2 :=
  x.val (PaperLib.ell2Basis G 1)

/-- Definitional unfolding of `ReducedGroupCStar.toEll2`. -/
theorem toEll2_def (x : PaperLib.ReducedGroupCStar G) :
    toEll2 x = x.val (PaperLib.ell2Basis G 1) := by rw [toEll2]

@[simp, grind =]
theorem toEll2_zero : toEll2 (0 : PaperLib.ReducedGroupCStar G) = 0 := by
  rw [toEll2_def]; rfl

@[simp, grind =]
theorem toEll2_one : toEll2 (1 : PaperLib.ReducedGroupCStar G) = PaperLib.ell2Basis G 1 := by
  rw [toEll2_def]; rfl

@[simp, grind =]
theorem toEll2_add (x y : PaperLib.ReducedGroupCStar G) :
    toEll2 (x + y) = toEll2 x + toEll2 y := by rw [toEll2_def, toEll2_def, toEll2_def]; rfl

@[simp, grind =]
theorem toEll2_sub (x y : PaperLib.ReducedGroupCStar G) :
    toEll2 (x - y) = toEll2 x - toEll2 y := by rw [toEll2_def, toEll2_def, toEll2_def]; rfl

@[simp, grind =]
theorem toEll2_neg (x : PaperLib.ReducedGroupCStar G) :
    toEll2 (-x) = -toEll2 x := by rw [toEll2_def, toEll2_def]; rfl

@[simp, grind =]
theorem toEll2_smul (c : ℂ) (x : PaperLib.ReducedGroupCStar G) :
    toEll2 (c • x) = c • toEll2 x := by rw [toEll2_def, toEll2_def]; rfl

@[simp, grind =]
theorem toEll2_leftRegular (g : G) :
    toEll2 (PaperLib.leftRegular G g) = PaperLib.ell2Basis G g := by
  rw [toEll2_def, PaperLib.coe_leftRegular, PaperLib.leftRegularCLM_ell2Basis, mul_one]

/-- On `PaperLib.groupAlgebraToReducedGroupCStar G f`, `toEll2` recovers the coefficients of $f$.
-/
@[simp, grind =]
theorem toEll2_groupAlgebraToReducedGroupCStar (f : MonoidAlgebra ℂ G) (g : G) :
    toEll2 (PaperLib.groupAlgebraToReducedGroupCStar G f) g = f.coeff g := by
  rw [toEll2_def, PaperLib.coe_groupAlgebraToReducedGroupCStar,
    PaperLib.groupAlgebraToLeftRegular_ell2Basis_one]

/-- Faithfulness of the $\ell^2(G)$-vector map $x \mapsto x(\delta_1)$ on $C^*_r(G)$. -/
theorem toEll2_injective : Function.Injective (toEll2 (G := G)) := fun x y hxy ↦ by
  have hz : (x - y).val (PaperLib.ell2Basis G 1) = 0 := by
    rw [← toEll2_def, toEll2_sub]; exact sub_eq_zero.mpr hxy
  have htr : PaperLib.canonicalGroupTrace G (star (x - y) * (x - y)) = 0 := by
    rw [PaperLib.canonicalGroupTrace_star_mul_self, hz, norm_zero]; simp
  exact sub_eq_zero.mp (PaperLib.canonicalGroupTrace_star_mul_self_eq_zero_iff.mp htr)

/-- Evaluation of $x \in C^*_r(G)$ on a standard basis vector $\delta_h$ via right-regular
translation of $x(\delta_1)$. -/
theorem apply_ell2Basis_eq_rightRegular_toEll2 (x : PaperLib.ReducedGroupCStar G) (h : G) :
    x.val (PaperLib.ell2Basis G h) = PaperLib.rightRegularCLM G h⁻¹ (toEll2 x) := by
  have hr : PaperLib.rightRegularCLM G h⁻¹ (PaperLib.ell2Basis G 1) = PaperLib.ell2Basis G h := by
    simp
  have hcomm := DFunLike.congr_fun
    (PaperLib.commute_reducedGroupCStar_rightRegularCLM x h⁻¹).eq (PaperLib.ell2Basis G 1)
  rw [← hr, toEll2_def]; exact hcomm

/-- Involution formula `(toEll2 (star x)) g = star (toEll2 x g⁻¹)` on $C^*_r(G)$, proved via
commutation with the right regular representation. -/
@[simp, grind =]
theorem toEll2_star (x : PaperLib.ReducedGroupCStar G) (g : G) :
    toEll2 (star x) g = star (toEll2 x g⁻¹) := by
  rw [← PaperLib.inner_ell2Basis_left g (toEll2 (star x)), toEll2_def]
  change ⟪PaperLib.ell2Basis G g, (star x.val) (PaperLib.ell2Basis G 1)⟫_ℂ = star (toEll2 x g⁻¹)
  rw [ContinuousLinearMap.star_eq_adjoint, ContinuousLinearMap.adjoint_inner_right,
    ← inner_conj_symm, PaperLib.inner_ell2Basis_left, apply_ell2Basis_eq_rightRegular_toEll2,
    PaperLib.rightRegularCLM_apply, one_mul]; rfl

/-- The $\ell^2(G)$-norm of `toEll2 x` is bounded by the $C^*_r(G)$ operator norm `‖x‖`. -/
theorem norm_toEll2_le (x : PaperLib.ReducedGroupCStar G) : ‖toEll2 x‖ ≤ ‖x‖ := by
  calc ‖toEll2 x‖ = ‖x.val (PaperLib.ell2Basis G 1)‖ := by rw [toEll2_def]
    _ ≤ ‖x.val‖ * ‖PaperLib.ell2Basis G 1‖ := x.val.le_opNorm (PaperLib.ell2Basis G 1)
    _ = ‖x‖ := by rw [PaperLib.norm_ell2Basis, mul_one]; rfl

/-- Pointwise left-convolution action of $x \in C^*_r(G)$ on $\xi \in \ell^2(G, \mathbb{C})$:
$(x \xi)(g) = \sum'_{a \in G} x(\delta_1)(a) \, \xi(a^{-1} g)$. -/
theorem apply_eq_tsum_toEll2 (x : PaperLib.ReducedGroupCStar G)
    (ξ : lp (fun _ : G ↦ ℂ) 2) (g : G) :
    x.val ξ g = ∑' a : G, toEll2 x a * ξ (a⁻¹ * g) := by
  have : Fact (1 ≤ (2 : ℝ≥0∞)) := ⟨by norm_num⟩
  rw [← PaperLib.inner_ell2Basis_left g (x.val ξ), ← ContinuousLinearMap.adjoint_inner_left,
    ← ContinuousLinearMap.star_eq_adjoint]
  change ⟪(star x).val (PaperLib.ell2Basis G g), ξ⟫_ℂ = _
  rw [lp.inner_eq_tsum]
  have hterm : ∀ h : G, ⟪((star x).val (PaperLib.ell2Basis G g)) h, ξ h⟫_ℂ =
      toEll2 x (g * h⁻¹) * ξ h := fun h ↦ by
    have h1 : ((star x).val (PaperLib.ell2Basis G g)) h = star (toEll2 x (g * h⁻¹)) := by
      rw [apply_ell2Basis_eq_rightRegular_toEll2 (star x) g, PaperLib.rightRegularCLM_apply,
        toEll2_star, mul_inv_rev, inv_inv]
    rw [h1, RCLike.inner_apply, show (starRingEnd ℂ) (star (toEll2 x (g * h⁻¹))) =
      star (star (toEll2 x (g * h⁻¹))) from rfl, star_star, mul_comm]
  simp_rw [hterm]
  let e : G ≃ G := (Equiv.inv G).trans (Equiv.mulRight g)
  rw [← e.tsum_eq]
  refine tsum_congr fun a ↦ ?_
  have hea : e a = a⁻¹ * g := rfl
  rw [hea, mul_inv_rev, inv_inv, mul_inv_cancel_left]

/-- Pointwise convolution formula for multiplication in $C^*_r(G)$. -/
theorem toEll2_mul (x y : PaperLib.ReducedGroupCStar G) (g : G) :
    toEll2 (x * y) g = ∑' a : G, toEll2 x a * toEll2 y (a⁻¹ * g) := by
  rw [toEll2_def]; exact apply_eq_tsum_toEll2 x (toEll2 y) g

/-- Membership of $x \in C^*_r(G)$ in the order-$s$ Sobolev space $H^s(G, S)$: summability of
$g \mapsto \|x(\delta_1)(g)\|^2 (1 + |g|_S)^{2s}$. -/
def MemSobolevRD (S : Set G) (s : ℝ) (x : PaperLib.ReducedGroupCStar G) : Prop :=
  Summable fun g : G ↦ ‖toEll2 x g‖ ^ 2 * (1 + (Group.wordLength S g : ℝ)) ^ (2 * s)

/-- Definitional unfolding of `ReducedGroupCStar.MemSobolevRD`. -/
theorem memSobolevRD_def (S : Set G) (s : ℝ) (x : PaperLib.ReducedGroupCStar G) :
    MemSobolevRD S s x =
      Summable (fun g : G ↦ ‖toEll2 x g‖ ^ 2 * (1 + (Group.wordLength S g : ℝ)) ^ (2 * s)) := by
  rw [MemSobolevRD]

@[simp, grind =]
theorem memSobolevRD_iff {S : Set G} {s : ℝ} {x : PaperLib.ReducedGroupCStar G} :
    MemSobolevRD S s x ↔
      Summable fun g : G ↦ ‖toEll2 x g‖ ^ 2 * (1 + (Group.wordLength S g : ℝ)) ^ (2 * s) := by
  rw [memSobolevRD_def]

/-- The order-$s$ Sobolev norm $\|x\|_{2, s, S} = (\sum'_{g \in G} |x(\delta_1)(g)|^2
(1 + |g|_S)^{2s})^{1/2}$ on $C^*_r(G)$. -/
noncomputable def sobolevRDNorm (S : Set G) (s : ℝ)
    (x : PaperLib.ReducedGroupCStar G) : ℝ :=
  Real.sqrt (∑' g : G, ‖toEll2 x g‖ ^ 2 * (1 + (Group.wordLength S g : ℝ)) ^ (2 * s))

/-- Definitional unfolding of `ReducedGroupCStar.sobolevRDNorm`. -/
theorem sobolevRDNorm_def (S : Set G) (s : ℝ) (x : PaperLib.ReducedGroupCStar G) :
    sobolevRDNorm S s x =
      Real.sqrt (∑' g : G, ‖toEll2 x g‖ ^ 2 * (1 + (Group.wordLength S g : ℝ)) ^ (2 * s)) := by
  rw [sobolevRDNorm]

/-- Nonnegativity of `sobolevRDNorm`. -/
theorem sobolevRDNorm_nonneg (S : Set G) (s : ℝ) (x : PaperLib.ReducedGroupCStar G) :
    0 ≤ sobolevRDNorm S s x := Real.sqrt_nonneg _

/-- Squared Sobolev norm identity on $C^*_r(G)$. -/
theorem sobolevRDNorm_sq (S : Set G) (s : ℝ) (x : PaperLib.ReducedGroupCStar G) :
    sobolevRDNorm S s x ^ 2 =
      ∑' g : G, ‖toEll2 x g‖ ^ 2 * (1 + (Group.wordLength S g : ℝ)) ^ (2 * s) :=
  Real.sq_sqrt (tsum_nonneg fun _ ↦ mul_nonneg (sq_nonneg _) (Real.rpow_nonneg (by positivity) _))

/-- Every group-algebra element belongs to `MemSobolevRD S s` for all $s \in \mathbb{R}$. -/
theorem memSobolevRD_groupAlgebraToReducedGroupCStar
    (S : Set G) (s : ℝ) (f : MonoidAlgebra ℂ G) :
    MemSobolevRD S s (PaperLib.groupAlgebraToReducedGroupCStar G f) := by
  rw [memSobolevRD_iff]
  refine summable_of_ne_finset_zero (s := f.coeff.support) fun g hg ↦ ?_
  rw [toEll2_groupAlgebraToReducedGroupCStar, Finsupp.notMem_support_iff.mp hg,
    norm_zero, sq, zero_mul, zero_mul]

/-- `sobolevRDNorm` agrees with `MonoidAlgebra.sobolevNorm` on $\mathbb{C}[G] \subseteq C^*_r(G)$.
-/
@[simp, grind =]
theorem sobolevRDNorm_groupAlgebraToReducedGroupCStar
    (S : Set G) (s : ℝ) (f : MonoidAlgebra ℂ G) :
    sobolevRDNorm S s (PaperLib.groupAlgebraToReducedGroupCStar G f) =
      MonoidAlgebra.sobolevNorm S s f := by
  rw [sobolevRDNorm_def, MonoidAlgebra.sobolevNorm_def]; congr 1
  rw [tsum_eq_sum fun g hg ↦ by
    rw [toEll2_groupAlgebraToReducedGroupCStar, Finsupp.notMem_support_iff.mp hg,
      norm_zero, sq, zero_mul, zero_mul]]
  exact Finset.sum_congr rfl fun g _ ↦ by rw [toEll2_groupAlgebraToReducedGroupCStar]

/-- The zero element of $C^*_r(G)$ belongs to $H^s(G, S)$. -/
theorem memSobolevRD_zero (S : Set G) (s : ℝ) :
    MemSobolevRD S s (0 : PaperLib.ReducedGroupCStar G) := by simp [memSobolevRD_iff]

@[simp, grind =]
theorem sobolevRDNorm_zero (S : Set G) (s : ℝ) :
    sobolevRDNorm S s (0 : PaperLib.ReducedGroupCStar G) = 0 := by simp [sobolevRDNorm_def]

/-- The identity element of $C^*_r(G)$ belongs to $H^s(G, S)$. -/
theorem memSobolevRD_one (S : Set G) (s : ℝ) :
    MemSobolevRD S s (1 : PaperLib.ReducedGroupCStar G) := by
  simpa using memSobolevRD_groupAlgebraToReducedGroupCStar S s 1

@[simp, grind =]
theorem sobolevRDNorm_one (S : Set G) (s : ℝ) :
    sobolevRDNorm S s (1 : PaperLib.ReducedGroupCStar G) = 1 := by
  have h1 : (1 : PaperLib.ReducedGroupCStar G) =
      PaperLib.groupAlgebraToReducedGroupCStar G 1 := (map_one _).symm
  rw [h1, sobolevRDNorm_groupAlgebraToReducedGroupCStar, MonoidAlgebra.one_def,
    MonoidAlgebra.sobolevNorm_single, norm_one, Group.wordLength_one, Nat.cast_zero, add_zero,
    Real.one_rpow, mul_one]

/-- Scalar-multiplication closure of `MemSobolevRD`. -/
theorem MemSobolevRD.smul {S : Set G} {s : ℝ} {x : PaperLib.ReducedGroupCStar G}
    (hx : MemSobolevRD S s x) (c : ℂ) : MemSobolevRD S s (c • x) := by
  rw [memSobolevRD_iff] at hx ⊢
  refine (hx.mul_left (‖c‖ ^ 2)).congr fun g ↦ ?_
  rw [toEll2_smul, FunLike.coe_smul, Pi.smul_apply, smul_eq_mul, norm_mul, mul_pow, mul_assoc]

/-- Complex-scalar homogeneity of `sobolevRDNorm`. -/
theorem sobolevRDNorm_smul (S : Set G) (s : ℝ) (c : ℂ)
    (x : PaperLib.ReducedGroupCStar G) : sobolevRDNorm S s (c • x) = ‖c‖ * sobolevRDNorm S s x := by
  rw [sobolevRDNorm_def, sobolevRDNorm_def]
  have htsum : (∑' g : G, ‖toEll2 (c • x) g‖ ^ 2 * (1 + (Group.wordLength S g : ℝ)) ^ (2 * s)) =
      ‖c‖ ^ 2 * ∑' g : G, ‖toEll2 x g‖ ^ 2 * (1 + (Group.wordLength S g : ℝ)) ^ (2 * s) := by
    rw [← tsum_mul_left]; refine tsum_congr fun g ↦ ?_
    rw [toEll2_smul, FunLike.coe_smul, Pi.smul_apply, smul_eq_mul, norm_mul, mul_pow, mul_assoc]
  rw [htsum, Real.sqrt_mul (sq_nonneg ‖c‖), Real.sqrt_sq (norm_nonneg c)]

/-- Negation closure of `MemSobolevRD`. -/
theorem MemSobolevRD.neg {S : Set G} {s : ℝ} {x : PaperLib.ReducedGroupCStar G}
    (hx : MemSobolevRD S s x) : MemSobolevRD S s (-x) := by simpa using hx.smul (-1 : ℂ)

@[simp, grind =]
theorem sobolevRDNorm_neg (S : Set G) (s : ℝ) (x : PaperLib.ReducedGroupCStar G) :
    sobolevRDNorm S s (-x) = sobolevRDNorm S s x := by simpa using sobolevRDNorm_smul S s (-1 : ℂ) x

/-- Involution invariance of `MemSobolevRD`. -/
theorem MemSobolevRD.star {S : Set G} {s : ℝ} {x : PaperLib.ReducedGroupCStar G}
    (hx : MemSobolevRD S s x) : MemSobolevRD S s (star x) := by
  rw [memSobolevRD_iff] at hx ⊢
  exact ((Equiv.inv G).summable_iff.mpr hx).congr fun g ↦ by
    simp [toEll2_star, Group.wordLength_inv]

/-- Equivalence of `MemSobolevRD` on `star x` and `x`. -/
@[grind =]
theorem memSobolevRD_star {S : Set G} {s : ℝ} {x : PaperLib.ReducedGroupCStar G} :
    MemSobolevRD S s (star x) ↔ MemSobolevRD S s x :=
  ⟨fun h ↦ star_star x ▸ h.star, MemSobolevRD.star⟩

/-- Involution invariance of `sobolevRDNorm`. -/
@[simp, grind =]
theorem sobolevRDNorm_star (S : Set G) (s : ℝ) (x : PaperLib.ReducedGroupCStar G) :
    sobolevRDNorm S s (star x) = sobolevRDNorm S s x := by
  rw [sobolevRDNorm_def, sobolevRDNorm_def]; congr 1; rw [← (Equiv.inv G).tsum_eq]
  exact tsum_congr fun g ↦ by simp [toEll2_star, Group.wordLength_inv]

/-- Monotonicity of `MemSobolevRD` for $s_1 \le s_2$. -/
theorem MemSobolevRD.mono {S : Set G} {s₁ s₂ : ℝ} (hs : s₁ ≤ s₂)
    {x : PaperLib.ReducedGroupCStar G} (hx : MemSobolevRD S s₂ x) : MemSobolevRD S s₁ x := by
  rw [memSobolevRD_iff] at hx ⊢
  refine Summable.of_nonneg_of_le (fun _ ↦ mul_nonneg (sq_nonneg _) (Real.rpow_nonneg
    (by positivity) _)) (fun g ↦ mul_le_mul_of_nonneg_left ?_ (sq_nonneg _)) hx
  exact Real.rpow_le_rpow_of_exponent_le
    (by linarith [Nat.cast_nonneg (α := ℝ) (Group.wordLength S g)]) (by linarith)

/-- Monotonicity of `sobolevRDNorm` on `MemSobolevRD S s₂`. -/
theorem sobolevRDNorm_mono {S : Set G} {s₁ s₂ : ℝ} (hs : s₁ ≤ s₂)
    {x : PaperLib.ReducedGroupCStar G} (hx : MemSobolevRD S s₂ x) :
    sobolevRDNorm S s₁ x ≤ sobolevRDNorm S s₂ x := by
  rw [sobolevRDNorm_def, sobolevRDNorm_def]; rw [memSobolevRD_iff] at hx
  refine Real.sqrt_le_sqrt (((MemSobolevRD.mono hs hx).tsum_le_tsum) (fun g ↦
    mul_le_mul_of_nonneg_left ?_ (sq_nonneg _)) hx)
  exact Real.rpow_le_rpow_of_exponent_le
    (by linarith [Nat.cast_nonneg (α := ℝ) (Group.wordLength S g)]) (by linarith)

private noncomputable def sobolevWeightToLp (S : Set G) (s : ℝ) (x : PaperLib.ReducedGroupCStar G)
    (hx : MemSobolevRD S s x) : lp (fun _ : G ↦ ℂ) 2 :=
  ⟨fun g ↦ (((1 + (Group.wordLength S g : ℝ)) ^ s : ℝ) : ℂ) * toEll2 x g,
    memℓp_two_of_summable_sq <| (memSobolevRD_iff.mp hx).congr fun g ↦ by
      have hrpow : ((1 + (Group.wordLength S g : ℝ)) ^ s) ^ 2 =
          (1 + (Group.wordLength S g : ℝ)) ^ (2 * s) := by
        rw [← Real.rpow_two, ← Real.rpow_mul (by positivity), mul_comm]
      rw [norm_mul, Complex.norm_real,
        Real.norm_of_nonneg (Real.rpow_nonneg (by positivity) s), mul_pow, hrpow, mul_comm]⟩

private lemma sobolevWeightToLp_apply (S : Set G) (s : ℝ) (x : PaperLib.ReducedGroupCStar G)
    (hx : MemSobolevRD S s x) (g : G) :
    sobolevWeightToLp S s x hx g =
      (((1 + (Group.wordLength S g : ℝ)) ^ s : ℝ) : ℂ) * toEll2 x g := rfl

private lemma norm_sobolevWeightToLp (S : Set G) (s : ℝ) (x : PaperLib.ReducedGroupCStar G)
    (hx : MemSobolevRD S s x) :
    ‖sobolevWeightToLp S s x hx‖ = sobolevRDNorm S s x := by
  have hhas := lp2_hasSum_norm_sq_type (sobolevWeightToLp S s x hx)
  have hcongr : (fun g : G ↦ ‖sobolevWeightToLp S s x hx g‖ ^ 2) =
      fun g : G ↦ ‖toEll2 x g‖ ^ 2 * (1 + (Group.wordLength S g : ℝ)) ^ (2 * s) := by
    ext g
    have hrpow : ((1 + (Group.wordLength S g : ℝ)) ^ s) ^ 2 =
        (1 + (Group.wordLength S g : ℝ)) ^ (2 * s) := by
      rw [← Real.rpow_two, ← Real.rpow_mul (by positivity), mul_comm]
    rw [sobolevWeightToLp_apply, norm_mul, Complex.norm_real,
      Real.norm_of_nonneg (Real.rpow_nonneg (by positivity) s), mul_pow, hrpow, mul_comm]
  rw [hcongr] at hhas
  exact (sq_eq_sq₀ (norm_nonneg _) (sobolevRDNorm_nonneg S s x)).mp
    (hhas.tsum_eq.symm.trans (sobolevRDNorm_sq S s x).symm)

/-- Additive closure of `MemSobolevRD`. -/
theorem MemSobolevRD.add {S : Set G} {s : ℝ} {x y : PaperLib.ReducedGroupCStar G}
    (hx : MemSobolevRD S s x) (hy : MemSobolevRD S s y) : MemSobolevRD S s (x + y) := by
  rw [memSobolevRD_iff] at hx hy ⊢
  refine Summable.of_nonneg_of_le (fun _ ↦ mul_nonneg (sq_nonneg _) (Real.rpow_nonneg
    (by positivity) _)) (fun g ↦ ?_) ((Summable.add hx hy).mul_left 2)
  have hnorm : ‖toEll2 (x + y) g‖ ^ 2 ≤ 2 * (‖toEll2 x g‖ ^ 2 + ‖toEll2 y g‖ ^ 2) := by
    have hle : ‖toEll2 (x + y) g‖ ≤ ‖toEll2 x g‖ + ‖toEll2 y g‖ := by
      rw [toEll2_add]; exact norm_add_le _ _
    have hsq := pow_le_pow_left₀ (norm_nonneg _) hle 2
    nlinarith [sq_nonneg (‖toEll2 x g‖ - ‖toEll2 y g‖)]
  calc ‖toEll2 (x + y) g‖ ^ 2 * (1 + (Group.wordLength S g : ℝ)) ^ (2 * s)
      ≤ (2 * (‖toEll2 x g‖ ^ 2 + ‖toEll2 y g‖ ^ 2)) *
          (1 + (Group.wordLength S g : ℝ)) ^ (2 * s) :=
        mul_le_mul_of_nonneg_right hnorm (Real.rpow_nonneg (by positivity) _)
    _ = 2 * (‖toEll2 x g‖ ^ 2 * (1 + (Group.wordLength S g : ℝ)) ^ (2 * s) +
          ‖toEll2 y g‖ ^ 2 * (1 + (Group.wordLength S g : ℝ)) ^ (2 * s)) := by ring

/-- Subtractive closure of `MemSobolevRD`. -/
theorem MemSobolevRD.sub {S : Set G} {s : ℝ} {x y : PaperLib.ReducedGroupCStar G}
    (hx : MemSobolevRD S s x) (hy : MemSobolevRD S s y) : MemSobolevRD S s (x - y) :=
  sub_eq_add_neg x y ▸ hx.add hy.neg

/-- Triangle inequality for `sobolevRDNorm` on `MemSobolevRD S s`. -/
theorem sobolevRDNorm_add_le {S : Set G} {s : ℝ} {x y : PaperLib.ReducedGroupCStar G}
    (hx : MemSobolevRD S s x) (hy : MemSobolevRD S s y) :
    sobolevRDNorm S s (x + y) ≤ sobolevRDNorm S s x + sobolevRDNorm S s y := by
  rw [← norm_sobolevWeightToLp S s (x + y) (hx.add hy), ← norm_sobolevWeightToLp S s x hx,
    ← norm_sobolevWeightToLp S s y hy]
  have heq : sobolevWeightToLp S s (x + y) (hx.add hy) =
      sobolevWeightToLp S s x hx + sobolevWeightToLp S s y hy := by
    ext g
    rw [FunLike.coe_add, Pi.add_apply, sobolevWeightToLp_apply, sobolevWeightToLp_apply,
      sobolevWeightToLp_apply, toEll2_add, FunLike.coe_add, Pi.add_apply, mul_add]
  rw [heq]; exact norm_add_le _ _

/-- Under `Group.IsRapidDecayConstantPair S C s₀`, any coefficient family $c : G \to \mathbb{C}$
with summable $s_0$-Sobolev squares converges unconditionally in $C^*_r(G)$ to an element $y$
with $y(\delta_1) = c$ and $\|y\|_{C^*_r(G)} \le C \|c\|_{H^{s_0}}$. -/
theorem exists_reducedGroupCStar_of_summable_sobolev {S : Set G} {C s₀ : ℝ}
    (hRD : Group.IsRapidDecayConstantPair S C s₀) {c : G → ℂ}
    (hc : Summable fun g : G ↦ ‖c g‖ ^ 2 * (1 + (Group.wordLength S g : ℝ)) ^ (2 * s₀)) :
    ∃ y : PaperLib.ReducedGroupCStar G, HasSum (fun g : G ↦ c g • PaperLib.leftRegular G g) y ∧
      (∀ g : G, toEll2 y g = c g) ∧ ‖y‖ ≤ C * Real.sqrt
        (∑' g : G, ‖c g‖ ^ 2 * (1 + (Group.wordLength S g : ℝ)) ^ (2 * s₀)) := by
  classical
  obtain ⟨hC_pos, _, hRD_bound⟩ := Group.isRapidDecayConstantPair_iff.mp hRD
  set w : G → ℝ := fun g ↦ ‖c g‖ ^ 2 * (1 + (Group.wordLength S g : ℝ)) ^ (2 * s₀)
  have hw_nn : ∀ g, 0 ≤ w g := fun _ ↦
    mul_nonneg (sq_nonneg _) (Real.rpow_nonneg (by positivity) _)
  have hfin_bound : ∀ t : Finset G,
      ‖∑ g ∈ t, c g • PaperLib.leftRegular G g‖ ≤ C * Real.sqrt (∑ g ∈ t, w g) := fun t ↦ by
    let f : MonoidAlgebra ℂ G := ∑ g ∈ t, MonoidAlgebra.single g (c g)
    have hmap : PaperLib.groupAlgebraToReducedGroupCStar G f =
        ∑ g ∈ t, c g • PaperLib.leftRegular G g := by
      simp [f, map_sum]
    have hcoeff : ∀ g : G, f.coeff g = if g ∈ t then c g else 0 := fun g ↦ by
      simp [f, MonoidAlgebra.coeff_sum, sum_apply, MonoidAlgebra.coeff_single,
        Finsupp.single_apply]
    have hsupp : f.coeff.support ⊆ t := fun g hg ↦ by
      by_contra hgt; exact Finsupp.mem_support_iff.mp hg (by rw [hcoeff]; simp [hgt])
    have hsob : MonoidAlgebra.sobolevNorm S s₀ f ≤ Real.sqrt (∑ g ∈ t, w g) := by
      rw [MonoidAlgebra.sobolevNorm_def]
      refine Real.sqrt_le_sqrt ((Finset.sum_le_sum_of_subset_of_nonneg hsupp fun _ _ _ ↦
        mul_nonneg (sq_nonneg _) (Real.rpow_nonneg (by positivity) _)).trans
        (Finset.sum_le_sum fun g hg ↦ ?_))
      rw [hcoeff g]; simp [hg, w]
    exact hmap ▸ (hRD_bound f).trans (mul_le_mul_of_nonneg_left hsob hC_pos.le)
  have hsum_op : Summable (fun g : G ↦ c g • PaperLib.leftRegular G g) := by
    rw [summable_iff_vanishing_norm]; intro ε hε
    obtain ⟨s, hs⟩ := (summable_iff_vanishing_norm.mp hc) ((ε / C) ^ 2 / 2) (by positivity)
    refine ⟨s, fun t hts ↦ ?_⟩
    have hwt : ∑ g ∈ t, w g < (ε / C) ^ 2 / 2 :=
      (Real.norm_of_nonneg (Finset.sum_nonneg fun g _ ↦ hw_nn g)) ▸ hs t hts
    have hsqrt_lt : Real.sqrt (∑ g ∈ t, w g) < ε / C := by
      rw [Real.sqrt_lt' (div_pos hε hC_pos)]; linarith [sq_pos_of_pos (div_pos hε hC_pos)]
    exact (hfin_bound t).trans_lt ((mul_lt_mul_of_pos_left hsqrt_lt hC_pos).trans_eq
      (mul_div_cancel₀ ε hC_pos.ne'))
  set y := ∑' g : G, c g • PaperLib.leftRegular G g
  have hhas : HasSum (fun g : G ↦ c g • PaperLib.leftRegular G g) y := hsum_op.hasSum
  have hy_coeff : ∀ h : G, toEll2 y h = c h := fun h ↦ by
    let evalH : PaperLib.ReducedGroupCStar G →L[ℂ] ℂ :=
      ((innerSL ℂ (PaperLib.ell2Basis G h)).comp
        (ContinuousLinearMap.apply ℂ _ (PaperLib.ell2Basis G 1))).comp
        (PaperLib.reducedGroupCStarSubalgebra G).toSubmodule.subtypeL
    have heval_apply : ∀ z : PaperLib.ReducedGroupCStar G, evalH z = toEll2 z h := fun z ↦ by
      change ⟪PaperLib.ell2Basis G h, z.val (PaperLib.ell2Basis G 1)⟫_ℂ = toEll2 z h
      rw [PaperLib.inner_ell2Basis_left, toEll2_def]
    have hmap := hhas.map evalH evalH.continuous
    rw [heval_apply] at hmap
    have hsingle : (evalH ∘ fun g : G ↦ c g • PaperLib.leftRegular G g) = Pi.single h (c h) := by
      ext g
      rw [Function.comp_apply, heval_apply, toEll2_smul,
        toEll2_leftRegular, FunLike.coe_smul, Pi.smul_apply, smul_eq_mul]
      by_cases hgh : h = g
      · subst hgh; simp
      · rw [PaperLib.ell2Basis_apply_of_ne hgh, mul_zero, Pi.single_eq_of_ne (Ne.symm hgh)]
    rw [hsingle] at hmap; exact hmap.unique (hasSum_pi_single h (c h))
  refine ⟨y, hhas, hy_coeff, le_of_tendsto hhas.norm (Filter.Eventually.of_forall fun t ↦
    (hfin_bound t).trans (mul_le_mul_of_nonneg_left
      (Real.sqrt_le_sqrt (hc.sum_le_tsum t fun g _ ↦ hw_nn g)) hC_pos.le))⟩

/-- Under `Group.IsRapidDecayConstantPair S C s₀`, every $x \in H^{s_0}(G, S)$ expands in operator
norm as $\sum'_{g \in G} x(\delta_1)(g) \lambda_g$. -/
theorem hasSum_leftRegular_of_memSobolevRD {S : Set G} {C s₀ : ℝ}
    (hRD : Group.IsRapidDecayConstantPair S C s₀) {x : PaperLib.ReducedGroupCStar G}
    (hx : MemSobolevRD S s₀ x) :
    HasSum (fun g : G ↦ toEll2 x g • PaperLib.leftRegular G g) x := by
  obtain ⟨y, hhas, hy_eq, _⟩ :=
    exists_reducedGroupCStar_of_summable_sobolev hRD (memSobolevRD_iff.mp hx)
  exact (toEll2_injective (by ext g; exact hy_eq g) : y = x) ▸ hhas

/-- Operator-norm domination by `sobolevRDNorm` on $H^{s_0}(G, S)$. -/
theorem norm_le_of_memSobolevRD {S : Set G} {C s₀ : ℝ}
    (hRD : Group.IsRapidDecayConstantPair S C s₀) {x : PaperLib.ReducedGroupCStar G}
    (hx : MemSobolevRD S s₀ x) : ‖x‖ ≤ C * sobolevRDNorm S s₀ x := by
  obtain ⟨y, _, hy_eq, hy_norm⟩ :=
    exists_reducedGroupCStar_of_summable_sobolev hRD (memSobolevRD_iff.mp hx)
  rw [sobolevRDNorm_def]
  exact (toEll2_injective (by ext g; exact hy_eq g) : y = x) ▸ hy_norm

/-- Sequential Cauchy completeness of $H^s(G, S)$ (`MemSobolevRD S s`) under `sobolevRDNorm S s`
whenever $(G, S)$ satisfies `IsRapidDecayConstantPair S C s₀` with $s_0 \le s$. -/
theorem exists_memSobolevRD_limit_of_cauchy {S : Set G} {C s₀ s : ℝ}
    (hRD : Group.IsRapidDecayConstantPair S C s₀) (hs : s₀ ≤ s)
    {u : ℕ → PaperLib.ReducedGroupCStar G} (hu : ∀ n, MemSobolevRD S s (u n))
    (hcauchy : ∀ ε > 0, ∃ N : ℕ, ∀ m ≥ N, ∀ n ≥ N, sobolevRDNorm S s (u m - u n) < ε) :
    ∃ x : PaperLib.ReducedGroupCStar G, MemSobolevRD S s x ∧
      Filter.Tendsto (fun n ↦ sobolevRDNorm S s (u n - x)) Filter.atTop (𝓝 0) := by
  let v : ℕ → lp (fun _ : G ↦ ℂ) 2 := fun n ↦ sobolevWeightToLp S s (u n) (hu n)
  have hv_cauchy : CauchySeq v := by
    rw [Metric.cauchySeq_iff]; intro ε hε; obtain ⟨N, hN⟩ := hcauchy ε hε
    refine ⟨N, fun m hm n hn ↦ ?_⟩
    have hsub : v m - v n = sobolevWeightToLp S s (u m - u n) ((hu m).sub (hu n)) := by
      ext g; rw [FunLike.coe_sub, Pi.sub_apply, sobolevWeightToLp_apply, sobolevWeightToLp_apply,
        sobolevWeightToLp_apply, toEll2_sub, FunLike.coe_sub, Pi.sub_apply, mul_sub]
    rw [dist_eq_norm, hsub, norm_sobolevWeightToLp]; exact hN m hm n hn
  obtain ⟨η, hη⟩ := cauchySeq_tendsto_of_complete hv_cauchy
  let c : G → ℂ := fun g ↦ (((1 + (Group.wordLength S g : ℝ)) ^ (-s) : ℝ) : ℂ) * η g
  have hc_sum_s : Summable fun g : G ↦ ‖c g‖ ^ 2 * (1 + (Group.wordLength S g : ℝ)) ^ (2 * s) := by
    refine (lp2_hasSum_norm_sq_type η).summable.congr fun g ↦ ?_
    have hrpow : ((1 + (Group.wordLength S g : ℝ)) ^ (-s)) ^ 2 *
        (1 + (Group.wordLength S g : ℝ)) ^ (2 * s) = 1 := by
      rw [← Real.rpow_two, ← Real.rpow_mul (by positivity), ← Real.rpow_add (by positivity)]
      ring_nf; exact Real.rpow_zero _
    dsimp only [c]; rw [norm_mul, Complex.norm_real,
      Real.norm_of_nonneg (Real.rpow_nonneg (by positivity) _), mul_pow, mul_right_comm, hrpow,
      one_mul]
  have hc_sum_s₀ : Summable fun g : G ↦
      ‖c g‖ ^ 2 * (1 + (Group.wordLength S g : ℝ)) ^ (2 * s₀) := by
    refine Summable.of_nonneg_of_le (fun _ ↦ mul_nonneg (sq_nonneg _) (Real.rpow_nonneg
      (by positivity) _)) (fun g ↦ mul_le_mul_of_nonneg_left ?_ (sq_nonneg _)) hc_sum_s
    exact Real.rpow_le_rpow_of_exponent_le
      (by linarith [Nat.cast_nonneg (α := ℝ) (Group.wordLength S g)]) (by linarith)
  obtain ⟨x, _, hx_coeff, _⟩ := exists_reducedGroupCStar_of_summable_sobolev hRD hc_sum_s₀
  have hx_mem : MemSobolevRD S s x :=
    memSobolevRD_iff.mpr (hc_sum_s.congr fun g ↦ by rw [hx_coeff g])
  have hx_lp : sobolevWeightToLp S s x hx_mem = η := by
    ext g; rw [sobolevWeightToLp_apply, hx_coeff g]; dsimp only [c]
    rw [← mul_assoc, ← Complex.ofReal_mul, ← Real.rpow_add (by positivity), add_neg_cancel,
      Real.rpow_zero, Complex.ofReal_one, one_mul]
  refine ⟨x, hx_mem, (tendsto_iff_norm_sub_tendsto_zero.mp hη).congr fun n ↦ ?_⟩
  have hdiff : v n - η = sobolevWeightToLp S s (u n - x) ((hu n).sub hx_mem) := by
    rw [← hx_lp]; ext g; rw [FunLike.coe_sub, Pi.sub_apply, sobolevWeightToLp_apply,
      sobolevWeightToLp_apply, sobolevWeightToLp_apply, toEll2_sub, FunLike.coe_sub, Pi.sub_apply,
      mul_sub]
  rw [hdiff, norm_sobolevWeightToLp]

/-- Finite word-ball truncation $\Pi_{\le n}(x) = \sum_{|g|_S \le n} x(\delta_1)(g) \, g \in
\mathbb{C}[G]$ of $x \in C^*_r(G)$ with respect to a finite symmetric generating set $S$. -/
noncomputable def ballTruncateAlg (S : Set G) (hSfin : S.Finite)
    (hSsymm : Group.IsSymmetricGeneratingSet S) (n : ℕ) (x : PaperLib.ReducedGroupCStar G) :
    MonoidAlgebra ℂ G :=
  ∑ g ∈ (Group.finite_setOf_wordLength_le hSsymm.closure_eq_top hSfin n).toFinset,
    MonoidAlgebra.single g (toEll2 x g)

/-- Definitional unfolding of `ReducedGroupCStar.ballTruncateAlg`. -/
theorem ballTruncateAlg_def (S : Set G) (hSfin : S.Finite)
    (hSsymm : Group.IsSymmetricGeneratingSet S) (n : ℕ) (x : PaperLib.ReducedGroupCStar G) :
    ballTruncateAlg S hSfin hSsymm n x =
      ∑ g ∈ (Group.finite_setOf_wordLength_le hSsymm.closure_eq_top hSfin n).toFinset,
        MonoidAlgebra.single g (toEll2 x g) := by rw [ballTruncateAlg]

/-- Coefficients of `ballTruncateAlg`: `toEll2 x g` on `{g : |g|_S ≤ n}` and `0` outside. -/
theorem coeff_ballTruncateAlg (S : Set G) (hSfin : S.Finite)
    (hSsymm : Group.IsSymmetricGeneratingSet S) (n : ℕ) (x : PaperLib.ReducedGroupCStar G) (g : G) :
    (ballTruncateAlg S hSfin hSsymm n x).coeff g =
      if Group.wordLength S g ≤ n then toEll2 x g else 0 := by
  classical
  rw [ballTruncateAlg_def, MonoidAlgebra.coeff_sum, sum_apply]
  simp only [MonoidAlgebra.coeff_single, Finsupp.single_apply, Finset.sum_ite_eq,
    Set.Finite.mem_toFinset, Set.mem_ofPred_eq]

/-- Quantitative Sobolev tail estimate for ball truncation:
$\|x - \lambda(\Pi_{\le n}(x))\|_{2, s, S} \le (1 + n)^{-1} \|x\|_{2, s + 1, S}$ for every
$x \in H^{s + 1}(G, S)$. -/
theorem sobolevRDNorm_sub_ballTruncateAlg_le {S : Set G}
    (hSfin : S.Finite) (hSsymm : Group.IsSymmetricGeneratingSet S) (n : ℕ) {s : ℝ}
    {x : PaperLib.ReducedGroupCStar G} (hx : MemSobolevRD S (s + 1) x) :
    sobolevRDNorm S s
        (x - PaperLib.groupAlgebraToReducedGroupCStar G (ballTruncateAlg S hSfin hSsymm n x)) ≤
      (1 + (n : ℝ))⁻¹ * sobolevRDNorm S (s + 1) x := by
  set y := x - PaperLib.groupAlgebraToReducedGroupCStar G (ballTruncateAlg S hSfin hSsymm n x)
  have hy_mem : MemSobolevRD S s y :=
    (hx.mono (by linarith)).sub (memSobolevRD_groupAlgebraToReducedGroupCStar S s _)
  have hn_pos : 0 < 1 + (n : ℝ) := by positivity
  have hsq : sobolevRDNorm S s y ^ 2 ≤ ((1 + (n : ℝ))⁻¹ * sobolevRDNorm S (s + 1) x) ^ 2 := by
    rw [sobolevRDNorm_sq, mul_pow, sobolevRDNorm_sq, ← tsum_mul_left]
    refine (memSobolevRD_iff.mp hy_mem).tsum_le_tsum (fun g ↦ ?_)
      ((memSobolevRD_iff.mp hx).mul_left (((1 + (n : ℝ))⁻¹) ^ 2))
    have hyg : toEll2 y g = if Group.wordLength S g ≤ n then 0 else toEll2 x g := by
      rw [toEll2_sub, FunLike.coe_sub, Pi.sub_apply, toEll2_groupAlgebraToReducedGroupCStar,
        coeff_ballTruncateAlg]; split_ifs <;> simp
    rw [hyg]; split_ifs with hle
    · rw [norm_zero, zero_pow two_ne_zero, zero_mul]
      exact mul_nonneg (sq_nonneg _)
        (mul_nonneg (sq_nonneg _) (Real.rpow_nonneg (by positivity) _))
    · have hgt : 1 + (n : ℝ) ≤ 1 + (Group.wordLength S g : ℝ) := by
        exact_mod_cast Nat.add_le_add_left (Nat.le_of_not_le hle) 1
      have hinv_le : ((1 + (Group.wordLength S g : ℝ))⁻¹) ^ 2 ≤ ((1 + (n : ℝ))⁻¹) ^ 2 :=
        pow_le_pow_left₀ (by positivity) (inv_anti₀ hn_pos hgt) 2
      have hexp : (1 + (Group.wordLength S g : ℝ)) ^ (2 * s) =
          ((1 + (Group.wordLength S g : ℝ))⁻¹) ^ 2 *
            (1 + (Group.wordLength S g : ℝ)) ^ (2 * (s + 1)) := by
        have hw_pos : 0 < 1 + (Group.wordLength S g : ℝ) := by positivity
        rw [show 2 * (s + 1) = 2 * s + 2 by ring, Real.rpow_add hw_pos, Real.rpow_ofNat,
          inv_pow, mul_left_comm, inv_mul_cancel₀ (pow_ne_zero 2 hw_pos.ne'), mul_one]
      calc ‖toEll2 x g‖ ^ 2 * (1 + (Group.wordLength S g : ℝ)) ^ (2 * s)
          = ((1 + (Group.wordLength S g : ℝ))⁻¹) ^ 2 *
              (‖toEll2 x g‖ ^ 2 * (1 + (Group.wordLength S g : ℝ)) ^ (2 * (s + 1))) := by
            rw [hexp]; ring
        _ ≤ ((1 + (n : ℝ))⁻¹) ^ 2 *
              (‖toEll2 x g‖ ^ 2 * (1 + (Group.wordLength S g : ℝ)) ^ (2 * (s + 1))) :=
            mul_le_mul_of_nonneg_right hinv_le
              (mul_nonneg (sq_nonneg _) (Real.rpow_nonneg (by positivity) _))
  exact (sq_le_sq₀ (sobolevRDNorm_nonneg S s y)
    (mul_nonneg (by positivity) (sobolevRDNorm_nonneg S (s + 1) x))).mp hsq

private lemma lafforgue_product_bound_aux {S : Set G} (hS : Subgroup.closure S = ⊤)
    {C s₀ s : ℝ} (hRD : Group.IsRapidDecayConstantPair S C s₀) (hs : s₀ ≤ s)
    {x y : PaperLib.ReducedGroupCStar G} (hx : MemSobolevRD S s x)
    (hy : MemSobolevRD S s y) :
    ∃ ζ : lp (fun _ : G ↦ ℂ) 2,
      (∀ g : G, ‖toEll2 (x * y) g‖ * (1 + (Group.wordLength S g : ℝ)) ^ s ≤ ‖ζ g‖) ∧
      ‖ζ‖ ≤ 2 ^ (s + 1) * C *
        sobolevRDNorm S s x * sobolevRDNorm S s y := by
  obtain ⟨hC_pos, hs₀_nn, _⟩ := Group.isRapidDecayConstantPair_iff.mp hRD
  have hs_nn : 0 ≤ s := hs₀_nn.trans hs
  let cX : G → ℂ := fun a ↦ (‖toEll2 x a‖ : ℂ)
  have hcX : Summable fun a : G ↦ ‖cX a‖ ^ 2 * (1 + (Group.wordLength S a : ℝ)) ^ (2 * s₀) :=
    (memSobolevRD_iff.mp (hx.mono hs)).congr fun a ↦ by simp [cX]
  obtain ⟨Xpos, _, hXpos_coeff, hXpos_norm⟩ := exists_reducedGroupCStar_of_summable_sobolev hRD hcX
  have hXpos_le : ‖Xpos‖ ≤ C * sobolevRDNorm S s x :=
    hXpos_norm.trans <| mul_le_mul_of_nonneg_left
      ((show Real.sqrt (∑' a : G, ‖cX a‖ ^ 2 * (1 + (Group.wordLength S a : ℝ)) ^ (2 * s₀)) =
          sobolevRDNorm S s₀ x by
        rw [sobolevRDNorm_def]; congr 1
        exact tsum_congr fun a ↦ by simp [cX]).trans_le
        (sobolevRDNorm_mono hs hx))
      hC_pos.le
  let cY : G → ℂ := fun b ↦ (‖toEll2 y b⁻¹‖ : ℂ)
  have hcY : Summable fun b : G ↦ ‖cY b‖ ^ 2 * (1 + (Group.wordLength S b : ℝ)) ^ (2 * s₀) :=
    (memSobolevRD_iff.mp (hy.star.mono hs)).congr fun b ↦ by
      simp [cY, toEll2_star]
  obtain ⟨Ypos, _, hYpos_coeff, hYpos_norm⟩ := exists_reducedGroupCStar_of_summable_sobolev hRD hcY
  have hYpos_le : ‖Ypos‖ ≤ C * sobolevRDNorm S s y := by
    refine hYpos_norm.trans (mul_le_mul_of_nonneg_left ?_ hC_pos.le)
    have heq : Real.sqrt (∑' b : G, ‖cY b‖ ^ 2 * (1 + (Group.wordLength S b : ℝ)) ^ (2 * s₀)) =
        sobolevRDNorm S s₀ (star y) := by
      rw [sobolevRDNorm_def]; congr 1
      exact tsum_congr fun b ↦ by simp [cY, toEll2_star]
    rw [heq, sobolevRDNorm_star]
    exact sobolevRDNorm_mono hs hy
  have hηY_eq : ∀ b : G,
      ‖(((‖toEll2 y b‖ * (1 + (Group.wordLength S b : ℝ)) ^ s) : ℝ) : ℂ)‖ =
        ‖sobolevWeightToLp S s y hy b‖ := fun b ↦ by
    rw [Complex.norm_real,
      Real.norm_of_nonneg (mul_nonneg (norm_nonneg _) (Real.rpow_nonneg (by positivity) _)),
      sobolevWeightToLp_apply, norm_mul, Complex.norm_real,
      Real.norm_of_nonneg (Real.rpow_nonneg (by positivity) _), mul_comm]
  let ηY : lp (fun _ : G ↦ ℂ) 2 :=
    ⟨fun b ↦ (((‖toEll2 y b‖ * (1 + (Group.wordLength S b : ℝ)) ^ s) : ℝ) : ℂ),
      memℓp_two_of_norm_le_lp (sobolevWeightToLp S s y hy) fun b ↦ (hηY_eq b).le⟩
  have hηY_apply : ∀ b : G, ηY b =
      (((‖toEll2 y b‖ * (1 + (Group.wordLength S b : ℝ)) ^ s) : ℝ) : ℂ) := fun _ ↦ rfl
  have hηY_norm : ‖ηY‖ ≤ sobolevRDNorm S s y :=
    (lp.norm_mono (by norm_num) fun b ↦ (hηY_eq b).le).trans_eq (norm_sobolevWeightToLp S s y hy)
  have hξX_eq : ∀ a : G,
      ‖(((‖toEll2 x a⁻¹‖ * (1 + (Group.wordLength S a⁻¹ : ℝ)) ^ s) : ℝ) : ℂ)‖ =
        ‖sobolevWeightToLp S s (star x) hx.star a‖ := fun a ↦ by
    rw [Complex.norm_real,
      Real.norm_of_nonneg (mul_nonneg (norm_nonneg _) (Real.rpow_nonneg (by positivity) _)),
      sobolevWeightToLp_apply, norm_mul, Complex.norm_real, toEll2_star,
      norm_star, Group.wordLength_inv,
      Real.norm_of_nonneg (Real.rpow_nonneg (by positivity) _), mul_comm]
  let ξX : lp (fun _ : G ↦ ℂ) 2 :=
    ⟨fun a ↦ (((‖toEll2 x a⁻¹‖ * (1 + (Group.wordLength S a⁻¹ : ℝ)) ^ s) : ℝ) : ℂ),
      memℓp_two_of_norm_le_lp (sobolevWeightToLp S s (star x) hx.star) fun a ↦ (hξX_eq a).le⟩
  have hξX_apply : ∀ a : G, ξX a =
      (((‖toEll2 x a⁻¹‖ * (1 + (Group.wordLength S a⁻¹ : ℝ)) ^ s) : ℝ) : ℂ) := fun _ ↦ rfl
  have hξX_norm : ‖ξX‖ ≤ sobolevRDNorm S s x :=
    (lp.norm_mono (by norm_num) fun a ↦ (hξX_eq a).le).trans_eq
      ((norm_sobolevWeightToLp S s (star x) hx.star).trans
        (sobolevRDNorm_star S s x))
  let ζ₁ : lp (fun _ : G ↦ ℂ) 2 := PaperLib.lpPermCLM (Equiv.inv G) (Ypos.val ξX)
  let ζ₂ : lp (fun _ : G ↦ ℂ) 2 := Xpos.val ηY
  let ζ : lp (fun _ : G ↦ ℂ) 2 := ((2 ^ s : ℝ) : ℂ) • (ζ₁ + ζ₂)
  have hζ₁_norm : ‖ζ₁‖ ≤ C * sobolevRDNorm S s x * sobolevRDNorm S s y := by
    have hperm : ‖ζ₁‖ ≤ ‖Ypos.val ξX‖ := by
      simpa only [one_mul] using (PaperLib.lpPermCLM (Equiv.inv G)).le_opNorm (Ypos.val ξX) |>.trans
        (mul_le_of_le_one_left (norm_nonneg _)
          (ContinuousLinearMap.opNorm_le_bound _ zero_le_one fun f ↦ by
            rw [one_mul, lp.norm_eq_tsum_rpow (by norm_num), lp.norm_eq_tsum_rpow (by norm_num)]
            exact le_of_eq (congrArg (· ^ (1 / (2 : ℝ≥0∞).toReal))
              ((Equiv.inv G).tsum_eq fun k ↦ ‖f k‖ ^ (2 : ℝ≥0∞).toReal))))
    calc ‖ζ₁‖ ≤ ‖Ypos.val ξX‖ := hperm
      _ ≤ ‖Ypos‖ * ‖ξX‖ := Ypos.val.le_opNorm ξX
      _ ≤ (C * sobolevRDNorm S s y) * sobolevRDNorm S s x :=
          mul_le_mul hYpos_le hξX_norm (norm_nonneg _)
            (mul_nonneg hC_pos.le (sobolevRDNorm_nonneg S s y))
      _ = C * sobolevRDNorm S s x * sobolevRDNorm S s y := by
          ring
  have hζ₂_norm : ‖ζ₂‖ ≤ C * sobolevRDNorm S s x * sobolevRDNorm S s y :=
    (Xpos.val.le_opNorm ηY).trans <| mul_le_mul hXpos_le hηY_norm (norm_nonneg _)
      (mul_nonneg hC_pos.le (sobolevRDNorm_nonneg S s x))
  have hζ_norm : ‖ζ‖ ≤ 2 ^ (s + 1) * C * sobolevRDNorm S s x * sobolevRDNorm S s y := by
    rw [norm_smul, Complex.norm_real, Real.norm_of_nonneg (Real.rpow_nonneg zero_le_two s)]
    have hadd : ‖ζ₁ + ζ₂‖ ≤ 2 * (C * sobolevRDNorm S s x * sobolevRDNorm S s y) :=
      (norm_add_le _ _).trans (by linarith)
    calc 2 ^ s * ‖ζ₁ + ζ₂‖
        ≤ 2 ^ s * (2 * (C * sobolevRDNorm S s x * sobolevRDNorm S s y)) :=
          mul_le_mul_of_nonneg_left hadd (Real.rpow_nonneg zero_le_two s)
      _ = (2 ^ s * 2 ^ (1 : ℝ)) * C * sobolevRDNorm S s x * sobolevRDNorm S s y := by
          rw [Real.rpow_one]; ring
      _ = 2 ^ (s + 1) * C * sobolevRDNorm S s x * sobolevRDNorm S s y := by
          rw [← Real.rpow_add zero_lt_two]
  refine ⟨ζ, fun g ↦ ?_, hζ_norm⟩
  have : Fact (1 ≤ (2 : ℝ≥0∞)) := ⟨by norm_num⟩
  have hζ₂_val : ζ₂ g = (((∑' a : G, ‖toEll2 x a‖ *
      (‖toEll2 y (a⁻¹ * g)‖ * (1 + (Group.wordLength S (a⁻¹ * g) : ℝ)) ^ s)) : ℝ) : ℂ) := by
    change Xpos.val ηY g = _; rw [apply_eq_tsum_toEll2]
    have hterm : ∀ a : G, toEll2 Xpos a * ηY (a⁻¹ * g) =
        (((‖toEll2 x a‖ *
          (‖toEll2 y (a⁻¹ * g)‖ * (1 + (Group.wordLength S (a⁻¹ * g) : ℝ)) ^ s)) : ℝ) : ℂ) :=
      fun a ↦ by rw [hXpos_coeff a, hηY_apply]; simp [cX]
    simp_rw [hterm, Complex.ofReal_tsum]
  have hsum₂ : Summable fun a : G ↦ ‖toEll2 x a‖ *
      (‖toEll2 y (a⁻¹ * g)‖ * (1 + (Group.wordLength S (a⁻¹ * g) : ℝ)) ^ s) := by
    have hinner := lp.summable_inner (𝕜 := ℂ) ((star Xpos).val (PaperLib.ell2Basis G g)) ηY
    let e : G ≃ G := (Equiv.inv G).trans (Equiv.mulRight g)
    refine (e.summable_iff.mpr hinner.norm).congr fun a ↦ ?_
    have hea : e a = a⁻¹ * g := rfl
    change ‖⟪((star Xpos).val (PaperLib.ell2Basis G g)) (e a), ηY (e a)⟫_ℂ‖ = _
    have hgrp : (e a * g⁻¹)⁻¹ = a := by
      rw [hea, mul_assoc, mul_inv_cancel, mul_one, inv_inv]
    have hst : ((star Xpos).val (PaperLib.ell2Basis G g)) (e a) = (‖toEll2 x a‖ : ℂ) := by
      rw [apply_ell2Basis_eq_rightRegular_toEll2 (star Xpos) g, PaperLib.rightRegularCLM_apply,
        toEll2_star, hgrp, hXpos_coeff a]; simp [cX]
    rw [hst, RCLike.inner_apply, hηY_apply, hea, norm_mul, RCLike.norm_conj,
      Complex.norm_real, Complex.norm_real, Real.norm_of_nonneg (norm_nonneg _),
      Real.norm_of_nonneg (mul_nonneg (norm_nonneg _) (Real.rpow_nonneg (by positivity) s)),
      mul_comm]
  have hζ₁_val : ζ₁ g = (((∑' a : G, (‖toEll2 x a‖ * (1 + (Group.wordLength S a : ℝ)) ^ s) *
      ‖toEll2 y (a⁻¹ * g)‖) : ℝ) : ℂ) := by
    change Ypos.val ξX g⁻¹ = _; rw [apply_eq_tsum_toEll2]
    let e : G ≃ G := Equiv.mulLeft g⁻¹
    rw [← e.tsum_eq]
    have hterm : ∀ a : G, toEll2 Ypos (e a) * ξX ((e a)⁻¹ * g⁻¹) =
        ((((‖toEll2 x a‖ * (1 + (Group.wordLength S a : ℝ)) ^ s) *
          ‖toEll2 y (a⁻¹ * g)‖) : ℝ) : ℂ) := fun a ↦ by
      have hea : e a = g⁻¹ * a := rfl
      have heinv : ((e a)⁻¹ * g⁻¹)⁻¹ = a := by
        rw [hea, mul_inv_rev, inv_inv, mul_inv_rev, inv_inv, mul_inv_rev, inv_inv,
          mul_inv_cancel_left]
      rw [hYpos_coeff (e a), hξX_apply, heinv, hea]; dsimp only [cY]
      rw [mul_inv_rev, inv_inv, ← Complex.ofReal_mul, mul_comm]
    simp_rw [hterm, Complex.ofReal_tsum]
  have hsum₁ : Summable fun a : G ↦ (‖toEll2 x a‖ * (1 + (Group.wordLength S a : ℝ)) ^ s) *
      ‖toEll2 y (a⁻¹ * g)‖ := by
    have hinner := lp.summable_inner (𝕜 := ℂ) ((star Ypos).val (PaperLib.ell2Basis G g⁻¹)) ξX
    let e : G ≃ G := Equiv.inv G
    refine (e.summable_iff.mpr hinner.norm).congr fun a ↦ ?_
    have hea : e a = a⁻¹ := rfl
    change ‖⟪((star Ypos).val (PaperLib.ell2Basis G g⁻¹)) (e a), ξX (e a)⟫_ℂ‖ = _
    have hst : ((star Ypos).val (PaperLib.ell2Basis G g⁻¹)) (e a) = (‖toEll2 y (a⁻¹ * g)‖ : ℂ) := by
      rw [apply_ell2Basis_eq_rightRegular_toEll2 (star Ypos) g⁻¹, PaperLib.rightRegularCLM_apply,
        toEll2_star, hea, inv_inv, mul_inv_rev, inv_inv, hYpos_coeff (g⁻¹ * a)]
      dsimp only [cY]; rw [mul_inv_rev, inv_inv]; simp
    rw [hst, RCLike.inner_apply, hξX_apply, hea, inv_inv, norm_mul, RCLike.norm_conj,
      Complex.norm_real, Complex.norm_real, Real.norm_of_nonneg (norm_nonneg _),
      Real.norm_of_nonneg (mul_nonneg (norm_nonneg _) (Real.rpow_nonneg (by positivity) s)),
      mul_comm]
  have hconv_sum : Summable fun a : G ↦ ‖toEll2 x a * toEll2 y (a⁻¹ * g)‖ := by
    refine Summable.of_nonneg_of_le (fun _ ↦ norm_nonneg _) (fun a ↦ ?_) hsum₁
    rw [norm_mul]
    have h1 : 1 ≤ (1 + (Group.wordLength S a : ℝ)) ^ s :=
      Real.one_le_rpow (by linarith [Nat.cast_nonneg (α := ℝ) (Group.wordLength S a)]) hs_nn
    calc ‖toEll2 x a‖ * ‖toEll2 y (a⁻¹ * g)‖ = (‖toEll2 x a‖ * 1) * ‖toEll2 y (a⁻¹ * g)‖ := by ring
      _ ≤ (‖toEll2 x a‖ * (1 + (Group.wordLength S a : ℝ)) ^ s) * ‖toEll2 y (a⁻¹ * g)‖ :=
          mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left h1 (norm_nonneg _)) (norm_nonneg _)
  have hpt : ‖toEll2 (x * y) g‖ * (1 + (Group.wordLength S g : ℝ)) ^ s ≤
      2 ^ s * ((∑' a : G, (‖toEll2 x a‖ * (1 + (Group.wordLength S a : ℝ)) ^ s) *
        ‖toEll2 y (a⁻¹ * g)‖) + (∑' a : G, ‖toEll2 x a‖ *
        (‖toEll2 y (a⁻¹ * g)‖ * (1 + (Group.wordLength S (a⁻¹ * g) : ℝ)) ^ s))) := by
    rw [toEll2_mul]
    have hnorm_tsum : ‖∑' a : G, toEll2 x a * toEll2 y (a⁻¹ * g)‖ ≤
        ∑' a : G, ‖toEll2 x a‖ * ‖toEll2 y (a⁻¹ * g)‖ :=
      (norm_tsum_le_tsum_norm hconv_sum).trans_eq (tsum_congr fun _ ↦ norm_mul _ _)
    calc ‖∑' a : G, toEll2 x a * toEll2 y (a⁻¹ * g)‖ * (1 + (Group.wordLength S g : ℝ)) ^ s
        ≤ (∑' a : G, ‖toEll2 x a‖ * ‖toEll2 y (a⁻¹ * g)‖) *
            (1 + (Group.wordLength S g : ℝ)) ^ s :=
          mul_le_mul_of_nonneg_right hnorm_tsum (Real.rpow_nonneg (by positivity) s)
      _ = ∑' a : G, ‖toEll2 x a‖ * ‖toEll2 y (a⁻¹ * g)‖ *
            (1 + (Group.wordLength S g : ℝ)) ^ s := tsum_mul_right.symm
      _ ≤ ∑' a : G, 2 ^ s * ((‖toEll2 x a‖ * (1 + (Group.wordLength S a : ℝ)) ^ s) *
            ‖toEll2 y (a⁻¹ * g)‖ + ‖toEll2 x a‖ * (‖toEll2 y (a⁻¹ * g)‖ *
              (1 + (Group.wordLength S (a⁻¹ * g) : ℝ)) ^ s)) := by
          refine ((hconv_sum.congr fun _ ↦ norm_mul _ _).mul_right _).tsum_le_tsum (fun a ↦ ?_)
            ((hsum₁.add hsum₂).mul_left (2 ^ s))
          have hw_tri : 1 + (Group.wordLength S g : ℝ) ≤
              2 * max (1 + (Group.wordLength S a : ℝ))
                (1 + (Group.wordLength S (a⁻¹ * g) : ℝ)) := by
            have hmul_len : Group.wordLength S g ≤
                Group.wordLength S a + Group.wordLength S (a⁻¹ * g) := by
              simpa only [mul_inv_cancel_left] using Group.wordLength_mul_le hS a (a⁻¹ * g)
            have hcast : (Group.wordLength S g : ℝ) ≤
                (Group.wordLength S a : ℝ) + (Group.wordLength S (a⁻¹ * g) : ℝ) := by
              exact_mod_cast hmul_len
            linarith [le_max_left (1 + (Group.wordLength S a : ℝ))
              (1 + (Group.wordLength S (a⁻¹ * g) : ℝ)),
              le_max_right (1 + (Group.wordLength S a : ℝ))
              (1 + (Group.wordLength S (a⁻¹ * g) : ℝ))]
          have hw_rpow : (1 + (Group.wordLength S g : ℝ)) ^ s ≤
              2 ^ s * ((1 + (Group.wordLength S a : ℝ)) ^ s +
                (1 + (Group.wordLength S (a⁻¹ * g) : ℝ)) ^ s) := by
            calc (1 + (Group.wordLength S g : ℝ)) ^ s
                ≤ (2 * max (1 + (Group.wordLength S a : ℝ))
                    (1 + (Group.wordLength S (a⁻¹ * g) : ℝ))) ^ s :=
                  Real.rpow_le_rpow (by positivity) hw_tri hs_nn
              _ = 2 ^ s * (max (1 + (Group.wordLength S a : ℝ))
                    (1 + (Group.wordLength S (a⁻¹ * g) : ℝ))) ^ s :=
                  Real.mul_rpow zero_le_two (le_trans (by positivity) (le_max_left _ _))
              _ ≤ 2 ^ s * ((1 + (Group.wordLength S a : ℝ)) ^ s +
                    (1 + (Group.wordLength S (a⁻¹ * g) : ℝ)) ^ s) := by
                  refine mul_le_mul_of_nonneg_left ?_ (Real.rpow_nonneg zero_le_two s)
                  rcases max_cases (1 + (Group.wordLength S a : ℝ))
                    (1 + (Group.wordLength S (a⁻¹ * g) : ℝ)) with ⟨hmax, _⟩ | ⟨hmax, _⟩
                  · rw [hmax]; linarith [Real.rpow_nonneg
                      (show 0 ≤ 1 + (Group.wordLength S (a⁻¹ * g) : ℝ) by positivity) s]
                  · rw [hmax]; linarith [Real.rpow_nonneg
                      (show 0 ≤ 1 + (Group.wordLength S a : ℝ) by positivity) s]
          calc ‖toEll2 x a‖ * ‖toEll2 y (a⁻¹ * g)‖ * (1 + (Group.wordLength S g : ℝ)) ^ s
              ≤ ‖toEll2 x a‖ * ‖toEll2 y (a⁻¹ * g)‖ *
                  (2 ^ s * ((1 + (Group.wordLength S a : ℝ)) ^ s +
                    (1 + (Group.wordLength S (a⁻¹ * g) : ℝ)) ^ s)) :=
                mul_le_mul_of_nonneg_left hw_rpow (by positivity)
            _ = 2 ^ s * ((‖toEll2 x a‖ * (1 + (Group.wordLength S a : ℝ)) ^ s) *
                  ‖toEll2 y (a⁻¹ * g)‖ + ‖toEll2 x a‖ * (‖toEll2 y (a⁻¹ * g)‖ *
                    (1 + (Group.wordLength S (a⁻¹ * g) : ℝ)) ^ s)) := by ring
      _ = 2 ^ s * ((∑' a : G, (‖toEll2 x a‖ * (1 + (Group.wordLength S a : ℝ)) ^ s) *
            ‖toEll2 y (a⁻¹ * g)‖) + (∑' a : G, ‖toEll2 x a‖ * (‖toEll2 y (a⁻¹ * g)‖ *
              (1 + (Group.wordLength S (a⁻¹ * g) : ℝ)) ^ s))) := by
          rw [tsum_mul_left, hsum₁.tsum_add hsum₂]
  have hζg_eq : ‖ζ g‖ = 2 ^ s *
      ((∑' a : G, (‖toEll2 x a‖ * (1 + (Group.wordLength S a : ℝ)) ^ s) *
        ‖toEll2 y (a⁻¹ * g)‖) + (∑' a : G, ‖toEll2 x a‖ *
        (‖toEll2 y (a⁻¹ * g)‖ * (1 + (Group.wordLength S (a⁻¹ * g) : ℝ)) ^ s))) := by
    have hnn₁ : 0 ≤ ∑' a : G, (‖toEll2 x a‖ * (1 + (Group.wordLength S a : ℝ)) ^ s) *
        ‖toEll2 y (a⁻¹ * g)‖ :=
      tsum_nonneg fun _ ↦ mul_nonneg (mul_nonneg (norm_nonneg _)
        (Real.rpow_nonneg (by positivity) s)) (norm_nonneg _)
    have hnn₂ : 0 ≤ ∑' a : G, ‖toEll2 x a‖ *
        (‖toEll2 y (a⁻¹ * g)‖ * (1 + (Group.wordLength S (a⁻¹ * g) : ℝ)) ^ s) :=
      tsum_nonneg fun _ ↦ mul_nonneg (norm_nonneg _) (mul_nonneg (norm_nonneg _)
        (Real.rpow_nonneg (by positivity) s))
    change ‖(((2 ^ s : ℝ) : ℂ) • (ζ₁ + ζ₂)) g‖ = _
    rw [FunLike.coe_smul, Pi.smul_apply, FunLike.coe_add, Pi.add_apply, hζ₁_val, hζ₂_val,
      ← Complex.ofReal_add, smul_eq_mul, ← Complex.ofReal_mul, Complex.norm_real,
      Real.norm_of_nonneg (mul_nonneg (Real.rpow_nonneg zero_le_two s) (add_nonneg hnn₁ hnn₂))]
  exact hpt.trans_eq hζg_eq.symm

/-- **Lafforgue's Banach Subalgebra Closure**: if $\langle S \rangle = G$,
`Group.IsRapidDecayConstantPair S C s₀`, and $s_0 \le s$, then $H^s(G, S)$ is closed under
multiplication in $C^*_r(G)$. -/
theorem MemSobolevRD.mul {S : Set G} (hS : Subgroup.closure S = ⊤)
    {C s₀ s : ℝ} (hRD : Group.IsRapidDecayConstantPair S C s₀) (hs : s₀ ≤ s)
    {x y : PaperLib.ReducedGroupCStar G} (hx : MemSobolevRD S s x) (hy : MemSobolevRD S s y) :
    MemSobolevRD S s (x * y) := by
  obtain ⟨ζ, hpt, _⟩ := lafforgue_product_bound_aux hS hRD hs hx hy
  rw [memSobolevRD_iff]
  refine Summable.of_nonneg_of_le
    (fun _ ↦ mul_nonneg (sq_nonneg _) (Real.rpow_nonneg (by positivity) _))
    (fun g ↦ ?_) (lp2_hasSum_norm_sq_type ζ).summable
  have hrpow : (1 + (Group.wordLength S g : ℝ)) ^ (2 * s) =
      ((1 + (Group.wordLength S g : ℝ)) ^ s) ^ 2 := by
    rw [mul_comm, Real.rpow_mul (by positivity), Real.rpow_two]
  rw [hrpow, ← mul_pow]
  exact pow_le_pow_left₀ (mul_nonneg (norm_nonneg _) (Real.rpow_nonneg (by positivity) s)) (hpt g) 2

/-- **Lafforgue's Banach Subalgebra Inequality**: if $\langle S \rangle = G$,
`Group.IsRapidDecayConstantPair S C s₀`, and $s_0 \le s$, then for all $x, y \in H^s(G, S)$,
$\|x y\|_{2, s, S} \le 2^{s + 1} C \|x\|_{2, s, S} \|y\|_{2, s, S}$. -/
theorem sobolevRDNorm_mul_le {S : Set G} (hS : Subgroup.closure S = ⊤)
    {C s₀ s : ℝ} (hRD : Group.IsRapidDecayConstantPair S C s₀) (hs : s₀ ≤ s)
    {x y : PaperLib.ReducedGroupCStar G} (hx : MemSobolevRD S s x) (hy : MemSobolevRD S s y) :
    sobolevRDNorm S s (x * y) ≤
      2 ^ (s + 1) * C * sobolevRDNorm S s x * sobolevRDNorm S s y := by
  obtain ⟨ζ, hpt, hζ_norm⟩ := lafforgue_product_bound_aux hS hRD hs hx hy
  have hxy : MemSobolevRD S s (x * y) := hx.mul hS hRD hs hy
  have hsq : sobolevRDNorm S s (x * y) ^ 2 ≤ ‖ζ‖ ^ 2 := by
    rw [sobolevRDNorm_sq, ← (lp2_hasSum_norm_sq_type ζ).tsum_eq]
    refine (memSobolevRD_iff.mp hxy).tsum_le_tsum (fun g ↦ ?_) (lp2_hasSum_norm_sq_type ζ).summable
    have hrpow : (1 + (Group.wordLength S g : ℝ)) ^ (2 * s) =
        ((1 + (Group.wordLength S g : ℝ)) ^ s) ^ 2 := by
      rw [mul_comm, Real.rpow_mul (by positivity), Real.rpow_two]
    rw [hrpow, ← mul_pow]
    exact pow_le_pow_left₀
      (mul_nonneg (norm_nonneg _) (Real.rpow_nonneg (by positivity) s)) (hpt g) 2
  exact ((sq_le_sq₀ (sobolevRDNorm_nonneg S s (x * y)) (norm_nonneg ζ)).mp hsq).trans hζ_norm

/-- Lafforgue's Sobolev $*$-subalgebra $H^s(G, S) \subseteq C^*_r(G)$ for $s \ge s_0$ under
$\langle S \rangle = G$ and `Group.IsRapidDecayConstantPair S C s₀`. -/
noncomputable def sobolevRDSubalgebra (S : Set G)
    (hS : Subgroup.closure S = ⊤) {C s₀ s : ℝ}
    (hRD : Group.IsRapidDecayConstantPair S C s₀) (hs : s₀ ≤ s) :
    StarSubalgebra ℂ (PaperLib.ReducedGroupCStar G) where
  carrier := {x | MemSobolevRD S s x}
  mul_mem' hx hy := hx.mul hS hRD hs hy
  one_mem' := memSobolevRD_one S s
  add_mem' hx hy := hx.add hy
  zero_mem' := memSobolevRD_zero S s
  algebraMap_mem' c := by
    rw [Algebra.algebraMap_eq_smul_one]; exact (memSobolevRD_one S s).smul c
  star_mem' hx := hx.star

/-- Definitional carrier of `ReducedGroupCStar.sobolevRDSubalgebra`. -/
theorem sobolevRDSubalgebra_def (S : Set G)
    (hS : Subgroup.closure S = ⊤) {C s₀ s : ℝ}
    (hRD : Group.IsRapidDecayConstantPair S C s₀) (hs : s₀ ≤ s) :
    (sobolevRDSubalgebra S hS hRD hs : Set (PaperLib.ReducedGroupCStar G)) =
      {x | MemSobolevRD S s x} := by rw [sobolevRDSubalgebra]; rfl

@[simp, grind =]
theorem mem_sobolevRDSubalgebra_iff {S : Set G}
    (hS : Subgroup.closure S = ⊤) {C s₀ s : ℝ}
    (hRD : Group.IsRapidDecayConstantPair S C s₀) (hs : s₀ ≤ s)
    {x : PaperLib.ReducedGroupCStar G} :
    x ∈ sobolevRDSubalgebra S hS hRD hs ↔ MemSobolevRD S s x := by
  rw [← SetLike.mem_coe, sobolevRDSubalgebra_def, Set.mem_ofPred_eq]

end SobolevRD

end ReducedGroupCStar

end PaperLib

end
