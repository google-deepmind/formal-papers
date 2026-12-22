module

public import Mathlib.Analysis.CStarAlgebra.ContinuousLinearMap
public import Mathlib.Analysis.CStarAlgebra.PositiveLinearMap
public import Mathlib.Analysis.InnerProductSpace.StarOrder

import Mathlib.Analysis.CStarAlgebra.ContinuousFunctionalCalculus.Order
import Mathlib.Analysis.Convex.Slope
import Mathlib.Analysis.InnerProductSpace.PiL2

/-!
# Operator Convex Functions, Spectral Intervals, and the Mond–Pečarić Vector Inequality

Foundational theory of operator convex functions on subsets of the real line, spectral-interval
characterizations of the Loewner partial order on Hilbert-space operators, spectral preservation
under unital positive linear maps, and the Mond–Pečarić vector Jensen inequality:
1. **Spectral intervals, Loewner order, and positive linear maps**: exact equivalence between
   $\sigma_{\mathbb{R}}(A) \subseteq [m, M]$ and $m \mathbf{1}_{\mathcal{H}} \le A \le M
   \mathbf{1}_{\mathcal{H}}$ for self-adjoint bounded operators, strict positivity and
   invertibility when $m > 0$, the unit-vector quadratic-form characterization of $A \le B$, and
   preservation of self-adjointness and convex spectral containment under unital positive linear
   maps $\Phi$.
2. **Operator convex functions**: universe-polymorphic predicate
   `PaperLib.ContinuousLinearMap.IsOperatorConvexOn.{u} J f`, extension to closed weights
   $v \in [0, 1]$, deduction of scalar convexity `ConvexOn ℝ J f` on convex domains, convex-cone
   and domain stability (`const`, `id`, `mono`, `smul`, `add`), positive benchmarks $x \mapsto x^2$
   on $\mathbb{R}$ and $x \mapsto x^{-1}$ on $(0, \infty)$, and explicit $2 \times 2$ counterexample
   refuting operator convexity of $x \mapsto x^3$ on $[0, \infty)$.
3. **Mond–Pečarić operator Jensen inequality**: for self-adjoint $A \in \mathcal{B}(\mathcal{H})$
   with $\sigma_{\mathbb{R}}(A) \subseteq J$ ($J$ convex), continuous convex $f \colon J \to
   \mathbb{R}$, and unit vector $\|x\| = 1$, $\mathrm{Re}\langle A x, x \rangle \in J$ and
   $f(\mathrm{Re}\langle A x, x \rangle) \le \mathrm{Re}\langle f(A) x, x \rangle$.

## Main definitions

- `PaperLib.ContinuousLinearMap.IsOperatorConvexOn`: universe-polymorphic operator convexity
  predicate on subsets of $\mathbb{R}$.

## Main results

- `PaperLib.ContinuousLinearMap.isOperatorConvexOn_def`,
  `PaperLib.ContinuousLinearMap.isOperatorConvexOn_iff`,
  `PaperLib.ContinuousLinearMap.IsOperatorConvexOn.continuousOn`,
  `PaperLib.ContinuousLinearMap.IsOperatorConvexOn.apply_le`,
  `PaperLib.ContinuousLinearMap.IsOperatorConvexOn.convexOn`: operator convexity unfolding,
  closed-weight evaluation, and scalar convexity specialization.
- `PaperLib.ContinuousLinearMap.isOperatorConvexOn_const`,
  `PaperLib.ContinuousLinearMap.isOperatorConvexOn_id`,
  `PaperLib.ContinuousLinearMap.IsOperatorConvexOn.mono`,
  `PaperLib.ContinuousLinearMap.IsOperatorConvexOn.smul`,
  `PaperLib.ContinuousLinearMap.IsOperatorConvexOn.add`,
  `PaperLib.ContinuousLinearMap.isOperatorConvexOn_sq`,
  `PaperLib.ContinuousLinearMap.isOperatorConvexOn_inv`,
  `PaperLib.ContinuousLinearMap.not_isOperatorConvexOn_cube`: convex-cone stability, quadratic and
  reciprocal operator convexity, and cubic counterexample on $\mathbb{C}^2$.
- `PaperLib.ContinuousLinearMap.spectrum_subset_Icc_iff_algebraMap`,
  `PaperLib.ContinuousLinearMap.spectrum_subset_Icc_iff`,
  `PaperLib.ContinuousLinearMap.isStrictlyPositive_of_spectrum_subset_Icc`,
  `PaperLib.ContinuousLinearMap.isUnit_of_spectrum_subset_Icc`,
  `PaperLib.ContinuousLinearMap.spectrum_convex_combo_subset`,
  `PaperLib.ContinuousLinearMap.le_iff_re_inner_le`,
  `PaperLib.ContinuousLinearMap.le_iff_re_inner_le_of_norm_eq_one`: spectral interval dictionary and
  unit-vector Loewner order test.
- `PaperLib.PositiveLinearMap.isSelfAdjoint_apply`,
  `PaperLib.PositiveLinearMap.spectrum_apply_subset_Icc`,
  `PaperLib.PositiveLinearMap.spectrum_apply_subset_of_convex`: preservation of self-adjointness
  and convex real spectral containment under unital positive linear maps.
- `PaperLib.ContinuousLinearMap.cfc_apply_eq_smul_of_apply_eq_smul`,
  `PaperLib.ContinuousLinearMap.re_inner_mem_of_spectrum_subset`,
  `PaperLib.ContinuousLinearMap.apply_re_inner_le_re_inner_cfc`,
  `PaperLib.ContinuousLinearMap.ofReal_apply_re_inner_le_inner_cfc`: eigenvector action of the
  continuous functional calculus and the Mond–Pečarić operator Jensen inequality.

## References

- Rajendra Bhatia, *Matrix Analysis*, Springer, 1997 (DOI: 10.1007/978-1-4612-0653-8).
- Frank Hansen and Gert K. Pedersen, *Jensen's inequality for operators and Löwner's theorem*,
  Mathematische Annalen 258 (1982), 229–241 (DOI: 10.1007/bf01450679).
- Jadranka Mićić, Josip Pečarić, and Yuki Seo, *Complementary inequalities to inequalities of
  Jensen and Ando based on the Mond–Pečarić method*, Linear Algebra Appl. 318 (2000), 87–107
  (DOI: 10.1016/s0024-3795(00)00160-9).
* Seyyed Saeid Hashemi Karouei, Mohammad Sadegh Asgari, Mohsen Shah Hosseini, *On Reversing
  Operator Choi-Davis-Jensen inequality*, arXiv:2104.02350 (2021) (source licensed under CC BY
  4.0).
-/

public section

open scoped InnerProductSpace ComplexOrder ComplexConjugate

namespace PaperLib

/-! ### Spectral intervals, Loewner order, and unital positive linear maps -/

namespace PositiveLinearMap

section CStarAlgebra

variable {A B : Type*} [CStarAlgebra A] [PartialOrder A] [StarOrderedRing A]
  [CStarAlgebra B] [PartialOrder B] [StarOrderedRing B]

/-- Every positive $\mathbb{C}$-linear map between unital $C^*$-algebras preserves self-adjoint
elements. -/
theorem isSelfAdjoint_apply (Φ : A →ₚ[ℂ] B) {a : A} (ha : IsSelfAdjoint a) :
    IsSelfAdjoint (Φ a) := by
  have h₁ : 0 ≤ a + algebraMap ℝ A ‖a‖ :=
    neg_le_iff_add_nonneg.mp (ha.neg_algebraMap_norm_le_self a)
  have h₂ : 0 ≤ algebraMap ℝ A ‖a‖ := by
    rw [Algebra.algebraMap_eq_smul_one]
    exact smul_nonneg (norm_nonneg a) zero_le_one
  have hdecomp : Φ a = Φ (a + algebraMap ℝ A ‖a‖) - Φ (algebraMap ℝ A ‖a‖) := by
    rw [← map_sub, add_sub_cancel_right]
  rw [hdecomp]
  exact (IsSelfAdjoint.of_nonneg (Φ.map_nonneg h₁)).sub
    (IsSelfAdjoint.of_nonneg (Φ.map_nonneg h₂))

/-- A unital positive $\mathbb{C}$-linear map between unital $C^*$-algebras preserves containment
of the real spectrum of a self-adjoint element in any closed interval $[m, M]$. -/
theorem spectrum_apply_subset_Icc (Φ : A →ₚ[ℂ] B) (hΦ : Φ 1 = 1) {a : A} {m M : ℝ}
    (ha : IsSelfAdjoint a) (hs : spectrum ℝ a ⊆ Set.Icc m M) :
    spectrum ℝ (Φ a) ⊆ Set.Icc m M := by
  have hΦa : IsSelfAdjoint (Φ a) := isSelfAdjoint_apply Φ ha
  have hm : algebraMap ℝ A m ≤ a :=
    (algebraMap_le_iff_le_spectrum ha).mpr fun x hx ↦ (hs hx).1
  have hM : a ≤ algebraMap ℝ A M :=
    (le_algebraMap_iff_spectrum_le ha).mpr fun x hx ↦ (hs hx).2
  have hmap (r : ℝ) : Φ (algebraMap ℝ A r) = algebraMap ℝ B r := by
    rw [Algebra.algebraMap_eq_smul_one, Φ.map_smul_of_tower, hΦ, ← Algebra.algebraMap_eq_smul_one]
  have hm' : algebraMap ℝ B m ≤ Φ a := hmap m ▸ OrderHomClass.mono Φ hm
  have hM' : Φ a ≤ algebraMap ℝ B M := hmap M ▸ OrderHomClass.mono Φ hM
  exact fun x hx ↦ ⟨(algebraMap_le_iff_le_spectrum hΦa).mp hm' x hx,
    (le_algebraMap_iff_spectrum_le hΦa).mp hM' x hx⟩

/-- A unital positive $\mathbb{C}$-linear map between unital $C^*$-algebras preserves containment
of the real spectrum of a self-adjoint element in any convex subset $J \subseteq \mathbb{R}$. -/
theorem spectrum_apply_subset_of_convex (Φ : A →ₚ[ℂ] B) (hΦ : Φ 1 = 1) {J : Set ℝ}
    (hJ : Convex ℝ J) {a : A} (ha : IsSelfAdjoint a) (hs : spectrum ℝ a ⊆ J) :
    spectrum ℝ (Φ a) ⊆ J := by
  obtain hB | hB := subsingleton_or_nontrivial B
  · intro x hx
    exact (hx (isUnit_of_subsingleton _)).elim
  · have hA : Nontrivial A :=
      ⟨⟨1, 0, fun h10 ↦ one_ne_zero (α := B) (by rw [← hΦ, h10, map_zero])⟩⟩
    have hK_cpct : IsCompact (spectrum ℝ a) := ContinuousFunctionalCalculus.isCompact_spectrum a
    have hK_ne : (spectrum ℝ a).Nonempty := ContinuousFunctionalCalculus.spectrum_nonempty a ha
    let m₀ : ℝ := sInf (spectrum ℝ a)
    let M₀ : ℝ := sSup (spectrum ℝ a)
    have hm₀ : m₀ ∈ spectrum ℝ a := hK_cpct.sInf_mem hK_ne
    have hM₀ : M₀ ∈ spectrum ℝ a := hK_cpct.sSup_mem hK_ne
    have hsub : spectrum ℝ a ⊆ Set.Icc m₀ M₀ :=
      fun x hx ↦ ⟨csInf_le hK_cpct.bddBelow hx, le_csSup hK_cpct.bddAbove hx⟩
    exact (spectrum_apply_subset_Icc Φ hΦ ha hsub).trans (hJ.ordConnected.out (hs hm₀) (hs hM₀))

end CStarAlgebra

end PositiveLinearMap

namespace ContinuousLinearMap

open _root_.ContinuousLinearMap

private lemma re_inner_real_smul_left {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℂ E]
    (r : ℝ) (u v : E) : RCLike.re ⟪r • u, v⟫_ℂ = r * RCLike.re ⟪u, v⟫_ℂ := by
  rw [RCLike.real_smul_eq_coe_smul (K := ℂ) r u, inner_smul_left]
  simp

private lemma spectrum_algebraMap_real_subset {R : Type*} [Ring R] [Algebra ℝ R] (r : ℝ) :
    spectrum ℝ (algebraMap ℝ R r) ⊆ {r} := by
  intro x hx
  rw [spectrum.mem_iff] at hx
  rw [Set.mem_singleton_iff]
  by_contra hne
  apply hx
  rw [← map_sub]
  exact (IsUnit.mk0 (x - r) (sub_ne_zero.mpr hne)).map (algebraMap ℝ R)

section Hilbert

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]

/-- For a self-adjoint operator $A \in \mathcal{B}(\mathcal{H})$, $\sigma_{\mathbb{R}}(A) \subseteq
[m, M]$ if and only if $\mathrm{algebraMap}\, \mathbb{R}\, \mathcal{B}(\mathcal{H})\, m \le A \le
\mathrm{algebraMap}\, \mathbb{R}\, \mathcal{B}(\mathcal{H})\, M$. -/
theorem spectrum_subset_Icc_iff_algebraMap {A : H →L[ℂ] H} {m M : ℝ} (hA : IsSelfAdjoint A) :
    spectrum ℝ A ⊆ Set.Icc m M ↔
      algebraMap ℝ (H →L[ℂ] H) m ≤ A ∧ A ≤ algebraMap ℝ (H →L[ℂ] H) M := by
  rw [Set.subset_def]
  simp only [Set.mem_Icc, forall_and, algebraMap_le_iff_le_spectrum hA,
    le_algebraMap_iff_spectrum_le hA]

/-- For a self-adjoint operator $A \in \mathcal{B}(\mathcal{H})$, $\sigma_{\mathbb{R}}(A) \subseteq
[m, M]$ if and only if $m \mathbf{1}_{\mathcal{H}} \le A \le M \mathbf{1}_{\mathcal{H}}$ in the
Loewner order. -/
theorem spectrum_subset_Icc_iff {A : H →L[ℂ] H} {m M : ℝ} (hA : IsSelfAdjoint A) :
    spectrum ℝ A ⊆ Set.Icc m M ↔
      m • (1 : H →L[ℂ] H) ≤ A ∧ A ≤ M • (1 : H →L[ℂ] H) := by
  simp_rw [← Algebra.algebraMap_eq_smul_one]
  exact spectrum_subset_Icc_iff_algebraMap hA

/-- A self-adjoint operator $A \in \mathcal{B}(\mathcal{H})$ whose real spectrum is contained in
$[m, M]$ with $m > 0$ is strictly positive. -/
theorem isStrictlyPositive_of_spectrum_subset_Icc {A : H →L[ℂ] H} {m M : ℝ} (hm : 0 < m)
    (hA : IsSelfAdjoint A) (hs : spectrum ℝ A ⊆ Set.Icc m M) :
    IsStrictlyPositive A :=
  (StarOrderedRing.isStrictlyPositive_iff_spectrum_pos A hA).mpr fun _ hx ↦
    hm.trans_le (hs hx).1

/-- A self-adjoint operator $A \in \mathcal{B}(\mathcal{H})$ whose real spectrum is contained in
$[m, M]$ with $m > 0$ is invertible in $\mathcal{B}(\mathcal{H})$. -/
theorem isUnit_of_spectrum_subset_Icc {A : H →L[ℂ] H} {m M : ℝ} (hm : 0 < m)
    (hA : IsSelfAdjoint A) (hs : spectrum ℝ A ⊆ Set.Icc m M) :
    IsUnit A :=
  (isStrictlyPositive_of_spectrum_subset_Icc hm hA hs).isUnit

/-- If $J \subseteq \mathbb{R}$ is convex and $A, B \in \mathcal{B}(\mathcal{H})$ are self-adjoint
operators with real spectra contained in $J$, then $(1 - v) A + v B$ has real spectrum contained in
$J$ for every $v \in [0, 1]$. -/
theorem spectrum_convex_combo_subset {A B : H →L[ℂ] H} {J : Set ℝ} (hJ : Convex ℝ J)
    (hA : IsSelfAdjoint A) (hB : IsSelfAdjoint B)
    (hsA : spectrum ℝ A ⊆ J) (hsB : spectrum ℝ B ⊆ J)
    {v : ℝ} (hv₀ : 0 ≤ v) (hv₁ : v ≤ 1) :
    spectrum ℝ ((1 - v) • A + v • B) ⊆ J := by
  obtain hH | hH := subsingleton_or_nontrivial H
  · intro x hx
    exact (hx (isUnit_of_subsingleton _)).elim
  · have hAB : IsSelfAdjoint ((1 - v) • A + v • B) :=
      ((IsSelfAdjoint.all (1 - v)).smul hA).add ((IsSelfAdjoint.all v).smul hB)
    have hKA_cpct : IsCompact (spectrum ℝ A) := ContinuousFunctionalCalculus.isCompact_spectrum A
    have hKA_ne : (spectrum ℝ A).Nonempty := ContinuousFunctionalCalculus.spectrum_nonempty A hA
    have hKB_cpct : IsCompact (spectrum ℝ B) := ContinuousFunctionalCalculus.isCompact_spectrum B
    have hKB_ne : (spectrum ℝ B).Nonempty := ContinuousFunctionalCalculus.spectrum_nonempty B hB
    let mA := sInf (spectrum ℝ A)
    let MA := sSup (spectrum ℝ A)
    let mB := sInf (spectrum ℝ B)
    let MB := sSup (spectrum ℝ B)
    have hA_Icc : mA • (1 : H →L[ℂ] H) ≤ A ∧ A ≤ MA • (1 : H →L[ℂ] H) :=
      (spectrum_subset_Icc_iff hA).mp fun x hx ↦
        ⟨csInf_le hKA_cpct.bddBelow hx, le_csSup hKA_cpct.bddAbove hx⟩
    have hB_Icc : mB • (1 : H →L[ℂ] H) ≤ B ∧ B ≤ MB • (1 : H →L[ℂ] H) :=
      (spectrum_subset_Icc_iff hB).mp fun x hx ↦
        ⟨csInf_le hKB_cpct.bddBelow hx, le_csSup hKB_cpct.bddAbove hx⟩
    have hv₀' : 0 ≤ 1 - v := sub_nonneg.mpr hv₁
    have hlow : ((1 - v) * mA + v * mB) • (1 : H →L[ℂ] H) ≤ (1 - v) • A + v • B := by
      rw [add_smul, mul_smul, mul_smul]
      exact add_le_add (smul_le_smul_of_nonneg_left hA_Icc.1 hv₀')
        (smul_le_smul_of_nonneg_left hB_Icc.1 hv₀)
    have hhigh : (1 - v) • A + v • B ≤ ((1 - v) * MA + v * MB) • (1 : H →L[ℂ] H) := by
      rw [add_smul, mul_smul, mul_smul]
      exact add_le_add (smul_le_smul_of_nonneg_left hA_Icc.2 hv₀')
        (smul_le_smul_of_nonneg_left hB_Icc.2 hv₀)
    have hIcc : spectrum ℝ ((1 - v) • A + v • B) ⊆
        Set.Icc ((1 - v) * mA + v * mB) ((1 - v) * MA + v * MB) :=
      (spectrum_subset_Icc_iff hAB).mpr ⟨hlow, hhigh⟩
    have hm_mem : (1 - v) * mA + v * mB ∈ J :=
      hJ (hsA (hKA_cpct.sInf_mem hKA_ne)) (hsB (hKB_cpct.sInf_mem hKB_ne))
        hv₀' hv₀ (sub_add_cancel 1 v)
    have hM_mem : (1 - v) * MA + v * MB ∈ J :=
      hJ (hsA (hKA_cpct.sSup_mem hKA_ne)) (hsB (hKB_cpct.sSup_mem hKB_ne))
        hv₀' hv₀ (sub_add_cancel 1 v)
    exact hIcc.trans (hJ.ordConnected.out hm_mem hM_mem)

/-- For self-adjoint operators $A, B \in \mathcal{B}(\mathcal{H})$, $A \le B$ in the Loewner order
if and only if $\mathrm{Re}\langle A x, x \rangle \le \mathrm{Re}\langle B x, x \rangle$ for every
vector $x \in \mathcal{H}$. -/
theorem le_iff_re_inner_le {A B : H →L[ℂ] H} (hA : IsSelfAdjoint A) (hB : IsSelfAdjoint B) :
    A ≤ B ↔ ∀ x : H, RCLike.re ⟪A x, x⟫_ℂ ≤ RCLike.re ⟪B x, x⟫_ℂ := by
  rw [ContinuousLinearMap.le_def, ContinuousLinearMap.isPositive_def']
  simp_rw [hB.sub hA, true_and, ContinuousLinearMap.reApplyInnerSelf_apply, sub_apply,
    inner_sub_left, map_sub, sub_nonneg]

/-- Unit-vector characterization of the Loewner order: for self-adjoint operators
$A, B \in \mathcal{B}(\mathcal{H})$, $A \le B$ if and only if
$\mathrm{Re}\langle A x, x \rangle \le \mathrm{Re}\langle B x, x \rangle$ for every unit vector
$x \in \mathcal{H}$ with $\|x\| = 1$. -/
theorem le_iff_re_inner_le_of_norm_eq_one {A B : H →L[ℂ] H}
    (hA : IsSelfAdjoint A) (hB : IsSelfAdjoint B) :
    A ≤ B ↔ ∀ x : H, ‖x‖ = 1 → RCLike.re ⟪A x, x⟫_ℂ ≤ RCLike.re ⟪B x, x⟫_ℂ := by
  rw [le_iff_re_inner_le hA hB]
  refine ⟨fun h x _ ↦ h x, fun h y ↦ ?_⟩
  by_cases hy : y = 0
  · simp [hy]
  · have hny : 0 < ‖y‖ := norm_pos_iff.mpr hy
    let u : H := ‖y‖⁻¹ • y
    have hu : ‖u‖ = 1 := by
      rw [norm_smul, Real.norm_eq_abs, abs_of_pos (inv_pos.mpr hny), inv_mul_cancel₀ hny.ne']
    have hyu : y = ‖y‖ • u := by
      simp [u, smul_smul, mul_inv_cancel₀ hny.ne']
    have key := mul_le_mul_of_nonneg_left (h u hu) (sq_nonneg ‖y‖)
    have hscale (T : H →L[ℂ] H) :
        RCLike.re ⟪T y, y⟫_ℂ = ‖y‖ ^ 2 * RCLike.re ⟪T u, u⟫_ℂ := by
      conv_lhs => rw [hyu]
      rw [T.map_smul_of_tower, re_inner_real_smul_left, RCLike.real_smul_eq_coe_smul (K := ℂ) ‖y‖ u,
        inner_smul_right]
      simp [sq, mul_assoc]
    linarith [hscale A, hscale B]

end Hilbert

/-! ### Operator convex functions and cone / power benchmarks -/

universe u

/-- A function $f \colon \mathbb{R} \to \mathbb{R}$ is **operator convex** on a set
$J \subseteq \mathbb{R}$ (at Hilbert-space universe level `u`) if $f$ is continuous on $J$ and
satisfies $f((1 - v) A + v B) \le (1 - v) f(A) + v f(B)$ in the Loewner partial order for every
complex Hilbert space $E$ in `Type u`, all self-adjoint bounded operators $A, B \in \mathcal{B}(E)$
with $\sigma_{\mathbb{R}}(A), \sigma_{\mathbb{R}}(B) \subseteq J$, and all $v \in (0, 1)$. -/
def IsOperatorConvexOn (J : Set ℝ) (f : ℝ → ℝ) : Prop :=
  ContinuousOn f J ∧
    ∀ ⦃E : Type u⦄ [NormedAddCommGroup E] [InnerProductSpace ℂ E] [CompleteSpace E]
      (A B : E →L[ℂ] E), IsSelfAdjoint A → IsSelfAdjoint B →
      spectrum ℝ A ⊆ J → spectrum ℝ B ⊆ J →
      ∀ v : ℝ, 0 < v → v < 1 →
        cfc f ((1 - v) • A + v • B) ≤ (1 - v) • cfc f A + v • cfc f B

/-- Explicit unfolding of `PaperLib.ContinuousLinearMap.IsOperatorConvexOn`. -/
theorem isOperatorConvexOn_def (J : Set ℝ) (f : ℝ → ℝ) :
    IsOperatorConvexOn.{u} J f ↔
      ContinuousOn f J ∧
        ∀ ⦃E : Type u⦄ [NormedAddCommGroup E] [InnerProductSpace ℂ E] [CompleteSpace E]
          (A B : E →L[ℂ] E), IsSelfAdjoint A → IsSelfAdjoint B →
          spectrum ℝ A ⊆ J → spectrum ℝ B ⊆ J →
          ∀ v : ℝ, 0 < v → v < 1 →
            cfc f ((1 - v) • A + v • B) ≤ (1 - v) • cfc f A + v • cfc f B :=
  Iff.rfl

@[grind =]
theorem isOperatorConvexOn_iff {J : Set ℝ} {f : ℝ → ℝ} :
    IsOperatorConvexOn.{u} J f ↔
      ContinuousOn f J ∧
        ∀ ⦃E : Type u⦄ [NormedAddCommGroup E] [InnerProductSpace ℂ E] [CompleteSpace E]
          (A B : E →L[ℂ] E), IsSelfAdjoint A → IsSelfAdjoint B →
          spectrum ℝ A ⊆ J → spectrum ℝ B ⊆ J →
          ∀ v : ℝ, 0 < v → v < 1 →
            cfc f ((1 - v) • A + v • B) ≤ (1 - v) • cfc f A + v • cfc f B :=
  Iff.rfl

/-- An operator convex function on $J$ is continuous on $J$. -/
theorem IsOperatorConvexOn.continuousOn {J : Set ℝ} {f : ℝ → ℝ}
    (hf : IsOperatorConvexOn.{u} J f) : ContinuousOn f J :=
  hf.1

/-- Operator convexity extends from open weights $v \in (0, 1)$ to all closed weights
$v \in [0, 1]$. -/
theorem IsOperatorConvexOn.apply_le {J : Set ℝ} {f : ℝ → ℝ}
    (hf : IsOperatorConvexOn.{u} J f)
    {E : Type u} [NormedAddCommGroup E] [InnerProductSpace ℂ E] [CompleteSpace E]
    {A B : E →L[ℂ] E} (hA : IsSelfAdjoint A) (hB : IsSelfAdjoint B)
    (hsA : spectrum ℝ A ⊆ J) (hsB : spectrum ℝ B ⊆ J)
    {v : ℝ} (hv₀ : 0 ≤ v) (hv₁ : v ≤ 1) :
    cfc f ((1 - v) • A + v • B) ≤ (1 - v) • cfc f A + v • cfc f B := by
  rcases eq_or_lt_of_le hv₀ with rfl | hv₀_lt
  · simp
  · rcases eq_or_lt_of_le hv₁ with rfl | hv₁_lt
    · simp
    · exact hf.2 A B hA hB hsA hsB v hv₀_lt hv₁_lt

private lemma cfc_algebraMap_real {E : Type u} [NormedAddCommGroup E] [InnerProductSpace ℂ E]
    [CompleteSpace E] (f : ℝ → ℝ) (r : ℝ) :
    cfc f (algebraMap ℝ (E →L[ℂ] E) r) = algebraMap ℝ (E →L[ℂ] E) (f r) := by
  have hsub : spectrum ℝ (algebraMap ℝ (E →L[ℂ] E) r) ⊆ {r} := spectrum_algebraMap_real_subset r
  have heq : (spectrum ℝ (algebraMap ℝ (E →L[ℂ] E) r)).EqOn f (fun _ ↦ f r) :=
    fun x hx ↦ congr_arg f (Set.mem_singleton_iff.mp (hsub hx))
  rw [cfc_congr heq, cfc_const (f r) _ (cfc_predicate_algebraMap r)]

/-- Every operator convex function on a convex subset $J \subseteq \mathbb{R}$ is convex in the
ordinary scalar sense. -/
theorem IsOperatorConvexOn.convexOn {J : Set ℝ} {f : ℝ → ℝ}
    (hf : IsOperatorConvexOn.{u} J f) (hJ : Convex ℝ J) : ConvexOn ℝ J f := by
  refine ⟨hJ, fun x hx y hy a b ha hb hab ↦ ?_⟩
  let E : Type u := PiLp 2 (fun _ : PUnit.{u + 1} ↦ ℂ)
  let e : E := WithLp.toLp 2 (fun _ : PUnit.{u + 1} ↦ (1 : ℂ))
  have he_re : RCLike.re ⟪e, e⟫_ℂ = 1 := by
    rw [PiLp.inner_apply]
    simp [e]
  let A : E →L[ℂ] E := algebraMap ℝ (E →L[ℂ] E) x
  let B : E →L[ℂ] E := algebraMap ℝ (E →L[ℂ] E) y
  have hA : IsSelfAdjoint A := cfc_predicate_algebraMap x
  have hB : IsSelfAdjoint B := cfc_predicate_algebraMap y
  have hsA : spectrum ℝ A ⊆ J :=
    (spectrum_algebraMap_real_subset x).trans (Set.singleton_subset_iff.mpr hx)
  have hsB : spectrum ℝ B ⊆ J :=
    (spectrum_algebraMap_real_subset y).trans (Set.singleton_subset_iff.mpr hy)
  have hb₁ : b ≤ 1 := by linarith
  have ha_eq : a = 1 - b := by linarith
  have hop := hf.apply_le hA hB hsA hsB hb hb₁
  have hlin : (1 - b) • A + b • B = algebraMap ℝ (E →L[ℂ] E) (a * x + b * y) := by
    rw [← ha_eq, map_add, Algebra.algebraMap_eq_smul_one, Algebra.algebraMap_eq_smul_one]
    simp [A, B, Algebra.algebraMap_eq_smul_one, mul_smul]
  rw [hlin, cfc_algebraMap_real, cfc_algebraMap_real, cfc_algebraMap_real, ← ha_eq] at hop
  have hpair := (le_iff_re_inner_le (cfc_predicate_algebraMap _)
    (((IsSelfAdjoint.all a).smul (cfc_predicate_algebraMap _)).add
      ((IsSelfAdjoint.all b).smul (cfc_predicate_algebraMap _)))).mp hop e
  have hre (r : ℝ) : RCLike.re ⟪algebraMap ℝ (E →L[ℂ] E) r e, e⟫_ℂ = r := by
    rw [Algebra.algebraMap_eq_smul_one, smul_apply, one_apply_eq_self, re_inner_real_smul_left,
      he_re, mul_one]
  rw [add_apply, smul_apply, smul_apply, inner_add_left, map_add, re_inner_real_smul_left,
    re_inner_real_smul_left, hre, hre, hre] at hpair
  simpa [smul_eq_mul] using hpair

/-- Every constant function $x \mapsto c$ is operator convex on any set $J \subseteq \mathbb{R}$. -/
theorem isOperatorConvexOn_const (J : Set ℝ) (c : ℝ) :
    IsOperatorConvexOn.{u} J (fun _ ↦ c) := by
  refine ⟨continuousOn_const, fun E _ _ _ A B hA hB _ _ v _ _ ↦ ?_⟩
  have hAB : IsSelfAdjoint ((1 - v) • A + v • B) :=
    ((IsSelfAdjoint.all (1 - v)).smul hA).add ((IsSelfAdjoint.all v).smul hB)
  rw [cfc_const c _ hAB, cfc_const c A hA, cfc_const c B hB, ← add_smul, sub_add_cancel, one_smul]

/-- The identity function $x \mapsto x$ is operator convex on any set $J \subseteq \mathbb{R}$. -/
theorem isOperatorConvexOn_id (J : Set ℝ) :
    IsOperatorConvexOn.{u} J (fun x ↦ x) := by
  refine ⟨continuousOn_id, fun E _ _ _ A B hA hB _ _ v _ _ ↦ ?_⟩
  have hAB : IsSelfAdjoint ((1 - v) • A + v • B) :=
    ((IsSelfAdjoint.all (1 - v)).smul hA).add ((IsSelfAdjoint.all v).smul hB)
  rw [cfc_id' ℝ _ hAB, cfc_id' ℝ A hA, cfc_id' ℝ B hB]

/-- Operator convexity is preserved under restriction to a smaller domain $J_1 \subseteq J_2$. -/
theorem IsOperatorConvexOn.mono {J₁ J₂ : Set ℝ} {f : ℝ → ℝ} (h : J₁ ⊆ J₂)
    (hf : IsOperatorConvexOn.{u} J₂ f) : IsOperatorConvexOn.{u} J₁ f :=
  ⟨hf.1.mono h, fun _ _ _ _ A B hA hB hsA hsB v hv₀ hv₁ ↦
    hf.2 A B hA hB (hsA.trans h) (hsB.trans h) v hv₀ hv₁⟩

/-- Nonnegative real scalar multiples of operator convex functions are operator convex. -/
theorem IsOperatorConvexOn.smul {J : Set ℝ} {f : ℝ → ℝ} {c : ℝ} (hc : 0 ≤ c)
    (hf : IsOperatorConvexOn.{u} J f) : IsOperatorConvexOn.{u} J (c • f) := by
  rcases eq_or_lt_of_le hc with rfl | hc_pos
  · have h0 : (0 : ℝ) • f = fun _ ↦ 0 := by ext; simp
    rw [h0]
    exact isOperatorConvexOn_const.{u} J 0
  · refine ⟨hf.1.const_smul c, fun E _ _ _ A B hA hB hsA hsB v hv₀ hv₁ ↦ ?_⟩
    have hcfc_smul (T : E →L[ℂ] E) : cfc (c • f) T = c • cfc f T := by
      by_cases hcont : ContinuousOn f (spectrum ℝ T)
      · exact cfc_smul c f T hcont
      · have hcont' : ¬ ContinuousOn (c • f) (spectrum ℝ T) := fun h ↦
          hcont (by simpa [smul_smul, inv_mul_cancel₀ hc_pos.ne'] using h.const_smul c⁻¹)
        rw [cfc_apply_of_not_continuousOn T hcont, cfc_apply_of_not_continuousOn T hcont',
          smul_zero]
    rw [hcfc_smul, hcfc_smul, hcfc_smul, smul_comm (1 - v) c, smul_comm v c, ← smul_add]
    exact smul_le_smul_of_nonneg_left (hf.2 A B hA hB hsA hsB v hv₀ hv₁) hc

/-- Pointwise sums of operator convex functions on a convex set $J \subseteq \mathbb{R}$ are
operator convex. -/
theorem IsOperatorConvexOn.add {J : Set ℝ} {f g : ℝ → ℝ} (hJ : Convex ℝ J)
    (hf : IsOperatorConvexOn.{u} J f) (hg : IsOperatorConvexOn.{u} J g) :
    IsOperatorConvexOn.{u} J (f + g) := by
  refine ⟨hf.1.add hg.1, fun E _ _ _ A B hA hB hsA hsB v hv₀ hv₁ ↦ ?_⟩
  let C : E →L[ℂ] E := (1 - v) • A + v • B
  have hsC : spectrum ℝ C ⊆ J := spectrum_convex_combo_subset hJ hA hB hsA hsB hv₀.le hv₁.le
  change cfc (fun x ↦ f x + g x) C ≤ (1 - v) • cfc (fun x ↦ f x + g x) A +
    v • cfc (fun x ↦ f x + g x) B
  rw [cfc_add (a := C) f g (hf.1.mono hsC) (hg.1.mono hsC),
    cfc_add (a := A) f g (hf.1.mono hsA) (hg.1.mono hsA),
    cfc_add (a := B) f g (hf.1.mono hsB) (hg.1.mono hsB),
    smul_add, smul_add, add_add_add_comm]
  exact add_le_add (hf.2 A B hA hB hsA hsB v hv₀ hv₁) (hg.2 A B hA hB hsA hsB v hv₀ hv₁)

/-- The square function $x \mapsto x^2$ is operator convex on $\mathbb{R}$. -/
theorem isOperatorConvexOn_sq : IsOperatorConvexOn.{u} Set.univ (fun x : ℝ ↦ x ^ 2) := by
  refine ⟨(continuous_pow 2).continuousOn, fun E _ _ _ A B hA hB _ _ v hv₀ hv₁ ↦ ?_⟩
  have hAB : IsSelfAdjoint ((1 - v) • A + v • B) :=
    ((IsSelfAdjoint.all (1 - v)).smul hA).add ((IsSelfAdjoint.all v).smul hB)
  rw [cfc_pow_id _ 2 hAB, cfc_pow_id A 2 hA, cfc_pow_id B 2 hB, ← sub_nonneg]
  have hid : (1 - v) • A ^ 2 + v • B ^ 2 - ((1 - v) • A + v • B) ^ 2 =
      (v * (1 - v)) • (star (A - B) * (A - B)) := by
    rw [(hA.sub hB).star_eq]
    ext x
    simp only [sq, sub_apply, add_apply, smul_apply, mul_apply_eq_comp, map_add, map_sub,
      ContinuousLinearMap.map_smul_of_tower]
    module
  rw [hid]
  exact smul_nonneg (mul_nonneg hv₀.le (sub_nonneg.mpr hv₁.le)) (star_mul_self_nonneg (A - B))

/-- The reciprocal function $x \mapsto x^{-1}$ is operator convex on $(0, \infty)$. -/
theorem isOperatorConvexOn_inv : IsOperatorConvexOn.{u} (Set.Ioi 0) (fun x : ℝ ↦ x⁻¹) := by
  refine ⟨continuousOn_inv₀.mono fun x (hx : 0 < x) ↦ hx.ne',
    fun E _ _ _ A B hA hB hsA hsB v hv₀ hv₁ ↦ ?_⟩
  have hv₀' : 0 < 1 - v := sub_pos.mpr hv₁
  have hAsp : IsStrictlyPositive A :=
    (StarOrderedRing.isStrictlyPositive_iff_spectrum_pos A hA).mpr hsA
  have hBsp : IsStrictlyPositive B :=
    (StarOrderedRing.isStrictlyPositive_iff_spectrum_pos B hB).mpr hsB
  let D : E →L[ℂ] E := (1 - v) • A + v • B
  have hDsa : IsSelfAdjoint D :=
    ((IsSelfAdjoint.all (1 - v)).smul hA).add ((IsSelfAdjoint.all v).smul hB)
  lift A to (E →L[ℂ] E)ˣ using hAsp.isUnit
  lift B to (E →L[ℂ] E)ˣ using hBsp.isUnit
  have hsqrt_nonneg : 0 ≤ CFC.sqrt (A : E →L[ℂ] E) := CFC.sqrt_nonneg (A : E →L[ℂ] E)
  have hsqrt_sa : IsSelfAdjoint (CFC.sqrt (A : E →L[ℂ] E)) := .of_nonneg hsqrt_nonneg
  have hsqrt_sq : CFC.sqrt (A : E →L[ℂ] E) * CFC.sqrt (A : E →L[ℂ] E) = (A : E →L[ℂ] E) :=
    CFC.sqrt_mul_sqrt_self (A : E →L[ℂ] E) hAsp.nonneg
  let L : E →L[ℂ] E := (↑A⁻¹ : E →L[ℂ] E) * CFC.sqrt (A : E →L[ℂ] E)
  let R : E →L[ℂ] E := CFC.sqrt (A : E →L[ℂ] E) * (↑A⁻¹ : E →L[ℂ] E)
  have hLx : L * CFC.sqrt (A : E →L[ℂ] E) = 1 := by
    dsimp only [L]
    rw [mul_assoc, hsqrt_sq, Units.inv_mul]
  have hxR : CFC.sqrt (A : E →L[ℂ] E) * R = 1 := by
    dsimp only [R]
    rw [← mul_assoc, hsqrt_sq, Units.mul_inv]
  have hLR : L = R := by
    calc L = L * (CFC.sqrt (A : E →L[ℂ] E) * R) := by rw [hxR, mul_one]
      _ = (L * CFC.sqrt (A : E →L[ℂ] E)) * R := (mul_assoc ..).symm
      _ = R := by rw [hLx, one_mul]
  let S : (E →L[ℂ] E)ˣ := ⟨CFC.sqrt (A : E →L[ℂ] E), R, hxR, hLR ▸ hLx⟩
  have hS_val : (S : E →L[ℂ] E) = CFC.sqrt (A : E →L[ℂ] E) := rfl
  have hS_sa : IsSelfAdjoint (S : E →L[ℂ] E) := hS_val ▸ hsqrt_sa
  have hSinv_sa : IsSelfAdjoint (↑S⁻¹ : E →L[ℂ] E) := by
    rw [IsSelfAdjoint]
    have hmul : star (↑S⁻¹ : E →L[ℂ] E) * (S : E →L[ℂ] E) = 1 := by
      rw [← hS_sa.star_eq, ← star_mul, Units.mul_inv, star_one]
    calc star (↑S⁻¹ : E →L[ℂ] E)
        = (star (↑S⁻¹ : E →L[ℂ] E) * (S : E →L[ℂ] E)) * (↑S⁻¹ : E →L[ℂ] E) := by
            simp [mul_assoc]
      _ = (↑S⁻¹ : E →L[ℂ] E) := by rw [hmul, one_mul]
  have hS_mul : S * S = A := Units.ext (by simp [hS_val, hsqrt_sq])
  let C : (E →L[ℂ] E)ˣ := S⁻¹ * B * S⁻¹
  have hCsp : IsStrictlyPositive (C : E →L[ℂ] E) := by
    change IsStrictlyPositive ((↑S⁻¹ : E →L[ℂ] E) * (B : E →L[ℂ] E) * (↑S⁻¹ : E →L[ℂ] E))
    exact IsStrictlyPositive.conjugate_of_isUnit_of_isSelfAdjoint _ _ S⁻¹.isUnit hSinv_sa hBsp
  have hCsa : IsSelfAdjoint (C : E →L[ℂ] E) := hCsp.isSelfAdjoint
  have hC_pos : ∀ x ∈ spectrum ℝ (C : E →L[ℂ] E), 0 < x :=
    (StarOrderedRing.isStrictlyPositive_iff_spectrum_pos (C : E →L[ℂ] E) hCsa).mp hCsp
  let W₀ : E →L[ℂ] E := (1 - v) • (1 : E →L[ℂ] E) + v • (C : E →L[ℂ] E)
  have hW₀_pos : ∀ x ∈ spectrum ℝ (C : E →L[ℂ] E), 0 < (1 - v) + v * x :=
    fun x hx ↦ add_pos hv₀' (mul_pos hv₀ (hC_pos x hx))
  have hW₀_cfc : cfc (fun x : ℝ ↦ (1 - v) + v * x) (C : E →L[ℂ] E) = W₀ := by
    rw [cfc_const_add (1 - v) (fun x : ℝ ↦ v * x) (C : E →L[ℂ] E) (by fun_prop) hCsa,
      cfc_const_mul_id v (C : E →L[ℂ] E) hCsa, Algebra.algebraMap_eq_smul_one]
  have hW₀_sp : IsStrictlyPositive W₀ := by
    rw [← hW₀_cfc, cfc_isStrictlyPositive_iff _ (C : E →L[ℂ] E) (by fun_prop) hCsa]
    exact hW₀_pos
  let W : (E →L[ℂ] E)ˣ := hW₀_sp.isUnit.unit
  have hW_val : (W : E →L[ℂ] E) = W₀ := IsUnit.unit_spec hW₀_sp.isUnit
  have hSW_eq_D : ((S * W * S : (E →L[ℂ] E)ˣ) : E →L[ℂ] E) = D := by
    have hSBC : (S : E →L[ℂ] E) * (C : E →L[ℂ] E) * (S : E →L[ℂ] E) = (B : E →L[ℂ] E) := by
      simp [C, mul_assoc]
    calc ((S * W * S : (E →L[ℂ] E)ˣ) : E →L[ℂ] E)
        = (S : E →L[ℂ] E) * ((1 - v) • (1 : E →L[ℂ] E) + v • (C : E →L[ℂ] E)) *
            (S : E →L[ℂ] E) := by simp [hW_val, W₀, mul_assoc]
      _ = (1 - v) • ((S : E →L[ℂ] E) * (S : E →L[ℂ] E)) +
            v • ((S : E →L[ℂ] E) * (C : E →L[ℂ] E) * (S : E →L[ℂ] E)) := by
          simp [mul_add, add_mul, mul_assoc]
      _ = D := by rw [← Units.val_mul, hS_mul, hSBC]
  have hscalar : ∀ x ∈ spectrum ℝ (C : E →L[ℂ] E), ((1 - v) + v * x)⁻¹ ≤ (1 - v) + v * x⁻¹ := by
    intro x hx
    have hx_pos : 0 < x := hC_pos x hx
    have hden_pos : 0 < (1 - v) + v * x := hW₀_pos x hx
    rw [inv_eq_one_div, div_le_iff₀ hden_pos, ← sub_nonneg]
    have halg : ((1 - v) + v * x⁻¹) * ((1 - v) + v * x) - 1 =
        v * (1 - v) * (x - 1) ^ 2 / x := by
      field_simp [hx_pos.ne']
      ring
    rw [halg]
    positivity
  have hWinv_cfc : (↑W⁻¹ : E →L[ℂ] E) =
      cfc (fun x : ℝ ↦ ((1 - v) + v * x)⁻¹) (C : E →L[ℂ] E) := by
    have hinv := cfc_inv (f := fun x : ℝ ↦ (1 - v) + v * x) (a := (C : E →L[ℂ] E))
      (fun x hx ↦ (hW₀_pos x hx).ne') (by fun_prop) hCsa
    rw [hW₀_cfc, ← hW_val, Ring.inverse_unit] at hinv
    exact hinv.symm
  have hcont_inv : ContinuousOn (fun x : ℝ ↦ x⁻¹) (spectrum ℝ (C : E →L[ℂ] E)) :=
    continuousOn_inv₀.mono fun x hx ↦ (hC_pos x hx).ne'
  have hRHS_cfc : (1 - v) • (1 : E →L[ℂ] E) + v • (↑C⁻¹ : E →L[ℂ] E) =
      cfc (fun x : ℝ ↦ (1 - v) + v * x⁻¹) (C : E →L[ℂ] E) := by
    rw [cfc_const_add (1 - v) (fun x : ℝ ↦ v * x⁻¹) (C : E →L[ℂ] E)
      (continuousOn_const.mul hcont_inv) hCsa,
      cfc_const_mul v (fun x : ℝ ↦ x⁻¹) (C : E →L[ℂ] E) hcont_inv, cfc_inv_id C hCsa,
      Algebra.algebraMap_eq_smul_one]
  have hcont_lhs : ContinuousOn (fun x : ℝ ↦ ((1 - v) + v * x)⁻¹) (spectrum ℝ (C : E →L[ℂ] E)) :=
    (continuousOn_const.add (continuousOn_const.mul continuousOn_id)).inv₀
      fun x hx ↦ (hW₀_pos x hx).ne'
  have hW_le : (↑W⁻¹ : E →L[ℂ] E) ≤ (1 - v) • (1 : E →L[ℂ] E) + v • (↑C⁻¹ : E →L[ℂ] E) := by
    rw [hWinv_cfc, hRHS_cfc]
    exact cfc_mono (hf := hcont_lhs)
      (hg := continuousOn_const.add (continuousOn_const.mul hcont_inv)) hscalar
  have hconj := hSinv_sa.conjugate_le_conjugate hW_le
  have hLHS_eq : cfc (fun x : ℝ ↦ x⁻¹) D =
      (↑S⁻¹ : E →L[ℂ] E) * (↑W⁻¹ : E →L[ℂ] E) * (↑S⁻¹ : E →L[ℂ] E) := by
    rw [← hSW_eq_D, cfc_inv_id (S * W * S) (hSW_eq_D.symm ▸ hDsa)]
    simp [mul_inv_rev, mul_assoc]
  have hAinv_eq : (↑A⁻¹ : E →L[ℂ] E) = (↑S⁻¹ : E →L[ℂ] E) * (↑S⁻¹ : E →L[ℂ] E) := by
    rw [← hS_mul, mul_inv_rev, Units.val_mul]
  have hBinv_eq : (↑B⁻¹ : E →L[ℂ] E) =
      (↑S⁻¹ : E →L[ℂ] E) * (↑C⁻¹ : E →L[ℂ] E) * (↑S⁻¹ : E →L[ℂ] E) := by
    have hB_eq : B = S * C * S := Units.ext (by simp [C, mul_assoc])
    rw [hB_eq, mul_inv_rev, mul_inv_rev]
    simp [mul_assoc]
  rw [hLHS_eq, cfc_inv_id A hA, cfc_inv_id B hB, hAinv_eq, hBinv_eq]
  simpa [mul_add, add_mul, mul_assoc] using hconj

/-- Sharpness counterexample: the cubic power $x \mapsto x^3$ is scalar convex and monotone on
$[0, \infty)$ yet is **not** operator convex on $[0, \infty)$. -/
theorem not_isOperatorConvexOn_cube :
    ¬ IsOperatorConvexOn.{0} (Set.Ici 0) (fun x : ℝ ↦ x ^ 3) := by
  intro h
  let H := EuclideanSpace ℂ (Fin 2)
  let rankOne (u : H) : H →L[ℂ] H := (innerSL ℂ u).smulRight u
  have hpos (u : H) : 0 ≤ rankOne u := by
    rw [ContinuousLinearMap.nonneg_iff_isPositive, ContinuousLinearMap.isPositive_def']
    refine ⟨ContinuousLinearMap.isSelfAdjoint_iff_isSymmetric.mpr fun x y ↦ ?_, fun x ↦ ?_⟩
    · change ⟪rankOne u x, y⟫_ℂ = ⟪x, rankOne u y⟫_ℂ
      dsimp only [rankOne]
      rw [smulRight_apply, smulRight_apply, innerSL_apply_apply, innerSL_apply_apply,
        inner_smul_left, inner_smul_right, inner_conj_symm x u, mul_comm]
    · rw [ContinuousLinearMap.reApplyInnerSelf_apply]
      simp only [rankOne, smulRight_apply, innerSL_apply_apply, inner_smul_left]
      rw [RCLike.conj_mul]
      exact mod_cast sq_nonneg ‖⟪u, x⟫_ℂ‖
  let w : H := WithLp.toLp 2 ![1, 1]
  let u : H := WithLp.toLp 2 ![4, 0]
  let e₂ : H := WithLp.toLp 2 ![0, 1]
  let A : H →L[ℂ] H := rankOne w
  let B : H →L[ℂ] H := rankOne u
  have hA₀ : 0 ≤ A := hpos w
  have hB₀ : 0 ≤ B := hpos u
  have hA : IsSelfAdjoint A := .of_nonneg hA₀
  have hB : IsSelfAdjoint B := .of_nonneg hB₀
  have hsA : spectrum ℝ A ⊆ Set.Ici 0 := fun x hx ↦ spectrum_nonneg_of_nonneg hA₀ hx
  have hsB : spectrum ℝ B ⊆ Set.Ici 0 := fun x hx ↦ spectrum_nonneg_of_nonneg hB₀ hx
  have hop := h.2 A B hA hB hsA hsB (1 / 2) (by norm_num) (by norm_num)
  have hnorm : (1 - (1 / 2 : ℝ)) = 1 / 2 := by norm_num
  rw [hnorm] at hop
  let C : H →L[ℂ] H := (1 / 2 : ℝ) • A + (1 / 2 : ℝ) • B
  have hsmul_sa {T : H →L[ℂ] H} (hT : IsSelfAdjoint T) : IsSelfAdjoint ((1 / 2 : ℝ) • T) := by
    rw [ContinuousLinearMap.isSelfAdjoint_iff_isSymmetric] at hT ⊢
    intro x y
    change ⟪(1 / 2 : ℝ) • T x, y⟫_ℂ = ⟪x, (1 / 2 : ℝ) • T y⟫_ℂ
    rw [RCLike.real_smul_eq_coe_smul (K := ℂ), RCLike.real_smul_eq_coe_smul (K := ℂ),
      inner_smul_left, inner_smul_right, RCLike.conj_ofReal]
    exact congr_arg _ (hT x y)
  have hadd_sa {S T : H →L[ℂ] H} (hS : IsSelfAdjoint S) (hT : IsSelfAdjoint T) :
      IsSelfAdjoint (S + T) := by
    rw [ContinuousLinearMap.isSelfAdjoint_iff_isSymmetric] at hS hT ⊢
    intro x y
    change ⟪S x + T x, y⟫_ℂ = ⟪x, S y + T y⟫_ℂ
    rw [inner_add_left, inner_add_right]
    exact congr_arg₂ (· + ·) (hS x y) (hT x y)
  have hC : IsSelfAdjoint C := hadd_sa (hsmul_sa hA) (hsmul_sa hB)
  change cfc (fun x : ℝ ↦ x ^ 3) C ≤
    (1 / 2 : ℝ) • cfc (fun x : ℝ ↦ x ^ 3) A + (1 / 2 : ℝ) • cfc (fun x : ℝ ↦ x ^ 3) B at hop
  rw [cfc_pow_id C 3 hC, cfc_pow_id A 3 hA, cfc_pow_id B 3 hB] at hop
  have hwe₂ : ⟪w, e₂⟫_ℂ = 1 := by
    rw [PiLp.inner_apply, Fin.sum_univ_two]
    simp [w, e₂]
  have hww : ⟪w, w⟫_ℂ = 2 := by
    rw [PiLp.inner_apply, Fin.sum_univ_two]
    simp [w]
    norm_num
  have hue₂ : ⟪u, e₂⟫_ℂ = 0 := by
    rw [PiLp.inner_apply, Fin.sum_univ_two]
    simp [u, e₂]
  have huw : ⟪u, w⟫_ℂ = 4 := by
    rw [PiLp.inner_apply, Fin.sum_univ_two]
    simp [u, w, map_ofNat]
  have hwu : ⟪w, u⟫_ℂ = 4 := by
    rw [PiLp.inner_apply, Fin.sum_univ_two]
    simp [w, u]
  have huu : ⟪u, u⟫_ℂ = 16 := by
    rw [PiLp.inner_apply, Fin.sum_univ_two]
    simp [u, map_ofNat]
    norm_num
  have hAe₂ : A e₂ = w := by
    dsimp only [A, rankOne]
    rw [smulRight_apply, innerSL_apply_apply, hwe₂, one_smul]
  have hBe₂ : B e₂ = 0 := by
    dsimp only [B, rankOne]
    rw [smulRight_apply, innerSL_apply_apply, hue₂, zero_smul]
  have hAw : A w = (2 : ℂ) • w := by
    dsimp only [A, rankOne]
    rw [smulRight_apply, innerSL_apply_apply, hww]
  have hBw : B w = (4 : ℂ) • u := by
    dsimp only [B, rankOne]
    rw [smulRight_apply, innerSL_apply_apply, huw]
  have hAu : A u = (4 : ℂ) • w := by
    dsimp only [A, rankOne]
    rw [smulRight_apply, innerSL_apply_apply, hwu]
  have hBu : B u = (16 : ℂ) • u := by
    dsimp only [B, rankOne]
    rw [smulRight_apply, innerSL_apply_apply, huu]
  have hA3 : (A ^ 3) e₂ = (4 : ℂ) • w := by
    rw [pow_three, mul_apply_eq_comp, mul_apply_eq_comp, hAe₂, hAw, map_smul, hAw, smul_smul]
    norm_num
  have hB3 : (B ^ 3) e₂ = 0 := by
    rw [pow_three, mul_apply_eq_comp, mul_apply_eq_comp, hBe₂, map_zero, map_zero]
  have hCe₂ : C e₂ = (1 / 2 : ℂ) • w := by
    dsimp only [C]
    rw [add_apply, smul_apply, smul_apply, hAe₂, hBe₂, smul_zero, add_zero,
      RCLike.real_smul_eq_coe_smul (K := ℂ)]
    push_cast
    rfl
  have hCw : C w = w + (2 : ℂ) • u := by
    dsimp only [C]
    rw [add_apply, smul_apply, smul_apply, hAw, hBw,
      RCLike.real_smul_eq_coe_smul (K := ℂ), RCLike.real_smul_eq_coe_smul (K := ℂ),
      smul_smul, smul_smul]
    norm_num
  have hCu : C u = (2 : ℂ) • w + (8 : ℂ) • u := by
    dsimp only [C]
    rw [add_apply, smul_apply, smul_apply, hAu, hBu,
      RCLike.real_smul_eq_coe_smul (K := ℂ), RCLike.real_smul_eq_coe_smul (K := ℂ),
      smul_smul, smul_smul]
    norm_num
  have hC3 : (C ^ 3) e₂ = (5 / 2 : ℂ) • w + (9 : ℂ) • u := by
    rw [pow_three, mul_apply_eq_comp, mul_apply_eq_comp, hCe₂, map_smul, hCw, map_smul, map_add,
      map_smul, hCw, hCu]
    module
  have hRHS_sa : IsSelfAdjoint ((1 / 2 : ℝ) • A ^ 3 + (1 / 2 : ℝ) • B ^ 3) :=
    hadd_sa (hsmul_sa (hA.pow 3)) (hsmul_sa (hB.pow 3))
  have hineq := (le_iff_re_inner_le (hC.pow 3) hRHS_sa).mp hop e₂
  rw [hC3, add_apply, smul_apply, smul_apply, hA3, hB3, smul_zero, add_zero,
    inner_add_left, inner_smul_left, inner_smul_left, re_inner_real_smul_left, inner_smul_left,
    hwe₂, hue₂] at hineq
  simp only [map_div₀, map_ofNat] at hineq
  norm_num at hineq

/-! ### Eigenvector action and the Mond–Pečarić operator Jensen inequality -/

section MondPecaric

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]

private lemma eq_zero_of_nonneg_of_re_inner_eq_zero {T : H →L[ℂ] H} (hT : 0 ≤ T) {x : H}
    (hx : RCLike.re ⟪T x, x⟫_ℂ = 0) : T x = 0 := by
  let S : H →L[ℂ] H := CFC.sqrt T
  have hSpos : S.IsPositive := ContinuousLinearMap.nonneg_iff_isPositive.mp (CFC.sqrt_nonneg T)
  have hSS : S * S = T := CFC.sqrt_mul_sqrt_self T hT
  have hnorm : ‖S x‖ ^ 2 = RCLike.re ⟪T x, x⟫_ℂ := by
    rw [← hSS, mul_apply_eq_comp, hSpos.inner_left_eq_inner_right (S x) x, inner_self_eq_norm_sq]
  have hSx : S x = 0 := norm_eq_zero.mp (sq_eq_zero_iff.mp (hnorm.trans hx))
  rw [← hSS, mul_apply_eq_comp, hSx, map_zero]

/-- If $A \in \mathcal{B}(\mathcal{H})$ is self-adjoint, $f$ is continuous on
$\sigma_{\mathbb{R}}(A)$, and $A x = c \cdot x$ for some $c \in \mathbb{R}$ and $x \in \mathcal{H}$,
then $f(A) x = f(c) \cdot x$. -/
theorem cfc_apply_eq_smul_of_apply_eq_smul {A : H →L[ℂ] H} (hA : IsSelfAdjoint A) {f : ℝ → ℝ}
    (hf : ContinuousOn f (spectrum ℝ A)) {c : ℝ} {x : H} (hx : A x = c • x) :
    cfc f A x = f c • x := by
  by_cases hx0 : x = 0
  · simp [hx0]
  · have hc : c ∈ spectrum ℝ A := by
      rw [spectrum.mem_iff]
      intro hu
      obtain ⟨u, hu_eq⟩ := hu
      have hux : (u : H →L[ℂ] H) x = 0 := by
        rw [hu_eq, sub_apply, Algebra.algebraMap_eq_smul_one, smul_apply, one_apply_eq_self, hx,
          sub_self]
      exact hx0 (by
        simpa [← mul_apply_eq_comp] using congr_arg (↑u⁻¹ : H →L[ℂ] H) hux)
    have hcpct : CompactSpace (spectrum ℝ A) :=
      isCompact_iff_compactSpace.mp (ContinuousFunctionalCalculus.isCompact_spectrum A)
    let c₀ : spectrum ℝ A := ⟨c, hc⟩
    have key (g : C(spectrum ℝ A, ℝ)) : cfcHom hA g x = g c₀ • x := by
      induction g using ContinuousMap.induction_on_of_compact with
      | const r =>
        have hr : ContinuousMap.const (spectrum ℝ A) r =
            algebraMap ℝ C(spectrum ℝ A, ℝ) r := by ext; simp
        simp [hr, Algebra.algebraMap_eq_smul_one]
      | id => simpa [c₀, cfcHom_id hA] using hx
      | star_id => simpa [c₀, star_trivial, cfcHom_id hA] using hx
      | add g₁ g₂ hg₁ hg₂ =>
        rw [map_add, add_apply, hg₁, hg₂, add_apply, add_smul]
      | mul g₁ g₂ hg₁ hg₂ =>
        rw [map_mul, mul_apply_eq_comp, hg₂, ContinuousLinearMap.map_smul_of_tower, hg₁,
          mul_apply, mul_comm (g₁ c₀), mul_smul]
      | frequently g hg =>
        have hclosed : IsClosed {g : C(spectrum ℝ A, ℝ) | cfcHom hA g x = g c₀ • x} :=
          isClosed_eq
            ((ContinuousLinearMap.apply ℂ H x).continuous.comp (cfcHom_continuous hA))
            (by fun_prop)
        exact hclosed.closure_subset_iff.mpr subset_rfl (mem_closure_iff_frequently.mpr hg)
    rw [cfc_apply f A hA hf]
    exact key (ContinuousMap.mk _ hf.domRestrict)

/-- If $A \in \mathcal{B}(\mathcal{H})$ is self-adjoint with $\sigma_{\mathbb{R}}(A) \subseteq J$
for a convex set $J \subseteq \mathbb{R}$, then $\mathrm{Re}\langle A x, x \rangle \in J$ for every
unit vector $x \in \mathcal{H}$ ($\|x\| = 1$). -/
theorem re_inner_mem_of_spectrum_subset {A : H →L[ℂ] H} {J : Set ℝ} {x : H}
    (hA : IsSelfAdjoint A) (hs : spectrum ℝ A ⊆ J) (hJ : Convex ℝ J) (hx : ‖x‖ = 1) :
    RCLike.re ⟪A x, x⟫_ℂ ∈ J := by
  have hx0 : x ≠ 0 := norm_ne_zero_iff.mp (by rw [hx]; exact one_ne_zero)
  have : Nontrivial H := ⟨⟨x, 0, hx0⟩⟩
  have hK_cpct : IsCompact (spectrum ℝ A) := ContinuousFunctionalCalculus.isCompact_spectrum A
  have hK_ne : (spectrum ℝ A).Nonempty := ContinuousFunctionalCalculus.spectrum_nonempty A hA
  let m₀ := sInf (spectrum ℝ A)
  let M₀ := sSup (spectrum ℝ A)
  have hIcc : m₀ • (1 : H →L[ℂ] H) ≤ A ∧ A ≤ M₀ • (1 : H →L[ℂ] H) :=
    (spectrum_subset_Icc_iff hA).mp fun t ht ↦
      ⟨csInf_le hK_cpct.bddBelow ht, le_csSup hK_cpct.bddAbove ht⟩
  have hxx : RCLike.re ⟪x, x⟫_ℂ = 1 := by
    rw [inner_self_eq_norm_sq, hx, one_pow]
  have hm₀_le : m₀ ≤ RCLike.re ⟪A x, x⟫_ℂ := by
    have h1 := (le_iff_re_inner_le
      ((IsSelfAdjoint.all m₀).smul (IsSelfAdjoint.one (H →L[ℂ] H))) hA).mp hIcc.1 x
    rw [smul_apply, one_apply_eq_self, re_inner_real_smul_left, hxx, mul_one] at h1
    exact h1
  have hle_M₀ : RCLike.re ⟪A x, x⟫_ℂ ≤ M₀ := by
    have h2 := (le_iff_re_inner_le hA
      ((IsSelfAdjoint.all M₀).smul (IsSelfAdjoint.one (H →L[ℂ] H)))).mp hIcc.2 x
    rw [smul_apply, one_apply_eq_self, re_inner_real_smul_left, hxx, mul_one] at h2
    exact h2
  exact hJ.ordConnected.out (hs (hK_cpct.sInf_mem hK_ne)) (hs (hK_cpct.sSup_mem hK_ne))
    ⟨hm₀_le, hle_M₀⟩

/-- **Mond–Pečarić operator Jensen inequality**: for any self-adjoint operator
$A \in \mathcal{B}(\mathcal{H})$ whose real spectrum lies in $J \subseteq \mathbb{R}$, any
continuous convex function $f \colon \mathbb{R} \to \mathbb{R}$ on $J$, and any unit vector
$x \in \mathcal{H}$ ($\|x\| = 1$), one has
$f(\mathrm{Re}\langle A x, x \rangle) \le \mathrm{Re}\langle f(A) x, x \rangle$. -/
theorem apply_re_inner_le_re_inner_cfc {A : H →L[ℂ] H} {J : Set ℝ} {f : ℝ → ℝ} {x : H}
    (hA : IsSelfAdjoint A) (hs : spectrum ℝ A ⊆ J)
    (hfc : ContinuousOn f J) (hf : ConvexOn ℝ J f) (hx : ‖x‖ = 1) :
    f (RCLike.re ⟪A x, x⟫_ℂ) ≤ RCLike.re ⟪cfc f A x, x⟫_ℂ := by
  have hx0 : x ≠ 0 := norm_ne_zero_iff.mp (by rw [hx]; exact one_ne_zero)
  have : Nontrivial H := ⟨⟨x, 0, hx0⟩⟩
  have hK_cpct : IsCompact (spectrum ℝ A) := ContinuousFunctionalCalculus.isCompact_spectrum A
  have hK_ne : (spectrum ℝ A).Nonempty := ContinuousFunctionalCalculus.spectrum_nonempty A hA
  let m₀ := sInf (spectrum ℝ A)
  let M₀ := sSup (spectrum ℝ A)
  have hm₀_mem : m₀ ∈ J := hs (hK_cpct.sInf_mem hK_ne)
  have hM₀_mem : M₀ ∈ J := hs (hK_cpct.sSup_mem hK_ne)
  have hsub_Icc : spectrum ℝ A ⊆ Set.Icc m₀ M₀ :=
    fun t ht ↦ ⟨csInf_le hK_cpct.bddBelow ht, le_csSup hK_cpct.bddAbove ht⟩
  have hIcc_J : Set.Icc m₀ M₀ ⊆ J := hf.1.ordConnected.out hm₀_mem hM₀_mem
  have hIcc : m₀ • (1 : H →L[ℂ] H) ≤ A ∧ A ≤ M₀ • (1 : H →L[ℂ] H) :=
    (spectrum_subset_Icc_iff hA).mp hsub_Icc
  have hxx : RCLike.re ⟪x, x⟫_ℂ = 1 := by
    rw [inner_self_eq_norm_sq, hx, one_pow]
  let c : ℝ := RCLike.re ⟪A x, x⟫_ℂ
  have hm₀_c : m₀ ≤ c := by
    have h1 := (le_iff_re_inner_le
      ((IsSelfAdjoint.all m₀).smul (IsSelfAdjoint.one (H →L[ℂ] H))) hA).mp hIcc.1 x
    rw [smul_apply, one_apply_eq_self, re_inner_real_smul_left, hxx, mul_one] at h1
    exact h1
  have hc_M₀ : c ≤ M₀ := by
    have h2 := (le_iff_re_inner_le hA
      ((IsSelfAdjoint.all M₀).smul (IsSelfAdjoint.one (H →L[ℂ] H)))).mp hIcc.2 x
    rw [smul_apply, one_apply_eq_self, re_inner_real_smul_left, hxx, mul_one] at h2
    exact h2
  have hc_J : c ∈ J := hIcc_J ⟨hm₀_c, hc_M₀⟩
  rcases eq_or_lt_of_le hm₀_c with hcm₀ | hm₀_lt_c
  · have hT0 : 0 ≤ A - m₀ • (1 : H →L[ℂ] H) := sub_nonneg.mpr hIcc.1
    have hTre : RCLike.re ⟪(A - m₀ • (1 : H →L[ℂ] H)) x, x⟫_ℂ = 0 := by
      rw [sub_apply, smul_apply, one_apply_eq_self, inner_sub_left, map_sub,
        re_inner_real_smul_left, hxx, mul_one, hcm₀]
      exact sub_self c
    have hAx : A x = c • x := by
      have h0 := eq_zero_of_nonneg_of_re_inner_eq_zero hT0 hTre
      rw [sub_apply, smul_apply, one_apply_eq_self, sub_eq_zero] at h0
      exact hcm₀ ▸ h0
    rw [cfc_apply_eq_smul_of_apply_eq_smul hA (hfc.mono hs) hAx, re_inner_real_smul_left, hxx,
      mul_one]
  · rcases eq_or_lt_of_le hc_M₀ with hcM₀ | hc_lt_M₀
    · have hT0 : 0 ≤ M₀ • (1 : H →L[ℂ] H) - A := sub_nonneg.mpr hIcc.2
      have hTre : RCLike.re ⟪(M₀ • (1 : H →L[ℂ] H) - A) x, x⟫_ℂ = 0 := by
        rw [sub_apply, smul_apply, one_apply_eq_self, inner_sub_left, map_sub,
          re_inner_real_smul_left, hxx, mul_one, ← hcM₀]
        exact sub_self c
      have hAx : A x = c • x := by
        have h0 := eq_zero_of_nonneg_of_re_inner_eq_zero hT0 hTre
        rw [sub_apply, smul_apply, one_apply_eq_self, sub_eq_zero] at h0
        exact hcM₀ ▸ h0.symm
      rw [cfc_apply_eq_smul_of_apply_eq_smul hA (hfc.mono hs) hAx, re_inner_real_smul_left, hxx,
        mul_one]
    · let q : ℝ → ℝ := fun t ↦ (f t - f c) / (t - c)
      let Sset : Set ℝ := q '' Set.Ioc c M₀
      have hS_ne : Sset.Nonempty := ⟨q M₀, ⟨M₀, ⟨hc_lt_M₀, le_rfl⟩, rfl⟩⟩
      have hS_bdd : BddBelow Sset := by
        refine ⟨q m₀, ?_⟩
        rintro _ ⟨t, ht, rfl⟩
        exact hf.secant_mono hc_J hm₀_mem (hIcc_J ⟨hm₀_lt_c.le.trans ht.1.le, ht.2⟩)
          hm₀_lt_c.ne ht.1.ne' (hm₀_lt_c.trans ht.1).le
      let s : ℝ := sInf Sset
      have hsupp : ∀ t ∈ spectrum ℝ A, f c + s * (t - c) ≤ f t := by
        intro t htA
        have htIcc : t ∈ Set.Icc m₀ M₀ := hsub_Icc htA
        have htJ : t ∈ J := hs htA
        rcases lt_trichotomy t c with htc | rfl | hct
        · have hle_s : q t ≤ s := by
            refine le_csInf hS_ne ?_
            rintro _ ⟨u, hu, rfl⟩
            exact hf.secant_mono hc_J htJ (hIcc_J ⟨hm₀_lt_c.le.trans hu.1.le, hu.2⟩)
              htc.ne hu.1.ne' (htc.trans hu.1).le
          have htc_neg : t - c < 0 := sub_neg.mpr htc
          have hmul := mul_le_mul_of_nonpos_right hle_s htc_neg.le
          rw [div_mul_cancel₀ _ htc_neg.ne] at hmul
          linarith
        · simp
        · have hs_le : s ≤ q t := csInf_le hS_bdd ⟨t, ⟨hct, htIcc.2⟩, rfl⟩
          have hct_pos : 0 < t - c := sub_pos.mpr hct
          have hmul := (le_div_iff₀ hct_pos).mp hs_le
          linarith
      have hcfc_le : cfc (fun t ↦ f c + s * (t - c)) A ≤ cfc f A :=
        cfc_mono (hf := by fun_prop) (hg := hfc.mono hs) hsupp
      have hlin_cfc : cfc (fun t : ℝ ↦ f c + s * (t - c)) A =
          f c • (1 : H →L[ℂ] H) + s • (A - c • (1 : H →L[ℂ] H)) := by
        rw [cfc_const_add (f c) (fun t : ℝ ↦ s * (t - c)) A (by fun_prop) hA,
          cfc_const_mul s (fun t : ℝ ↦ t - c) A (by fun_prop),
          cfc_sub (fun t : ℝ ↦ t) (fun _ ↦ c) A (by fun_prop) continuousOn_const,
          cfc_id' ℝ A hA, cfc_const c A hA, Algebra.algebraMap_eq_smul_one,
          Algebra.algebraMap_eq_smul_one]
      rw [hlin_cfc] at hcfc_le
      have h1sa : IsSelfAdjoint (1 : H →L[ℂ] H) := IsSelfAdjoint.one (H →L[ℂ] H)
      have hlin_sa : IsSelfAdjoint (f c • (1 : H →L[ℂ] H) + s • (A - c • (1 : H →L[ℂ] H))) :=
        ((IsSelfAdjoint.all (f c)).smul h1sa).add
          ((IsSelfAdjoint.all s).smul (hA.sub ((IsSelfAdjoint.all c).smul h1sa)))
      have hpair := (le_iff_re_inner_le hlin_sa (cfc_predicate f A)).mp hcfc_le x
      have hlhs : RCLike.re ⟪(f c • (1 : H →L[ℂ] H) + s • (A - c • (1 : H →L[ℂ] H))) x, x⟫_ℂ =
          f c := by
        rw [add_apply, smul_apply, smul_apply, sub_apply, smul_apply, one_apply_eq_self,
          inner_add_left, map_add, re_inner_real_smul_left, re_inner_real_smul_left,
          inner_sub_left, map_sub, re_inner_real_smul_left, hxx]
        change f c * 1 + s * (c - c * 1) = f c
        ring
      linarith

/-- Complex-order form of the **Mond–Pečarić operator Jensen inequality**: for self-adjoint
$A \in \mathcal{B}(\mathcal{H})$ with $\sigma_{\mathbb{R}}(A) \subseteq J$, continuous convex $f$
on $J$, and $\|x\| = 1$, $(f(\mathrm{Re}\langle A x, x \rangle) : \mathbb{C}) \le \langle f(A) x,
x \rangle$ in `ComplexOrder`. -/
theorem ofReal_apply_re_inner_le_inner_cfc {A : H →L[ℂ] H} {J : Set ℝ} {f : ℝ → ℝ} {x : H}
    (hA : IsSelfAdjoint A) (hs : spectrum ℝ A ⊆ J)
    (hfc : ContinuousOn f J) (hf : ConvexOn ℝ J f) (hx : ‖x‖ = 1) :
    (f (RCLike.re ⟪A x, x⟫_ℂ) : ℂ) ≤ ⟪cfc f A x, x⟫_ℂ := by
  have hreal : (RCLike.re ⟪cfc f A x, x⟫_ℂ : ℂ) = ⟪cfc f A x, x⟫_ℂ :=
    (ContinuousLinearMap.isSelfAdjoint_iff_isSymmetric.mp
      (cfc_predicate f A)).coe_re_inner_apply_self x
  rw [← hreal]
  exact (RCLike.ofReal_le_ofReal (K := ℂ)).mpr (apply_re_inner_le_re_inner_cfc hA hs hfc hf hx)

end MondPecaric

end ContinuousLinearMap

end PaperLib
