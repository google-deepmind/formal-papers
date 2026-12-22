module

public import TauCeti.Analysis.Normed.Operator.SNumbers.Bernstein
public import TauCeti.Analysis.Normed.Operator.SNumbers.Gelfand
public import TauCeti.Analysis.Normed.Operator.SNumbers.Kolmogorov
public import TauCeti.Analysis.OperatorIdeal.ApproximationNumber.Basic

/-!
# Gelfand Numbers, Bernstein Numbers, and Algebraic $s$-Number Calculus

Supplementary algebraic calculus for Gelfand numbers `ContinuousLinearMap.gelfandNumber` ($c_n(T)$)
and Bernstein numbers `ContinuousLinearMap.bernsteinNumber` ($b_n(T)$) over arbitrary nontrivially
normed fields (extending `TauCeti.Analysis.Normed.Operator.SNumbers.Gelfand` and
`TauCeti.Analysis.Normed.Operator.SNumbers.Bernstein`), together with the universal algebraic
hierarchy $b_n(T) \le c_n(T) \le a_n(T)$ and $d_n(T) \le a_n(T)$.

## Main declarations

* `ContinuousLinearMap.gelfandNumber_comp_le_left`,
  `ContinuousLinearMap.gelfandNumber_comp_le_right`, `ContinuousLinearMap.gelfandNumber_smul`,
  `ContinuousLinearMap.gelfandNumber_neg`: one-sided ideal bounds and scalar homogeneity for
  $c_n(T)$.
* `ContinuousLinearMap.max_gelfandNumber_kolmogorovNumber_le_singularValue`: combined dominance
  $\max(c_n(T), d_n(T)) \le a_n(T)$ over any nontrivially normed field.
* `ContinuousLinearMap.bernsteinNumber_eq_zero_of_rank_domain_le`,
  `ContinuousLinearMap.le_bernsteinNumber`, `ContinuousLinearMap.bernsteinNumber_smul`,
  `ContinuousLinearMap.bernsteinNumber_neg`: supplementary lower bounds and homogeneity for
  $b_n(T)$.
* `TauCeti.SNumbers.isSNumberSequence_gelfand`: Pietsch $s$-number sequence structure on
  `TauCeti.SNumbers.gelfand`.

## References

* Jan Lang, Ales Nekvinda, *Embeddings between Lorenz sequence spaces are strictly singular*,
  arXiv:2104.00471 (2021) (source licensed under CC BY 4.0).
-/

public section

open scoped NNReal

namespace ContinuousLinearMap
section Seminormed

variable {𝕜 E F G : Type*} [NontriviallyNormedField 𝕜]
  [SeminormedAddCommGroup E] [NormedSpace 𝕜 E] [SeminormedAddCommGroup F] [NormedSpace 𝕜 F]
  [SeminormedAddCommGroup G] [NormedSpace 𝕜 G]

private instance instNonemptyClosedSubmoduleRankLe (n : ℕ) :
    Nonempty {M : Submodule 𝕜 E // IsClosed (M : Set E) ∧ Module.rank 𝕜 (E ⧸ M) ≤ n} :=
  ⟨⟨⊤, Submodule.top_coe (R := 𝕜) (M := E) ▸ isClosed_univ, by simp⟩⟩

/-- Postcomposition bound `c_n(B ∘L T) ≤ ‖B‖₊ * c_n(T)`. -/
theorem gelfandNumber_comp_le_left (B : F →L[𝕜] G) (T : E →L[𝕜] F) (n : ℕ) :
    (B ∘L T).gelfandNumber n ≤ ‖B‖₊ * T.gelfandNumber n := by
  simpa using B.gelfandNumber_comp_add_le_mul T 0 n

/-- Precomposition bound `c_n(T ∘L A) ≤ c_n(T) * ‖A‖₊`. -/
theorem gelfandNumber_comp_le_right (T : F →L[𝕜] G) (A : E →L[𝕜] F) (n : ℕ) :
    (T ∘L A).gelfandNumber n ≤ T.gelfandNumber n * ‖A‖₊ := by
  simpa using T.gelfandNumber_comp_add_le_mul A n 0

/-- Scalar homogeneity `c_n(c • T) = ‖c‖₊ * c_n(T)`. -/
@[simp, grind =] theorem gelfandNumber_smul (c : 𝕜) (T : E →L[𝕜] F) (n : ℕ) :
    (c • T).gelfandNumber n = ‖c‖₊ * T.gelfandNumber n := by
  have hle (a : 𝕜) (S : E →L[𝕜] F) : (a • S).gelfandNumber n ≤ ‖a‖₊ * S.gelfandNumber n := by
    rw [gelfandNumber_def S, NNReal.mul_iInf]
    refine le_ciInf fun M ↦ ((a • S).gelfandNumber_le M.property.2).trans ?_
    rw [smul_comp]; exact nnNorm_smul_le a (S ∘L M.val.subtypeL)
  refine (hle c T).antisymm ?_; rcases eq_or_ne c 0 with rfl | hc; · simp
  calc ‖c‖₊ * T.gelfandNumber n = ‖c‖₊ * (c⁻¹ • c • T).gelfandNumber n := by rw [inv_smul_smul₀ hc]
    _ ≤ ‖c‖₊ * (‖c⁻¹‖₊ * (c • T).gelfandNumber n) := by gcongr; exact hle _ _
    _ = (c • T).gelfandNumber n := by
        rw [← mul_assoc, nnNorm_inv, mul_inv_cancel₀ (nnNorm_ne_zero_iff.mpr hc), one_mul]

/-- Negation invariance `c_n(-T) = c_n(T)`. -/
@[simp, grind =] theorem gelfandNumber_neg (T : E →L[𝕜] F) (n : ℕ) :
    (-T).gelfandNumber n = T.gelfandNumber n := by simpa using gelfandNumber_smul (-1 : 𝕜) T n

/-- Over any nontrivially normed field, `max (c_n(T)) (d_n(T)) ≤ a_n(T)`. -/
theorem max_gelfandNumber_kolmogorovNumber_le_singularValue (T : E →L[𝕜] F) (n : ℕ) :
    max (T.gelfandNumber n) (T.kolmogorovNumber n) ≤ T.singularValue n :=
  max_le (T.gelfandNumber_le_singularValue n) (T.kolmogorovNumber_le_singularValue n)

end Seminormed

section NormedDomain

variable {𝕜 E F : Type*} [NontriviallyNormedField 𝕜]
  [NormedAddCommGroup E] [NormedSpace 𝕜 E] [SeminormedAddCommGroup F] [NormedSpace 𝕜 F]

/-- If `Module.rank 𝕜 E ≤ n`, then `bₙ(T) = 0`. -/
theorem bernsteinNumber_eq_zero_of_rank_domain_le (T : E →L[𝕜] F) {n : ℕ}
    (hE : Module.rank 𝕜 E ≤ n) : T.bernsteinNumber n = 0 :=
  bernsteinNumber_eq_zero_of_rank_le <|
    Cardinal.lift_le_natCast_iff.mp <| (lift_rank_range_le (T : E →ₗ[𝕜] F)).trans <|
      Cardinal.lift_le_natCast_iff.mpr hE

/-- Any `r`-coercive subspace of dimension `> n` bounds `bₙ(T)` from below. -/
theorem le_bernsteinNumber (T : E →L[𝕜] F) {n : ℕ} {V : Submodule 𝕜 E}
    (hV : (n : Cardinal) < Module.rank 𝕜 V) {r : ℝ≥0}
    (hr : ∀ x ∈ V, (r : ℝ) * ‖x‖ ≤ ‖T x‖) : r ≤ T.bernsteinNumber n := by
  obtain ⟨M, hMV, hM⟩ := Submodule.exists_le_rank_eq (M := V) (k := n + 1)
    (by rw [Nat.cast_add_one]; exact Cardinal.natCast_add_one_le_iff.mpr hV)
  exact T.le_bernsteinNumber_of_rank_eq (by exact_mod_cast hM) fun x hx ↦
    by exact_mod_cast hr x (hMV hx)

/-- Scalar homogeneity `b_n(c • T) = ‖c‖₊ * b_n(T)`. -/
@[simp, grind =] theorem bernsteinNumber_smul (c : 𝕜) (T : E →L[𝕜] F) (n : ℕ) :
    (c • T).bernsteinNumber n = ‖c‖₊ * T.bernsteinNumber n := by
  have hle (a : 𝕜) (S : E →L[𝕜] F) : (a • S).bernsteinNumber n ≤ ‖a‖₊ * S.bernsteinNumber n := by
    rcases eq_or_ne a 0 with rfl | ha; · simp
    refine bernsteinNumber_le_iff.mpr fun M hM d hd ↦
      (div_le_iff₀' (pos_iff_ne_zero.mpr (nnNorm_ne_zero_iff.mpr ha))).mp
        (S.le_bernsteinNumber_of_rank_eq hM fun x hxM ↦ ?_)
    rw [div_mul_eq_mul_div, div_le_iff₀' (pos_iff_ne_zero.mpr (nnNorm_ne_zero_iff.mpr ha))]
    simpa [smul_apply, nnNorm_smul] using hd x hxM
  refine (hle c T).antisymm ?_; rcases eq_or_ne c 0 with rfl | hc; · simp
  calc ‖c‖₊ * T.bernsteinNumber n = ‖c‖₊ * (c⁻¹ • c • T).bernsteinNumber n := by
        rw [inv_smul_smul₀ hc]
    _ ≤ ‖c‖₊ * (‖c⁻¹‖₊ * (c • T).bernsteinNumber n) := by gcongr; exact hle _ _
    _ = (c • T).bernsteinNumber n := by
        rw [← mul_assoc, nnNorm_inv, mul_inv_cancel₀ (nnNorm_ne_zero_iff.mpr hc), one_mul]

/-- Negation invariance `b_n(-T) = b_n(T)`. -/
@[simp, grind =] theorem bernsteinNumber_neg (T : E →L[𝕜] F) (n : ℕ) :
    (-T).bernsteinNumber n = T.bernsteinNumber n := by simpa using bernsteinNumber_smul (-1 : 𝕜) T n

end NormedDomain
end ContinuousLinearMap

universe u
namespace TauCeti.SNumbers
variable {𝕜 : Type u} [NontriviallyNormedField 𝕜]

/-- Gelfand numbers satisfy Pietsch's five `s`-number axioms over every nontrivially normed
field. -/
theorem isSNumberSequence_gelfand : IsSNumberSequence (gelfand (𝕜 := 𝕜)) :=
  isStrictSNumberSequence_gelfand.toIsSNumberSequence

end TauCeti.SNumbers
