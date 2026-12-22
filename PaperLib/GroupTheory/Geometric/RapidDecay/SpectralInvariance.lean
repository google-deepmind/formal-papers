module

public import PaperLib.Analysis.Spectral.HolomorphicCalculus
public import PaperLib.GroupTheory.Geometric.RapidDecay.Sobolev
public import Mathlib.Analysis.SpecialFunctions.ContinuousFunctionalCalculus.Rpow.Basic

import Mathlib.Analysis.CStarAlgebra.ContinuousFunctionalCalculus.Order
import Mathlib.Analysis.CStarAlgebra.Spectrum
import Mathlib.Analysis.SpecialFunctions.Complex.Analytic

/-!
# Rapidly Decreasing Algebra $H^\infty(G)$ and Connes–Jolissaint Spectral Invariance

This module constructs the Fréchet $*$-subalgebra $H^\infty(G, S) = \bigcap_{k \in \mathbb{N}}
H^k(G, S) \subseteq C^*_r(G)$ of rapidly decreasing elements and proves Connes–Jolissaint spectral
invariance and Riesz–Dunford holomorphic functional calculus stability under Property RD:

1. **Rapidly decreasing $*$-subalgebra $H^\infty(G, S)$**:
   `PaperLib.ReducedGroupCStar.MemRapidDecay` and
   `PaperLib.ReducedGroupCStar.rapidDecaySubalgebra`.
2. **Truncated word-length derivations**: bounded multiplication operators
   `PaperLib.Group.truncWordLengthCLM` $M_R(\delta_g) = \min(|g|_S, R)\,\delta_g$ and inner
   derivations `PaperLib.Group.truncWordLengthDeriv` $D_R(T) = [M_R, T]$, proving that under
   Property RD, $x \in H^\infty(G, S)$ if and only if for every $k \in \mathbb{N}$,
   $\sup_{R \in \mathbb{N}} \|D_R^k(x)\| < \infty$
   (`PaperLib.ReducedGroupCStar.memRapidDecay_iff_forall_exists_norm_iterate_le`).
3. **Spectral invariance and holomorphic functional calculus**: iterated Leibniz bounds on
   $D_R^k(x^{-1})$ yield `PaperLib.ReducedGroupCStar.MemRapidDecay.inv_of_isUnit`; contour
   integration of the resolvent yields stability under Riesz–Dunford holomorphic functional
   calculus (`PaperLib.ReducedGroupCStar.MemRapidDecay.holoCalc`) and positive invertible
   continuous-functional-calculus square roots
   (`PaperLib.ReducedGroupCStar.MemRapidDecay.cfc_sqrt`).

## Main definitions

* `PaperLib.ReducedGroupCStar.MemRapidDecay`, `PaperLib.ReducedGroupCStar.rapidDecaySubalgebra`:
  the Fréchet $*$-subalgebra $H^\infty(G, S) \subseteq C^*_r(G)$.
* `PaperLib.Group.truncWordLengthCLM`, `PaperLib.Group.truncWordLengthDeriv`: bounded truncated
  word-length multiplication operators and inner derivations on $\mathcal{B}(\ell^2(G))$.
* `PaperLib.ReducedGroupCStar.holoCalc`: Riesz–Dunford holomorphic functional calculus on
  $C^*_r(G)$.

## Main results

* `PaperLib.ReducedGroupCStar.memRapidDecay_def`,
  `PaperLib.ReducedGroupCStar.memRapidDecay_iff`,
  `PaperLib.ReducedGroupCStar.MemRapidDecay.memSobolevRD`,
  `PaperLib.ReducedGroupCStar.memRapidDecay_groupAlgebraToReducedGroupCStar`,
  `PaperLib.ReducedGroupCStar.memRapidDecay_zero`,
  `PaperLib.ReducedGroupCStar.memRapidDecay_one`,
  `PaperLib.ReducedGroupCStar.MemRapidDecay.add`,
  `PaperLib.ReducedGroupCStar.MemRapidDecay.smul`,
  `PaperLib.ReducedGroupCStar.MemRapidDecay.neg`,
  `PaperLib.ReducedGroupCStar.MemRapidDecay.sub`,
  `PaperLib.ReducedGroupCStar.MemRapidDecay.star`,
  `PaperLib.ReducedGroupCStar.MemRapidDecay.mul`,
  `PaperLib.ReducedGroupCStar.memRapidDecay_iff_of_isSymmetricGeneratingSet`,
  `PaperLib.ReducedGroupCStar.rapidDecaySubalgebra_def`,
  `PaperLib.ReducedGroupCStar.mem_rapidDecaySubalgebra_iff`: $*$-subalgebra closure and
  generating-set invariance of $H^\infty(G, S)$.
* `PaperLib.Group.truncWordLengthCLM_def`, `PaperLib.Group.truncWordLengthCLM_apply`,
  `PaperLib.Group.truncWordLengthCLM_ell2Basis_one`, `PaperLib.Group.truncWordLengthDeriv_def`,
  `PaperLib.Group.truncWordLengthDeriv_apply`,
  `PaperLib.Group.truncWordLengthDeriv_iterate_ell2Basis_one`,
  `PaperLib.Group.norm_truncWordLengthDeriv_iterate_le_of_memSobolevRD`,
  `PaperLib.Group.memSobolevRD_of_forall_norm_truncWordLengthDeriv_iterate_le`,
  `PaperLib.ReducedGroupCStar.memRapidDecay_iff_forall_exists_norm_iterate_le`: uniform
  commutator characterization of $H^\infty(G, S)$.
* `PaperLib.ReducedGroupCStar.MemRapidDecay.units_inv`,
  `PaperLib.ReducedGroupCStar.MemRapidDecay.inv_of_isUnit`,
  `PaperLib.ReducedGroupCStar.holoCalc_def`, `PaperLib.ReducedGroupCStar.coe_holoCalc`,
  `PaperLib.ReducedGroupCStar.holoCalc_mul`, `PaperLib.ReducedGroupCStar.holoCalc_id`,
  `PaperLib.ReducedGroupCStar.MemRapidDecay.holoCalc`,
  `PaperLib.ReducedGroupCStar.MemRapidDecay.cfc_sqrt`: Connes–Jolissaint spectral invariance,
  holomorphic functional calculus stability, and positive invertible square roots.

## References

* P. Jolissaint, *K-theory of reduced $C^*$-algebras and rapidly decreasing functions on groups*,
  K-Theory 2 (1989), 723–735, doi:10.1007/bf00538429.
* P. Jolissaint, *Rapidly decreasing functions in reduced $C^*$-algebras of groups*, Trans. Amer.
  Math. Soc. 317 (1990), 167–196, doi:10.2307/2001458.
* V. Lafforgue, *K-théorie bivariante pour les algèbres de Banach et conjecture de Baum–Connes*,
  Invent. Math. 149 (2002), 1–95, doi:10.1007/s002220200213.
* I. Chatterji, *Introduction to the rapid decay property*, Contemporary Mathematics, vol. 691,
  American Mathematical Society, Providence, RI, 2017, doi:10.1090/conm/691/13893.
* N. P. Brown and N. Ozawa, *$C^*$-Algebras and Finite-Dimensional Approximations*, Graduate
  Studies in Mathematics, vol. 88, American Mathematical Society, Providence, RI, 2008,
  doi:10.1090/gsm/088.
* Isaac Goldbring, *Computable presentations of reduced group C*-algebras of groups with the
  rapid decay property*, arXiv:2610.05990 (2026) (source licensed under CC BY 4.0).
-/

public section

open scoped ENNReal GroupStarAlgebra InnerProductSpace Pointwise Topology

namespace PaperLib

section LpTwoHelpers

private lemma memℓp_two_of_norm_le_lp {ι : Type*} {g : ι → ℂ} (ξ : lp (fun _ : ι ↦ ℂ) 2)
    (hg : ∀ x, ‖g x‖ ≤ ‖ξ x‖) : Memℓp g 2 := by
  rw [memℓp_gen_iff (by norm_num)]
  exact Summable.of_nonneg_of_le (fun _ ↦ by positivity)
    (fun x ↦ Real.rpow_le_rpow (norm_nonneg _) (hg x) (by norm_num))
    ((lp.memℓp ξ).summable (by norm_num))

private lemma lp2_norm_le_of_forall_sum_sq {ι : Type*} {C : ℝ} (hC : 0 ≤ C)
    {ξ : lp (fun _ : ι ↦ ℂ) 2} (h : ∀ s : Finset ι, ∑ x ∈ s, ‖ξ x‖ ^ 2 ≤ C ^ 2) : ‖ξ‖ ≤ C := by
  refine lp.norm_le_of_forall_sum_le (p := (2 : ℝ≥0∞)) (by norm_num) hC fun s ↦ ?_
  simpa [ENNReal.toReal_ofNat, Real.rpow_two] using h s

end LpTwoHelpers

namespace ReducedGroupCStar

/-! ### 4. Rapidly Decreasing $*$-Subalgebra $H^\infty(G)$ and Connes–Jolissaint Stability -/

section RapidDecayAndDerivations

variable {G : Type*} [Group G]

/-- Membership of $x \in C^*_r(G)$ in the Fréchet space $H^\infty(G, S)$ of rapidly decreasing
elements: $x \in H^k(G, S)$ for every $k \in \mathbb{N}$. -/
def MemRapidDecay (S : Set G) (x : PaperLib.ReducedGroupCStar G) : Prop :=
  ∀ k : ℕ, MemSobolevRD S (k : ℝ) x

/-- Definitional unfolding of `PaperLib.ReducedGroupCStar.MemRapidDecay`. -/
theorem memRapidDecay_def (S : Set G) (x : PaperLib.ReducedGroupCStar G) :
    MemRapidDecay S x = (∀ k : ℕ, MemSobolevRD S (k : ℝ) x) := by rw [MemRapidDecay]

@[grind =]
theorem memRapidDecay_iff {S : Set G} {x : PaperLib.ReducedGroupCStar G} :
    MemRapidDecay S x ↔ ∀ k : ℕ, MemSobolevRD S (k : ℝ) x := by rw [memRapidDecay_def]

/-- Characterization of `MemRapidDecay` across all real orders $s \in \mathbb{R}$. -/
theorem MemRapidDecay.memSobolevRD {S : Set G} {x : PaperLib.ReducedGroupCStar G}
    (hx : MemRapidDecay S x) (s : ℝ) : MemSobolevRD S s x :=
  ((memRapidDecay_iff.mp hx) ⌈s⌉₊).mono (Nat.le_ceil s)

/-- Every group-algebra element belongs to `MemRapidDecay S`. -/
theorem memRapidDecay_groupAlgebraToReducedGroupCStar
    (S : Set G) (f : MonoidAlgebra ℂ G) :
    MemRapidDecay S (PaperLib.groupAlgebraToReducedGroupCStar G f) :=
  memRapidDecay_iff.mpr fun k ↦ memSobolevRD_groupAlgebraToReducedGroupCStar S k f

/-- The zero element of $C^*_r(G)$ belongs to $H^\infty(G, S)$. -/
theorem memRapidDecay_zero (S : Set G) :
    MemRapidDecay S (0 : PaperLib.ReducedGroupCStar G) :=
  memRapidDecay_iff.mpr fun k ↦ memSobolevRD_zero S k

/-- The identity element of $C^*_r(G)$ belongs to $H^\infty(G, S)$. -/
theorem memRapidDecay_one (S : Set G) :
    MemRapidDecay S (1 : PaperLib.ReducedGroupCStar G) :=
  memRapidDecay_iff.mpr fun k ↦ memSobolevRD_one S k

/-- Additive closure of `MemRapidDecay`. -/
theorem MemRapidDecay.add {S : Set G} {x y : PaperLib.ReducedGroupCStar G}
    (hx : MemRapidDecay S x) (hy : MemRapidDecay S y) : MemRapidDecay S (x + y) :=
  memRapidDecay_iff.mpr fun k ↦ (memRapidDecay_iff.mp hx k).add (memRapidDecay_iff.mp hy k)

/-- Scalar-multiplication closure of `MemRapidDecay`. -/
theorem MemRapidDecay.smul {S : Set G} {x : PaperLib.ReducedGroupCStar G}
    (hx : MemRapidDecay S x) (c : ℂ) : MemRapidDecay S (c • x) :=
  memRapidDecay_iff.mpr fun k ↦ (memRapidDecay_iff.mp hx k).smul c

/-- Negation closure of `MemRapidDecay`. -/
theorem MemRapidDecay.neg {S : Set G} {x : PaperLib.ReducedGroupCStar G}
    (hx : MemRapidDecay S x) : MemRapidDecay S (-x) :=
  memRapidDecay_iff.mpr fun k ↦ (memRapidDecay_iff.mp hx k).neg

/-- Subtractive closure of `MemRapidDecay`. -/
theorem MemRapidDecay.sub {S : Set G} {x y : PaperLib.ReducedGroupCStar G}
    (hx : MemRapidDecay S x) (hy : MemRapidDecay S y) : MemRapidDecay S (x - y) :=
  memRapidDecay_iff.mpr fun k ↦ (memRapidDecay_iff.mp hx k).sub (memRapidDecay_iff.mp hy k)

/-- Involution invariance of `MemRapidDecay`. -/
theorem MemRapidDecay.star {S : Set G} {x : PaperLib.ReducedGroupCStar G}
    (hx : MemRapidDecay S x) : MemRapidDecay S (star x) :=
  memRapidDecay_iff.mpr fun k ↦ (memRapidDecay_iff.mp hx k).star

/-- Multiplicative closure of `MemRapidDecay` under $\langle S \rangle = G$ and
`PaperLib.Group.HasRapidDecayFor S`. -/
theorem MemRapidDecay.mul {S : Set G} (hS : Subgroup.closure S = ⊤)
    (hRD : Group.HasRapidDecayFor S) {x y : PaperLib.ReducedGroupCStar G}
    (hx : MemRapidDecay S x) (hy : MemRapidDecay S y) :
    MemRapidDecay S (x * y) := by
  obtain ⟨C, s₀, hC_pair⟩ := Group.hasRapidDecayFor_iff.mp hRD
  refine memRapidDecay_iff.mpr fun k ↦ ?_
  exact ((hx.memSobolevRD (max (k : ℝ) s₀)).mul hS hC_pair (le_max_right _ _)
    (hy.memSobolevRD (max (k : ℝ) s₀))).mono (le_max_left _ _)

/-- Invariance of `MemRapidDecay` across finite symmetric generating sets. -/
theorem memRapidDecay_iff_of_isSymmetricGeneratingSet {S₁ S₂ : Set G}
    (hS₁fin : S₁.Finite) (hS₂fin : S₂.Finite)
    (hS₁ : Group.IsSymmetricGeneratingSet S₁) (hS₂ : Group.IsSymmetricGeneratingSet S₂)
    {x : PaperLib.ReducedGroupCStar G} :
    MemRapidDecay S₁ x ↔ MemRapidDecay S₂ x := by
  have hsub : ∀ {A B : Set G}, Subgroup.closure A = ⊤ → Subgroup.closure B = ⊤ → B.Finite →
      MemRapidDecay B x → MemRapidDecay A x := fun {A B} hAtop hBtop hBfin hBx ↦ by
    obtain ⟨K, hK_pos, hK_len⟩ := Group.exists_wordLength_le_mul_wordLength hBtop hBfin hAtop
    have hK_real : (1 : ℝ) ≤ (K : ℝ) := by exact_mod_cast hK_pos
    refine memRapidDecay_iff.mpr fun k ↦ memSobolevRD_iff.mpr ?_
    refine Summable.of_nonneg_of_le (fun _ ↦ by positivity) (fun g ↦ ?_)
      ((memSobolevRD_iff.mp (memRapidDecay_iff.mp hBx k)).mul_left ((K : ℝ) ^ (2 * k)))
    have hlen : 1 + (Group.wordLength A g : ℝ) ≤ (K : ℝ) * (1 + (Group.wordLength B g : ℝ)) := by
      have hk : (Group.wordLength A g : ℝ) ≤ (K : ℝ) * (Group.wordLength B g : ℝ) := by
        exact_mod_cast hK_len g
      linarith
    have hrpow : (1 + (Group.wordLength A g : ℝ)) ^ (2 * (k : ℝ)) ≤
        (K : ℝ) ^ (2 * k) * (1 + (Group.wordLength B g : ℝ)) ^ (2 * (k : ℝ)) := by
      calc (1 + (Group.wordLength A g : ℝ)) ^ (2 * (k : ℝ))
          ≤ ((K : ℝ) * (1 + (Group.wordLength B g : ℝ))) ^ (2 * (k : ℝ)) :=
            Real.rpow_le_rpow (by positivity) hlen (by positivity)
        _ = (K : ℝ) ^ (2 * (k : ℝ)) * (1 + (Group.wordLength B g : ℝ)) ^ (2 * (k : ℝ)) :=
            Real.mul_rpow (by positivity) (by positivity)
        _ = (K : ℝ) ^ (2 * k) * (1 + (Group.wordLength B g : ℝ)) ^ (2 * (k : ℝ)) := by
            rw [show (2 * (k : ℝ)) = ((2 * k : ℕ) : ℝ) by push_cast; ring, Real.rpow_natCast]
    calc ‖toEll2 x g‖ ^ 2 * (1 + (Group.wordLength A g : ℝ)) ^ (2 * (k : ℝ))
        ≤ ‖toEll2 x g‖ ^ 2 *
            ((K : ℝ) ^ (2 * k) * (1 + (Group.wordLength B g : ℝ)) ^ (2 * (k : ℝ))) :=
          mul_le_mul_of_nonneg_left hrpow (sq_nonneg _)
      _ = (K : ℝ) ^ (2 * k) *
            (‖toEll2 x g‖ ^ 2 * (1 + (Group.wordLength B g : ℝ)) ^ (2 * (k : ℝ))) := by ring
  exact ⟨hsub hS₂.closure_eq_top hS₁.closure_eq_top hS₁fin,
    hsub hS₁.closure_eq_top hS₂.closure_eq_top hS₂fin⟩

/-- The rapidly decreasing Fréchet $*$-subalgebra $H^\infty(G, S) \subseteq C^*_r(G)$ under
$\langle S \rangle = G$ and `PaperLib.Group.HasRapidDecayFor S`. -/
noncomputable def rapidDecaySubalgebra (S : Set G)
    (hS : Subgroup.closure S = ⊤) (hRD : Group.HasRapidDecayFor S) :
    StarSubalgebra ℂ (PaperLib.ReducedGroupCStar G) where
  carrier := {x | MemRapidDecay S x}
  mul_mem' hx hy := hx.mul hS hRD hy
  one_mem' := memRapidDecay_one S
  add_mem' hx hy := hx.add hy
  zero_mem' := memRapidDecay_zero S
  algebraMap_mem' c := by rw [Algebra.algebraMap_eq_smul_one]; exact (memRapidDecay_one S).smul c
  star_mem' hx := hx.star

/-- Definitional carrier of `PaperLib.ReducedGroupCStar.rapidDecaySubalgebra`. -/
theorem rapidDecaySubalgebra_def (S : Set G)
    (hS : Subgroup.closure S = ⊤) (hRD : Group.HasRapidDecayFor S) :
    (rapidDecaySubalgebra S hS hRD : Set (PaperLib.ReducedGroupCStar G)) =
      {x | MemRapidDecay S x} := by
  rw [rapidDecaySubalgebra]; rfl

@[simp, grind =]
theorem mem_rapidDecaySubalgebra_iff {S : Set G}
    (hS : Subgroup.closure S = ⊤) (hRD : Group.HasRapidDecayFor S)
    {x : PaperLib.ReducedGroupCStar G} :
    x ∈ rapidDecaySubalgebra S hS hRD ↔ MemRapidDecay S x := by
  rw [← SetLike.mem_coe, rapidDecaySubalgebra_def, Set.mem_ofPred_eq]

end RapidDecayAndDerivations

end ReducedGroupCStar

section InnerDerivDiag

/-- Continuous inner derivation $\mathrm{ad}_M(T) = M T - T M$ induced by a bounded operator
$M \in \mathcal{B}(E)$. -/
private noncomputable def innerDerivCLM {E : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E]
    (M : E →L[ℂ] E) : (E →L[ℂ] E) →L[ℂ] (E →L[ℂ] E) :=
  ContinuousLinearMap.mulLeftRight ℂ _ M 1 - ContinuousLinearMap.mulLeftRight ℂ _ 1 M

private lemma innerDerivCLM_apply {E : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E]
    (M T : E →L[ℂ] E) : innerDerivCLM M T = M * T - T * M := by
  rw [innerDerivCLM]; simp [ContinuousLinearMap.mulLeftRight_apply]

private lemma innerDerivCLM_mul {E : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E]
    (M A B : E →L[ℂ] E) :
    innerDerivCLM M (A * B) = innerDerivCLM M A * B + A * innerDerivCLM M B := by
  simp only [innerDerivCLM_apply, mul_sub, sub_mul, mul_assoc]
  abel

private lemma innerDerivCLM_one {E : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E]
    (M : E →L[ℂ] E) : innerDerivCLM M 1 = 0 := by
  simp [innerDerivCLM_apply]

private lemma innerDerivCLM_units_inv {E : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E]
    (M : E →L[ℂ] E) (u : (E →L[ℂ] E)ˣ) :
    innerDerivCLM M (↑u⁻¹) = -(↑u⁻¹ * innerDerivCLM M (↑u) * ↑u⁻¹) := by
  have h1 : innerDerivCLM M ((u : E →L[ℂ] E) * ↑u⁻¹) = 0 := by
    rw [Units.mul_inv, innerDerivCLM_one]
  rw [innerDerivCLM_mul] at h1
  have hleft := congrArg ((↑u⁻¹ : E →L[ℂ] E) * ·) h1
  simp only [mul_add, mul_zero, ← mul_assoc, Units.inv_mul, one_mul] at hleft
  exact eq_neg_of_add_eq_zero_right hleft

end InnerDerivDiag

namespace Group

open _root_.Group (wordLength wordLength_inv wordLength_mul_le)

section TruncWordLengthDeriv

variable {G : Type*} [Group G]

/-- Bounded diagonal multiplication operator $(M_{S, R} \xi)(g) = \min(|g|_S, R) \xi(g)$ on
$\ell^2(G, \mathbb{C})$, approximating the unbounded word-length operator $M_S$. -/
noncomputable def truncWordLengthCLM (S : Set G) (R : ℕ) :
    lp (fun _ : G ↦ ℂ) 2 →L[ℂ] lp (fun _ : G ↦ ℂ) 2 :=
  LinearMap.mkContinuous
    { toFun := fun ξ ↦ ⟨fun g ↦ ((min (wordLength S g) R : ℕ) : ℂ) * ξ g,
        memℓp_two_of_norm_le_lp ((R : ℂ) • ξ) fun g ↦ by
          rw [FunLike.coe_smul, Pi.smul_apply, smul_eq_mul, norm_mul, norm_mul,
            Complex.norm_natCast, Complex.norm_natCast]
          exact mul_le_mul_of_nonneg_right (by exact_mod_cast min_le_right _ R) (norm_nonneg _)⟩
      map_add' := fun ξ η ↦ by
        ext g
        change ((min (wordLength S g) R : ℕ) : ℂ) * (ξ g + η g) =
          ((min (wordLength S g) R : ℕ) : ℂ) * ξ g +
            ((min (wordLength S g) R : ℕ) : ℂ) * η g
        ring
      map_smul' := fun c ξ ↦ by
        ext g
        change ((min (wordLength S g) R : ℕ) : ℂ) * (c * ξ g) =
          c * (((min (wordLength S g) R : ℕ) : ℂ) * ξ g)
        ring }
    (R : ℝ) fun ξ ↦ lp2_norm_le_of_forall_sum_sq
      (mul_nonneg (Nat.cast_nonneg R) (norm_nonneg ξ)) fun t ↦ by
        calc ∑ g ∈ t, ‖(((min (wordLength S g) R : ℕ) : ℂ) * ξ g)‖ ^ 2
            ≤ ∑ g ∈ t, ((R : ℝ) * ‖ξ g‖) ^ 2 := Finset.sum_le_sum fun g _ ↦ by
                rw [norm_mul, Complex.norm_natCast]
                exact pow_le_pow_left₀ (by positivity)
                  (mul_le_mul_of_nonneg_right (by exact_mod_cast min_le_right _ R)
                    (norm_nonneg _)) 2
          _ = (R : ℝ) ^ 2 * ∑ g ∈ t, ‖ξ g‖ ^ 2 := by
                rw [Finset.mul_sum]; exact Finset.sum_congr rfl fun _ _ ↦ mul_pow _ _ 2
          _ ≤ (R : ℝ) ^ 2 * ‖ξ‖ ^ 2 := mul_le_mul_of_nonneg_left
                (by simpa [ENNReal.toReal_ofNat, Real.rpow_two] using
                  lp.sum_rpow_le_norm_rpow (p := (2 : ℝ≥0∞)) (by norm_num) ξ t) (sq_nonneg _)
          _ = ((R : ℝ) * ‖ξ‖) ^ 2 := (mul_pow _ _ 2).symm

/-- Definitional evaluation of `PaperLib.Group.truncWordLengthCLM`. -/
theorem truncWordLengthCLM_def (S : Set G) (R : ℕ) (ξ : lp (fun _ : G ↦ ℂ) 2) (g : G) :
    truncWordLengthCLM S R ξ g = ((min (wordLength S g) R : ℕ) : ℂ) * ξ g := by
  rw [truncWordLengthCLM]; rfl

@[simp, grind =]
theorem truncWordLengthCLM_apply (S : Set G) (R : ℕ) (ξ : lp (fun _ : G ↦ ℂ) 2) (g : G) :
    truncWordLengthCLM S R ξ g = ((min (wordLength S g) R : ℕ) : ℂ) * ξ g :=
  truncWordLengthCLM_def S R ξ g

/-- At the identity basis vector $\delta_1$, `truncWordLengthCLM S R` vanishes. -/
@[simp, grind =]
theorem truncWordLengthCLM_ell2Basis_one (S : Set G) (R : ℕ) :
    truncWordLengthCLM S R (PaperLib.ell2Basis G 1) = 0 := by
  ext g
  rw [truncWordLengthCLM_apply, FunLike.coe_zero, Pi.zero_apply]
  by_cases hg : g = 1
  · subst hg; simp
  · rw [PaperLib.ell2Basis_apply_of_ne hg, mul_zero]

/-- Continuous inner derivation $D_{S, R}(T) = [M_{S, R}, T] = M_{S, R} T - T M_{S, R}$ on
$\mathcal{B}(\ell^2(G, \mathbb{C}))$. -/
noncomputable def truncWordLengthDeriv (S : Set G) (R : ℕ) :
    (lp (fun _ : G ↦ ℂ) 2 →L[ℂ] lp (fun _ : G ↦ ℂ) 2) →L[ℂ]
      (lp (fun _ : G ↦ ℂ) 2 →L[ℂ] lp (fun _ : G ↦ ℂ) 2) :=
  innerDerivCLM (truncWordLengthCLM S R)

/-- Definitional unfolding of `PaperLib.Group.truncWordLengthDeriv`. -/
theorem truncWordLengthDeriv_def (S : Set G) (R : ℕ)
    (T : lp (fun _ : G ↦ ℂ) 2 →L[ℂ] lp (fun _ : G ↦ ℂ) 2) :
    truncWordLengthDeriv S R T =
      truncWordLengthCLM S R * T - T * truncWordLengthCLM S R := by
  rw [truncWordLengthDeriv, innerDerivCLM_apply]

@[simp, grind =]
theorem truncWordLengthDeriv_apply (S : Set G) (R : ℕ)
    (T : lp (fun _ : G ↦ ℂ) 2 →L[ℂ] lp (fun _ : G ↦ ℂ) 2) :
    truncWordLengthDeriv S R T =
      truncWordLengthCLM S R * T - T * truncWordLengthCLM S R :=
  truncWordLengthDeriv_def S R T

private lemma truncWordLengthDeriv_mul (S : Set G) (R : ℕ)
    (A B : lp (fun _ : G ↦ ℂ) 2 →L[ℂ] lp (fun _ : G ↦ ℂ) 2) :
    truncWordLengthDeriv S R (A * B) =
      truncWordLengthDeriv S R A * B + A * truncWordLengthDeriv S R B :=
  innerDerivCLM_mul (truncWordLengthCLM S R) A B

private lemma truncWordLengthDeriv_one (S : Set G) (R : ℕ) :
    truncWordLengthDeriv S R 1 = 0 :=
  innerDerivCLM_one (truncWordLengthCLM S R)

private lemma truncWordLengthDeriv_units_inv (S : Set G) (R : ℕ)
    (u : (lp (fun _ : G ↦ ℂ) 2 →L[ℂ] lp (fun _ : G ↦ ℂ) 2)ˣ) :
    truncWordLengthDeriv S R (↑u⁻¹) = -(↑u⁻¹ * truncWordLengthDeriv S R (↑u) * ↑u⁻¹) :=
  innerDerivCLM_units_inv (truncWordLengthCLM S R) u

/-- Iterated action of `truncWordLengthDeriv S R` on $\delta_1$ multiplies each coordinate $g$ by
$\min(|g|_S, R)^k$. -/
theorem truncWordLengthDeriv_iterate_ell2Basis_one (S : Set G) (R k : ℕ)
    (T : lp (fun _ : G ↦ ℂ) 2 →L[ℂ] lp (fun _ : G ↦ ℂ) 2) (g : G) :
    (((truncWordLengthDeriv S R)^[k] T) (PaperLib.ell2Basis G 1)) g =
      ((min (wordLength S g) R : ℕ) : ℂ) ^ k * (T (PaperLib.ell2Basis G 1) g) := by
  induction k generalizing T with
  | zero => simp
  | succ k ih =>
    rw [Function.iterate_succ_apply']
    change (truncWordLengthCLM S R
      (((truncWordLengthDeriv S R)^[k] T) (PaperLib.ell2Basis G 1)) -
      ((truncWordLengthDeriv S R)^[k] T)
        (truncWordLengthCLM S R (PaperLib.ell2Basis G 1))) g = _
    rw [truncWordLengthCLM_ell2Basis_one, map_zero, sub_zero, truncWordLengthCLM_apply, ih T,
      pow_succ', mul_assoc]

end TruncWordLengthDeriv

section RapidDecaySpectralInvariance

variable {G : Type*} [Group G]

private lemma truncWordLengthDeriv_iterate_leftRegular_apply (S : Set G) (R m : ℕ) (g : G)
    (ξ : lp (fun _ : G ↦ ℂ) 2) (h : G) :
    (((truncWordLengthDeriv S R)^[m] (PaperLib.leftRegular G g).val) ξ) h =
      ((((min (wordLength S h) R : ℕ) : ℝ) -
        ((min (wordLength S (g⁻¹ * h)) R : ℕ) : ℝ) : ℝ) : ℂ) ^ m * ξ (g⁻¹ * h) := by
  induction m generalizing ξ h with
  | zero => simp [PaperLib.coe_leftRegular]
  | succ m ih =>
    rw [Function.iterate_succ_apply']
    change (truncWordLengthCLM S R
      (((truncWordLengthDeriv S R)^[m] (PaperLib.leftRegular G g).val) ξ) -
      ((truncWordLengthDeriv S R)^[m] (PaperLib.leftRegular G g).val)
        (truncWordLengthCLM S R ξ)) h = _
    rw [FunLike.coe_sub, Pi.sub_apply, truncWordLengthCLM_apply, ih ξ h,
      ih (truncWordLengthCLM S R ξ) h, truncWordLengthCLM_apply]
    have hab : ((((min (wordLength S h) R : ℕ) : ℝ) -
        ((min (wordLength S (g⁻¹ * h)) R : ℕ) : ℝ) : ℝ) : ℂ) =
        ((min (wordLength S h) R : ℕ) : ℂ) -
          ((min (wordLength S (g⁻¹ * h)) R : ℕ) : ℂ) := by
      rw [Complex.ofReal_sub, Complex.ofReal_natCast, Complex.ofReal_natCast]
    rw [hab]; ring

private lemma abs_min_wordLength_sub_inv_mul_le {S : Set G} (hS : Subgroup.closure S = ⊤)
    (R : ℕ) (g h : G) :
    |((min (wordLength S h) R : ℕ) : ℝ) -
      ((min (wordLength S (g⁻¹ * h)) R : ℕ) : ℝ)| ≤ wordLength S g := by
  have h1 : wordLength S h ≤ wordLength S g + wordLength S (g⁻¹ * h) := by
    simpa only [mul_inv_cancel_left] using wordLength_mul_le hS g (g⁻¹ * h)
  have h2 : wordLength S (g⁻¹ * h) ≤ wordLength S g + wordLength S h := by
    simpa only [wordLength_inv] using wordLength_mul_le hS g⁻¹ h
  have hm1 : min (wordLength S h) R ≤
      min (wordLength S (g⁻¹ * h)) R + wordLength S g := by omega
  have hm2 : min (wordLength S (g⁻¹ * h)) R ≤
      min (wordLength S h) R + wordLength S g := by omega
  have hr1 : ((min (wordLength S h) R : ℕ) : ℝ) ≤
      ((min (wordLength S (g⁻¹ * h)) R : ℕ) : ℝ) + (wordLength S g : ℝ) := by
    exact_mod_cast hm1
  have hr2 : ((min (wordLength S (g⁻¹ * h)) R : ℕ) : ℝ) ≤
      ((min (wordLength S h) R : ℕ) : ℝ) + (wordLength S g : ℝ) := by
    exact_mod_cast hm2
  rw [abs_sub_le_iff]; constructor <;> linarith

private noncomputable def iterateCLM {E : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E]
    (L : E →L[ℂ] E) : ℕ → (E →L[ℂ] E)
  | 0 => ContinuousLinearMap.id ℂ E
  | k + 1 => L.comp (iterateCLM L k)

private lemma iterateCLM_apply {E : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E]
    (L : E →L[ℂ] E) (k : ℕ) (v : E) : iterateCLM L k v = (L^[k]) v := by
  induction k with
  | zero => rfl
  | succ k ih => rw [iterateCLM, ContinuousLinearMap.comp_apply, ih, Function.iterate_succ_apply']

/-- Uniform bound on iterated truncated word-length derivations on $H^{s_0 + k}(G, S)$:
$\|D_{S, R}^k(x)\|_{\mathcal{B}(\ell^2(G))} \le C \|x\|_{2, s_0 + k, S}$ independently of $R$. -/
theorem norm_truncWordLengthDeriv_iterate_le_of_memSobolevRD {S : Set G}
    (hS : Subgroup.closure S = ⊤) {C s₀ : ℝ}
    (hRD : IsRapidDecayConstantPair S C s₀) (k R : ℕ) {x : PaperLib.ReducedGroupCStar G}
    (hx : ReducedGroupCStar.MemSobolevRD S (s₀ + (k : ℝ)) x) :
    ‖((truncWordLengthDeriv S R)^[k]) x.val‖ ≤
      C * ReducedGroupCStar.sobolevRDNorm S (s₀ + (k : ℝ)) x := by
  obtain ⟨hC_pos, _, _⟩ := isRapidDecayConstantPair_iff.mp hRD
  let cPos : G → ℂ := fun g ↦
    (((‖ReducedGroupCStar.toEll2 x g‖ * (wordLength S g : ℝ) ^ k) : ℝ) : ℂ)
  have hcPos_le : ∀ g : G,
      ‖cPos g‖ ^ 2 * (1 + (wordLength S g : ℝ)) ^ (2 * s₀) ≤
        ‖ReducedGroupCStar.toEll2 x g‖ ^ 2 *
          (1 + (wordLength S g : ℝ)) ^ (2 * (s₀ + (k : ℝ))) := fun g ↦ by
    have hnorm_c : ‖cPos g‖ ^ 2 =
        ‖ReducedGroupCStar.toEll2 x g‖ ^ 2 * (wordLength S g : ℝ) ^ (2 * k) := by
      dsimp only [cPos]
      rw [Complex.norm_real, Real.norm_of_nonneg (by positivity), mul_pow, ← pow_mul, mul_comm k 2]
    rw [hnorm_c, mul_assoc]
    refine mul_le_mul_of_nonneg_left ?_ (sq_nonneg _)
    calc (wordLength S g : ℝ) ^ (2 * k) * (1 + (wordLength S g : ℝ)) ^ (2 * s₀)
        ≤ (1 + (wordLength S g : ℝ)) ^ (2 * k) *
            (1 + (wordLength S g : ℝ)) ^ (2 * s₀) :=
          mul_le_mul_of_nonneg_right
            (pow_le_pow_left₀ (by positivity) (by linarith) (2 * k))
            (Real.rpow_nonneg (by positivity) _)
      _ = (1 + (wordLength S g : ℝ)) ^ (2 * (s₀ + (k : ℝ))) := by
          rw [← Real.rpow_natCast _ (2 * k), ← Real.rpow_add (by positivity)]
          congr 1; push_cast; ring
  have hcPos : Summable fun g : G ↦
      ‖cPos g‖ ^ 2 * (1 + (wordLength S g : ℝ)) ^ (2 * s₀) :=
    Summable.of_nonneg_of_le (fun _ ↦ by positivity) hcPos_le
      (ReducedGroupCStar.memSobolevRD_iff.mp hx)
  obtain ⟨Xpos, _, hXpos_coeff, hXpos_norm⟩ :=
    ReducedGroupCStar.exists_reducedGroupCStar_of_summable_sobolev hRD hcPos
  have hXpos_le : ‖Xpos‖ ≤ C * ReducedGroupCStar.sobolevRDNorm S (s₀ + (k : ℝ)) x := by
    refine hXpos_norm.trans (mul_le_mul_of_nonneg_left ?_ hC_pos.le)
    rw [ReducedGroupCStar.sobolevRDNorm_def]
    exact Real.sqrt_le_sqrt (hcPos.tsum_le_tsum hcPos_le
      (ReducedGroupCStar.memSobolevRD_iff.mp hx))
  have hx_s₀ : ReducedGroupCStar.MemSobolevRD S s₀ x :=
    hx.mono (by linarith [Nat.cast_nonneg (α := ℝ) k])
  have hhas_x := ReducedGroupCStar.hasSum_leftRegular_of_memSobolevRD hRD hx_s₀
  let L_iter : PaperLib.ReducedGroupCStar G →L[ℂ]
      (lp (fun _ : G ↦ ℂ) 2 →L[ℂ] lp (fun _ : G ↦ ℂ) 2) :=
    (iterateCLM (truncWordLengthDeriv S R) k).comp
      (PaperLib.reducedGroupCStarSubalgebra G).toSubmodule.subtypeL
  have hhas_D : HasSum (fun g : G ↦ ReducedGroupCStar.toEll2 x g •
      ((truncWordLengthDeriv S R)^[k] (PaperLib.leftRegular G g).val))
      (((truncWordLengthDeriv S R)^[k]) x.val) := by
    have hmap := hhas_x.map L_iter L_iter.continuous
    have hLx : L_iter x = ((truncWordLengthDeriv S R)^[k]) x.val := iterateCLM_apply _ k x.val
    rw [hLx] at hmap
    exact hmap.congr_fun fun g ↦ by
      rw [Function.comp_apply, map_smul]; congr 1
      exact (iterateCLM_apply _ k _).symm
  refine ContinuousLinearMap.opNorm_le_bound _
    (mul_nonneg hC_pos.le (ReducedGroupCStar.sobolevRDNorm_nonneg _ _ _)) fun ξ ↦ ?_
  let ξabs : lp (fun _ : G ↦ ℂ) 2 :=
    ⟨fun h ↦ (‖ξ h‖ : ℂ), memℓp_two_of_norm_le_lp ξ fun h ↦ by simp⟩
  have hξabs_norm : ‖ξabs‖ ≤ ‖ξ‖ := lp.norm_mono (by norm_num) fun h ↦ by simp [ξabs]
  have hpt_le : ∀ h : G, ‖(((truncWordLengthDeriv S R)^[k]) x.val) ξ h‖ ≤
      ‖Xpos.val ξabs h‖ := fun h ↦ by
    let evalH : (lp (fun _ : G ↦ ℂ) 2 →L[ℂ] lp (fun _ : G ↦ ℂ) 2) →L[ℂ] ℂ :=
      (innerSL ℂ (PaperLib.ell2Basis G h)).comp (ContinuousLinearMap.apply ℂ _ ξ)
    have heval : ∀ T : lp (fun _ : G ↦ ℂ) 2 →L[ℂ] lp (fun _ : G ↦ ℂ) 2,
        evalH T = T ξ h := fun T ↦ by
      change ⟪PaperLib.ell2Basis G h, T ξ⟫_ℂ = T ξ h; rw [PaperLib.inner_ell2Basis_left]
    have hhas_h := hhas_D.map evalH evalH.continuous
    rw [heval] at hhas_h
    have : Fact (1 ≤ (2 : ℝ≥0∞)) := ⟨by norm_num⟩
    have hsum_maj : Summable fun g : G ↦
        ‖ReducedGroupCStar.toEll2 x g‖ * (wordLength S g : ℝ) ^ k * ‖ξ (g⁻¹ * h)‖ := by
      have hinner := lp.summable_inner (𝕜 := ℂ) ((star Xpos).val (PaperLib.ell2Basis G h)) ξabs
      let e : G ≃ G := (Equiv.inv G).trans (Equiv.mulRight h)
      refine (e.summable_iff.mpr hinner.norm).congr fun g ↦ ?_
      have heg : e g = g⁻¹ * h := rfl
      have hgrp : (e g * h⁻¹)⁻¹ = g := by
        rw [heg, mul_assoc, mul_inv_cancel, mul_one, inv_inv]
      change ‖⟪((star Xpos).val (PaperLib.ell2Basis G h)) (e g), ξabs (e g)⟫_ℂ‖ = _
      have hst : ((star Xpos).val (PaperLib.ell2Basis G h)) (e g) = cPos g := by
        rw [ReducedGroupCStar.apply_ell2Basis_eq_rightRegular_toEll2 (star Xpos) h,
          PaperLib.rightRegularCLM_apply, ReducedGroupCStar.toEll2_star, hgrp, hXpos_coeff g]
        dsimp only [cPos]; rw [Complex.star_def, Complex.conj_ofReal]
      have hξabs_eg : ξabs (e g) = (‖ξ (g⁻¹ * h)‖ : ℂ) := rfl
      rw [hst, hξabs_eg, RCLike.inner_apply, norm_mul, RCLike.norm_conj]
      dsimp only [cPos]
      rw [Complex.norm_real, Complex.norm_real,
        Real.norm_of_nonneg (norm_nonneg _), Real.norm_of_nonneg (by positivity), mul_comm]
    have hterm_le : ∀ g : G, ‖(evalH ∘ fun g : G ↦ ReducedGroupCStar.toEll2 x g •
        ((truncWordLengthDeriv S R)^[k] (PaperLib.leftRegular G g).val)) g‖ ≤
        ‖ReducedGroupCStar.toEll2 x g‖ * (wordLength S g : ℝ) ^ k * ‖ξ (g⁻¹ * h)‖ := fun g ↦ by
      rw [Function.comp_apply, heval, _root_.smul_apply, FunLike.coe_smul, Pi.smul_apply,
        smul_eq_mul, truncWordLengthDeriv_iterate_leftRegular_apply, norm_mul, norm_mul, norm_pow,
        Complex.norm_real, Real.norm_eq_abs, ← mul_assoc]
      exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left
        (pow_le_pow_left₀ (abs_nonneg _) (abs_min_wordLength_sub_inv_mul_le hS R g h) k)
        (norm_nonneg _)) (norm_nonneg _)
    have hsum_lhs : Summable (evalH ∘ fun g : G ↦ ReducedGroupCStar.toEll2 x g •
        ((truncWordLengthDeriv S R)^[k] (PaperLib.leftRegular G g).val)) := hhas_h.summable
    have hXpos_val : Xpos.val ξabs h = (((∑' g : G, ‖ReducedGroupCStar.toEll2 x g‖ *
        (wordLength S g : ℝ) ^ k * ‖ξ (g⁻¹ * h)‖) : ℝ) : ℂ) := by
      rw [ReducedGroupCStar.apply_eq_tsum_toEll2]
      have ht : ∀ g : G, ReducedGroupCStar.toEll2 Xpos g * ξabs (g⁻¹ * h) =
          (((‖ReducedGroupCStar.toEll2 x g‖ * (wordLength S g : ℝ) ^ k *
            ‖ξ (g⁻¹ * h)‖) : ℝ) : ℂ) :=
        fun g ↦ by rw [hXpos_coeff g]; dsimp only [cPos, ξabs]; push_cast; rfl
      simp_rw [ht, Complex.ofReal_tsum]
    rw [← hhas_h.tsum_eq, hXpos_val, Complex.norm_real,
      Real.norm_of_nonneg (tsum_nonneg fun _ ↦ by positivity)]
    exact (norm_tsum_le_tsum_norm hsum_lhs.norm).trans
      (hsum_lhs.norm.tsum_le_tsum hterm_le hsum_maj)
  calc ‖(((truncWordLengthDeriv S R)^[k]) x.val) ξ‖
      ≤ ‖Xpos.val ξabs‖ := lp.norm_mono (by norm_num) hpt_le
    _ ≤ ‖Xpos‖ * ‖ξabs‖ := Xpos.val.le_opNorm ξabs
    _ ≤ (C * ReducedGroupCStar.sobolevRDNorm S (s₀ + (k : ℝ)) x) * ‖ξ‖ :=
        mul_le_mul hXpos_le hξabs_norm (norm_nonneg _)
          (mul_nonneg hC_pos.le (ReducedGroupCStar.sobolevRDNorm_nonneg _ _ _))

/-- Converse Sobolev estimate from uniform bounds on iterated truncated word-length derivations:
if $\sup_R \|D_{S, R}^k(x)\| \le M_k$ and $\|x\| \le M_0$, then $x \in H^k(G, S)$. -/
theorem memSobolevRD_of_forall_norm_truncWordLengthDeriv_iterate_le (S : Set G) (k : ℕ)
    {M₀ Mₖ : ℝ} {x : PaperLib.ReducedGroupCStar G} (hx₀ : ‖x‖ ≤ M₀)
    (hxk : ∀ R : ℕ, ‖((truncWordLengthDeriv S R)^[k]) x.val‖ ≤ Mₖ) :
    ReducedGroupCStar.MemSobolevRD S (k : ℝ) x := by
  rw [ReducedGroupCStar.memSobolevRD_iff]
  refine summable_of_sum_le (c := 2 ^ (2 * k) * (M₀ ^ 2 + Mₖ ^ 2))
    (fun _ ↦ by positivity) fun t ↦ ?_
  let R : ℕ := t.sup (wordLength S)
  have hsum_zero : ∑ g ∈ t, ‖ReducedGroupCStar.toEll2 x g‖ ^ 2 ≤ M₀ ^ 2 := by
    calc ∑ g ∈ t, ‖ReducedGroupCStar.toEll2 x g‖ ^ 2
        ≤ ‖ReducedGroupCStar.toEll2 x‖ ^ 2 := by
          simpa [ENNReal.toReal_ofNat, Real.rpow_two] using
            lp.sum_rpow_le_norm_rpow (p := (2 : ℝ≥0∞)) (by norm_num)
              (ReducedGroupCStar.toEll2 x) t
      _ ≤ ‖x‖ ^ 2 := pow_le_pow_left₀ (norm_nonneg _) (ReducedGroupCStar.norm_toEll2_le x) 2
      _ ≤ M₀ ^ 2 := pow_le_pow_left₀ (norm_nonneg _) hx₀ 2
  have hsum_k : ∑ g ∈ t,
      ‖ReducedGroupCStar.toEll2 x g‖ ^ 2 * (wordLength S g : ℝ) ^ (2 * k) ≤ Mₖ ^ 2 := by
    set η := (((truncWordLengthDeriv S R)^[k]) x.val) (PaperLib.ell2Basis G 1)
    have hη_norm : ‖η‖ ≤ Mₖ := by
      calc ‖η‖ ≤ ‖((truncWordLengthDeriv S R)^[k]) x.val‖ * ‖PaperLib.ell2Basis G 1‖ :=
            (((truncWordLengthDeriv S R)^[k]) x.val).le_opNorm _
        _ = ‖((truncWordLengthDeriv S R)^[k]) x.val‖ := by rw [PaperLib.norm_ell2Basis, mul_one]
        _ ≤ Mₖ := hxk R
    have hterm_eq : ∀ g ∈ t,
        ‖ReducedGroupCStar.toEll2 x g‖ ^ 2 * (wordLength S g : ℝ) ^ (2 * k) =
          ‖η g‖ ^ 2 := fun g hg ↦ by
      have hmin : min (wordLength S g) R = wordLength S g :=
        min_eq_left (Finset.le_sup (f := wordLength S) hg)
      have hηg : η g =
          ((min (wordLength S g) R : ℕ) : ℂ) ^ k * ReducedGroupCStar.toEll2 x g := by
        simpa only [ReducedGroupCStar.toEll2_def] using
          truncWordLengthDeriv_iterate_ell2Basis_one S R k x.val g
      rw [hηg, hmin, norm_mul, norm_pow, Complex.norm_natCast, mul_pow, ← pow_mul,
        mul_comm k 2, mul_comm]
    calc ∑ g ∈ t, ‖ReducedGroupCStar.toEll2 x g‖ ^ 2 * (wordLength S g : ℝ) ^ (2 * k)
        = ∑ g ∈ t, ‖η g‖ ^ 2 := Finset.sum_congr rfl hterm_eq
      _ ≤ ‖η‖ ^ 2 := by
          simpa [ENNReal.toReal_ofNat, Real.rpow_two] using
            lp.sum_rpow_le_norm_rpow (p := (2 : ℝ≥0∞)) (by norm_num) η t
      _ ≤ Mₖ ^ 2 := pow_le_pow_left₀ (norm_nonneg _) hη_norm 2
  calc ∑ g ∈ t, ‖ReducedGroupCStar.toEll2 x g‖ ^ 2 * (1 + (wordLength S g : ℝ)) ^ (2 * (k : ℝ))
      ≤ ∑ g ∈ t, 2 ^ (2 * k) *
          (‖ReducedGroupCStar.toEll2 x g‖ ^ 2 +
            ‖ReducedGroupCStar.toEll2 x g‖ ^ 2 * (wordLength S g : ℝ) ^ (2 * k)) := by
        refine Finset.sum_le_sum fun g _ ↦ ?_
        have hrpow : (1 + (wordLength S g : ℝ)) ^ (2 * (k : ℝ)) =
            (1 + (wordLength S g : ℝ)) ^ (2 * k) := by
          rw [show (2 * (k : ℝ)) = ((2 * k : ℕ) : ℝ) by push_cast; ring, Real.rpow_natCast]
        have hpow_le : (1 + (wordLength S g : ℝ)) ^ (2 * k) ≤
            2 ^ (2 * k) * (1 + (wordLength S g : ℝ) ^ (2 * k)) := by
          have hm : 1 + (wordLength S g : ℝ) ≤
              2 * max 1 (wordLength S g : ℝ) := by
            linarith [le_max_left (1 : ℝ) (wordLength S g : ℝ),
              le_max_right (1 : ℝ) (wordLength S g : ℝ)]
          calc (1 + (wordLength S g : ℝ)) ^ (2 * k)
              ≤ (2 * max 1 (wordLength S g : ℝ)) ^ (2 * k) :=
                pow_le_pow_left₀ (by positivity) hm (2 * k)
            _ = 2 ^ (2 * k) * (max 1 (wordLength S g : ℝ)) ^ (2 * k) := mul_pow _ _ _
            _ ≤ 2 ^ (2 * k) * (1 + (wordLength S g : ℝ) ^ (2 * k)) := by
                refine mul_le_mul_of_nonneg_left ?_ (by positivity)
                rcases max_cases (1 : ℝ) (wordLength S g : ℝ) with ⟨h1, _⟩ | ⟨h1, _⟩
                · rw [h1, one_pow]; linarith [pow_nonneg (Nat.cast_nonneg (α := ℝ)
                    (wordLength S g)) (2 * k)]
                · rw [h1]; linarith
        rw [hrpow]
        calc ‖ReducedGroupCStar.toEll2 x g‖ ^ 2 * (1 + (wordLength S g : ℝ)) ^ (2 * k)
            ≤ ‖ReducedGroupCStar.toEll2 x g‖ ^ 2 *
                (2 ^ (2 * k) * (1 + (wordLength S g : ℝ) ^ (2 * k))) :=
              mul_le_mul_of_nonneg_left hpow_le (sq_nonneg _)
          _ = 2 ^ (2 * k) * (‖ReducedGroupCStar.toEll2 x g‖ ^ 2 +
                ‖ReducedGroupCStar.toEll2 x g‖ ^ 2 * (wordLength S g : ℝ) ^ (2 * k)) := by ring
    _ = 2 ^ (2 * k) * ((∑ g ∈ t, ‖ReducedGroupCStar.toEll2 x g‖ ^ 2) +
          ∑ g ∈ t, ‖ReducedGroupCStar.toEll2 x g‖ ^ 2 * (wordLength S g : ℝ) ^ (2 * k)) := by
        rw [← Finset.mul_sum, Finset.sum_add_distrib]
    _ ≤ 2 ^ (2 * k) * (M₀ ^ 2 + Mₖ ^ 2) :=
        mul_le_mul_of_nonneg_left (add_le_add hsum_zero hsum_k) (by positivity)

end RapidDecaySpectralInvariance

end Group

namespace ReducedGroupCStar

section SpectralInvarianceConnes

variable {G : Type*} [Group G]

/-- **Connes–Jolissaint Derivation Characterization of $H^\infty(G, S)$**: under
$\langle S \rangle = G$ and `PaperLib.Group.HasRapidDecayFor S`, an element $x \in C^*_r(G)$
belongs to `MemRapidDecay S` if and only if for every $k \in \mathbb{N}$ the iterated commutators
$D_{S, R}^k(x)$ are bounded in $\mathcal{B}(\ell^2(G))$ uniformly in the cutoff $R \in \mathbb{N}$.
-/
theorem memRapidDecay_iff_forall_exists_norm_iterate_le {S : Set G}
    (hS : Subgroup.closure S = ⊤) (hRD : Group.HasRapidDecayFor S)
    {x : PaperLib.ReducedGroupCStar G} :
    MemRapidDecay S x ↔ ∀ k : ℕ, ∃ M ≥ 0, ∀ R : ℕ,
      ‖((Group.truncWordLengthDeriv S R)^[k]) x.val‖ ≤ M := by
  obtain ⟨C, s₀, hC_pair⟩ := Group.hasRapidDecayFor_iff.mp hRD
  obtain ⟨hC_pos, _, _⟩ := Group.isRapidDecayConstantPair_iff.mp hC_pair
  constructor
  · intro hx k
    refine ⟨C * sobolevRDNorm S (s₀ + (k : ℝ)) x,
      mul_nonneg hC_pos.le (sobolevRDNorm_nonneg _ _ _), fun R ↦ ?_⟩
    exact Group.norm_truncWordLengthDeriv_iterate_le_of_memSobolevRD hS hC_pair k R
      (hx.memSobolevRD (s₀ + (k : ℝ)))
  · intro hbound
    rw [memRapidDecay_iff]
    intro k
    obtain ⟨Mₖ, _, hk⟩ := hbound k
    exact Group.memSobolevRD_of_forall_norm_truncWordLengthDeriv_iterate_le S k le_rfl hk

private lemma exists_norm_iterate_mul_le_uniform {ι : Type*} (S : Set G) (n : ℕ)
    {A B : ι → ℕ → lp (fun _ : G ↦ ℂ) 2 →L[ℂ] lp (fun _ : G ↦ ℂ) 2}
    (hA : ∀ j ≤ n, ∃ M ≥ 0, ∀ i R, ‖((Group.truncWordLengthDeriv S R)^[j]) (A i R)‖ ≤ M)
    (hB : ∀ j ≤ n, ∃ M ≥ 0, ∀ i R, ‖((Group.truncWordLengthDeriv S R)^[j]) (B i R)‖ ≤ M) :
    ∃ M ≥ 0, ∀ i R, ‖((Group.truncWordLengthDeriv S R)^[n]) (A i R * B i R)‖ ≤ M := by
  induction n generalizing A B with
  | zero =>
    obtain ⟨MA, hMA0, hMA⟩ := hA 0 le_rfl
    obtain ⟨MB, hMB0, hMB⟩ := hB 0 le_rfl
    exact ⟨MA * MB, mul_nonneg hMA0 hMB0, fun i R ↦
      (norm_mul_le _ _).trans (mul_le_mul (hMA i R) (hMB i R) (norm_nonneg _) hMA0)⟩
  | succ n ih =>
    have hDA : ∀ j ≤ n, ∃ M ≥ 0, ∀ i R,
        ‖((Group.truncWordLengthDeriv S R)^[j])
          (Group.truncWordLengthDeriv S R (A i R))‖ ≤ M := fun j hj ↦ by
      obtain ⟨M, hM0, hM⟩ := hA (j + 1) (Nat.add_le_add_right hj 1)
      exact ⟨M, hM0, fun i R ↦ by rw [← Function.iterate_succ_apply]; exact hM i R⟩
    have hDB : ∀ j ≤ n, ∃ M ≥ 0, ∀ i R,
        ‖((Group.truncWordLengthDeriv S R)^[j])
          (Group.truncWordLengthDeriv S R (B i R))‖ ≤ M := fun j hj ↦ by
      obtain ⟨M, hM0, hM⟩ := hB (j + 1) (Nat.add_le_add_right hj 1)
      exact ⟨M, hM0, fun i R ↦ by rw [← Function.iterate_succ_apply]; exact hM i R⟩
    obtain ⟨M₁, hM₁0, hM₁⟩ := ih hDA (fun j hj ↦ hB j (Nat.le_succ_of_le hj))
    obtain ⟨M₂, hM₂0, hM₂⟩ := ih (fun j hj ↦ hA j (Nat.le_succ_of_le hj)) hDB
    refine ⟨M₁ + M₂, add_nonneg hM₁0 hM₂0, fun i R ↦ ?_⟩
    rw [Function.iterate_succ_apply, Group.truncWordLengthDeriv_mul,
      ← Group.iterateCLM_apply, map_add, Group.iterateCLM_apply, Group.iterateCLM_apply]
    exact (norm_add_le _ _).trans (add_le_add (hM₁ i R) (hM₂ i R))

private lemma exists_norm_iterate_units_inv_le_uniform {ι : Type*} (S : Set G)
    (u : ι → (lp (fun _ : G ↦ ℂ) 2 →L[ℂ] lp (fun _ : G ↦ ℂ) 2)ˣ)
    (hu_inv0 : ∃ B ≥ 0, ∀ i,
      ‖(↑(u i)⁻¹ : lp (fun _ : G ↦ ℂ) 2 →L[ℂ] lp (fun _ : G ↦ ℂ) 2)‖ ≤ B)
    (hu_pos : ∀ k : ℕ, ∃ M ≥ 0, ∀ i R,
      ‖((Group.truncWordLengthDeriv S R)^[k + 1]) ((u i : _) : _)‖ ≤ M) :
    ∀ k : ℕ, ∃ M ≥ 0, ∀ i R, ‖((Group.truncWordLengthDeriv S R)^[k]) (↑(u i)⁻¹ : _)‖ ≤ M := by
  have hall : ∀ n : ℕ, ∀ j ≤ n, ∃ M ≥ 0, ∀ i R,
      ‖((Group.truncWordLengthDeriv S R)^[j]) (↑(u i)⁻¹ : _)‖ ≤ M := by
    intro n
    induction n with
    | zero =>
      intro j hj; obtain rfl : j = 0 := Nat.le_zero.mp hj
      obtain ⟨B, hB0, hB⟩ := hu_inv0
      exact ⟨B, hB0, fun i _ ↦ hB i⟩
    | succ n ih =>
      intro j hj
      rcases Nat.of_le_succ hj with hle | rfl
      · exact ih j hle
      · have hDu : ∀ m ≤ n, ∃ M ≥ 0, ∀ i R,
            ‖((Group.truncWordLengthDeriv S R)^[m])
              (Group.truncWordLengthDeriv S R (u i : _))‖ ≤ M :=
          fun m _ ↦ by
            obtain ⟨M, hM0, hM⟩ := hu_pos m
            exact ⟨M, hM0, fun i R ↦ by rw [← Function.iterate_succ_apply]; exact hM i R⟩
        have hstep1 : ∀ m ≤ n, ∃ M ≥ 0, ∀ i R,
            ‖((Group.truncWordLengthDeriv S R)^[m])
              ((↑(u i)⁻¹ : _) * Group.truncWordLengthDeriv S R (u i : _))‖ ≤ M :=
          fun m hm ↦ exists_norm_iterate_mul_le_uniform S m
            (fun r hr ↦ ih r (hr.trans hm)) (fun r hr ↦ hDu r (hr.trans hm))
        obtain ⟨M, hM0, hM⟩ := exists_norm_iterate_mul_le_uniform S n hstep1 ih
        refine ⟨M, hM0, fun i R ↦ ?_⟩
        rw [Function.iterate_succ_apply, Group.truncWordLengthDeriv_units_inv,
          ← Group.iterateCLM_apply, map_neg, Group.iterateCLM_apply, norm_neg]
        exact hM i R
  exact fun k ↦ hall k k le_rfl

/-- **Connes–Jolissaint Spectral Invariance Theorem**: under $\langle S \rangle = G$ and
`PaperLib.Group.HasRapidDecayFor S`, if $u \in (C^*_r(G))^\times$ has $u \in H^\infty(G, S)$, then
$u^{-1} \in H^\infty(G, S)$. -/
theorem MemRapidDecay.units_inv {S : Set G} (hS : Subgroup.closure S = ⊤)
    (hRD : Group.HasRapidDecayFor S) (u : (PaperLib.ReducedGroupCStar G)ˣ)
    (hu : MemRapidDecay S (u : _)) :
    MemRapidDecay S (↑u⁻¹ : PaperLib.ReducedGroupCStar G) := by
  let uB : (lp (fun _ : G ↦ ℂ) 2 →L[ℂ] lp (fun _ : G ↦ ℂ) 2)ˣ :=
    Units.map (PaperLib.reducedGroupCStarSubalgebra G).subtype.toMonoidHom u
  rw [memRapidDecay_iff_forall_exists_norm_iterate_le hS hRD] at hu ⊢
  intro k
  obtain ⟨M, hM0, hM⟩ := exists_norm_iterate_units_inv_le_uniform (ι := Unit) S (fun _ ↦ uB)
    ⟨‖(↑uB⁻¹ : lp (fun _ : G ↦ ℂ) 2 →L[ℂ] lp (fun _ : G ↦ ℂ) 2)‖, norm_nonneg _,
      fun _ ↦ le_rfl⟩
    (fun m ↦ by obtain ⟨Mm, hMm0, hMm⟩ := hu (m + 1); exact ⟨Mm, hMm0, fun _ R ↦ hMm R⟩) k
  exact ⟨M, hM0, fun R ↦ hM () R⟩

/-- Ring-inverse form of Connes–Jolissaint spectral invariance on $C^*_r(G)$: if $x \in H^\infty(G)$
is invertible in $C^*_r(G)$, then `Ring.inverse x` belongs to $H^\infty(G)$. -/
theorem MemRapidDecay.inv_of_isUnit {S : Set G} (hS : Subgroup.closure S = ⊤)
    (hRD : Group.HasRapidDecayFor S) {x : PaperLib.ReducedGroupCStar G} (hx : MemRapidDecay S x)
    (hunit : IsUnit x) : MemRapidDecay S (Ring.inverse x) := by
  obtain ⟨u, rfl⟩ := hunit
  rw [Ring.inverse_unit]
  exact hx.units_inv hS hRD u

private lemma spectrum_coe_reducedGroupCStar_eq (x : PaperLib.ReducedGroupCStar G) :
    spectrum ℂ (x.val : lp (fun _ : G ↦ ℂ) 2 →L[ℂ] lp (fun _ : G ↦ ℂ) 2) = spectrum ℂ x :=
  (StarSubalgebra.spectrum_eq (S := PaperLib.reducedGroupCStarSubalgebra G) (a := x)).symm

private lemma closedSubmodule_integral_mem {E : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E]
    (W : Submodule ℂ E) [IsClosed (W : Set E)] [CompleteSpace E]
    {a b : ℝ} {F : ℝ → E} (hab : ∀ t ∈ Set.Ioc a b, F t ∈ W) :
    (∫ t in Set.Ioc a b, F t) ∈ W := by
  classical
  have : CompleteSpace W := IsClosed.completeSpace_coe (s := (W : Set E))
  let p : ℝ → W := fun t ↦ if hp : F t ∈ W then ⟨F t, hp⟩ else 0
  have hp_ae : (fun t ↦ (W.subtypeₗᵢ : W → E) (p t)) =ᵐ[MeasureTheory.volume.restrict
      (Set.Ioc a b)] F := by
    filter_upwards [MeasureTheory.ae_restrict_of_forall_mem measurableSet_Ioc hab] with t ht
    have hpt : p t = ⟨F t, ht⟩ := dite_eq_left ht
    change (p t : E) = F t
    rw [hpt]
  rw [← MeasureTheory.integral_congr_ae hp_ae, W.subtypeₗᵢ.integral_comp_comm p]
  exact (∫ t in Set.Ioc a b, p t).property

private lemma holoCalc_coe_mem_reducedGroupCStarSubalgebra (U : Set ℂ) (φ : ℂ → ℂ)
    (x : PaperLib.ReducedGroupCStar G) :
    ContinuousLinearMap.holoCalc U φ x.val ∈ PaperLib.reducedGroupCStarSubalgebra G := by
  by_cases h : IsOpen U ∧ spectrum ℂ x.val ⊆ U
  · rw [ContinuousLinearMap.holoCalc_def, dite_eq_left h]
    set C := (ContinuousLinearMap.exists_isSpectralCycle_spectrum h.1 h.2).choose
    obtain ⟨hC, _, _⟩ := (ContinuousLinearMap.exists_isSpectralCycle_spectrum h.1 h.2).choose_spec
    rw [LinearPMap.rieszIntegral_def]
    refine (PaperLib.reducedGroupCStarSubalgebra G).smul_mem ?_ _
    rw [TauCeti.Contour.Cycle.integral_eq_sum_support]
    refine (PaperLib.reducedGroupCStarSubalgebra G).sum_mem fun γ hγ ↦ ?_
    rw [← Int.cast_smul_eq_zsmul ℂ]
    refine (PaperLib.reducedGroupCStarSubalgebra G).smul_mem ?_ _
    rw [intervalIntegral]
    have hmem_s : ∀ s ∈ TauCeti.Contour.Cycle.trace C,
        φ s • (x.val.toLinearMap.toPMap ⊤).resolvent s ∈
          PaperLib.reducedGroupCStarSubalgebra G := fun s hs ↦ by
      have hsR : s ∈ _root_.resolventSet ℂ x.val :=
        (x.val.mem_continuousResolventSet_toPMap_top_iff s).mp
          (TauCeti.Contour.Cycle.isIn_iff.mp hC.isIn_resolventSet hs)
      rw [x.val.resolvent_toPMap_top hsR]
      refine (PaperLib.reducedGroupCStarSubalgebra G).smul_mem ?_ (φ s)
      have hs_sub : IsUnit (algebraMap ℂ (PaperLib.ReducedGroupCStar G) s - x) := by
        rw [← StarSubalgebra.coe_isUnit (S := PaperLib.reducedGroupCStarSubalgebra G)]
        exact _root_.spectrum.mem_resolventSet_iff.mp hsR
      obtain ⟨v, hv⟩ := hs_sub
      have hv_coe : (algebraMap ℂ (lp (fun _ : G ↦ ℂ) 2 →L[ℂ] lp (fun _ : G ↦ ℂ) 2) s - x.val) *
          (↑v⁻¹ : PaperLib.ReducedGroupCStar G).val = 1 :=
        congrArg Subtype.val (hv ▸ v.mul_inv)
      have hres_eq : _root_.resolvent x.val s = (↑v⁻¹ : PaperLib.ReducedGroupCStar G).val := by
        rw [_root_.resolvent]
        have huB : IsUnit (algebraMap ℂ _ s - x.val) :=
          _root_.spectrum.mem_resolventSet_iff.mp hsR
        rw [← mul_one (Ring.inverse _), ← hv_coe, ← mul_assoc,
          Ring.inverse_mul_cancel _ huB, one_mul]
      rw [hres_eq]; exact (↑v⁻¹ : PaperLib.ReducedGroupCStar G).property
    have hcurve : ∀ t ∈ Set.uIcc γ.a γ.b,
        deriv γ t • (φ (γ t) • (x.val.toLinearMap.toPMap ⊤).resolvent (γ t)) ∈
          (PaperLib.reducedGroupCStarSubalgebra G).toSubmodule := fun t ht ↦
      (PaperLib.reducedGroupCStarSubalgebra G).smul_mem
        (hmem_s (γ t) (TauCeti.Contour.Cycle.mem_trace_iff.mpr ⟨γ, hγ, t, ht, rfl⟩)) (deriv γ t)
    have hI_cl : IsClosed ((PaperLib.reducedGroupCStarSubalgebra G).toSubmodule :
        Set (lp (fun _ : G ↦ ℂ) 2 →L[ℂ] lp (fun _ : G ↦ ℂ) 2)) :=
      PaperLib.instIsClosedReducedGroupCStarSubalgebra G
    exact (PaperLib.reducedGroupCStarSubalgebra G).sub_mem
      (@closedSubmodule_integral_mem _ _ _ (PaperLib.reducedGroupCStarSubalgebra G).toSubmodule
        hI_cl _ γ.a γ.b _ fun t ht ↦
        hcurve t (Set.Ioc_subset_Icc_self.trans Set.Icc_subset_uIcc ht))
      (@closedSubmodule_integral_mem _ _ _ (PaperLib.reducedGroupCStarSubalgebra G).toSubmodule
        hI_cl _ γ.b γ.a _ fun t ht ↦ hcurve t
        (Set.Ioc_subset_Icc_self.trans Set.Icc_subset_uIcc' ht))
  · rw [ContinuousLinearMap.holoCalc_def, dite_eq_right h]
    exact (PaperLib.reducedGroupCStarSubalgebra G).zero_mem

/-- The **Riesz–Dunford holomorphic functional calculus** on the reduced group $C^*$-algebra
$C^*_r(G)$, induced by restricting `ContinuousLinearMap.holoCalc` to the closed $*$-subalgebra
`PaperLib.reducedGroupCStarSubalgebra G`. -/
noncomputable def holoCalc (U : Set ℂ) (φ : ℂ → ℂ)
    (x : PaperLib.ReducedGroupCStar G) : PaperLib.ReducedGroupCStar G :=
  ⟨ContinuousLinearMap.holoCalc U φ x.val, holoCalc_coe_mem_reducedGroupCStarSubalgebra U φ x⟩

/-- Definitional coercion of `PaperLib.ReducedGroupCStar.holoCalc`. -/
theorem holoCalc_def (U : Set ℂ) (φ : ℂ → ℂ) (x : PaperLib.ReducedGroupCStar G) :
    (holoCalc U φ x : lp (fun _ : G ↦ ℂ) 2 →L[ℂ] lp (fun _ : G ↦ ℂ) 2) =
      ContinuousLinearMap.holoCalc U φ x.val := by rw [holoCalc]

@[simp, grind =]
theorem coe_holoCalc (U : Set ℂ) (φ : ℂ → ℂ) (x : PaperLib.ReducedGroupCStar G) :
    (holoCalc U φ x : lp (fun _ : G ↦ ℂ) 2 →L[ℂ] lp (fun _ : G ↦ ℂ) 2) =
      ContinuousLinearMap.holoCalc U φ x.val := holoCalc_def U φ x

/-- Multiplicativity of `PaperLib.ReducedGroupCStar.holoCalc`. -/
theorem holoCalc_mul {U : Set ℂ} {φ ψ : ℂ → ℂ} {x : PaperLib.ReducedGroupCStar G}
    (hU : IsOpen U) (hxU : spectrum ℂ x ⊆ U) (hφ : DifferentiableOn ℂ φ U)
    (hψ : DifferentiableOn ℂ ψ U) :
    holoCalc U (fun z ↦ φ z * ψ z) x = holoCalc U φ x * holoCalc U ψ x := by
  apply Subtype.ext
  change ContinuousLinearMap.holoCalc U (fun z ↦ φ z * ψ z) x.val =
    ContinuousLinearMap.holoCalc U φ x.val * ContinuousLinearMap.holoCalc U ψ x.val
  exact ContinuousLinearMap.holoCalc_mul hU (spectrum_coe_reducedGroupCStar_eq x ▸ hxU) hφ hψ

/-- Identity-function evaluation of `PaperLib.ReducedGroupCStar.holoCalc`. -/
theorem holoCalc_id {U : Set ℂ} {x : PaperLib.ReducedGroupCStar G}
    (hU : IsOpen U) (hxU : spectrum ℂ x ⊆ U) : holoCalc U id x = x :=
  Subtype.ext (ContinuousLinearMap.holoCalc_id hU (spectrum_coe_reducedGroupCStar_eq x ▸ hxU))

private lemma norm_rieszIntegral_apply_clm_le {E : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E]
    [CompleteSpace E] (L : (E →L[ℂ] E) →L[ℂ] (E →L[ℂ] E))
    {U : Set ℂ} {φ : ℂ → ℂ} {T : E →L[ℂ] E} {Γ : TauCeti.Contour.Cycle}
    (hU : IsOpen U) (hφ : DifferentiableOn ℂ φ U)
    (hΓ : (T.toLinearMap.toPMap ⊤).IsSpectralCycle (spectrum ℂ T) Γ)
    (hΓU : Γ.IsIn U) (hnull : Γ.IsNullHomologous U)
    {M : ℝ} (hM : ∀ z ∈ TauCeti.Contour.Cycle.trace Γ,
      ‖φ z • L ((T.toLinearMap.toPMap ⊤).resolvent z)‖ ≤ M) :
    ‖L (ContinuousLinearMap.holoCalc U φ T)‖ ≤
      (2 * Real.pi)⁻¹ * ((∑ γ ∈ FreeAddCommGroup.support Γ,
        |(FreeAddCommGroup.coeff γ Γ : ℝ)| * ∫ t in Set.uIoc γ.a γ.b, ‖deriv γ t‖) * M) := by
  have hcont_int : ContinuousOn (fun s ↦ φ s • (T.toLinearMap.toPMap ⊤).resolvent s)
      (TauCeti.Contour.Cycle.trace Γ) :=
    (hφ.continuousOn.mono (TauCeti.Contour.Cycle.isIn_iff.mp hΓU)).smul
      ((T.toLinearMap.toPMap ⊤).analyticOnNhd_resolvent.continuousOn.mono
        (TauCeti.Contour.Cycle.isIn_iff.mp hΓ.isIn_resolventSet))
  rw [ContinuousLinearMap.holoCalc_eq_rieszIntegral hU hφ hΓ hΓU hnull,
    LinearPMap.rieszIntegral_def, map_smul,
    ← TauCeti.Contour.Cycle.integral_comp_comm
      (fun γ hγ ↦ TauCeti.Contour.Cycle.intervalIntegrable_of_mem_support hcont_int hγ) L,
    norm_smul, norm_inv, Complex.norm_mul, Complex.norm_mul, Complex.norm_ofNat,
    Complex.norm_real, Real.norm_of_nonneg Real.pi_pos.le, Complex.norm_I, mul_one]
  exact mul_le_mul_of_nonneg_left
    (TauCeti.Contour.Cycle.norm_integral_le_of_norm_le_const fun z hz ↦ by
      simpa only [map_smul] using hM z hz)
    (by positivity)

/-- **Connes–Jolissaint Holomorphic Functional Calculus Stability**: if $\langle S \rangle = G$ and
`PaperLib.Group.HasRapidDecayFor S`, then for every $x \in H^\infty(G, S)$ and every function
$\varphi$ holomorphic on an open neighborhood $U \supseteq \sigma_{C^*_r(G)}(x)$, the operator
$\varphi(x) = \mathrm{holoCalc}\; U\; \varphi\; x \in C^*_r(G)$ belongs to $H^\infty(G, S)$. -/
theorem MemRapidDecay.holoCalc {S : Set G} (hS : Subgroup.closure S = ⊤)
    (hRD : Group.HasRapidDecayFor S) {U : Set ℂ} {φ : ℂ → ℂ} {x : PaperLib.ReducedGroupCStar G}
    (hx : MemRapidDecay S x) (hU : IsOpen U) (hxU : spectrum ℂ x ⊆ U)
    (hφ : DifferentiableOn ℂ φ U) :
    MemRapidDecay S (holoCalc U φ x) := by
  have hx1U : spectrum ℂ x.val ⊆ U := spectrum_coe_reducedGroupCStar_eq x ▸ hxU
  obtain ⟨Γ, hΓ, hΓU, hnull⟩ := ContinuousLinearMap.exists_isSpectralCycle_spectrum hU hx1U
  have htr_res : ∀ s : TauCeti.Contour.Cycle.trace Γ, s.val ∈ _root_.resolventSet ℂ x.val :=
    fun s ↦ (x.val.mem_continuousResolventSet_toPMap_top_iff s.val).mp
      (TauCeti.Contour.Cycle.isIn_iff.mp hΓ.isIn_resolventSet s.property)
  let uFam : TauCeti.Contour.Cycle.trace Γ →
      (lp (fun _ : G ↦ ℂ) 2 →L[ℂ] lp (fun _ : G ↦ ℂ) 2)ˣ :=
    fun s ↦ (_root_.spectrum.mem_resolventSet_iff.mp (htr_res s)).unit
  have huFam_inv_eq : ∀ s : TauCeti.Contour.Cycle.trace Γ,
      (↑(uFam s)⁻¹ : lp (fun _ : G ↦ ℂ) 2 →L[ℂ] lp (fun _ : G ↦ ℂ) 2) =
        (x.val.toLinearMap.toPMap ⊤).resolvent s.val := fun s ↦ by
    rw [x.val.resolvent_toPMap_top (htr_res s), _root_.resolvent]
    exact (Ring.inverse_unit (uFam s)).symm
  have hcpct_tr : IsCompact (TauCeti.Contour.Cycle.trace Γ) :=
    TauCeti.Contour.Cycle.isCompact_trace Γ
  obtain ⟨B_res, hB_res0, hB_res⟩ : ∃ B ≥ 0, ∀ s ∈ TauCeti.Contour.Cycle.trace Γ,
      ‖(x.val.toLinearMap.toPMap ⊤).resolvent s‖ ≤ B := by
    rcases (TauCeti.Contour.Cycle.trace Γ).eq_empty_or_nonempty with hemp | hne
    · exact ⟨0, le_rfl, fun s hs ↦ (hemp ▸ hs).elim⟩
    · obtain ⟨s₀', _, hmax⟩ := hcpct_tr.exists_isMaxOn hne
        (continuous_norm.comp_continuousOn
          ((x.val.toLinearMap.toPMap ⊤).analyticOnNhd_resolvent.continuousOn.mono
            (TauCeti.Contour.Cycle.isIn_iff.mp hΓ.isIn_resolventSet)))
      exact ⟨‖(x.val.toLinearMap.toPMap ⊤).resolvent s₀'‖, norm_nonneg _,
        fun s hs ↦ isMaxOn_iff.mp hmax s hs⟩
  obtain ⟨B_phi, hB_phi0, hB_phi⟩ : ∃ B ≥ 0, ∀ s ∈ TauCeti.Contour.Cycle.trace Γ, ‖φ s‖ ≤ B := by
    rcases (TauCeti.Contour.Cycle.trace Γ).eq_empty_or_nonempty with hemp | hne
    · exact ⟨0, le_rfl, fun s hs ↦ (hemp ▸ hs).elim⟩
    · obtain ⟨s₀', _, hmax⟩ := hcpct_tr.exists_isMaxOn hne
        (continuous_norm.comp_continuousOn
          (hφ.continuousOn.mono (TauCeti.Contour.Cycle.isIn_iff.mp hΓU)))
      exact ⟨‖φ s₀'‖, norm_nonneg _, fun s hs ↦ isMaxOn_iff.mp hmax s hs⟩
  have hx_iter := (memRapidDecay_iff_forall_exists_norm_iterate_le hS hRD).mp hx
  have huFam_pos : ∀ m : ℕ, ∃ M ≥ 0, ∀ (s : TauCeti.Contour.Cycle.trace Γ) (R : ℕ),
      ‖((Group.truncWordLengthDeriv S R)^[m + 1]) ((uFam s : _) : _)‖ ≤ M := fun m ↦ by
    obtain ⟨Mm, hMm0, hMm⟩ := hx_iter (m + 1)
    refine ⟨Mm, hMm0, fun s R ↦ ?_⟩
    have hu_val : ((uFam s : (lp (fun _ : G ↦ ℂ) 2 →L[ℂ] lp (fun _ : G ↦ ℂ) 2)ˣ) :
        lp (fun _ : G ↦ ℂ) 2 →L[ℂ] lp (fun _ : G ↦ ℂ) 2) = s.val • 1 - x.val := by
      change algebraMap ℂ _ s.val - x.val = _; rw [Algebra.algebraMap_eq_smul_one]
    have hD1 : Group.truncWordLengthDeriv S R ((uFam s : _) : _) =
        -Group.truncWordLengthDeriv S R x.val := by
      rw [hu_val, map_sub, map_smul, Group.truncWordLengthDeriv_one]
      ext ξ
      simp
    rw [Function.iterate_succ_apply, hD1, ← Group.iterateCLM_apply, map_neg,
      Group.iterateCLM_apply, ← Function.iterate_succ_apply, norm_neg]
    exact hMm R
  have hres_unif := exists_norm_iterate_units_inv_le_uniform S uFam
    ⟨B_res, hB_res0, fun s ↦ by rw [huFam_inv_eq]; exact hB_res s.val s.property⟩ huFam_pos
  rw [memRapidDecay_iff_forall_exists_norm_iterate_le hS hRD]
  intro k
  obtain ⟨Mk, hMk0, hMk⟩ := hres_unif k
  set lenΓ : ℝ := ∑ γ ∈ FreeAddCommGroup.support Γ,
    |(FreeAddCommGroup.coeff γ Γ : ℝ)| * ∫ t in Set.uIoc γ.a γ.b, ‖deriv γ t‖
  have hlenΓ_nn : 0 ≤ lenΓ := Finset.sum_nonneg fun γ _ ↦ mul_nonneg (abs_nonneg _)
    (MeasureTheory.integral_nonneg fun _ ↦ norm_nonneg _)
  refine ⟨(2 * Real.pi)⁻¹ * (lenΓ * (B_phi * Mk)),
    mul_nonneg (by positivity) (mul_nonneg hlenΓ_nn (mul_nonneg hB_phi0 hMk0)), fun R ↦ ?_⟩
  rw [coe_holoCalc, ← Group.iterateCLM_apply]
  exact norm_rieszIntegral_apply_clm_le (Group.iterateCLM (Group.truncWordLengthDeriv S R) k)
    hU hφ hΓ hΓU hnull fun z hz ↦ by
      rw [Group.iterateCLM_apply, ← huFam_inv_eq ⟨z, hz⟩, norm_smul]
      exact mul_le_mul (hB_phi z hz) (hMk ⟨z, hz⟩ R) (norm_nonneg _) hB_phi0

/-- **Positive Invertible Square-Root Stability in $H^\infty(G, S)$**: if $\langle S \rangle = G$,
`PaperLib.Group.HasRapidDecayFor S`, and $x \in H^\infty(G, S)$ is nonnegative (`0 ≤ x`) and
invertible in $C^*_r(G)$, then its $C^*$-algebraic positive square root `CFC.sqrt x` belongs to
$H^\infty(G, S)$. -/
theorem MemRapidDecay.cfc_sqrt {S : Set G} (hS : Subgroup.closure S = ⊤)
    (hRD : Group.HasRapidDecayFor S) {x : PaperLib.ReducedGroupCStar G}
    (hx : MemRapidDecay S x) (hx_nn : 0 ≤ x) (hx_unit : IsUnit x) :
    MemRapidDecay S (CFC.sqrt x) := by
  let s : PaperLib.ReducedGroupCStar G := CFC.sqrt x
  have hs_nn : 0 ≤ s := CFC.sqrt_nonneg x
  have hs_unit : IsUnit s := (CFC.isUnit_sqrt_iff x hx_nn).mpr hx_unit
  have hs_sq : s * s = x := CFC.sqrt_mul_sqrt_self x hx_nn
  let U_re : Set ℂ := {w : ℂ | 0 < w.re}
  have hU_re_open : IsOpen U_re := isOpen_lt continuous_const Complex.continuous_re
  have hsp_pos : ∀ {a : PaperLib.ReducedGroupCStar G}, 0 ≤ a → IsUnit a →
      ∀ z ∈ spectrum ℂ a, z.im = 0 ∧ 0 < z.re := fun {a} ha_nn ha_unit z hz ↦ by
    have ha_sa : IsSelfAdjoint a := IsSelfAdjoint.of_nonneg ha_nn
    have hz_re : z = (z.re : ℂ) := ha_sa.mem_spectrum_eq_re hz
    have him : z.im = 0 := by conv_lhs => rw [hz_re]; exact Complex.ofReal_im z.re
    have hre_mem : z.re ∈ spectrum ℝ a := by
      have hz_alg : algebraMap ℝ ℂ z.re = z := hz_re.symm
      rwa [← _root_.spectrum.algebraMap_mem_iff ℂ, hz_alg]
    have hre_nn : 0 ≤ z.re := spectrum_nonneg_of_nonneg ha_nn hre_mem
    have hz_ne : z ≠ 0 := fun h0 ↦
      ((_root_.spectrum.zero_notMem_iff ℂ).mpr ha_unit) (h0 ▸ hz)
    have hre_ne : z.re ≠ 0 := fun hr0 ↦ hz_ne (by rw [hz_re, hr0, Complex.ofReal_zero])
    exact ⟨him, lt_of_le_of_ne hre_nn hre_ne.symm⟩
  have hs_U : spectrum ℂ s ⊆ U_re := fun z hz ↦ (hsp_pos hs_nn hs_unit z hz).2
  have hx_slit : spectrum ℂ x ⊆ Complex.slitPlane := fun z hz ↦
    Complex.mem_slitPlane_iff.mpr (Or.inl (hsp_pos hx_nn hx_unit z hz).2)
  let φ : ℂ → ℂ := fun z ↦ z ^ ((1 / 2 : ℝ) : ℂ)
  have hφ_diff : DifferentiableOn ℂ φ Complex.slitPlane :=
    (analyticOnNhd_id.cpow (fun _ _ ↦ analyticAt_const) fun _ hz ↦ hz).differentiableOn
  have hy_rd : MemRapidDecay S (ReducedGroupCStar.holoCalc Complex.slitPlane φ x) :=
    hx.holoCalc hS hRD Complex.isOpen_slitPlane hx_slit hφ_diff
  have hy_eq : ReducedGroupCStar.holoCalc Complex.slitPlane φ x = CFC.sqrt x := by
    change ReducedGroupCStar.holoCalc Complex.slitPlane φ x = s
    apply Subtype.ext
    rw [coe_holoCalc]
    have hs1_U : spectrum ℂ s.val ⊆ U_re := spectrum_coe_reducedGroupCStar_eq s ▸ hs_U
    have hsq_calc : ContinuousLinearMap.holoCalc U_re (fun w ↦ w ^ 2) s.val = x.val := by
      rw [ContinuousLinearMap.holoCalc_pow hU_re_open hs1_U 2, sq]
      exact congrArg Subtype.val hs_sq
    have hmaps : Set.MapsTo (fun w : ℂ ↦ w ^ 2) U_re Complex.slitPlane := fun w hw ↦ by
      dsimp only
      have hw0 : w ≠ 0 := fun h0 ↦ by simp [U_re, h0] at hw
      have harg_lt : |Complex.arg w| < Real.pi / 2 :=
        Complex.abs_arg_lt_pi_div_two_iff.mpr (Or.inl hw)
      rw [abs_lt] at harg_lt
      have harg_sq : Complex.arg (w * w) = Complex.arg w + Complex.arg w :=
        Complex.arg_mul hw0 hw0 ⟨by linarith, by linarith⟩
      exact Complex.mem_slitPlane_iff_arg.mpr ⟨by rw [sq, harg_sq]; linarith, pow_ne_zero 2 hw0⟩
    have hcomp := (ContinuousLinearMap.holoCalc_comp hU_re_open Complex.isOpen_slitPlane hs1_U
      (differentiable_pow 2).differentiableOn hmaps hφ_diff).2
    rw [hsq_calc] at hcomp
    have hφ_sq : Set.EqOn (φ ∘ fun w : ℂ ↦ w ^ 2) id U_re := fun w hw ↦ by
      dsimp only [Function.comp_apply, φ, id]
      have hw0 : w ≠ 0 := fun h0 ↦ by simp [U_re, h0] at hw
      have harg_lt : |Complex.arg w| < Real.pi / 2 :=
        Complex.abs_arg_lt_pi_div_two_iff.mpr (Or.inl hw)
      rw [abs_lt] at harg_lt
      have hlog_sq : Complex.log (w ^ 2) = 2 * Complex.log w := by
        rw [sq, Complex.log_mul hw0 hw0 ⟨by linarith, by linarith⟩, two_mul]
      rw [Complex.cpow_def_of_ne_zero (pow_ne_zero 2 hw0), hlog_sq,
        show (2 * Complex.log w) * ((1 / 2 : ℝ) : ℂ) = Complex.log w by push_cast; ring,
        Complex.exp_log hw0]
    rw [← hcomp, ContinuousLinearMap.holoCalc_congr hU_re_open hs1_U hφ_sq,
      ContinuousLinearMap.holoCalc_id hU_re_open hs1_U]
  rwa [hy_eq] at hy_rd

end SpectralInvarianceConnes

end ReducedGroupCStar

end PaperLib

end
