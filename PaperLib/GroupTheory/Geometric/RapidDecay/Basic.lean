module

public import PaperLib.Algebra.Category.StarAlgCat.Adjunction
public import PaperLib.GroupTheory.Geometric.RapidDecay.HaagerupSphere

import Mathlib.GroupTheory.Finiteness

/-!
# Group Sobolev Norms and Jolissaint's Property RD

This module develops the group Sobolev norm on the complex group $*$-algebra $\mathbb{C}[G]$ and
Jolissaint's rapid decay property (Property RD) for discrete groups:

1. **Group Sobolev norms on $\mathbb{C}[G]$**: the weighted $\ell^2$-norm
   `PaperLib.MonoidAlgebra.sobolevNorm`
   $\|f\|_{2, s, S} = (\sum_g |f(g)|^2 (1 + |g|_S)^{2s})^{1/2}$, its scaling, monotonicity in $s$,
   $*$-invariance for symmetric $S$, $\ell^2$-domination, and finite-ball upper bounds.
2. **Property RD and generating-set invariance**: `PaperLib.Group.IsRapidDecayConstantPair`,
   integer ceiling normalization `PaperLib.Group.IsRapidDecayConstantPair.natCeil`,
   `PaperLib.Group.HasRapidDecayFor`, invariance across finite symmetric generating sets, the
   intrinsic typeclass `PaperLib.Group.HasPropertyRD`, finite groups, and Haagerup's rapid-decay
   instance on `FreeGroup α`.

## Main definitions

* `PaperLib.MonoidAlgebra.sobolevNorm`: weighted group $s$-Sobolev norm on $\mathbb{C}[G]$.
* `PaperLib.Group.IsRapidDecayConstantPair`: quantitative rapid-decay constant pair $(C, s)$ for
  $(G, S)$.
* `PaperLib.Group.HasRapidDecayFor`: existence of a rapid-decay constant pair for $S \subseteq G$.
* `PaperLib.Group.HasPropertyRD`: intrinsic Property RD typeclass for finitely generated groups.

## Main results

* `PaperLib.MonoidAlgebra.sobolevNorm_mono`, `PaperLib.MonoidAlgebra.sobolevNorm_star`,
  `PaperLib.MonoidAlgebra.norm_ell2_eq_sobolevNorm_zero`,
  `PaperLib.MonoidAlgebra.norm_ell2_le_sobolevNorm`,
  `PaperLib.MonoidAlgebra.sobolevNorm_le_of_support_wordLength_le`: monotonicity, $*$-invariance,
  $\ell^2$-comparison, and finite-ball Sobolev bounds.
* `PaperLib.Group.IsRapidDecayConstantPair.natCeil`, `PaperLib.Group.hasRapidDecayFor_iff_nat`,
  `PaperLib.Group.hasRapidDecayFor_of_closure_eq_top`,
  `PaperLib.Group.hasRapidDecayFor_iff_of_isSymmetricGeneratingSet`,
  `PaperLib.Group.HasPropertyRD.fg`, `PaperLib.Group.HasPropertyRD.hasRapidDecayFor`,
  `PaperLib.Group.hasPropertyRD_iff_forall_isSymmetricGeneratingSet`: integer-exponent
  normalization, generating-set invariance, and intrinsic characterization of Property RD.
* `PaperLib.Group.hasRapidDecayFor_univ_of_finite`, `PaperLib.Group.instHasPropertyRDOfFinite`,
  `PaperLib.FreeGroup.isRapidDecayConstantPair_range_of_union_inv`,
  `PaperLib.FreeGroup.hasRapidDecayFor_range_of_union_inv`, `PaperLib.FreeGroup.instHasPropertyRD`:
  Property RD for finite groups and finitely generated free groups.

## References

* Uffe Haagerup, *An example of a non-nuclear $C^*$-algebra, which has the metric approximation
  property*, Inventiones Mathematicae 50 (1978/79), no. 3, 279–293, `doi:10.1007/bf01410082`.
* Paul Jolissaint, *Rapidly decreasing functions in reduced $C^*$-algebras of groups*,
  Transactions of the American Mathematical Society 317 (1990), no. 1, 167–196,
  `doi:10.2307/2001458`.
* Indira Chatterji and Kim E. Ruane, *Some geometric groups with rapid decay*, Geometric and
  Functional Analysis 15 (2005), no. 2, 311–339, `doi:10.1007/s00039-005-0508-9`.
* Nathanial P. Brown and Narutaka Ozawa, *$C^*$-Algebras and Finite-Dimensional Approximations*,
  Graduate Studies in Mathematics, vol. 88, American Mathematical Society, Providence, RI, 2008,
  `doi:10.1090/gsm/088`.
* Indira Chatterji, *Introduction to the rapid decay property*, Contemporary Mathematics,
  vol. 691, American Mathematical Society, Providence, RI, 2017, 53–72,
  `doi:10.1090/conm/691/13893`.
* Isaac Goldbring, *Computable presentations of reduced group C*-algebras of groups with the
  rapid decay property*, arXiv:2610.05990 (2026) (source licensed under CC BY 4.0).
-/

public section

open scoped ENNReal GroupStarAlgebra Pointwise

namespace PaperLib

/-! ### 1. Group Sobolev Norm on `MonoidAlgebra ℂ G` -/

namespace MonoidAlgebra

section SobolevNorm

variable {G : Type*} [Group G]

private lemma one_add_wordLength_pos (S : Set G) (g : G) :
    0 < 1 + (Group.wordLength S g : ℝ) := by positivity

private lemma one_le_one_add_wordLength (S : Set G) (g : G) :
    1 ≤ 1 + (Group.wordLength S g : ℝ) := by
  linarith [Nat.cast_nonneg (α := ℝ) (Group.wordLength S g)]

/-- The $s$-Sobolev norm $\|f\|_{2, s, S} = (\sum_{g \in \mathrm{supp}(f)} |f(g)|^2
(1 + |g|_S)^{2s})^{1/2}$ on `MonoidAlgebra ℂ G` with respect to $S \subseteq G$. -/
noncomputable def sobolevNorm (S : Set G) (s : ℝ) (f : MonoidAlgebra ℂ G) : ℝ :=
  Real.sqrt (∑ g ∈ f.coeff.support, ‖f.coeff g‖ ^ 2 * (1 + (Group.wordLength S g : ℝ)) ^ (2 * s))

/-- Definitional unfolding of `MonoidAlgebra.sobolevNorm`. -/
theorem sobolevNorm_def (S : Set G) (s : ℝ) (f : MonoidAlgebra ℂ G) :
    sobolevNorm S s f = Real.sqrt
      (∑ g ∈ f.coeff.support, ‖f.coeff g‖ ^ 2 * (1 + (Group.wordLength S g : ℝ)) ^ (2 * s)) := by
  rw [sobolevNorm]

/-- The group Sobolev norm is everywhere nonnegative. -/
theorem sobolevNorm_nonneg (S : Set G) (s : ℝ) (f : MonoidAlgebra ℂ G) :
    0 ≤ sobolevNorm S s f := Real.sqrt_nonneg _

/-- Squared Sobolev norm identity on `MonoidAlgebra ℂ G`. -/
theorem sobolevNorm_sq (S : Set G) (s : ℝ) (f : MonoidAlgebra ℂ G) :
    sobolevNorm S s f ^ 2 =
      ∑ g ∈ f.coeff.support, ‖f.coeff g‖ ^ 2 * (1 + (Group.wordLength S g : ℝ)) ^ (2 * s) :=
  Real.sq_sqrt (Finset.sum_nonneg fun g _ ↦
    mul_nonneg (sq_nonneg _) (Real.rpow_nonneg (one_add_wordLength_pos S g).le _))

@[simp, grind =]
theorem sobolevNorm_zero (S : Set G) (s : ℝ) :
    sobolevNorm S s (0 : MonoidAlgebra ℂ G) = 0 := by simp [sobolevNorm_def]

/-- Sobolev norm of a single group-algebra monomial `MonoidAlgebra.single g c`. -/
@[simp, grind =]
theorem sobolevNorm_single (S : Set G) (s : ℝ) (g : G) (c : ℂ) :
    sobolevNorm S s (MonoidAlgebra.single g c) = ‖c‖ * (1 + (Group.wordLength S g : ℝ)) ^ s := by
  by_cases hc : c = 0
  · subst hc; simp
  · have hsupp : (MonoidAlgebra.single g c).coeff.support = {g} := by
      ext x; simp [MonoidAlgebra.coeff_single, hc, eq_comm]
    have hrpow : (1 + (Group.wordLength S g : ℝ)) ^ (2 * s) =
        ((1 + (Group.wordLength S g : ℝ)) ^ s) ^ 2 := by
      rw [mul_comm, Real.rpow_mul (one_add_wordLength_pos S g).le, Real.rpow_two]
    rw [sobolevNorm_def, hsupp, Finset.sum_singleton, MonoidAlgebra.coeff_single,
      Finsupp.single_eq_same, hrpow, ← mul_pow, Real.sqrt_sq (mul_nonneg (norm_nonneg c)
        (Real.rpow_nonneg (one_add_wordLength_pos S g).le s))]

/-- Complex-scalar homogeneity of `MonoidAlgebra.sobolevNorm`. -/
theorem sobolevNorm_smul (S : Set G) (s : ℝ) (c : ℂ) (f : MonoidAlgebra ℂ G) :
    sobolevNorm S s (c • f) = ‖c‖ * sobolevNorm S s f := by
  by_cases hc : c = 0
  · subst hc; simp
  · have hsupp : (c • f).coeff.support = f.coeff.support := by
      ext g; simp [Finsupp.mem_support_iff, hc]
    have hsum : ∑ g ∈ (c • f).coeff.support,
        ‖(c • f).coeff g‖ ^ 2 * (1 + (Group.wordLength S g : ℝ)) ^ (2 * s) =
        ‖c‖ ^ 2 * ∑ g ∈ f.coeff.support,
          ‖f.coeff g‖ ^ 2 * (1 + (Group.wordLength S g : ℝ)) ^ (2 * s) := by
      rw [hsupp, Finset.mul_sum]
      refine Finset.sum_congr rfl fun g _ ↦ ?_
      rw [MonoidAlgebra.coeff_smul, smul_apply, smul_eq_mul, norm_mul, mul_pow, mul_assoc]
    rw [sobolevNorm_def, sobolevNorm_def, hsum, Real.sqrt_mul (sq_nonneg ‖c‖),
      Real.sqrt_sq (norm_nonneg c)]

/-- Monotonicity of `MonoidAlgebra.sobolevNorm` in the Sobolev order $s_1 \le s_2$. -/
theorem sobolevNorm_mono {S : Set G} {s₁ s₂ : ℝ} (hs : s₁ ≤ s₂) (f : MonoidAlgebra ℂ G) :
    sobolevNorm S s₁ f ≤ sobolevNorm S s₂ f := by
  rw [sobolevNorm_def, sobolevNorm_def]
  refine Real.sqrt_le_sqrt (Finset.sum_le_sum fun g _ ↦ mul_le_mul_of_nonneg_left ?_ (sq_nonneg _))
  exact Real.rpow_le_rpow_of_exponent_le (one_le_one_add_wordLength S g) (by linarith)

/-- Invariance of `MonoidAlgebra.sobolevNorm` under the group $*$-involution. -/
@[simp, grind =]
theorem sobolevNorm_star (S : Set G) (s : ℝ) (f : MonoidAlgebra ℂ G) :
    sobolevNorm S s (star f) = sobolevNorm S s f := by
  rw [sobolevNorm_def, sobolevNorm_def]
  congr 1
  refine Finset.sum_nbij (·⁻¹) (fun g hg ↦ ?_) inv_injective.injOn (fun h hh ↦ ?_) (fun g _ ↦ ?_)
  · rw [Finsupp.mem_support_iff] at hg ⊢
    rwa [MonoidAlgebra.coeff_star_of_group, star_ne_zero] at hg
  · refine ⟨h⁻¹, ?_, inv_inv h⟩
    rw [Finset.mem_coe, Finsupp.mem_support_iff, MonoidAlgebra.coeff_star_of_group, inv_inv,
      star_ne_zero]
    exact Finsupp.mem_support_iff.mp (Finset.mem_coe.mp hh)
  · rw [MonoidAlgebra.coeff_star_of_group, norm_star, Group.wordLength_inv]

/-- At order $s = 0$, `sobolevNorm S 0 f` equals the $\ell^2(G)$-norm of $\lambda(f)\delta_1$. -/
theorem norm_ell2_eq_sobolevNorm_zero (S : Set G) (f : MonoidAlgebra ℂ G) :
    ‖PaperLib.groupAlgebraToLeftRegular G f (PaperLib.ell2Basis G 1)‖ = sobolevNorm S 0 f := by
  set ξ := PaperLib.groupAlgebraToLeftRegular G f (PaperLib.ell2Basis G 1)
  have hhas : HasSum (fun g : G ↦ ‖ξ g‖ ^ 2) (‖ξ‖ ^ 2) := by
    simpa [ENNReal.toReal_ofNat, Real.rpow_two] using
      lp.hasSum_norm (p := (2 : ℝ≥0∞)) (by norm_num) ξ
  have hfin : ∑ g ∈ f.coeff.support, ‖ξ g‖ ^ 2 = ‖ξ‖ ^ 2 := by
    refine (tsum_eq_sum fun g hg ↦ ?_).symm.trans hhas.tsum_eq
    rw [PaperLib.groupAlgebraToLeftRegular_ell2Basis_one, Finsupp.notMem_support_iff.mp hg,
      norm_zero, sq, mul_zero]
  have h0 : sobolevNorm S 0 f ^ 2 = ∑ g ∈ f.coeff.support, ‖ξ g‖ ^ 2 := by
    rw [sobolevNorm_sq]
    refine Finset.sum_congr rfl fun g _ ↦ ?_
    rw [PaperLib.groupAlgebraToLeftRegular_ell2Basis_one, mul_zero, Real.rpow_zero, mul_one]
  exact (sq_eq_sq₀ (norm_nonneg ξ) (sobolevNorm_nonneg S 0 f)).mp (hfin.symm.trans h0.symm)

/-- For $s \ge 0$, the $\ell^2(G)$-norm of $\lambda(f)\delta_1$ is dominated by
`sobolevNorm S s f`. -/
theorem norm_ell2_le_sobolevNorm {S : Set G} {s : ℝ} (hs : 0 ≤ s) (f : MonoidAlgebra ℂ G) :
    ‖PaperLib.groupAlgebraToLeftRegular G f (PaperLib.ell2Basis G 1)‖ ≤ sobolevNorm S s f :=
  (norm_ell2_eq_sobolevNorm_zero S f).trans_le (sobolevNorm_mono hs f)

/-- Finite-ball comparison bound: if $s \ge 0$ and $\mathrm{supp}(f) \subseteq \{g : |g|_S \le n\}$,
then $\|f\|_{2, s, S} \le (1 + n)^s \|f\|_{2, 0, S}$. -/
theorem sobolevNorm_le_of_support_wordLength_le {S : Set G} {s : ℝ} {n : ℕ} (hs : 0 ≤ s)
    {f : MonoidAlgebra ℂ G} (hf : ∀ g ∈ f.coeff.support, Group.wordLength S g ≤ n) :
    sobolevNorm S s f ≤ (1 + (n : ℝ)) ^ s * sobolevNorm S 0 f := by
  have hn_pos : 0 < 1 + (n : ℝ) := by positivity
  have hsq : sobolevNorm S s f ^ 2 ≤ ((1 + (n : ℝ)) ^ s * sobolevNorm S 0 f) ^ 2 := by
    rw [sobolevNorm_sq, mul_pow, sobolevNorm_sq, Finset.mul_sum]
    refine Finset.sum_le_sum fun g hg ↦ ?_
    have hgn : 1 + (Group.wordLength S g : ℝ) ≤ 1 + (n : ℝ) := by
      exact_mod_cast Nat.add_le_add_left (hf g hg) 1
    have hrpow : (1 + (Group.wordLength S g : ℝ)) ^ (2 * s) ≤ ((1 + (n : ℝ)) ^ s) ^ 2 := by
      calc (1 + (Group.wordLength S g : ℝ)) ^ (2 * s)
          ≤ (1 + (n : ℝ)) ^ (2 * s) :=
            Real.rpow_le_rpow (one_add_wordLength_pos S g).le hgn (by positivity)
        _ = ((1 + (n : ℝ)) ^ s) ^ 2 := by rw [mul_comm, Real.rpow_mul hn_pos.le, Real.rpow_two]
    rw [mul_zero, Real.rpow_zero, mul_one, mul_comm (((1 + (n : ℝ)) ^ s) ^ 2)]
    exact mul_le_mul_of_nonneg_left hrpow (sq_nonneg _)
  exact (sq_le_sq₀ (sobolevNorm_nonneg S s f)
    (mul_nonneg (Real.rpow_nonneg hn_pos.le s) (sobolevNorm_nonneg S 0 f))).mp hsq

end SobolevNorm

end MonoidAlgebra

/-! ### 2. Property RD and Generating-Set Invariance -/

namespace Group

section PropertyRD

variable {G : Type*} [Group G]

/-- Quantitative rapid-decay constant pair $(C, s)$ for $(G, S)$: $C > 0$, $s \ge 0$, and
$\|\lambda(f)\|_{C^*_r(G)} \le C \|f\|_{2, s, S}$ for every $f \in \mathbb{C}[G]$. -/
def IsRapidDecayConstantPair (S : Set G) (C s : ℝ) : Prop :=
  0 < C ∧ 0 ≤ s ∧ ∀ f : MonoidAlgebra ℂ G,
    ‖PaperLib.groupAlgebraToReducedGroupCStar G f‖ ≤ C * MonoidAlgebra.sobolevNorm S s f

/-- Definitional unfolding of `Group.IsRapidDecayConstantPair`. -/
theorem isRapidDecayConstantPair_def (S : Set G) (C s : ℝ) :
    IsRapidDecayConstantPair S C s = (0 < C ∧ 0 ≤ s ∧ ∀ f : MonoidAlgebra ℂ G,
      ‖PaperLib.groupAlgebraToReducedGroupCStar G f‖ ≤ C * MonoidAlgebra.sobolevNorm S s f) := by
  rw [IsRapidDecayConstantPair]

@[grind =]
theorem isRapidDecayConstantPair_iff {S : Set G} {C s : ℝ} :
    IsRapidDecayConstantPair S C s ↔ 0 < C ∧ 0 ≤ s ∧ ∀ f : MonoidAlgebra ℂ G,
      ‖PaperLib.groupAlgebraToReducedGroupCStar G f‖ ≤ C * MonoidAlgebra.sobolevNorm S s f := by
  rw [isRapidDecayConstantPair_def]

/-- Monotonicity of `IsRapidDecayConstantPair` in both $C$ and $s$. -/
theorem IsRapidDecayConstantPair.mono {S : Set G} {C₁ C₂ s₁ s₂ : ℝ}
    (h : IsRapidDecayConstantPair S C₁ s₁) (hC : C₁ ≤ C₂) (hs : s₁ ≤ s₂) :
    IsRapidDecayConstantPair S C₂ s₂ :=
  ⟨h.1.trans_le hC, h.2.1.trans hs, fun f ↦
    (h.2.2 f).trans (mul_le_mul hC (MonoidAlgebra.sobolevNorm_mono hs f)
      (MonoidAlgebra.sobolevNorm_nonneg S s₁ f) (h.1.le.trans hC))⟩

/-- Rounding $(C, s)$ up to natural numbers $(\lceil C \rceil_+, \lceil s \rceil_+)$ preserves
`IsRapidDecayConstantPair`. -/
theorem IsRapidDecayConstantPair.natCeil {S : Set G} {C s : ℝ}
    (h : IsRapidDecayConstantPair S C s) :
    IsRapidDecayConstantPair S (⌈C⌉₊ : ℝ) (⌈s⌉₊ : ℝ) :=
  h.mono (Nat.le_ceil C) (Nat.le_ceil s)

/-- A subset $S \subseteq G$ has rapid decay (`HasRapidDecayFor S`) if $(G, S)$ admits a
rapid-decay constant pair $(C, s)$. -/
def HasRapidDecayFor (S : Set G) : Prop :=
  ∃ C s : ℝ, IsRapidDecayConstantPair S C s

/-- Definitional unfolding of `Group.HasRapidDecayFor`. -/
theorem hasRapidDecayFor_def (S : Set G) :
    HasRapidDecayFor S = (∃ C s : ℝ, IsRapidDecayConstantPair S C s) := by
  rw [HasRapidDecayFor]

@[grind =]
theorem hasRapidDecayFor_iff {S : Set G} :
    HasRapidDecayFor S ↔ ∃ C s : ℝ, IsRapidDecayConstantPair S C s := by
  rw [hasRapidDecayFor_def]

/-- Characterization of `HasRapidDecayFor` with positive natural-number constants $(C, d)$. -/
theorem hasRapidDecayFor_iff_nat (S : Set G) :
    HasRapidDecayFor S ↔ ∃ C d : ℕ, IsRapidDecayConstantPair S (C : ℝ) (d : ℝ) :=
  ⟨fun ⟨C, s, h⟩ ↦ ⟨⌈C⌉₊, ⌈s⌉₊, h.natCeil⟩, fun ⟨C, d, h⟩ ↦ ⟨C, d, h⟩⟩

/-- Transfer of `HasRapidDecayFor` from any generating set $S_1$ to any finite generating set
$S_2$. -/
theorem hasRapidDecayFor_of_closure_eq_top {S₁ S₂ : Set G}
    (hS₁ : Subgroup.closure S₁ = ⊤) (hS₂ : Subgroup.closure S₂ = ⊤) (hS₂fin : S₂.Finite)
    (hRD : HasRapidDecayFor S₁) : HasRapidDecayFor S₂ := by
  rcases hRD with ⟨C, s, hC, hs, hbound⟩
  obtain ⟨K, hK_pos, hK_len⟩ := Group.exists_wordLength_le_mul_wordLength hS₂ hS₂fin hS₁
  have hK_real : (1 : ℝ) ≤ (K : ℝ) := by exact_mod_cast hK_pos
  have hK_rpow_pos : 0 < (K : ℝ) ^ s := Real.rpow_pos_of_pos (by positivity) s
  refine ⟨C * (K : ℝ) ^ s, s, mul_pos hC hK_rpow_pos, hs, fun f ↦ ?_⟩
  have hsob :
      MonoidAlgebra.sobolevNorm S₁ s f ≤ (K : ℝ) ^ s * MonoidAlgebra.sobolevNorm S₂ s f := by
    have hsq : MonoidAlgebra.sobolevNorm S₁ s f ^ 2 ≤
        ((K : ℝ) ^ s * MonoidAlgebra.sobolevNorm S₂ s f) ^ 2 := by
      rw [MonoidAlgebra.sobolevNorm_sq, mul_pow, MonoidAlgebra.sobolevNorm_sq, Finset.mul_sum]
      refine Finset.sum_le_sum fun g _ ↦ ?_
      have hlen_g :
          1 + (Group.wordLength S₁ g : ℝ) ≤ (K : ℝ) * (1 + (Group.wordLength S₂ g : ℝ)) := by
        have hk : (Group.wordLength S₁ g : ℝ) ≤ (K : ℝ) * (Group.wordLength S₂ g : ℝ) := by
          exact_mod_cast hK_len g
        linarith
      have hrpow : (1 + (Group.wordLength S₁ g : ℝ)) ^ (2 * s) ≤
          ((K : ℝ) ^ s) ^ 2 * (1 + (Group.wordLength S₂ g : ℝ)) ^ (2 * s) := by
        calc (1 + (Group.wordLength S₁ g : ℝ)) ^ (2 * s)
            ≤ ((K : ℝ) * (1 + (Group.wordLength S₂ g : ℝ))) ^ (2 * s) :=
              Real.rpow_le_rpow (by positivity) hlen_g (by positivity)
          _ = (K : ℝ) ^ (2 * s) * (1 + (Group.wordLength S₂ g : ℝ)) ^ (2 * s) :=
              Real.mul_rpow (by positivity) (by positivity)
          _ = ((K : ℝ) ^ s) ^ 2 * (1 + (Group.wordLength S₂ g : ℝ)) ^ (2 * s) := by
              rw [mul_comm 2 s, Real.rpow_mul (by positivity), Real.rpow_two]
      calc ‖f.coeff g‖ ^ 2 * (1 + (Group.wordLength S₁ g : ℝ)) ^ (2 * s)
          ≤ ‖f.coeff g‖ ^ 2 *
              (((K : ℝ) ^ s) ^ 2 * (1 + (Group.wordLength S₂ g : ℝ)) ^ (2 * s)) :=
            mul_le_mul_of_nonneg_left hrpow (sq_nonneg _)
        _ = ((K : ℝ) ^ s) ^ 2 *
              (‖f.coeff g‖ ^ 2 * (1 + (Group.wordLength S₂ g : ℝ)) ^ (2 * s)) := by
            ring
    exact (sq_le_sq₀ (MonoidAlgebra.sobolevNorm_nonneg S₁ s f)
      (mul_nonneg hK_rpow_pos.le (MonoidAlgebra.sobolevNorm_nonneg S₂ s f))).mp hsq
  calc ‖PaperLib.groupAlgebraToReducedGroupCStar G f‖
      ≤ C * MonoidAlgebra.sobolevNorm S₁ s f := hbound f
    _ ≤ C * ((K : ℝ) ^ s * MonoidAlgebra.sobolevNorm S₂ s f) :=
        mul_le_mul_of_nonneg_left hsob hC.le
    _ = C * (K : ℝ) ^ s * MonoidAlgebra.sobolevNorm S₂ s f := (mul_assoc _ _ _).symm

/-- Generating-set invariance of Property RD across finite symmetric generating sets. -/
theorem hasRapidDecayFor_iff_of_isSymmetricGeneratingSet {S₁ S₂ : Set G}
    (hS₁fin : S₁.Finite) (hS₂fin : S₂.Finite)
    (hS₁ : Group.IsSymmetricGeneratingSet S₁) (hS₂ : Group.IsSymmetricGeneratingSet S₂) :
    HasRapidDecayFor S₁ ↔ HasRapidDecayFor S₂ :=
  ⟨hasRapidDecayFor_of_closure_eq_top hS₁.closure_eq_top hS₂.closure_eq_top hS₂fin,
    hasRapidDecayFor_of_closure_eq_top hS₂.closure_eq_top hS₁.closure_eq_top hS₁fin⟩

end PropertyRD

section HasPropertyRDClass

/-- Intrinsic Property RD (Jolissaint's Rapid Decay property) for a finitely generated group $G$:
existence of a finite symmetric generating set $S \subseteq G$ satisfying `HasRapidDecayFor S`. -/
class HasPropertyRD (G : Type*) [Group G] : Prop where
  /-- Existence of a finite symmetric generating set with rapid decay. -/
  exists_hasRapidDecayFor :
    ∃ S : Set G, S.Finite ∧ Group.IsSymmetricGeneratingSet S ∧ HasRapidDecayFor S

/-- Every group with `HasPropertyRD` is finitely generated. -/
theorem HasPropertyRD.fg (G : Type*) [Group G] [HasPropertyRD G] : Group.FG G := by
  obtain ⟨S, hSfin, hSsymm, _⟩ := HasPropertyRD.exists_hasRapidDecayFor (G := G)
  exact Group.fg_iff.mpr ⟨S, hSsymm.closure_eq_top, hSfin⟩

/-- In a group with `HasPropertyRD`, every finite symmetric generating set satisfies
`HasRapidDecayFor`. -/
theorem HasPropertyRD.hasRapidDecayFor {G : Type*} [Group G] [HasPropertyRD G] {S : Set G}
    (hSfin : S.Finite) (hS : Group.IsSymmetricGeneratingSet S) : HasRapidDecayFor S := by
  obtain ⟨S₀, hS₀fin, hS₀symm, hRD₀⟩ := HasPropertyRD.exists_hasRapidDecayFor (G := G)
  exact (hasRapidDecayFor_iff_of_isSymmetricGeneratingSet hS₀fin hSfin hS₀symm hS).mp hRD₀

/-- For a finitely generated group $G$, `HasPropertyRD G` holds if and only if every finite
symmetric generating set of $G$ has rapid decay. -/
theorem hasPropertyRD_iff_forall_isSymmetricGeneratingSet (G : Type*) [Group G] [Group.FG G] :
    HasPropertyRD G ↔
      ∀ S : Set G, S.Finite → Group.IsSymmetricGeneratingSet S → HasRapidDecayFor S := by
  refine ⟨fun h _ hSfin hS ↦ @HasPropertyRD.hasRapidDecayFor G _ h _ hSfin hS, fun h ↦ ?_⟩
  obtain ⟨A, hAtop, hAfin⟩ := Group.fg_iff.mp ‹Group.FG G›
  let S : Set G := A ∪ A⁻¹
  have hSfin : S.Finite := hAfin.union hAfin.inv
  have hSsymm : Group.IsSymmetricGeneratingSet S := by
    rw [Group.isSymmetricGeneratingSet_iff]
    refine ⟨by rw [Set.union_inv, inv_inv, Set.union_comm], ?_⟩
    rw [eq_top_iff, ← hAtop]
    exact Subgroup.closure_mono Set.subset_union_left
  exact ⟨⟨S, hSfin, hSsymm, h S hSfin hSsymm⟩⟩

/-- Every finite group has rapid decay with respect to `Set.univ` (at order $s = 0$). -/
theorem hasRapidDecayFor_univ_of_finite {G : Type*} [Group G] [Finite G] :
    HasRapidDecayFor (Set.univ : Set G) := by
  cases nonempty_fintype G
  have hcard_pos : 0 < (Fintype.card G : ℝ) := by exact_mod_cast Fintype.card_pos
  refine ⟨Real.sqrt (Fintype.card G : ℝ), 0, Real.sqrt_pos.mpr hcard_pos, le_rfl, fun f ↦ ?_⟩
  have hf_eq : f = ∑ g ∈ f.coeff.support, MonoidAlgebra.single g (f.coeff g) :=
    (MonoidAlgebra.sum_coeff_single f).symm
  have hunit_le : ∀ g : G, ‖PaperLib.leftRegular G g‖ ≤ 1 := fun g ↦
    ContinuousLinearMap.opNorm_le_bound (PaperLib.leftRegularCLM G g) zero_le_one fun ξ ↦ by
      rw [one_mul, PaperLib.norm_leftRegularCLM_apply]
  have hnorm_le : ‖PaperLib.groupAlgebraToReducedGroupCStar G f‖ ≤
      ∑ g ∈ f.coeff.support, ‖f.coeff g‖ := by
    conv_lhs => rw [hf_eq]
    rw [map_sum]
    refine (norm_sum_le _ _).trans (Finset.sum_le_sum fun g _ ↦ ?_)
    rw [PaperLib.groupAlgebraToReducedGroupCStar_single, norm_smul]
    exact mul_le_of_le_one_right (norm_nonneg _) (hunit_le g)
  have hcs : (∑ g ∈ f.coeff.support, (1 : ℝ) * ‖f.coeff g‖) ^ 2 ≤
      (∑ _g ∈ f.coeff.support, (1 : ℝ) ^ 2) * ∑ g ∈ f.coeff.support, ‖f.coeff g‖ ^ 2 :=
    Finset.sum_mul_sq_le_sq_mul_sq f.coeff.support _ _
  simp only [one_mul, one_pow, Finset.sum_const, nsmul_eq_mul, mul_one] at hcs
  have hcard_le : (f.coeff.support.card : ℝ) ≤ (Fintype.card G : ℝ) := by
    exact_mod_cast Finset.card_le_univ f.coeff.support
  have hsob0 : ∑ g ∈ f.coeff.support, ‖f.coeff g‖ ^ 2 =
      MonoidAlgebra.sobolevNorm (Set.univ : Set G) 0 f ^ 2 := by
    rw [MonoidAlgebra.sobolevNorm_sq]
    refine Finset.sum_congr rfl fun g _ ↦ by rw [mul_zero, Real.rpow_zero, mul_one]
  have hsq : (∑ g ∈ f.coeff.support, ‖f.coeff g‖) ^ 2 ≤
      (Real.sqrt (Fintype.card G : ℝ) * MonoidAlgebra.sobolevNorm (Set.univ : Set G) 0 f) ^ 2 := by
    rw [mul_pow, Real.sq_sqrt hcard_pos.le, ← hsob0]
    exact hcs.trans (mul_le_mul_of_nonneg_right hcard_le (Finset.sum_nonneg fun _ _ ↦ sq_nonneg _))
  exact hnorm_le.trans ((sq_le_sq₀ (Finset.sum_nonneg fun _ _ ↦ norm_nonneg _)
    (mul_nonneg (Real.sqrt_nonneg _) (MonoidAlgebra.sobolevNorm_nonneg _ 0 f))).mp hsq)

/-- Every finite group satisfies `Group.HasPropertyRD`. -/
instance instHasPropertyRDOfFinite (G : Type*) [Group G] [Finite G] : HasPropertyRD G :=
  ⟨⟨Set.univ, Set.finite_univ, Group.IsSymmetricGeneratingSet.univ,
    hasRapidDecayFor_univ_of_finite⟩⟩

end HasPropertyRDClass

end Group

namespace FreeGroup

section FreeGroupPropertyRD

/-- **Haagerup's Rapid-Decay Constant Pair**: for any alphabet $\alpha$, `FreeGroup α` satisfies
`Group.IsRapidDecayConstantPair` with $(C, s) = (2, 2)$ for the signed free generating set
`Set.range FreeGroup.of ∪ (Set.range FreeGroup.of)⁻¹`. -/
theorem isRapidDecayConstantPair_range_of_union_inv (α : Type*) :
    Group.IsRapidDecayConstantPair
      (Set.range (FreeGroup.of : α → FreeGroup α) ∪
        (Set.range (FreeGroup.of : α → FreeGroup α))⁻¹) 2 2 := by
  refine ⟨by positivity, by positivity, fun f ↦ ?_⟩
  refine (FreeGroup.norm_reducedGroupCStar_le_two_mul_sqrt_sum f).trans_eq ?_
  rw [MonoidAlgebra.sobolevNorm_def]
  congr 2
  refine Finset.sum_congr rfl fun w _ ↦ ?_
  rw [FreeGroup.wordLength_eq_groupWordLength_union_inv w]
  norm_num

/-- For any alphabet $\alpha$, the signed free generating set of `FreeGroup α` satisfies
`Group.HasRapidDecayFor`. -/
theorem hasRapidDecayFor_range_of_union_inv (α : Type*) :
    Group.HasRapidDecayFor
      (Set.range (FreeGroup.of : α → FreeGroup α) ∪
        (Set.range (FreeGroup.of : α → FreeGroup α))⁻¹) :=
  ⟨2, 2, isRapidDecayConstantPair_range_of_union_inv α⟩

/-- Every finitely generated free group `FreeGroup α` (`[Finite α]`) has Property RD. -/
instance instHasPropertyRD {α : Type*} [Finite α] : Group.HasPropertyRD (FreeGroup α) :=
  ⟨⟨Set.range (FreeGroup.of : α → FreeGroup α) ∪
      (Set.range (FreeGroup.of : α → FreeGroup α))⁻¹,
    (Set.finite_range _).union (Set.finite_range _).inv,
    isSymmetricGeneratingSet_range_of_union_inv α,
    hasRapidDecayFor_range_of_union_inv α⟩⟩

end FreeGroupPropertyRD

end FreeGroup

end PaperLib

end
