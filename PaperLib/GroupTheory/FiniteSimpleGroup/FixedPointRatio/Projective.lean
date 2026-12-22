module

public import PaperLib.GroupTheory.FiniteSimpleGroup.FixedPointRatio.Defs
public import Mathlib.FieldTheory.Fixed
public import Mathlib.LinearAlgebra.Eigenspace.Basic
public import Mathlib.LinearAlgebra.Projectivization.Cardinality
public import TauCeti.LinearAlgebra.Dimension.DirectSum
public import TauCeti.LinearAlgebra.Projectivization.PSL.Simple

/-!
# Fixed Points and Socles of Projective Semilinear Groups over Finite Fields

This module establishes fixed-point formulas, sharp upper bounds, fixed-point-ratio exclusion
theorems, and projective-line socle identifications for the canonical action of
$\mathrm{P\Gamma L}_d(K)$ (`Matrix.ProjectiveGammaLinearGroup d K`) on $\mathbb{P}_K(K^d)$
(`Projectivization K (Fin d → K)`) over a finite field $K$, proved under standard Lean axioms:

1. **Cardinality of $\mathbb{P}_K(K^d)$**: fraction-free identity
   $|\mathbb{P}_K(K^d)| (|K| - 1) = |K|^d - 1$, geometric-sum expansion
   $\sum_{i < d} |K|^i$, and projective-line formula $|\mathbb{P}_K(K^2)| = |K| + 1$.
2. **Linear fixed-point formula and convexity bound**: for $A \in \mathrm{GL}_d(K)$, the fixed
   points of `linearToProjectiveGamma d K A` decompose as the disjoint union over $\mu \in K^\times$
   of $\mathbb{P}_K(\ker(A - \mu I))$, yielding
   $|\mathrm{Fix}(g)| (|K| - 1) = \sum_{\mu \in K^\times} (|K|^{\dim E_\mu(A)} - 1)$ and, for
   nonidentity $g$ and $d \ge 2$, $|\mathrm{Fix}(g)| (|K| - 1) \le (|K|^{d-1} - 1) + (|K| - 1)$
   (in particular $|\mathrm{Fix}(g)| \le 2$ at $d = 2$).
3. **Semilinear Galois descent and fixed-point dichotomy**: via Dedekind linear independence of
   automorphisms, Hilbert's Theorem 90, and finite-group norm surjectivity, every nonidentity
   $g \in \mathrm{P\Gamma L}_d(K)$ ($d \ge 2$) either satisfies the linear upper bound (when
   $g^r \ne 1$ for $r = \mathrm{ord}(\sigma)$) or fixes a projective $K_0$-form of dimension $d$
   of exact size $(q_0^d - 1) / (q_0 - 1)$ with $q_0^r = |K|$ and $r \ge 2$.
4. **Fixed-point-ratio consequences and $\mathrm{PSL}_2(K)$ socle theorem**: strict bound
   $\mathrm{fpr}(g) < 1/3$ when $|K| \ge 4$, $d \ge 3$, and $(d, |K|) \ne (3, 4)$ (in particular
   at $|K| = 4$, $d \ge 4$), impossibility of $\mathrm{fpr}(g) = 1/3$ at $|K| = 3$ ($d \ge 2$),
   $|K| = 2$ ($d \ge 3$), and whenever $|\mathbb{P}_K(K^d)| > 276$, together with
   $\mathrm{Soc}(H) \simeq^* \mathrm{PSL}_2(K)$ for
   $\mathrm{PSL}_2(K) \le H \le \mathrm{P\Gamma L}_2(K)$ when $|K| \ge 4$.

## Main declarations

- `Projectivization.natCard_fin_mul_sub_one`, `Projectivization.natCard_fin`,
  `Projectivization.natCard_fin_two`.
- `Matrix.ProjectiveGammaLinearGroup.rightHom`,
  `Matrix.ProjectiveGammaLinearGroup.natCard_fixedBy_linear_mul_sub_one`,
  `Matrix.ProjectiveGammaLinearGroup.natCard_fixedBy_linear_mul_sub_one_le`,
  `Matrix.ProjectiveGammaLinearGroup.natCard_fixedBy_linear_finTwo_le`.
- `Matrix.ProjectiveGammaLinearGroup.fixedBy_dichotomy`,
  `Matrix.ProjectiveGammaLinearGroup.projective_finTwo_fixedBy_dichotomy`,
  `Matrix.ProjectiveGammaLinearGroup.projective_finTwo_involution_fixedBy_dichotomy`.
- `Matrix.ProjectiveGammaLinearGroup.projective_fpr_lt_one_third_of_three_le`,
  `Matrix.ProjectiveGammaLinearGroup.projective_fpr_lt_one_third_of_card_four`,
  `Matrix.ProjectiveGammaLinearGroup.projective_fpr_ne_one_third_of_card_three`,
  `Matrix.ProjectiveGammaLinearGroup.projective_fpr_ne_one_third_of_card_two`,
  `Matrix.ProjectiveGammaLinearGroup.projective_fpr_ne_one_third_of_gt_276`.
- `Matrix.ProjectiveSpecialLinearGroup.instNormalRangeToProjectiveGammaLinear`,
  `Matrix.ProjectiveGammaLinearGroup.socle_of_psl_le_projectiveGamma_finTwo`.

## References

* Benjamin Marsh, *Cyclic Shuffle Groups: Universal Two-Transitivity and Complete
  Classification*, arXiv:2608.12526 (2026) (source licensed under CC BY 4.0).
-/

public section

/-! ### Section 1: Cardinality of $\mathbb{P}_K(K^d)$ over a finite field -/

namespace Projectivization

/-- Fraction-free cardinality identity $|\mathbb{P}_K(K^d)| (|K| - 1) = |K|^d - 1$ over a finite
field $K$. -/
theorem natCard_fin_mul_sub_one (K : Type*) [Field K] (d : ℕ) :
    Nat.card (Projectivization K (Fin d → K)) * (Nat.card K - 1) = Nat.card K ^ d - 1 := by
  rw [← Projectivization.card K (Fin d → K), Nat.card_fun, Nat.card_fin]

/-- Geometric-sum cardinality formula $|\mathbb{P}_K(K^d)| = \sum_{i < d} |K|^i$ over a finite
field $K$. -/
theorem natCard_fin (K : Type*) [Field K] [Finite K] (d : ℕ) :
    Nat.card (Projectivization K (Fin d → K)) = ∑ i ∈ Finset.range d, Nat.card K ^ i :=
  Projectivization.card_of_finrank K (Fin d → K) (Module.finrank_fin_fun K)

/-- Projective-line cardinality formula $|\mathbb{P}_K(K^2)| = |K| + 1$ over a finite field $K$. -/
theorem natCard_fin_two (K : Type*) [Field K] [Finite K] :
    Nat.card (Projectivization K (Fin 2 → K)) = Nat.card K + 1 :=
  Projectivization.card_of_finrank_two K (Fin 2 → K) (Module.finrank_fin_fun K)

end Projectivization

/-! ### Section 2: Fixed points of linear elements in $\mathrm{P\Gamma L}_d(K)$ -/

namespace Matrix.ProjectiveGammaLinearGroup

/-- Canonical field-automorphism projection $\mathrm{P\Gamma L}_d(K) \to \mathrm{Aut}(K)$
descending `SemidirectProduct.rightHom` modulo scalar transformations. -/
def rightHom (d : ℕ) (K : Type*) [CommRing K] :
    ProjectiveGammaLinearGroup d K →* RingAut K :=
  QuotientGroup.lift (gammaScalarSubgroup d K) SemidirectProduct.rightHom fun g hg ↦ by
    obtain ⟨u, rfl⟩ : ∃ u : Kˣ, scalarToGammaLinear d K u = g := hg
    rfl

/-- Evaluation of `ProjectiveGammaLinearGroup.rightHom` on `mkProjectiveGammaLinear`. -/
@[simp, grind =]
theorem rightHom_mk {d : ℕ} {K : Type*} [CommRing K] (g : GammaLinearGroup d K) :
    rightHom d K (mkProjectiveGammaLinear d K g) = g.right := by
  change QuotientGroup.lift (gammaScalarSubgroup d K) SemidirectProduct.rightHom _
      (QuotientGroup.mk' (gammaScalarSubgroup d K) g) = g.right
  rw [QuotientGroup.mk'_apply, QuotientGroup.lift_mk', SemidirectProduct.rightHom_eq_right]

/-- Linear elements lie in the kernel of `ProjectiveGammaLinearGroup.rightHom`. -/
@[grind =]
theorem rightHom_linearToProjectiveGamma {d : ℕ} {K : Type*} [CommRing K] (A : GL (Fin d) K) :
    rightHom d K (linearToProjectiveGamma d K A) = 1 := by
  rw [linearToProjectiveGamma_apply, rightHom_mk, linearToGammaLinear_right]

/-- An element of $\mathrm{P\Gamma L}_d(K)$ lies in the kernel of `rightHom` if and only if it lies
in the range of `linearToProjectiveGamma`. -/
theorem mem_range_linearToProjectiveGamma_iff {d : ℕ} {K : Type*} [CommRing K]
    {g : ProjectiveGammaLinearGroup d K} :
    g ∈ (linearToProjectiveGamma d K).range ↔ rightHom d K g = 1 := by
  refine ⟨fun ⟨A, hA⟩ ↦ hA ▸ rightHom_linearToProjectiveGamma A, fun h ↦ ?_⟩
  induction g using QuotientGroup.induction_on with | H ĝ =>
  have hmk : (ĝ : ProjectiveGammaLinearGroup d K) = mkProjectiveGammaLinear d K ĝ := rfl
  rw [hmk, rightHom_mk] at h
  exact ⟨ĝ.left, by
    rw [hmk, linearToProjectiveGamma_apply]
    exact congrArg (mkProjectiveGammaLinear d K) (SemidirectProduct.ext rfl h.symm)⟩

private lemma linear_smul_mk_eq_self_iff {d : ℕ} {K : Type*} [Field K] (A : GL (Fin d) K)
    {v : Fin d → K} (hv : v ≠ 0) :
    linearToProjectiveGamma d K A • Projectivization.mk K v hv = Projectivization.mk K v hv ↔
      ∃ μ : Kˣ, v ∈ Module.End.eigenspace (Matrix.toLin' A.val) (μ : K) := by
  rw [linearToProjectiveGamma_smul_mk, Projectivization.mk_eq_mk_iff]
  refine ⟨fun ⟨a, ha⟩ ↦ ⟨a, ?_⟩, fun ⟨μ, hμ⟩ ↦ ⟨μ, ?_⟩⟩
  · rw [Module.End.mem_eigenspace_iff, Matrix.toLin'_apply', Matrix.mulVecLin_apply]
    exact ha.symm
  · rw [Module.End.mem_eigenspace_iff, Matrix.toLin'_apply', Matrix.mulVecLin_apply] at hμ
    exact hμ.symm

private lemma eigenspace_units_unique {d : ℕ} {K : Type*} [Field K] (A : GL (Fin d) K)
    {v : Fin d → K} (hv : v ≠ 0) {μ₁ μ₂ : Kˣ}
    (h₁ : v ∈ Module.End.eigenspace (Matrix.toLin' A.val) (μ₁ : K))
    (h₂ : v ∈ Module.End.eigenspace (Matrix.toLin' A.val) (μ₂ : K)) : μ₁ = μ₂ := by
  rw [Module.End.mem_eigenspace_iff] at h₁ h₂
  have heq : (μ₁ : K) • v = (μ₂ : K) • v := h₁.symm.trans h₂
  obtain ⟨i, hi⟩ : ∃ i : Fin d, v i ≠ 0 := Function.ne_iff.mp hv
  exact Units.ext (mul_right_cancel₀ hi
    (by simpa only [Pi.smul_apply, smul_eq_mul] using congrFun heq i))

private lemma nonempty_fixedByLinearEquivSigmaEigenspace {d : ℕ} {K : Type*} [Field K]
    (A : GL (Fin d) K) :
    Nonempty
      (MulAction.fixedBy (Projectivization K (Fin d → K)) (linearToProjectiveGamma d K A) ≃
        Σ μ : Kˣ, Projectivization K (Module.End.eigenspace (Matrix.toLin' A.val) (μ : K))) := by
  let E := fun μ : Kˣ ↦ Module.End.eigenspace (Matrix.toLin' A.val) (μ : K)
  let fromSigma : (Σ μ : Kˣ, Projectivization K (E μ)) →
      MulAction.fixedBy (Projectivization K (Fin d → K)) (linearToProjectiveGamma d K A) :=
    fun ⟨μ, y⟩ ↦
      ⟨Projectivization.map (E μ).subtype (Submodule.injective_subtype (E μ)) y, by
        induction y using Projectivization.ind with | h w hw =>
        rw [MulAction.mem_fixedBy, Projectivization.map_mk]
        exact (linear_smul_mk_eq_self_iff A (fun h0 ↦ hw (Subtype.ext h0))).mpr ⟨μ, w.property⟩⟩
  have hfrom_inj : Function.Injective fromSigma := by
    rintro ⟨μ₁, y₁⟩ ⟨μ₂, y₂⟩ hy
    induction y₁ using Projectivization.ind with | h w₁ hw₁ =>
    induction y₂ using Projectivization.ind with | h w₂ hw₂ =>
    have hw₁_val : (w₁ : Fin d → K) ≠ 0 := fun h0 ↦ hw₁ (Subtype.ext h0)
    have hw₂_val : (w₂ : Fin d → K) ≠ 0 := fun h0 ↦ hw₂ (Subtype.ext h0)
    have hmk : Projectivization.mk K w₁.val hw₁_val = Projectivization.mk K w₂.val hw₂_val := by
      have hy1 := congrArg Subtype.val hy
      dsimp only [fromSigma] at hy1
      rwa [Projectivization.map_mk, Projectivization.map_mk] at hy1
    obtain ⟨a, ha⟩ := (Projectivization.mk_eq_mk_iff K w₁.val w₂.val hw₁_val hw₂_val).mp hmk
    have hmem2 : w₁.val ∈ E μ₂ := by
      rw [← ha, Units.smul_def]; exact (E μ₂).smul_mem (a : K) w₂.property
    have hμ : μ₁ = μ₂ := eigenspace_units_unique A hw₁_val w₁.property hmem2
    subst hμ
    congr 1
    exact (Projectivization.mk_eq_mk_iff K w₁ w₂ hw₁ hw₂).mpr ⟨a, Subtype.ext ha⟩
  have hfrom_surj : Function.Surjective fromSigma := fun x ↦ by
    let v := x.val.rep
    have hv : v ≠ 0 := x.val.rep_ne_zero
    have hfix : linearToProjectiveGamma d K A • Projectivization.mk K v hv =
        Projectivization.mk K v hv := by
      have hrep : Projectivization.mk K v hv = x.val := Projectivization.mk_rep x.val
      rw [hrep]; exact x.property
    obtain ⟨μ, hμ⟩ := (linear_smul_mk_eq_self_iff A hv).mp hfix
    refine ⟨⟨μ, Projectivization.mk K (⟨v, hμ⟩ : E μ) (fun h0 ↦ hv (congrArg Subtype.val h0))⟩,
      Subtype.ext ?_⟩
    dsimp only [fromSigma]
    rw [Projectivization.map_mk]
    exact Projectivization.mk_rep x.val
  exact ⟨(Equiv.ofBijective fromSigma ⟨hfrom_inj, hfrom_surj⟩).symm⟩

/-- **Linear fixed-point formula**: for $A \in \mathrm{GL}_d(K)$ over a finite field $K$,
$|\mathrm{Fix}_{\mathbb{P}_K(K^d)}([A])| (|K| - 1) =
\sum_{\mu \in K^\times} (|K|^{\dim E_\mu(A)} - 1)$. -/
theorem natCard_fixedBy_linear_mul_sub_one {d : ℕ} {K : Type*} [Field K] [Fintype K]
    [DecidableEq K] (A : GL (Fin d) K) :
    Nat.card (MulAction.fixedBy (Projectivization K (Fin d → K))
        (linearToProjectiveGamma d K A)) * (Nat.card K - 1) =
      ∑ μ : Kˣ,
        (Nat.card K ^ Module.finrank K (Module.End.eigenspace (Matrix.toLin' A.val) (μ : K)) -
          1) := by
  let E := fun μ : Kˣ ↦ Module.End.eigenspace (Matrix.toLin' A.val) (μ : K)
  have hcard_sigma :
      Nat.card (MulAction.fixedBy (Projectivization K (Fin d → K))
          (linearToProjectiveGamma d K A)) =
        ∑ μ : Kˣ, Nat.card (Projectivization K (E μ)) := by
    obtain ⟨eqv⟩ := nonempty_fixedByLinearEquivSigmaEigenspace A
    rw [Nat.card_congr eqv, Nat.card_sigma]
  rw [hcard_sigma, Finset.sum_mul]
  refine Finset.sum_congr rfl fun μ _ ↦ ?_
  rw [← Projectivization.card K (E μ)]
  let e : E μ ≃ₗ[K] (Fin (Module.finrank K (E μ)) → K) :=
    LinearEquiv.ofFinrankEq _ _ (Module.finrank_fin_fun K).symm
  rw [Nat.card_congr e.toEquiv, Nat.card_fun, Nat.card_fin]

private lemma pow_sub_one_add_le {q a b : ℕ} (hq : 1 ≤ q) :
    (q ^ a - 1) + (q ^ b - 1) ≤ q ^ (a + b) - 1 := by
  have ha : 1 ≤ q ^ a := Nat.one_le_pow a q hq
  have hb : 1 ≤ q ^ b := Nat.one_le_pow b q hq
  have hexp : q ^ (a + b) + 1 = (q ^ a - 1) * (q ^ b - 1) + q ^ a + q ^ b := by
    rw [pow_add]; zify [ha, hb]; ring
  omega

private lemma sum_pow_sub_one_le_pow_sum {ι : Type*} (s : Finset ι) {q : ℕ} (hq : 1 ≤ q)
    (u : ι → ℕ) : ∑ i ∈ s, (q ^ u i - 1) ≤ q ^ (∑ i ∈ s, u i) - 1 := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert a s ha ih =>
    rw [Finset.sum_insert ha, Finset.sum_insert ha]
    exact (Nat.add_le_add_left ih _).trans (pow_sub_one_add_le hq)

private lemma sum_pow_sub_one_le_convex {ι : Type*} [Fintype ι] {q d : ℕ} (hq : 2 ≤ q)
    (hd : 2 ≤ d) (u : ι → ℕ) (hsum : ∑ i : ι, u i ≤ d) (hub : ∀ i : ι, u i ≤ d - 1) :
    ∑ i : ι, (q ^ u i - 1) ≤ (q ^ (d - 1) - 1) + (q - 1) := by
  classical
  have hq1 : 1 ≤ q := by omega
  by_cases hlt : ∑ i : ι, u i ≤ d - 1
  · calc ∑ i : ι, (q ^ u i - 1)
      _ ≤ q ^ (∑ i : ι, u i) - 1 := sum_pow_sub_one_le_pow_sum Finset.univ hq1 u
      _ ≤ q ^ (d - 1) - 1 := Nat.sub_le_sub_right (Nat.pow_le_pow_right hq1 hlt) 1
      _ ≤ (q ^ (d - 1) - 1) + (q - 1) := Nat.le_add_right _ _
  · have heq : ∑ i : ι, u i = d := by omega
    have hex : ∃ i₀ : ι, 1 ≤ u i₀ := by
      by_contra hall
      push Not at hall
      have h0 : ∑ i : ι, u i = 0 := Finset.sum_eq_zero fun i _ ↦ by have := hall i; omega
      omega
    obtain ⟨i₀, hi₀⟩ := hex
    set a := u i₀
    have ha_le : a ≤ d - 1 := hub i₀
    have hrest_sum : ∑ i ∈ Finset.univ.erase i₀, u i = d - a := by
      have hsplit := Finset.add_sum_erase Finset.univ u (Finset.mem_univ i₀)
      omega
    rw [(Finset.add_sum_erase Finset.univ (fun i ↦ q ^ u i - 1) (Finset.mem_univ i₀)).symm]
    change (q ^ a - 1) + ∑ i ∈ Finset.univ.erase i₀, (q ^ u i - 1) ≤ (q ^ (d - 1) - 1) + (q - 1)
    have hrest_le : ∑ i ∈ Finset.univ.erase i₀, (q ^ u i - 1) ≤ q ^ (d - a) - 1 := by
      rw [← hrest_sum]
      exact sum_pow_sub_one_le_pow_sum (Finset.univ.erase i₀) hq1 u
    refine (Nat.add_le_add_left hrest_le _).trans ?_
    have hqa : q ≤ q ^ a := by simpa only [pow_one] using Nat.pow_le_pow_right hq1 hi₀
    have hqa1 : 1 ≤ q ^ a := Nat.one_le_pow _ _ hq1
    have hqb : 1 ≤ q ^ (d - 1 - a) := Nat.one_le_pow _ _ hq1
    have hqd1 : 1 ≤ q ^ (d - 1) := Nat.one_le_pow _ _ hq1
    have hqda : 1 ≤ q ^ (d - a) := Nat.one_le_pow _ _ hq1
    have hqd1_eq : q ^ (d - 1) = q ^ a * q ^ (d - 1 - a) := by
      rw [← pow_add, show a + (d - 1 - a) = d - 1 by omega]
    have hqda_eq : q ^ (d - a) = q * q ^ (d - 1 - a) := by
      calc q ^ (d - a) = q ^ (1 + (d - 1 - a)) := by rw [show 1 + (d - 1 - a) = d - a by omega]
        _ = q * q ^ (d - 1 - a) := by rw [pow_add, pow_one]
    zify [hq1, hqa1, hqda, hqd1]
    zify [hqa, hqb, hqd1, hqda] at hqd1_eq hqda_eq
    have hnonneg : (0 : ℤ) ≤ ((q : ℤ) ^ a - (q : ℤ)) * ((q : ℤ) ^ (d - 1 - a) - 1) :=
      mul_nonneg (sub_nonneg.mpr (by exact_mod_cast hqa)) (sub_nonneg.mpr (by exact_mod_cast hqb))
    linarith

/-- **Linear fixed-point upper bound**: for $d \ge 2$ and any nonidentity linear element
$g = \mathrm{linearToProjectiveGamma}\,d\,K\,A \ne 1$ over a finite field $K$,
$|\mathrm{Fix}(g)| (|K| - 1) \le (|K|^{d-1} - 1) + (|K| - 1)$. -/
theorem natCard_fixedBy_linear_mul_sub_one_le {d : ℕ} {K : Type*} [Field K] [Finite K]
    (hd : 2 ≤ d) {A : GL (Fin d) K} (hA : linearToProjectiveGamma d K A ≠ 1) :
    Nat.card (MulAction.fixedBy (Projectivization K (Fin d → K))
        (linearToProjectiveGamma d K A)) * (Nat.card K - 1) ≤
      (Nat.card K ^ (d - 1) - 1) + (Nat.card K - 1) := by
  classical
  have := Fintype.ofFinite K
  rw [natCard_fixedBy_linear_mul_sub_one]
  let E := fun μ : Kˣ ↦ Module.End.eigenspace (Matrix.toLin' A.val) (μ : K)
  have hind : iSupIndep E :=
    (Module.End.eigenspaces_iSupIndep (Matrix.toLin' A.val)).comp Units.val_injective
  have hsum : ∑ μ : Kˣ, Module.finrank K (E μ) ≤ d := by
    rw [← TauCeti.finrank_iSup_eq_sum_finrank_of_iSupIndep hind]
    exact (Submodule.finrank_le _).trans_eq (Module.finrank_fin_fun K)
  have hub : ∀ μ : Kˣ, Module.finrank K (E μ) ≤ d - 1 := fun μ ↦ by
    have hne_top : E μ ≠ ⊤ := fun htop ↦ hA <| by
      rw [linearToProjectiveGamma_apply]
      change QuotientGroup.mk' (gammaScalarSubgroup d K) (linearToGammaLinear d K A) = 1
      rw [QuotientGroup.mk'_apply, QuotientGroup.eq_one_iff]
      refine ⟨μ, SemidirectProduct.ext ?_ rfl⟩
      ext i j
      have hej : Pi.single j (1 : K) ∈ E μ := htop ▸ Submodule.mem_top
      rw [Module.End.mem_eigenspace_iff, Matrix.toLin'_apply', Matrix.mulVecLin_apply] at hej
      have hcol := congrFun hej i
      rw [Matrix.mulVec_single_one, Matrix.col_apply] at hcol
      change Matrix.scalar (Fin d) (μ : K) i j = A.val i j
      rw [Matrix.scalar_apply, Matrix.diagonal_apply]
      simpa only [Pi.smul_apply, smul_eq_mul, Pi.single_apply, mul_ite, mul_one, mul_zero] using
        hcol.symm
    have hlt : Module.finrank K (E μ) < Module.finrank K (Fin d → K) := Submodule.finrank_lt hne_top
    rw [Module.finrank_fin_fun] at hlt
    omega
  exact sum_pow_sub_one_le_convex Finite.one_lt_card hd (fun μ ↦ Module.finrank K (E μ)) hsum hub

/-- Every nonidentity linear element of $\mathrm{P\Gamma L}_2(K)$ fixes at most $2$ points of
$\mathbb{P}_K(K^2)$. -/
theorem natCard_fixedBy_linear_finTwo_le {K : Type*} [Field K] [Finite K] {A : GL (Fin 2) K}
    (hA : linearToProjectiveGamma 2 K A ≠ 1) :
    Nat.card (MulAction.fixedBy (Projectivization K (Fin 2 → K))
      (linearToProjectiveGamma 2 K A)) ≤ 2 := by
  have hq : 2 ≤ Nat.card K := Finite.one_lt_card
  have hle := natCard_fixedBy_linear_mul_sub_one_le (by decide : 2 ≤ 2) hA
  simp only [Nat.reduceSub, pow_one] at hle
  have hmul : Nat.card (MulAction.fixedBy (Projectivization K (Fin 2 → K))
      (linearToProjectiveGamma 2 K A)) * (Nat.card K - 1) ≤ 2 * (Nat.card K - 1) := by omega
  exact Nat.le_of_mul_le_mul_right hmul (by omega)

/-! ### Section 3: Semilinear Galois descent, Hilbert 90, and fixed-point dichotomy -/

section SemilinearGaloisDescent

private lemma ringAut_pow_injOn_fin {K : Type*} [Field K] {σ : RingAut K} {r : ℕ}
    (hr : orderOf σ = r) :
    Function.Injective (fun j : Fin r ↦ ((σ ^ j.val).toRingHom.toMonoidHom : K →* K)) := by
  intro i j hij
  have heq : σ ^ i.val = σ ^ j.val := RingEquiv.ext fun x ↦ DFunLike.congr_fun hij x
  exact Fin.ext ((pow_injOn_Iio_orderOf.eq_iff (hr ▸ i.isLt) (hr ▸ j.isLt)).mp heq)

private lemma linearIndependent_ringAut_powers {K : Type*} [Field K] {σ : RingAut K} {r : ℕ}
    (hr : orderOf σ = r) :
    LinearIndependent K (fun j : Fin r ↦ fun x : K ↦ (σ ^ j.val) x) :=
  (linearIndependent_monoidHom K K).comp
    (fun j : Fin r ↦ ((σ ^ j.val).toRingHom.toMonoidHom : K →* K)) (ringAut_pow_injOn_fin hr)

private def cyclicNormSeq {K : Type*} [Field K] (σ : RingAut K) (c : K) : ℕ → K
  | 0 => 1
  | j + 1 => c * σ (cyclicNormSeq σ c j)

private lemma cyclicNormSeq_eq_prod {K : Type*} [Field K] (σ : RingAut K) (c : K) :
    ∀ j : ℕ, cyclicNormSeq σ c j = ∏ i ∈ Finset.range j, (σ ^ i) c
  | 0 => rfl
  | j + 1 => by
    rw [cyclicNormSeq, cyclicNormSeq_eq_prod σ c j, map_prod, Finset.prod_range_succ']
    simp only [pow_zero, RingAut.one_apply, mul_comm c]
    congr 1
    refine Finset.prod_congr rfl fun i _ ↦ ?_
    rw [pow_succ', RingAut.mul_apply]

private lemma exists_unit_mul_ringAut_eq_self {K : Type*} [Field K] {σ : RingAut K} {r : ℕ}
    (hr_pos : 1 ≤ r) (hr : orderOf σ = r) {c : Kˣ}
    (hnorm : ∏ i ∈ Finset.range r, (σ ^ i) (c : K) = 1) :
    ∃ b : Kˣ, (c : K) * σ (b : K) = (b : K) := by
  have hlin := linearIndependent_ringAut_powers hr
  let a : Fin r → K := fun j ↦ cyclicNormSeq σ (c : K) j.val
  have ha0 : a ⟨0, hr_pos⟩ = 1 := rfl
  have hcomb_ne : ∑ j : Fin r, a j • (fun x : K ↦ (σ ^ j.val) x) ≠ 0 := fun h0 ↦ by
    have hcoeff := (Fintype.linearIndependent_iff.mp hlin) a h0 ⟨0, hr_pos⟩
    exact one_ne_zero (ha0 ▸ hcoeff)
  obtain ⟨y, hy⟩ : ∃ y : K, (∑ j : Fin r, a j • (fun x : K ↦ (σ ^ j.val) x)) y ≠ 0 :=
    Function.ne_iff.mp hcomb_ne
  simp only [Finset.sum_apply, Pi.smul_apply, smul_eq_mul] at hy
  set bval : K := ∑ j : Fin r, a j * (σ ^ j.val) y
  refine ⟨Units.mk0 bval hy, ?_⟩
  rw [Units.val_mk0]
  dsimp only [bval, a]
  rw [Fin.sum_univ_eq_sum_range (fun j ↦ cyclicNormSeq σ (c : K) j * (σ ^ j) y)]
  change (c : K) * σ (∑ j ∈ Finset.range r, cyclicNormSeq σ (c : K) j * (σ ^ j) y) =
    ∑ j ∈ Finset.range r, cyclicNormSeq σ (c : K) j * (σ ^ j) y
  rw [map_sum, Finset.mul_sum]
  have hstep : ∀ j : ℕ, (c : K) * σ (cyclicNormSeq σ (c : K) j * (σ ^ j) y) =
      cyclicNormSeq σ (c : K) (j + 1) * (σ ^ (j + 1)) y := fun j ↦ by
    rw [map_mul, ← mul_assoc, ← cyclicNormSeq, pow_succ', RingAut.mul_apply]
  simp_rw [hstep]
  obtain ⟨m, rfl⟩ : ∃ m, r = m + 1 := Nat.exists_eq_succ_of_ne_zero (by omega)
  rw [Finset.sum_range_succ, Finset.sum_range_succ' _ m]
  have har : cyclicNormSeq σ (c : K) (m + 1) = 1 :=
    (cyclicNormSeq_eq_prod σ (c : K) (m + 1)).trans hnorm
  have hσr : σ ^ (m + 1) = 1 := hr ▸ pow_orderOf_eq_one σ
  rw [har, hσr, RingAut.one_apply, one_mul, cyclicNormSeq, pow_zero, RingAut.one_apply, one_mul,
    add_comm]

private lemma exists_unit_prod_ringAut_eq_of_fixed {K : Type*} [Field K] [Finite K]
    {σ : RingAut K} {r : ℕ} (hr_pos : 1 ≤ r) (hr : orderOf σ = r) {u : Kˣ}
    (hu : σ (u : K) = (u : K)) :
    ∃ μ : Kˣ, (∏ i ∈ Finset.range r, (σ ^ i) (μ : K)) = (u : K) := by
  classical
  have := Fintype.ofFinite K
  let σu : MulAut Kˣ :=
    { toFun := Units.map σ.toRingHom.toMonoidHom
      invFun := Units.map σ.symm.toRingHom.toMonoidHom
      left_inv := fun x ↦ Units.ext (σ.symm_apply_apply _)
      right_inv := fun x ↦ Units.ext (σ.apply_symm_apply _)
      map_mul' := fun x y ↦ map_mul _ x y }
  have hσu_val : ∀ x : Kˣ, (σu x : K) = σ (x : K) := fun _ ↦ rfl
  let F : Subgroup Kˣ :=
    { carrier := {x : Kˣ | σu x = x}
      one_mem' := map_one σu
      mul_mem' := fun {x y} hx hy ↦ by rw [Set.mem_ofPred_eq, map_mul, hx, hy]
      inv_mem' := fun {x} hx ↦ by rw [Set.mem_ofPred_eq, map_inv, hx] }
  let δ : Kˣ →* Kˣ :=
    { toFun := fun b ↦ b * (σu b)⁻¹
      map_one' := by simp
      map_mul' := fun x y ↦ by
        rw [map_mul, mul_inv]; exact (mul_mul_mul_comm x (σu x)⁻¹ y (σu y)⁻¹).symm }
  have hker_δ : δ.ker = F := by
    ext x
    simp only [MonoidHom.mem_ker, δ, MonoidHom.coe_mk, OneHom.coe_mk, mul_inv_eq_one]
    exact eq_comm
  let N_raw : Kˣ →* Kˣ :=
    { toFun := fun μ ↦ ∏ i ∈ Finset.range r, (σu ^ i) μ
      map_one' := by simp
      map_mul' := fun x y ↦ by simp only [Finset.prod_mul_distrib, map_mul] }
  have hσ_pow_apply : ∀ (i : ℕ) (x : Kˣ), ((σu ^ i) x : K) = (σ ^ i) (x : K) := by
    intro i x
    induction i with
    | zero => simp
    | succ i ih =>
      rw [pow_succ', pow_succ', MulAut.mul_apply, RingAut.mul_apply, hσu_val, ih]
  have hN_mem_F : ∀ μ : Kˣ, N_raw μ ∈ F := fun μ ↦ by
    change σu (∏ i ∈ Finset.range r, (σu ^ i) μ) = ∏ i ∈ Finset.range r, (σu ^ i) μ
    rw [map_prod]
    obtain ⟨m, rfl⟩ : ∃ m, r = m + 1 := Nat.exists_eq_succ_of_ne_zero (by omega)
    have hstep : ∀ i : ℕ, σu ((σu ^ i) μ) = (σu ^ (i + 1)) μ := fun i ↦ by
      rw [pow_succ', MulAut.mul_apply]
    simp_rw [hstep]
    rw [Finset.prod_range_succ, Finset.prod_range_succ' _ m]
    have hσ_ord : σ ^ (m + 1) = 1 := by rw [← hr, pow_orderOf_eq_one]
    have hσur : σu ^ (m + 1) = 1 := by
      ext x; rw [hσ_pow_apply, hσ_ord, RingAut.one_apply, MulAut.one_apply]
    rw [hσur, MulAut.one_apply, pow_zero, MulAut.one_apply, mul_comm]
  let N_hom : Kˣ →* F := N_raw.codRestrict F hN_mem_F
  have hker_N : N_hom.ker = δ.range := by
    ext x
    simp only [MonoidHom.mem_ker, N_hom, MonoidHom.codRestrict_apply, Subtype.ext_iff,
      Subgroup.coe_one, MonoidHom.mem_range]
    refine ⟨fun hx ↦ ?_, fun ⟨b, hb⟩ ↦ ?_⟩
    · have hx_val : ∏ i ∈ Finset.range r, (σ ^ i) (x : K) = 1 := by
        have h1 := congrArg Units.val hx
        simpa only [N_raw, MonoidHom.coe_mk, OneHom.coe_mk, Units.coe_prod, Units.val_one,
          hσ_pow_apply] using h1
      obtain ⟨b, hb⟩ := exists_unit_mul_ringAut_eq_self hr_pos hr hx_val
      refine ⟨b, Units.ext ?_⟩
      change (b : K) * ((σu b)⁻¹).val = (x : K)
      rw [Units.val_inv_eq_inv_val, hσu_val, mul_inv_eq_iff_eq_mul₀ (by simp [b.ne_zero])]
      exact hb.symm
    · rw [← hb]
      change ∏ i ∈ Finset.range r, (σu ^ i) (b * (σu b)⁻¹) = 1
      obtain ⟨m, rfl⟩ : ∃ m, r = m + 1 := Nat.exists_eq_succ_of_ne_zero (by omega)
      have htel : ∀ n : ℕ, ∏ i ∈ Finset.range n, (σu ^ i) (b * (σu b)⁻¹) =
          b * ((σu ^ n) b)⁻¹ := fun n ↦ by
        induction n with
        | zero => simp
        | succ n ih =>
          rw [Finset.prod_range_succ, ih, map_mul, map_inv, pow_succ, MulAut.mul_apply,
            mul_assoc, inv_mul_cancel_left]
      rw [htel (m + 1)]
      have hσ_ord : σ ^ (m + 1) = 1 := by rw [← hr, pow_orderOf_eq_one]
      have hσur : (σu ^ (m + 1)) b = b := by
        apply Units.ext
        rw [hσ_pow_apply, hσ_ord, RingAut.one_apply]
      rw [hσur, mul_inv_cancel]
  have hcard_δ : Nat.card δ.range * Nat.card F = Nat.card Kˣ := by
    rw [← hker_δ, mul_comm]
    simpa only [Nat.card_eq_fintype_card] using Subgroup.card_ker_mul_card_range δ
  have hcard_N : Nat.card δ.range * Nat.card N_hom.range = Nat.card Kˣ := by
    rw [← hker_N]
    simpa only [Nat.card_eq_fintype_card] using Subgroup.card_ker_mul_card_range N_hom
  have hrange_eq : Nat.card N_hom.range = Nat.card F :=
    Nat.mul_left_cancel Nat.card_pos (hcard_N.trans hcard_δ.symm)
  have htop : N_hom.range = ⊤ := Subgroup.eq_top_of_card_eq N_hom.range hrange_eq
  have huF : u ∈ F := Units.ext hu
  obtain ⟨μ, hμ⟩ := MonoidHom.mem_range.mp (htop ▸ Subgroup.mem_top (⟨u, huF⟩ : F))
  refine ⟨μ, ?_⟩
  have hval := congrArg (fun z : F ↦ (z.val : K)) hμ
  simpa only [N_hom, MonoidHom.codRestrict_apply, N_raw, MonoidHom.coe_mk, OneHom.coe_mk,
    Units.coe_prod, hσ_pow_apply] using hval

private lemma gammaLinearGroup_pow_right {d : ℕ} {K : Type*} [CommRing K]
    (g : GammaLinearGroup d K) (n : ℕ) : (g ^ n).right = g.right ^ n :=
  map_pow SemidirectProduct.rightHom g n

private lemma gammaLinearGroup_pow_smul_of_smul_eq {d : ℕ} {K : Type*} [Field K]
    (g : GammaLinearGroup d K) {c : K} {v : Fin d → K} (hv : g • v = c • v) :
    ∀ n : ℕ, (g ^ n) • v = (∏ i ∈ Finset.range n, (g.right ^ i) c) • v
  | 0 => by simp
  | n + 1 => by
    rw [pow_succ', mul_smul, gammaLinearGroup_pow_smul_of_smul_eq g hv n,
      gammaLinearGroup_smul_scalar, hv, smul_smul, Finset.prod_range_succ', map_prod,
      pow_zero, RingAut.one_apply]
    congr 1; congr 1
    exact Finset.prod_congr rfl fun i _ ↦ by rw [pow_succ', RingAut.mul_apply]

private lemma scalar_mul_gammaLinearGroup_pow_smul {d : ℕ} {K : Type*} [CommRing K]
    (g : GammaLinearGroup d K) (μ : Kˣ) (v : Fin d → K) :
    ∀ n : ℕ, ((scalarToGammaLinear d K μ * g) ^ n) • v =
      (∏ i ∈ Finset.range n, (g.right ^ i) (μ : K)) • ((g ^ n) • v)
  | 0 => by simp
  | n + 1 => by
    rw [pow_succ', mul_smul, scalar_mul_gammaLinearGroup_pow_smul g μ v n, mul_smul,
      gammaLinearGroup_smul_scalar, scalarToGammaLinear_smul, smul_smul, mul_comm (μ : K),
      ← mul_smul, ← pow_succ', Finset.prod_range_succ', map_prod, pow_zero, RingAut.one_apply]
    congr 1; congr 1
    exact Finset.prod_congr rfl fun i _ ↦ by rw [pow_succ', RingAut.mul_apply]

private lemma gammaLinearGroup_ext_of_smul {d : ℕ} {K : Type*} [CommRing K]
    {g₁ g₂ : GammaLinearGroup d K} (hr : g₁.right = g₂.right)
    (hsmul : ∀ v : Fin d → K, g₁ • v = g₂ • v) : g₁ = g₂ := by
  refine SemidirectProduct.ext ?_ hr
  ext i j
  let ej : Fin d → K := Pi.single j 1
  have hej := congrFun (hsmul ej) i
  have h1 : ∀ g : GammaLinearGroup d K, (g • ej) i = g.left.val i j := fun g ↦ by
    rw [gammaLinearGroup_smul_def, show (fun k : Fin d ↦ g.right (ej k)) =
      ej from funext fun k ↦ by by_cases hkj : k = j <;> simp [ej, hkj],
      Matrix.mulVec_single_one, Matrix.col_apply]
  rwa [h1, h1] at hej

private lemma mem_fixedPoints_zpowers_iff {K : Type*} [Field K] (σ : RingAut K) (x : K) :
    x ∈ FixedPoints.subfield (Subgroup.zpowers σ) K ↔ σ x = x := by
  refine ⟨fun hx ↦ hx ⟨σ, Subgroup.mem_zpowers σ⟩, fun hx ⟨τ, hτ⟩ ↦ ?_⟩
  obtain ⟨k, rfl⟩ := Subgroup.mem_zpowers_iff.mp hτ
  have hpos : ∀ n : ℕ, (σ ^ n) x = x := fun n ↦ by
    induction n with
    | zero => rfl
    | succ n ih => rw [pow_succ', RingAut.mul_apply, ih, hx]
  cases k with
  | ofNat n => exact hpos n
  | negSucc n =>
    change (σ ^ (n + 1))⁻¹ x = x
    exact (σ ^ (n + 1)).symm_apply_eq.mpr (hpos (n + 1)).symm

private def semilinearFixedSubmodule {d : ℕ} {K : Type*} [Field K] (h : GammaLinearGroup d K) :
    Submodule (FixedPoints.subfield (Subgroup.zpowers h.right) K) (Fin d → K) where
  carrier := {w : Fin d → K | h • w = w}
  zero_mem' := gammaLinearGroup_smul_zero h
  add_mem' {u v} hu hv := by rw [Set.mem_ofPred_eq, gammaLinearGroup_smul_add, hu, hv]
  smul_mem' c w hw := by
    change h • ((c : K) • w) = (c : K) • w
    rw [gammaLinearGroup_smul_scalar, (mem_fixedPoints_zpowers_iff h.right c.val).mp c.property, hw]

private lemma linearIndependent_coe_of_semilinearFixed {d : ℕ} {K : Type*} [Field K]
    (h : GammaLinearGroup d K) :
    ∀ (m : ℕ) (b : Fin m → semilinearFixedSubmodule h),
      LinearIndependent (FixedPoints.subfield (Subgroup.zpowers h.right) K) b →
        LinearIndependent K (fun i : Fin m ↦ (b i : Fin d → K))
  | 0, b, _ => linearIndependent_empty_type
  | m + 1, b, hb => by
    have hb_succ : LinearIndependent (FixedPoints.subfield (Subgroup.zpowers h.right) K)
        (b ∘ Fin.succ) := hb.comp Fin.succ (Fin.succ_injective m)
    have ih := linearIndependent_coe_of_semilinearFixed h m (b ∘ Fin.succ) hb_succ
    rw [Fintype.linearIndependent_iff]
    intro f hf
    by_cases hf0 : f 0 = 0
    · have hrest : ∑ j : Fin m, f j.succ • (b j.succ : Fin d → K) = 0 := by
        simpa only [Fin.sum_univ_succ, hf0, zero_smul, zero_add] using hf
      have hj := Fintype.linearIndependent_iff.mp ih (fun j ↦ f j.succ) hrest
      intro i
      exact Fin.cases hf0 hj i
    · exfalso
      let g : Fin (m + 1) → K := fun i ↦ (f 0)⁻¹ * f i
      have hg0 : g 0 = 1 := inv_mul_cancel₀ hf0
      have hsum_g : ∑ i : Fin (m + 1), g i • (b i : Fin d → K) = 0 := by
        have hmul : (f 0)⁻¹ • ∑ i : Fin (m + 1), f i • (b i : Fin d → K) = 0 := by
          rw [hf, smul_zero]
        simpa only [Finset.smul_sum, smul_smul, g] using hmul
      have hsmul_sum : ∀ (s : Finset (Fin (m + 1))) (φ : Fin (m + 1) → Fin d → K),
          h • (∑ i ∈ s, φ i) = ∑ i ∈ s, h • φ i := by
        intro s φ
        classical
        induction s using Finset.induction_on with
        | empty => exact gammaLinearGroup_smul_zero h
        | insert a s ha ihs => rw [Finset.sum_insert ha, Finset.sum_insert ha,
            gammaLinearGroup_smul_add, ihs]
      have hb_fix : ∀ x : Fin (m + 1), h • (b x : Fin d → K) = (b x : Fin d → K) :=
        fun x ↦ (b x).property
      have hsum_h : ∑ i : Fin (m + 1), h.right (g i) • (b i : Fin d → K) = 0 := by
        have h0 : h • (∑ i : Fin (m + 1), g i • (b i : Fin d → K)) = 0 := by
          rw [hsum_g, gammaLinearGroup_smul_zero]
        rw [hsmul_sum] at h0
        simpa only [gammaLinearGroup_smul_scalar, hb_fix] using h0
      have hdiff : ∑ i : Fin (m + 1), (g i - h.right (g i)) • (b i : Fin d → K) = 0 := by
        simp_rw [sub_smul, Finset.sum_sub_distrib, hsum_g, hsum_h, sub_zero]
      have hdiff0 : g 0 - h.right (g 0) = 0 := by rw [hg0, map_one, sub_self]
      have hdiff_succ :
          ∑ j : Fin m, (g j.succ - h.right (g j.succ)) • (b j.succ : Fin d → K) = 0 := by
        simpa only [Fin.sum_univ_succ, hdiff0, zero_smul, zero_add] using hdiff
      have hj_eq := Fintype.linearIndependent_iff.mp ih
        (fun j ↦ g j.succ - h.right (g j.succ)) hdiff_succ
      have hg_fixed : ∀ i : Fin (m + 1),
          g i ∈ FixedPoints.subfield (Subgroup.zpowers h.right) K := fun i ↦ by
        rw [mem_fixedPoints_zpowers_iff]
        refine Fin.cases ?_ (fun j ↦ (sub_eq_zero.mp (hj_eq j)).symm) i
        rw [hg0, map_one]
      let g₀ : Fin (m + 1) → FixedPoints.subfield (Subgroup.zpowers h.right) K :=
        fun i ↦ ⟨g i, hg_fixed i⟩
      have hsum_K₀ : ∑ i : Fin (m + 1), g₀ i • b i = 0 :=
        Subtype.ext ((Submodule.coe_sum _ _ _).trans
          ((Finset.sum_congr rfl fun _ _ ↦ rfl).trans hsum_g))
      have hg₀_zero := (Fintype.linearIndependent_iff.mp hb) g₀ hsum_K₀ 0
      have h01 : (1 : K) = 0 := by rw [← hg0]; exact congrArg Subtype.val hg₀_zero
      exact one_ne_zero h01

private lemma span_semilinearFixedSubmodule_eq_top {d : ℕ} {K : Type*} [Field K]
    {h : GammaLinearGroup d K} {r : ℕ} (hr_pos : 1 ≤ r) (hr : orderOf h.right = r)
    (hpow : h ^ r = 1) :
    Submodule.span K (semilinearFixedSubmodule h : Set (Fin d → K)) = ⊤ := by
  classical
  by_contra hne_top
  let W := Submodule.span K (semilinearFixedSubmodule h : Set (Fin d → K))
  have hnt : Nontrivial ((Fin d → K) ⧸ W) := Submodule.Quotient.nontrivial_iff.mpr hne_top
  obtain ⟨q, hq⟩ := exists_ne (0 : (Fin d → K) ⧸ W)
  let bQ := Module.Basis.ofVectorSpace K ((Fin d → K) ⧸ W)
  have hrepr_ne : bQ.repr q ≠ 0 := fun h0 ↦ hq (bQ.repr.injective (h0.trans (map_zero _).symm))
  obtain ⟨idx, hidx⟩ := Finsupp.ne_iff.mp hrepr_ne
  let φ : (Fin d → K) →ₗ[K] K := (bQ.coord idx).comp W.mkQ
  obtain ⟨v, rfl⟩ := Submodule.Quotient.mk_surjective W q
  have hφv : φ v ≠ 0 := hidx
  have hφW : ∀ w ∈ semilinearFixedSubmodule h, φ w = 0 := fun w hw ↦ by
    change bQ.coord idx (W.mkQ w) = 0
    rw [W.mkQ_apply, (Submodule.Quotient.mk_eq_zero W).mpr (Submodule.subset_span hw), map_zero]
  have hsmul_sum : ∀ (y : K),
      h • (∑ j ∈ Finset.range r, (h ^ j) • (y • v)) =
        ∑ j ∈ Finset.range r, (h ^ j) • (y • v) := fun y ↦ by
    have hdist : ∀ (s : Finset ℕ) (f : ℕ → Fin d → K),
        h • (∑ j ∈ s, f j) = ∑ j ∈ s, h • f j := by
      intro s f
      induction s using Finset.induction_on with
      | empty => exact gammaLinearGroup_smul_zero h
      | insert a s ha ihs =>
        rw [Finset.sum_insert ha, Finset.sum_insert ha, gammaLinearGroup_smul_add, ihs]
    rw [hdist]
    have hstep : ∀ j : ℕ, h • ((h ^ j) • (y • v)) = (h ^ (j + 1)) • (y • v) := fun j ↦ by
      rw [← mul_smul, ← pow_succ']
    simp_rw [hstep]
    obtain ⟨m, rfl⟩ : ∃ m, r = m + 1 := Nat.exists_eq_succ_of_ne_zero (by omega)
    rw [Finset.sum_range_succ, Finset.sum_range_succ' _ m, hpow, pow_zero, add_comm]
  have hcomb_zero : ∑ j : Fin r, φ ((h ^ j.val) • v) • (fun y : K ↦ (h.right ^ j.val) y) = 0 := by
    ext y
    simp only [Finset.sum_apply, Pi.smul_apply, smul_eq_mul, Pi.zero_apply]
    have hmem : (∑ j ∈ Finset.range r, (h ^ j) • (y • v)) ∈ semilinearFixedSubmodule h :=
      hsmul_sum y
    have h0 := hφW _ hmem
    rw [map_sum, ← Fin.sum_univ_eq_sum_range] at h0
    rw [← h0]
    refine Finset.sum_congr rfl fun j _ ↦ ?_
    rw [gammaLinearGroup_smul_scalar, gammaLinearGroup_pow_right, LinearMap.map_smul, smul_eq_mul,
      mul_comm]
  have hlin := linearIndependent_ringAut_powers hr
  have hcoeff0 := (Fintype.linearIndependent_iff.mp hlin)
    (fun j : Fin r ↦ φ ((h ^ j.val) • v)) hcomb_zero ⟨0, hr_pos⟩
  simp only [pow_zero, one_smul] at hcoeff0
  exact hφv hcoeff0

private lemma finrank_semilinearFixedSubmodule {d : ℕ} {K : Type*} [Field K] [Finite K]
    {h : GammaLinearGroup d K} {r : ℕ} (hr_pos : 1 ≤ r) (hr : orderOf h.right = r)
    (hpow : h ^ r = 1) :
    Module.finrank (FixedPoints.subfield (Subgroup.zpowers h.right) K)
      (semilinearFixedSubmodule h) = d := by
  classical
  have := Fintype.ofFinite K
  let K₀ := FixedPoints.subfield (Subgroup.zpowers h.right) K
  let V₀ := semilinearFixedSubmodule h
  have := Fintype.ofFinite K₀
  have := Fintype.ofFinite V₀
  let m := Module.finrank K₀ V₀
  let b := Module.finBasis K₀ V₀
  have hli : LinearIndependent K (fun i : Fin m ↦ (b i : Fin d → K)) :=
    linearIndependent_coe_of_semilinearFixed h m b b.linearIndependent
  have hle : m ≤ d := by
    have hc := hli.fintype_card_le_finrank
    rwa [Fintype.card_fin, Module.finrank_fin_fun] at hc
  have hspan_top : Submodule.span K (Set.range (fun i : Fin m ↦ (b i : Fin d → K))) = ⊤ := by
    refine top_unique ((span_semilinearFixedSubmodule_eq_top hr_pos hr hpow) ▸
      Submodule.span_le.mpr fun w hw ↦ ?_)
    have hw_eq : (⟨w, hw⟩ : V₀) = ∑ i : Fin m, b.repr ⟨w, hw⟩ i • b i :=
      (b.sum_repr ⟨w, hw⟩).symm
    have hw_val : w = ∑ i : Fin m, (b.repr ⟨w, hw⟩ i : K) • (b i : Fin d → K) :=
      (congrArg Subtype.val hw_eq).trans ((Submodule.coe_sum _ _ _).trans
        (Finset.sum_congr rfl fun _ _ ↦ rfl))
    rw [hw_val]
    exact Submodule.sum_mem _ fun i _ ↦
      Submodule.smul_mem _ _ (Submodule.subset_span (Set.mem_range_self i))
  have hge : d ≤ m := by
    have : Fintype (Set.range (fun i : Fin m ↦ (b i : Fin d → K))) := Set.fintypeRange _
    have hs := finrank_span_le_card (R := K) (Set.range (fun i : Fin m ↦ (b i : Fin d → K)))
    rw [hspan_top, finrank_top, Module.finrank_fin_fun, Set.toFinset_range] at hs
    exact hs.trans (Finset.card_image_le.trans_eq (Finset.card_fin m))
  exact le_antisymm hle hge

private noncomputable def fixedBySemilinearEquivProjectivization {d : ℕ} {K : Type*} [Field K]
    {h : GammaLinearGroup d K} {r : ℕ} (hr_pos : 1 ≤ r) (hr : orderOf h.right = r)
    (hpow : h ^ r = 1) :
    MulAction.fixedBy (Projectivization K (Fin d → K)) (mkProjectiveGammaLinear d K h) ≃
      Projectivization (FixedPoints.subfield (Subgroup.zpowers h.right) K)
        (semilinearFixedSubmodule h) := by
  classical
  let K₀ := FixedPoints.subfield (Subgroup.zpowers h.right) K
  let V₀ := semilinearFixedSubmodule h
  have hex_fixed_rep : ∀ x : MulAction.fixedBy (Projectivization K (Fin d → K))
      (mkProjectiveGammaLinear d K h),
      ∃ (w : V₀) (hw : w ≠ 0),
        Projectivization.mk K w.val (fun h0 ↦ hw (Subtype.ext h0)) = x.val := fun x ↦ by
    let v := x.val.rep
    have hv : v ≠ 0 := x.val.rep_ne_zero
    have hfix : mkProjectiveGammaLinear d K h • Projectivization.mk K v hv =
        Projectivization.mk K v hv := by
      dsimp only [v]; rw [Projectivization.mk_rep]; exact x.property
    rw [mk_smul_mk, Projectivization.mk_eq_mk_iff] at hfix
    obtain ⟨c, hc⟩ := hfix
    have hgv : h • v = (c : K) • v := hc.symm
    have hpow_v : (h ^ r) • v = (∏ i ∈ Finset.range r, (h.right ^ i) (c : K)) • v :=
      gammaLinearGroup_pow_smul_of_smul_eq h hgv r
    rw [hpow, one_smul] at hpow_v
    obtain ⟨i₀, hi₀⟩ := Function.ne_iff.mp hv
    have hnorm : ∏ i ∈ Finset.range r, (h.right ^ i) (c : K) = 1 :=
      mul_right_cancel₀ hi₀
        (by simpa only [Pi.smul_apply, smul_eq_mul, one_mul] using (congrFun hpow_v i₀).symm)
    obtain ⟨b, hb⟩ := exists_unit_mul_ringAut_eq_self hr_pos hr hnorm
    let wval : Fin d → K := (b : K) • v
    have hw_ne : wval ≠ 0 := smul_ne_zero b.ne_zero hv
    have hw_mem : wval ∈ V₀ := by
      change h • ((b : K) • v) = (b : K) • v
      rw [gammaLinearGroup_smul_scalar, hgv, smul_smul, mul_comm (h.right (b : K)), hb]
    refine ⟨⟨wval, hw_mem⟩, fun h0 ↦ hw_ne (congrArg Subtype.val h0), ?_⟩
    exact ((Projectivization.mk_eq_mk_iff K wval v hw_ne hv).mpr ⟨b, rfl⟩).trans
      (Projectivization.mk_rep x.val)
  let fromSub : Projectivization K₀ V₀ →
      MulAction.fixedBy (Projectivization K (Fin d → K)) (mkProjectiveGammaLinear d K h) :=
    Projectivization.lift
      (fun w ↦
        ⟨Projectivization.mk K w.val.val (fun h0 ↦ w.property (Subtype.ext h0)),
          by
            rw [MulAction.mem_fixedBy, mk_smul_mk, Projectivization.mk_eq_mk_iff]
            exact ⟨1, by rw [one_smul]; exact w.val.property.symm⟩⟩)
      fun a b t hab ↦ Subtype.ext <| (Projectivization.mk_eq_mk_iff' K _ _ _ _).mpr
        ⟨Units.map K₀.subtype.toMonoidHom
          (Units.mk0 t fun h0 ↦ a.property (Subtype.ext (by
            simpa only [Submodule.coe_smul_of_tower, h0, zero_smul] using
              congrArg Subtype.val hab))),
          (congrArg Subtype.val hab).symm⟩
  have hfrom_inj : Function.Injective fromSub := by
    intro y₁ y₂ hy
    induction y₁ using Projectivization.ind with | h w₁ hw₁ =>
    induction y₂ using Projectivization.ind with | h w₂ hw₂ =>
    have hmk_eq : Projectivization.mk K w₁.val (fun h0 ↦ hw₁ (Subtype.ext h0)) =
        Projectivization.mk K w₂.val (fun h0 ↦ hw₂ (Subtype.ext h0)) := congrArg Subtype.val hy
    obtain ⟨a, ha⟩ := (Projectivization.mk_eq_mk_iff K _ _ _ _).mp hmk_eq
    have ha_val : (a : K) • w₂.val = w₁.val := ha
    have hσa : h.right (a : K) = (a : K) := by
      have h1 : h • ((a : K) • w₂.val) = w₁.val := by rw [ha_val]; exact w₁.property
      rw [gammaLinearGroup_smul_scalar, w₂.property] at h1
      have hw₂_ne : w₂.val ≠ 0 := fun h0 ↦ hw₂ (Subtype.ext h0)
      obtain ⟨i₀, hi₀⟩ := Function.ne_iff.mp hw₂_ne
      exact mul_right_cancel₀ hi₀
        (by simpa only [Pi.smul_apply, smul_eq_mul] using congrFun (h1.trans ha_val.symm) i₀)
    let a₀ : K₀ˣ :=
      { val := ⟨(a : K), (mem_fixedPoints_zpowers_iff h.right (a : K)).mpr hσa⟩
        inv := ⟨((a⁻¹ : Kˣ) : K), (mem_fixedPoints_zpowers_iff h.right _).mpr <| by
          rw [Units.val_inv_eq_inv_val, map_inv₀, hσa]⟩
        val_inv := Subtype.ext a.mul_inv
        inv_val := Subtype.ext a.inv_mul }
    exact (Projectivization.mk_eq_mk_iff K₀ w₁ w₂ hw₁ hw₂).mpr ⟨a₀, Subtype.ext ha_val⟩
  have hfrom_surj : Function.Surjective fromSub := fun x ↦ by
    obtain ⟨w, hw, hwx⟩ := hex_fixed_rep x
    exact ⟨Projectivization.mk K₀ w hw, Subtype.ext hwx⟩
  exact (Equiv.ofBijective fromSub ⟨hfrom_inj, hfrom_surj⟩).symm

private lemma natCard_fixedBy_semilinear_of_pow_eq_one {d : ℕ} {K : Type*} [Field K] [Finite K]
    (hd : 1 ≤ d) {g : ProjectiveGammaLinearGroup d K} {r : ℕ}
    (hr2 : 2 ≤ r) (hr : orderOf (rightHom d K g) = r) (hgpow : g ^ r = 1) :
    ∃ q₀ : ℕ, 2 ≤ q₀ ∧ q₀ ^ r = Nat.card K ∧
      Nat.card (MulAction.fixedBy (Projectivization K (Fin d → K)) g) * (q₀ - 1) = q₀ ^ d - 1 ∧
      Nat.card (MulAction.fixedBy (Projectivization K (Fin d → K)) g) =
        ∑ i ∈ Finset.range d, q₀ ^ i := by
  classical
  have := Fintype.ofFinite K
  induction g using QuotientGroup.induction_on with | H ĝ =>
  have hmk : (ĝ : ProjectiveGammaLinearGroup d K) = mkProjectiveGammaLinear d K ĝ := rfl
  rw [hmk] at hr hgpow ⊢
  rw [rightHom_mk] at hr
  set σ := ĝ.right
  have hr_pos : 1 ≤ r := by omega
  have hpow_mem : ĝ ^ r ∈ gammaScalarSubgroup d K := by
    rw [← map_pow] at hgpow
    exact (QuotientGroup.eq_one_iff (ĝ ^ r)).mp hgpow
  obtain ⟨u, hu⟩ : ∃ u : Kˣ, scalarToGammaLinear d K u = ĝ ^ r := hpow_mem
  have hσu : σ (u : K) = (u : K) := by
    have hcomm : ĝ * ĝ ^ r = ĝ ^ r * ĝ := (Commute.refl ĝ).pow_right r
    rw [← hu] at hcomm
    let e₀ : Fin d → K := Pi.single ⟨0, hd⟩ 1
    have he₀_ne : e₀ ≠ 0 := fun h0 ↦
      one_ne_zero (by simpa only [e₀, Pi.single_eq_same, Pi.zero_apply] using congrFun h0 ⟨0, hd⟩)
    have hge₀_ne : ĝ • e₀ ≠ 0 := gammaLinearGroup_smul_ne_zero ĝ he₀_ne
    have hact := congrArg (· • e₀) hcomm
    rw [mul_smul, mul_smul, scalarToGammaLinear_smul, scalarToGammaLinear_smul,
      gammaLinearGroup_smul_scalar] at hact
    obtain ⟨i₀, hi₀⟩ := Function.ne_iff.mp hge₀_ne
    exact mul_right_cancel₀ hi₀
      (by simpa only [Pi.smul_apply, smul_eq_mul] using congrFun hact i₀)
  have hσu_inv : σ ((u⁻¹ : Kˣ) : K) = ((u⁻¹ : Kˣ) : K) := by
    rw [Units.val_inv_eq_inv_val, map_inv₀, hσu]
  obtain ⟨μ, hμ⟩ := exists_unit_prod_ringAut_eq_of_fixed hr_pos hr hσu_inv
  let h := scalarToGammaLinear d K μ * ĝ
  have h_mk : mkProjectiveGammaLinear d K h = mkProjectiveGammaLinear d K ĝ := by
    rw [map_mul]
    have hsc1 : mkProjectiveGammaLinear d K (scalarToGammaLinear d K μ) = 1 :=
      (QuotientGroup.eq_one_iff _).mpr ⟨μ, rfl⟩
    rw [hsc1, one_mul]
  have h_right : h.right = σ := by
    change (scalarToGammaLinear d K μ).right * ĝ.right = σ
    rw [scalarToGammaLinear_right, one_mul]
  have h_pow : h ^ r = 1 := by
    refine gammaLinearGroup_ext_of_smul ?_ fun v ↦ ?_
    · rw [gammaLinearGroup_pow_right, h_right, ← hr, pow_orderOf_eq_one]
      rfl
    · rw [scalar_mul_gammaLinearGroup_pow_smul, ← hu, scalarToGammaLinear_smul, smul_smul, hμ,
        Units.inv_mul, one_smul, one_smul]
  let K₀ := FixedPoints.subfield (Subgroup.zpowers h.right) K
  have : Finite (RingAut K) :=
    Finite.of_injective (fun τ : RingAut K ↦ (τ : K → K)) DFunLike.coe_injective
  have := Fintype.ofFinite K₀
  have := Fintype.ofFinite (Subgroup.zpowers h.right)
  have hfaithful : FaithfulSMul (Subgroup.zpowers h.right) K :=
    ⟨fun {a b} hab ↦ Subtype.ext (RingEquiv.ext fun x ↦ hab x)⟩
  have hfinK : Module.finrank K₀ K = r := by
    rw [FixedPoints.finrank_eq_card (Subgroup.zpowers h.right) K, ← Nat.card_eq_fintype_card,
      Nat.card_zpowers, h_right, hr]
  set q₀ := Nat.card K₀
  have hq₀ : 2 ≤ q₀ := Finite.one_lt_card
  have hq_eq : q₀ ^ r = Nat.card K := by
    let eK : K ≃ₗ[K₀] (Fin r → K₀) :=
      LinearEquiv.ofFinrankEq _ _ (hfinK.trans (Module.finrank_fin_fun K₀).symm)
    rw [Nat.card_congr eK.toEquiv, Nat.card_fun, Nat.card_fin]
  have hhr : orderOf h.right = r := h_right.symm ▸ hr
  have hfinV₀ : Module.finrank K₀ (semilinearFixedSubmodule h) = d :=
    finrank_semilinearFixedSubmodule hr_pos hhr h_pow
  have hcard_fix : Nat.card (MulAction.fixedBy (Projectivization K (Fin d → K))
      (mkProjectiveGammaLinear d K ĝ)) =
      Nat.card (Projectivization K₀ (semilinearFixedSubmodule h)) := by
    rw [← h_mk, Nat.card_congr (fixedBySemilinearEquivProjectivization hr_pos hhr h_pow)]
  refine ⟨q₀, hq₀, hq_eq, ?_, ?_⟩
  · rw [hcard_fix, ← Projectivization.card K₀ (semilinearFixedSubmodule h)]
    let eV₀ : semilinearFixedSubmodule h ≃ₗ[K₀] (Fin d → K₀) :=
      LinearEquiv.ofFinrankEq _ _ (hfinV₀.trans (Module.finrank_fin_fun K₀).symm)
    rw [Nat.card_congr eV₀.toEquiv, Nat.card_fun, Nat.card_fin]
  · rw [hcard_fix]
    exact Projectivization.card_of_finrank K₀ (semilinearFixedSubmodule h) hfinV₀

end SemilinearGaloisDescent

/-- **Projective semilinear fixed-point dichotomy**: for $d \ge 2$ over a finite field $K$ and any
nonidentity element $g \in \mathrm{P\Gamma L}_d(K)$, either
$|\mathrm{Fix}(g)| (|K| - 1) \le (|K|^{d-1} - 1) + (|K| - 1)$, or there exist $q_0 \ge 2$ and
$r \ge 2$ with $q_0^r = |K|$, $|\mathrm{Fix}(g)| (q_0 - 1) = q_0^d - 1$, and
$|\mathrm{Fix}(g)| = \sum_{i < d} q_0^i$. -/
theorem fixedBy_dichotomy {d : ℕ} {K : Type*} [Field K] [Finite K] (hd : 2 ≤ d)
    {g : ProjectiveGammaLinearGroup d K} (hg : g ≠ 1) :
    Nat.card (MulAction.fixedBy (Projectivization K (Fin d → K)) g) * (Nat.card K - 1) ≤
        (Nat.card K ^ (d - 1) - 1) + (Nat.card K - 1) ∨
      ∃ q₀ r : ℕ, 2 ≤ q₀ ∧ 2 ≤ r ∧ q₀ ^ r = Nat.card K ∧
        Nat.card (MulAction.fixedBy (Projectivization K (Fin d → K)) g) * (q₀ - 1) = q₀ ^ d - 1 ∧
        Nat.card (MulAction.fixedBy (Projectivization K (Fin d → K)) g) =
          ∑ i ∈ Finset.range d, q₀ ^ i := by
  have : Finite (RingAut K) :=
    Finite.of_injective (fun σ : RingAut K ↦ (σ : K → K)) DFunLike.coe_injective
  set r := orderOf (rightHom d K g)
  have hr_pos : 1 ≤ r := orderOf_pos (rightHom d K g)
  by_cases hr1 : r = 1
  · left
    have hlin : rightHom d K g = 1 := orderOf_eq_one_iff.mp hr1
    obtain ⟨A, rfl⟩ := mem_range_linearToProjectiveGamma_iff.mpr hlin
    exact natCard_fixedBy_linear_mul_sub_one_le hd hg
  · have hr2 : 2 ≤ r := by omega
    by_cases hgpow : g ^ r = 1
    · right
      obtain ⟨q₀, hq₀, hq_eq, hmul, hsum⟩ :=
        natCard_fixedBy_semilinear_of_pow_eq_one (by omega) hr2 rfl hgpow
      exact ⟨q₀, r, hq₀, hr2, hq_eq, hmul, hsum⟩
    · left
      have hlin_pow : rightHom d K (g ^ r) = 1 := by
        rw [map_pow, pow_orderOf_eq_one]
      obtain ⟨A, hA⟩ := mem_range_linearToProjectiveGamma_iff.mpr hlin_pow
      have hsub : MulAction.fixedBy (Projectivization K (Fin d → K)) g ⊆
          MulAction.fixedBy (Projectivization K (Fin d → K)) (g ^ r) := fun x hx ↦ by
        rw [MulAction.mem_fixedBy] at hx ⊢
        have hpow_x : ∀ n : ℕ, (g ^ n) • x = x := fun n ↦ by
          induction n with
          | zero => rw [pow_zero, one_smul]
          | succ n ih => rw [pow_succ', mul_smul, ih, hx]
        exact hpow_x r
      have hcard_le : Nat.card (MulAction.fixedBy (Projectivization K (Fin d → K)) g) ≤
          Nat.card (MulAction.fixedBy (Projectivization K (Fin d → K)) (g ^ r)) :=
        Nat.card_mono (Set.toFinite _) hsub
      refine (Nat.mul_le_mul_right (Nat.card K - 1) hcard_le).trans ?_
      rw [← hA] at hgpow ⊢
      exact natCard_fixedBy_linear_mul_sub_one_le hd hgpow

/-- **Projective-line fixed-point dichotomy**: every nonidentity element
$g \in \mathrm{P\Gamma L}_2(K)$ over a finite field $K$ satisfies either
$|\mathrm{Fix}(g)| \le 2$, or $|\mathrm{Fix}(g)| = q_0 + 1$ for some $q_0, r \in \mathbb{N}$
with $r \ge 2$ and $q_0^r = |K|$. -/
theorem projective_finTwo_fixedBy_dichotomy {K : Type*} [Field K] [Finite K]
    {g : ProjectiveGammaLinearGroup 2 K} (hg : g ≠ 1) :
    Nat.card (MulAction.fixedBy (Projectivization K (Fin 2 → K)) g) ≤ 2 ∨
      ∃ q₀ r : ℕ, 2 ≤ r ∧ q₀ ^ r = Nat.card K ∧
        Nat.card (MulAction.fixedBy (Projectivization K (Fin 2 → K)) g) = q₀ + 1 := by
  rcases fixedBy_dichotomy (by decide : 2 ≤ 2) hg with hlin | ⟨q₀, r, _, hr2, hq_eq, _, hsum⟩
  · left
    have hq : 2 ≤ Nat.card K := Finite.one_lt_card
    simp only [Nat.reduceSub, pow_one] at hlin
    exact Nat.le_of_mul_le_mul_right (by omega : _ * (Nat.card K - 1) ≤ 2 * (Nat.card K - 1))
      (by omega)
  · right
    refine ⟨q₀, r, hr2, hq_eq, ?_⟩
    simpa only [Finset.sum_range_succ, Finset.range_zero, Finset.sum_empty, zero_add, pow_zero,
      pow_one, add_comm 1 q₀] using hsum

/-- **Projective-line involution fixed-point dichotomy**: every involution
$h \in \mathrm{P\Gamma L}_2(K)$ ($\mathrm{ord}(h) = 2$) over a finite field $K$ satisfies either
$|\mathrm{Fix}(h)| \le 2$, or $|\mathrm{Fix}(h)| = q_0 + 1$ with $q_0^2 = |K|$. -/
theorem projective_finTwo_involution_fixedBy_dichotomy {K : Type*} [Field K] [Finite K]
    {h : ProjectiveGammaLinearGroup 2 K} (hh : orderOf h = 2) :
    Nat.card (MulAction.fixedBy (Projectivization K (Fin 2 → K)) h) ≤ 2 ∨
      ∃ q₀ : ℕ, q₀ ^ 2 = Nat.card K ∧
        Nat.card (MulAction.fixedBy (Projectivization K (Fin 2 → K)) h) = q₀ + 1 := by
  have hh_ne : h ≠ 1 := fun h1 ↦ by rw [h1, orderOf_one] at hh; omega
  have hdvd : orderOf (rightHom 2 K h) ∣ 2 := by
    have h0 := orderOf_map_dvd (rightHom 2 K) h
    rwa [hh] at h0
  rcases (Nat.dvd_prime Nat.prime_two).mp hdvd with hr1 | hr2
  · left
    obtain ⟨A, hA⟩ := mem_range_linearToProjectiveGamma_iff.mpr (orderOf_eq_one_iff.mp hr1)
    rw [← hA] at hh_ne ⊢
    exact natCard_fixedBy_linear_finTwo_le hh_ne
  · right
    have hsq : h ^ 2 = 1 := by have hpow := pow_orderOf_eq_one h; rwa [hh] at hpow
    obtain ⟨q₀, _, hq_eq, _, hsum⟩ :=
      natCard_fixedBy_semilinear_of_pow_eq_one (by decide : 1 ≤ 2) (by decide : 2 ≤ 2) hr2 hsq
    refine ⟨q₀, hq_eq, ?_⟩
    simpa only [Finset.sum_range_succ, Finset.range_zero, Finset.sum_empty, zero_add, pow_zero,
      pow_one, add_comm 1 q₀] using hsum

/-! ### Section 4: Fixed-point-ratio bounds and exclusions at $1 / 3$ -/

private lemma subsingleton_ringAut_of_prime_natCard {K : Type*} [Field K] [Finite K]
    (hp : (Nat.card K).Prime) : Subsingleton (RingAut K) := by
  have := Fintype.ofFinite K
  have hchar : ringChar K = Nat.card K := by
    have hdvd : ringChar K ∣ Nat.card K := ringChar.dvd <| by
      rw [Nat.card_eq_fintype_card]; exact Nat.cast_card_eq_zero K
    exact (hp.eq_one_or_self_of_dvd _ hdvd).resolve_left (CharP.char_ne_one K (ringChar K))
  have : NeZero (ringChar K) := ⟨hchar ▸ hp.ne_zero⟩
  refine ⟨fun σ₁ σ₂ ↦ RingEquiv.ext fun x ↦ ?_⟩
  let castHom : ZMod (ringChar K) →+* K := ZMod.castHom dvd_rfl K
  have hsurj : Function.Surjective castHom := by
    refine (Finite.injective_iff_surjective_of_equiv ?_).mp (ZMod.castHom_injective K)
    exact Fintype.equivOfCardEq (by rw [ZMod.card, hchar, Fintype.card_eq_nat_card])
  obtain ⟨z, rfl⟩ := hsurj x
  have hcast : castHom z = (z.val : K) := by
    calc castHom z = castHom (z.val : ZMod (ringChar K)) := by rw [ZMod.natCast_zmod_val z]
      _ = (z.val : K) := map_natCast castHom z.val
  rw [hcast, map_natCast, map_natCast]

private lemma three_mul_semilinear_lt_of_three_le {q₀ d r : ℕ} (hq₀ : 2 ≤ q₀) (hd : 3 ≤ d)
    (hr : 2 ≤ r) (hne : ¬ (d = 3 ∧ q₀ = 2 ∧ r = 2)) :
    3 * ((q₀ ^ d - 1) * (q₀ ^ r - 1)) < (q₀ - 1) * (q₀ ^ (r * d) - 1) := by
  by_cases hdr : d = 3 ∧ r = 2
  · obtain ⟨rfl, rfl⟩ := hdr
    have hq₀3 : 3 ≤ q₀ := by omega
    have hq3 : 1 ≤ q₀ ^ 3 := Nat.one_le_pow 3 q₀ (by omega)
    have hq2 : 1 ≤ q₀ ^ 2 := Nat.one_le_pow 2 q₀ (by omega)
    have hq6 : 1 ≤ q₀ ^ 6 := Nat.one_le_pow 6 q₀ (by omega)
    have hq1 : 1 ≤ q₀ := by omega
    zify [hq1, hq3, hq2, hq6]
    have hfactor : (q₀ : ℤ) ^ 6 - 1 = ((q₀ : ℤ) ^ 3 - 1) * ((q₀ : ℤ) ^ 3 + 1) := by ring
    have hfactor2 : (q₀ : ℤ) ^ 2 - 1 = ((q₀ : ℤ) - 1) * ((q₀ : ℤ) + 1) := by ring
    have hpos1 : (0 : ℤ) < (q₀ : ℤ) - 1 := by omega
    have hpos3 : (0 : ℤ) < (q₀ : ℤ) ^ 3 - 1 := by nlinarith
    have hcub : 3 * ((q₀ : ℤ) + 1) < (q₀ : ℤ) ^ 3 + 1 := by nlinarith
    have hmul := mul_lt_mul_of_pos_left (mul_lt_mul_of_pos_left hcub hpos3) hpos1
    calc 3 * (((q₀ : ℤ) ^ 3 - 1) * ((q₀ : ℤ) ^ 2 - 1))
      _ = ((q₀ : ℤ) - 1) * (((q₀ : ℤ) ^ 3 - 1) * (3 * ((q₀ : ℤ) + 1))) := by rw [hfactor2]; ring
      _ < ((q₀ : ℤ) - 1) * (((q₀ : ℤ) ^ 3 - 1) * ((q₀ : ℤ) ^ 3 + 1)) := hmul
      _ = ((q₀ : ℤ) - 1) * ((q₀ : ℤ) ^ (2 * 3) - 1) := by rw [← hfactor]
  · have hexp_gap : d + r + 2 ≤ r * d := by
      have hr1 : 1 ≤ r := by omega
      have hd1 : 1 ≤ d := by omega
      have hprod : 3 ≤ (r - 1) * (d - 1) := by
        by_cases hr3 : 3 ≤ r
        · have : 2 * 2 ≤ (r - 1) * (d - 1) := Nat.mul_le_mul (by omega) (by omega); omega
        · have hr_eq : r = 2 := by omega
          have hd4 : 4 ≤ d := by omega
          subst hr_eq; simp; omega
      zify [hr1, hd1] at hprod ⊢
      nlinarith
    have h4 : 4 * q₀ ^ (d + r) ≤ q₀ ^ (r * d) := by
      calc 4 * q₀ ^ (d + r)
        _ ≤ q₀ ^ 2 * q₀ ^ (d + r) := Nat.mul_le_mul_right _ (by nlinarith)
        _ = q₀ ^ (d + r + 2) := by rw [← pow_add, add_comm 2]
        _ ≤ q₀ ^ (r * d) := Nat.pow_le_pow_right (by omega) hexp_gap
    have hqd : 1 ≤ q₀ ^ d := Nat.one_le_pow d q₀ (by omega)
    have hqr : 1 ≤ q₀ ^ r := Nat.one_le_pow r q₀ (by omega)
    have hlhs : 3 * ((q₀ ^ d - 1) * (q₀ ^ r - 1)) < 3 * q₀ ^ (d + r) := by
      rw [pow_add]
      have hmul_lt := Nat.mul_lt_mul_of_lt_of_lt (by omega : q₀ ^ d - 1 < q₀ ^ d)
        (by omega : q₀ ^ r - 1 < q₀ ^ r)
      omega
    have hrhs : 4 * q₀ ^ (d + r) - 1 ≤ (q₀ - 1) * (q₀ ^ (r * d) - 1) := by
      have h1 : 1 * (q₀ ^ (r * d) - 1) ≤ (q₀ - 1) * (q₀ ^ (r * d) - 1) :=
        Nat.mul_le_mul_right _ (by omega)
      have hsub : 4 * q₀ ^ (d + r) - 1 ≤ q₀ ^ (r * d) - 1 := Nat.sub_le_sub_right h4 1
      omega
    have hpos_dr : 1 ≤ q₀ ^ (d + r) := Nat.one_le_pow _ _ (by omega)
    omega

/-- **Strict $1 / 3$ fixed-point-ratio bound for $d \ge 3, |K| \ge 4$**: over a finite field $K$
with $|K| \ge 4$, $d \ge 3$, and $(d, |K|) \ne (3, 4)$, every nonidentity $g \in
\mathrm{P\Gamma L}_d(K)$ satisfies $\mathrm{fpr}_{\mathbb{P}_K(K^d)}(g) < 1 / 3$. -/
theorem projective_fpr_lt_one_third_of_three_le {d : ℕ} {K : Type*} [Field K] [Finite K]
    (hd : 3 ≤ d) (hq : 4 ≤ Nat.card K) (hne : ¬ (d = 3 ∧ Nat.card K = 4))
    {g : ProjectiveGammaLinearGroup d K} (hg : g ≠ 1) :
    PaperLib.MulAction.fixedPointRatio (ProjectiveGammaLinearGroup d K)
      (Projectivization K (Fin d → K)) g < 1 / 3 := by
  rw [PaperLib.MulAction.fixedPointRatio_def]
  set q := Nat.card K
  set N := Nat.card (Projectivization K (Fin d → K))
  set F := Nat.card (MulAction.fixedBy (Projectivization K (Fin d → K)) g)
  have hN_mul : N * (q - 1) = q ^ d - 1 := Projectivization.natCard_fin_mul_sub_one K d
  have hqd_ge : 4 ≤ q ^ d := by
    calc 4 ≤ q ^ 1 := by simpa
      _ ≤ q ^ d := Nat.pow_le_pow_right (by omega) (by omega)
  have hN_pos : 0 < N := by
    by_contra h0; simp only [not_lt, Nat.le_zero] at h0; rw [h0, zero_mul] at hN_mul; omega
  suffices 3 * F < N by
    have hNR : (0 : ℝ) < (N : ℝ) := Nat.cast_pos.mpr hN_pos
    rw [div_lt_div_iff₀ hNR (by norm_num : (0 : ℝ) < 3)]
    exact_mod_cast (by omega : F * 3 < 1 * N)
  rcases fixedBy_dichotomy (by omega) hg with hlin | ⟨q₀, r, hq₀, hr, hq_eq, hF_mul, _⟩
  · suffices 3 * F * (q - 1) < N * (q - 1) from
      lt_of_mul_lt_mul_right this (Nat.zero_le (q - 1))
    change F * (q - 1) ≤ (q ^ (d - 1) - 1) + (q - 1) at hlin
    rw [hN_mul, Nat.mul_assoc]
    have h3 : 3 * (F * (q - 1)) ≤ 3 * ((q ^ (d - 1) - 1) + (q - 1)) :=
      Nat.mul_le_mul_left 3 hlin
    have hqd_split : q ^ d = q * q ^ (d - 1) := by
      conv_lhs => rw [show d = 1 + (d - 1) by omega, pow_add, pow_one]
    have hq2_le : q ^ 2 ≤ q ^ (d - 1) := Nat.pow_le_pow_right (by omega) (by omega)
    have h4q : 4 * q ≤ q ^ (d - 1) := (Nat.mul_le_mul_right q hq).trans (by rw [← sq]; exact hq2_le)
    have h4qd1 : 4 * q ^ (d - 1) ≤ q * q ^ (d - 1) := Nat.mul_le_mul_right _ hq
    set A := q ^ (d - 1)
    omega
  · suffices 3 * F * ((q₀ - 1) * (q - 1)) < N * ((q₀ - 1) * (q - 1)) from
      lt_of_mul_lt_mul_right this (Nat.zero_le _)
    have h_lhs : 3 * F * ((q₀ - 1) * (q - 1)) = 3 * ((q₀ ^ d - 1) * (q₀ ^ r - 1)) := by
      calc 3 * F * ((q₀ - 1) * (q - 1))
        _ = 3 * ((F * (q₀ - 1)) * (q - 1)) := by ring
        _ = 3 * ((q₀ ^ d - 1) * (q₀ ^ r - 1)) := by dsimp only [F]; rw [hF_mul, hq_eq]
    have h_rhs : N * ((q₀ - 1) * (q - 1)) = (q₀ - 1) * (q₀ ^ (r * d) - 1) := by
      calc N * ((q₀ - 1) * (q - 1))
        _ = (q₀ - 1) * (N * (q - 1)) := by ring
        _ = (q₀ - 1) * (q₀ ^ (r * d) - 1) := by
          rw [hN_mul]; dsimp only [q]; rw [← hq_eq, ← pow_mul]
    rw [h_lhs, h_rhs]
    refine three_mul_semilinear_lt_of_three_le hq₀ hd hr ?_
    rintro ⟨rfl, rfl, rfl⟩
    exact hne ⟨rfl, hq_eq.symm⟩

/-- **Strict $1 / 3$ fixed-point-ratio bound over $\mathbb{F}_4$ ($d \ge 4$)**: when $|K| = 4$ and
$d \ge 4$ (in particular $d \ge 5$), every nonidentity $g \in \mathrm{P\Gamma L}_d(K)$ satisfies
$\mathrm{fpr}_{\mathbb{P}_K(K^d)}(g) < 1 / 3$. -/
theorem projective_fpr_lt_one_third_of_card_four {d : ℕ} {K : Type*} [Field K] [Finite K]
    (hq : Nat.card K = 4) (hd : 4 ≤ d) {g : ProjectiveGammaLinearGroup d K} (hg : g ≠ 1) :
    PaperLib.MulAction.fixedPointRatio (ProjectiveGammaLinearGroup d K)
      (Projectivization K (Fin d → K)) g < 1 / 3 :=
  projective_fpr_lt_one_third_of_three_le (by omega) (by omega) (by rintro ⟨rfl, _⟩; omega) hg

/-- **No $1 / 3$ fixed point ratio over $\mathbb{F}_3$ ($d \ge 2$)**: when $|K| = 3$ and $d \ge 2$,
every $g \in \mathrm{P\Gamma L}_d(K)$ satisfies $\mathrm{fpr}_{\mathbb{P}_K(K^d)}(g) \ne 1 / 3$. -/
theorem projective_fpr_ne_one_third_of_card_three {d : ℕ} {K : Type*} [Field K] [Finite K]
    (hq : Nat.card K = 3) (hd : 2 ≤ d) (g : ProjectiveGammaLinearGroup d K) :
    PaperLib.MulAction.fixedPointRatio (ProjectiveGammaLinearGroup d K)
      (Projectivization K (Fin d → K)) g ≠ 1 / 3 := by
  classical
  have := Fintype.ofFinite K
  have hsub : Subsingleton (RingAut K) :=
    subsingleton_ringAut_of_prime_natCard (hq ▸ Nat.prime_three)
  have hlin : rightHom d K g = 1 := Subsingleton.elim _ _
  obtain ⟨A, rfl⟩ := mem_range_linearToProjectiveGamma_iff.mpr hlin
  rw [PaperLib.MulAction.fixedPointRatio_def]
  set N := Nat.card (Projectivization K (Fin d → K))
  set F := Nat.card (MulAction.fixedBy (Projectivization K (Fin d → K))
    (linearToProjectiveGamma d K A))
  have hN : N * 2 = 3 ^ d - 1 := by
    simpa only [hq] using Projectivization.natCard_fin_mul_sub_one K d
  have h3d : 9 ≤ 3 ^ d := le_trans (by decide) (Nat.pow_le_pow_right (by omega) hd)
  have hN_pos : (0 : ℝ) < (N : ℝ) := Nat.cast_pos.mpr (by omega)
  intro heq
  rw [div_eq_div_iff hN_pos.ne' (by norm_num : (3 : ℝ) ≠ 0)] at heq
  have hFN : 3 * F = N := by exact_mod_cast (by linarith : (3 : ℝ) * F = N)
  have hmod : 3 ∣ 3 ^ d - 1 := by rw [← hN, ← hFN, Nat.mul_assoc]; exact dvd_mul_right 3 (F * 2)
  have hdvd3d : 3 ∣ 3 ^ d := dvd_pow_self 3 (by omega)
  omega

/-- **No $1 / 3$ fixed point ratio over $\mathbb{F}_2$ ($d \ge 3$)**: when $|K| = 2$ and $d \ge 3$,
every $g \in \mathrm{P\Gamma L}_d(K)$ satisfies $\mathrm{fpr}_{\mathbb{P}_K(K^d)}(g) \ne 1 / 3$. -/
theorem projective_fpr_ne_one_third_of_card_two {d : ℕ} {K : Type*} [Field K] [Finite K]
    (hq : Nat.card K = 2) (hd : 3 ≤ d) (g : ProjectiveGammaLinearGroup d K) :
    PaperLib.MulAction.fixedPointRatio (ProjectiveGammaLinearGroup d K)
      (Projectivization K (Fin d → K)) g ≠ 1 / 3 := by
  classical
  have := Fintype.ofFinite K
  have hsub : Subsingleton (RingAut K) :=
    subsingleton_ringAut_of_prime_natCard (hq ▸ Nat.prime_two)
  have hlin : rightHom d K g = 1 := Subsingleton.elim _ _
  obtain ⟨A, rfl⟩ := mem_range_linearToProjectiveGamma_iff.mpr hlin
  rw [PaperLib.MulAction.fixedPointRatio_def]
  set N := Nat.card (Projectivization K (Fin d → K))
  set F := Nat.card (MulAction.fixedBy (Projectivization K (Fin d → K))
    (linearToProjectiveGamma d K A))
  have hN : N = 2 ^ d - 1 := by
    have hN0 := Projectivization.natCard_fin_mul_sub_one K d
    change N * (Nat.card K - 1) = Nat.card K ^ d - 1 at hN0
    rw [hq, show (2 - 1 : ℕ) = 1 from rfl, mul_one] at hN0; exact hN0
  have hF : F =
      2 ^ Module.finrank K (Module.End.eigenspace (Matrix.toLin' A.val) ((1 : Kˣ) : K)) - 1 := by
    have hf0 := natCard_fixedBy_linear_mul_sub_one A
    have hcard_u : Fintype.card Kˣ = 1 := by
      rw [Fintype.card_units, ← Nat.card_eq_fintype_card, hq]
    have : Subsingleton Kˣ := Fintype.card_le_one_iff_subsingleton.mp (by omega)
    change F * (Nat.card K - 1) = _ at hf0
    rw [hq, show (2 - 1 : ℕ) = 1 from rfl, mul_one,
      Finset.sum_eq_single (1 : Kˣ) (fun x _ hx ↦ absurd (Subsingleton.elim x 1) hx)
        (fun h ↦ absurd (Finset.mem_univ 1) h)] at hf0
    exact hf0
  have h2d : 8 ≤ 2 ^ d := le_trans (by decide) (Nat.pow_le_pow_right (by omega) hd)
  have hN_pos : (0 : ℝ) < (N : ℝ) := Nat.cast_pos.mpr (by omega)
  intro heq
  rw [div_eq_div_iff hN_pos.ne' (by norm_num : (3 : ℝ) ≠ 0)] at heq
  have hFN : 3 * F = N := by exact_mod_cast (by linarith : (3 : ℝ) * F = N)
  set u := Module.finrank K (Module.End.eigenspace (Matrix.toLin' A.val) ((1 : Kˣ) : K))
  rw [hF, hN] at hFN
  have h2u_pos : 1 ≤ 2 ^ u := Nat.one_le_pow u 2 (by omega)
  have heq_pow : 3 * 2 ^ u = 2 ^ d + 2 := by omega
  rcases (by omega : u = 0 ∨ u = 1 ∨ 2 ≤ u) with hu0 | hu1 | hu2
  · rw [hu0] at heq_pow; omega
  · rw [hu1] at heq_pow; omega
  · have h4 : 4 ∣ 3 * 2 ^ u := dvd_mul_of_dvd_right (by simpa using Nat.pow_dvd_pow 2 hu2) 3
    have h4d : 4 ∣ 2 ^ d := by simpa using Nat.pow_dvd_pow 2 (by omega : 2 ≤ d)
    omega

/-- **Large-degree projective fixed-point-ratio exclusion**: whenever $d \ge 2$ and
$|\mathbb{P}_K(K^d)| > 276$, no element $g \in \mathrm{P\Gamma L}_d(K)$ has
$\mathrm{fpr}_{\mathbb{P}_K(K^d)}(g) = 1 / 3$. -/
theorem projective_fpr_ne_one_third_of_gt_276 {d : ℕ} {K : Type*} [Field K] [Finite K]
    (hd : 2 ≤ d) (hdeg : 276 < Nat.card (Projectivization K (Fin d → K)))
    (g : ProjectiveGammaLinearGroup d K) :
    PaperLib.MulAction.fixedPointRatio (ProjectiveGammaLinearGroup d K)
      (Projectivization K (Fin d → K)) g ≠ 1 / 3 := by
  by_cases hg1 : g = 1
  · subst hg1
    have : Nonempty (Projectivization K (Fin d → K)) := Nat.card_pos_iff.mp (by omega) |>.1
    rw [PaperLib.MulAction.fixedPointRatio_one]; norm_num
  have hq : 2 ≤ Nat.card K := Finite.one_lt_card
  rcases (by omega : d = 2 ∨ 3 ≤ d) with rfl | hd3
  · rw [Projectivization.natCard_fin_two] at hdeg
    rw [PaperLib.MulAction.fixedPointRatio_def]
    set q := Nat.card K
    set F := Nat.card (MulAction.fixedBy (Projectivization K (Fin 2 → K)) g)
    suffices 3 * F < q + 1 by
      have hpos : (0 : ℝ) < ((q + 1 : ℕ) : ℝ) := Nat.cast_pos.mpr (by omega)
      intro heq
      rw [Projectivization.natCard_fin_two, div_eq_div_iff hpos.ne' (by norm_num)] at heq
      have hFN : 3 * F = q + 1 := by exact_mod_cast (by linarith : (3 : ℝ) * F = (q + 1 : ℕ))
      omega
    rcases projective_finTwo_fixedBy_dichotomy hg1 with hle2 | ⟨q₀, r, hr2, hq_eq, hF⟩
    · omega
    · dsimp only [F]; rw [hF]
      have hq₀_sq : q₀ ^ 2 ≤ q := by
        dsimp only [q]; rw [← hq_eq]
        exact Nat.pow_le_pow_right (Nat.pos_of_ne_zero fun h0 ↦ by
          rw [h0, zero_pow (by omega)] at hq_eq; omega) hr2
      by_cases hq₀3 : q₀ ≤ 3
      · omega
      · nlinarith
  · rcases (by omega : Nat.card K = 2 ∨ Nat.card K = 3 ∨ 4 ≤ Nat.card K) with hq2 | hq3 | hq4
    · exact projective_fpr_ne_one_third_of_card_two hq2 hd3 g
    · exact projective_fpr_ne_one_third_of_card_three hq3 hd g
    · refine ne_of_lt (projective_fpr_lt_one_third_of_three_le hd3 hq4 ?_ hg1)
      rintro ⟨rfl, h4⟩
      have hN21 := Projectivization.natCard_fin_mul_sub_one K 3
      rw [h4] at hN21; omega

end Matrix.ProjectiveGammaLinearGroup

/-! ### Section 5: Normality and socle of $\mathrm{PSL}_2(K) \le H \le \mathrm{P\Gamma L}_2(K)$ -/

namespace Matrix.ProjectiveSpecialLinearGroup

/-- The image of $\mathrm{PSL}_d(K)$ under `toProjectiveGammaLinear` is a normal subgroup of
$\mathrm{P\Gamma L}_d(K)$. -/
instance instNormalRangeToProjectiveGammaLinear (d : ℕ) (K : Type*) [CommRing K] :
    (ProjectiveSpecialLinearGroup.toProjectiveGammaLinear d K).range.Normal where
  conj_mem := by
    rintro _ ⟨x, rfl⟩ g
    induction x using QuotientGroup.induction_on with | H A =>
    induction g using QuotientGroup.induction_on with | H ĝ =>
    have hmk : (ĝ : ProjectiveGammaLinearGroup d K) = mkProjectiveGammaLinear d K ĝ := rfl
    rw [toProjectiveGammaLinear_mk, hmk, ← map_inv, ← map_mul, ← map_mul]
    set c := ĝ * linearToGammaLinear d K A.toGL * ĝ⁻¹
    have hc_right : c.right = 1 := by
      change SemidirectProduct.rightHom c = 1
      simp only [c, map_mul, map_inv, SemidirectProduct.rightHom_eq_right,
        linearToGammaLinear_right, mul_one, mul_inv_cancel]
    have hc_left : c.left = ĝ.left * gammaLinearMulAut d K ĝ.right A.toGL * ĝ.left⁻¹ := by
      simp only [c, SemidirectProduct.mul_left, SemidirectProduct.inv_left,
        SemidirectProduct.mul_right, linearToGammaLinear_left, linearToGammaLinear_right,
        mul_one]
      rw [← MulAut.mul_apply, ← map_mul (gammaLinearMulAut d K), mul_inv_cancel, map_one,
        MulAut.one_apply]
    have hc_det : Matrix.det c.left.val = 1 := by
      rw [hc_left, Units.val_mul, Units.val_mul, Matrix.det_mul, Matrix.det_mul]
      have hdet_σA : Matrix.det (gammaLinearMulAut d K ĝ.right A.toGL).val = 1 := by
        change Matrix.det ((RingHom.mapMatrix ĝ.right.toRingHom) A.val) = 1
        rw [← RingHom.map_det, A.property, map_one]
      rw [hdet_σA, mul_one, ← Matrix.det_mul, ← Units.val_mul, mul_inv_cancel, Units.val_one,
        Matrix.det_one]
    let B : SpecialLinearGroup (Fin d) K := ⟨c.left.val, hc_det⟩
    have hB_toGL : B.toGL = c.left := Units.ext rfl
    refine ⟨(B : ProjectiveSpecialLinearGroup (Fin d) K), ?_⟩
    rw [toProjectiveGammaLinear_mk]
    exact congrArg (mkProjectiveGammaLinear d K) (SemidirectProduct.ext hB_toGL hc_right.symm)

private lemma not_isMulCommutative_psl_finTwo (K : Type*) [Field K] :
    ¬ IsMulCommutative (ProjectiveSpecialLinearGroup (Fin 2) K) := by
  intro hcomm
  let U : SpecialLinearGroup (Fin 2) K :=
    SpecialLinearGroup.transvection (by decide : (0 : Fin 2) ≠ 1) (1 : K)
  let L : SpecialLinearGroup (Fin 2) K :=
    SpecialLinearGroup.transvection (by decide : (1 : Fin 2) ≠ 0) (1 : K)
  have hUL : ((U : ProjectiveSpecialLinearGroup (Fin 2) K) * L) = L * U := mul_comm' _ _
  rw [← QuotientGroup.mk_mul, ← QuotientGroup.mk_mul, QuotientGroup.eq] at hUL
  have hmem : (U * L)⁻¹ * (L * U) ∈ Subgroup.center (SpecialLinearGroup (Fin 2) K) := hUL
  rw [SpecialLinearGroup.mem_center_iff] at hmem
  obtain ⟨z, _, hz⟩ := hmem
  have heq : (L * U).val = z • (U * L).val := by
    have h1 : (U * L).val * ((U * L)⁻¹ * (L * U)).val =
        (U * L).val * Matrix.scalar (Fin 2) z := congrArg (fun M ↦ (U * L).val * M) hz.symm
    have hmul_cancel : (U * L).val * ((U * L)⁻¹ * (L * U)).val = (L * U).val := by
      rw [← SpecialLinearGroup.coe_mul, mul_inv_cancel_left]
    rw [hmul_cancel] at h1
    refine h1.trans ?_
    ext i j
    simp only [Matrix.scalar_apply, Matrix.mul_diagonal, Matrix.smul_apply, smul_eq_mul, mul_comm]
  have h01 : ((L * U).val 0 1 : K) = 1 := by
    change (L.val * U.val) 0 1 = 1
    simp [U, L, SpecialLinearGroup.transvection, Matrix.transvection, Matrix.mul_apply,
      Fin.sum_univ_two, Matrix.single]
  have h01' : ((U * L).val 0 1 : K) = 1 := by
    change (U.val * L.val) 0 1 = 1
    simp [U, L, SpecialLinearGroup.transvection, Matrix.transvection, Matrix.mul_apply,
      Fin.sum_univ_two, Matrix.single]
  have h00 : ((L * U).val 0 0 : K) = 1 := by
    change (L.val * U.val) 0 0 = 1
    simp [U, L, SpecialLinearGroup.transvection, Matrix.transvection, Matrix.mul_apply,
      Fin.sum_univ_two, Matrix.single]
  have h00' : ((U * L).val 0 0 : K) = 1 + 1 := by
    change (U.val * L.val) 0 0 = 1 + 1
    simp [U, L, SpecialLinearGroup.transvection, Matrix.transvection, Matrix.mul_apply,
      Fin.sum_univ_two, Matrix.single]
  have hz1 : z = 1 := by
    have e01 := congrArg (fun M : Matrix (Fin 2) (Fin 2) K ↦ M 0 1) heq
    simpa only [Matrix.smul_apply, smul_eq_mul, h01, h01', mul_one] using e01.symm
  have e00 := congrArg (fun M : Matrix (Fin 2) (Fin 2) K ↦ M 0 0) heq
  rw [hz1, one_smul, h00, h00'] at e00
  exact one_ne_zero (left_eq_add.mp e00)

end Matrix.ProjectiveSpecialLinearGroup

namespace Matrix.ProjectiveGammaLinearGroup

private lemma centralizer_psl_finTwo_eq_bot (K : Type*) [Field K] :
    Subgroup.centralizer
      ((ProjectiveSpecialLinearGroup.toProjectiveGammaLinear 2 K).range :
        Set (ProjectiveGammaLinearGroup 2 K)) = ⊥ := by
  have hfaith := faithfulSMul (d := 2) (K := K) (by decide)
  rw [eq_bot_iff]
  intro g hg
  rw [Subgroup.mem_bot]
  refine hfaith.eq_of_smul_eq_smul fun x ↦ ?_
  rw [one_smul]
  have hcomm_psl : ∀ s : ProjectiveSpecialLinearGroup (Fin 2) K,
      g * ProjectiveSpecialLinearGroup.toProjectiveGammaLinear 2 K s =
        ProjectiveSpecialLinearGroup.toProjectiveGammaLinear 2 K s * g := fun s ↦
    (Subgroup.mem_centralizer_iff.mp hg _ ⟨s, rfl⟩).symm
  let e₀ : Fin 2 → K := ![1, 0]
  let e₁ : Fin 2 → K := ![0, 1]
  have he₀ : e₀ ≠ 0 := fun h0 ↦ one_ne_zero (congrFun h0 (0 : Fin 2))
  have he₁ : e₁ ≠ 0 := fun h0 ↦ one_ne_zero (congrFun h0 (1 : Fin 2))
  let p₀ : Projectivization K (Fin 2 → K) := Projectivization.mk K e₀ he₀
  let p₁ : Projectivization K (Fin 2 → K) := Projectivization.mk K e₁ he₁
  let U : SpecialLinearGroup (Fin 2) K :=
    SpecialLinearGroup.transvection (by decide : (0 : Fin 2) ≠ 1) (1 : K)
  let u_psl : ProjectiveSpecialLinearGroup (Fin 2) K := U
  have hu_fix_iff : ∀ y : Projectivization K (Fin 2 → K),
      ProjectiveSpecialLinearGroup.toProjectiveGammaLinear 2 K u_psl • y = y ↔ y = p₀ := by
    intro y
    induction y using Projectivization.ind with | h v hv =>
    rw [ProjectiveSpecialLinearGroup.toProjectiveGammaLinear_mk, mk_smul_mk,
      Projectivization.mk_eq_mk_iff, Projectivization.mk_eq_mk_iff]
    have hUv : linearToGammaLinear 2 K U.toGL • v = ![v 0 + v 1, v 1] := by
      ext i; change U.val.mulVec v i = _
      fin_cases i <;>
        simp [U, SpecialLinearGroup.transvection, Matrix.transvection, Matrix.mulVec,
          dotProduct, Fin.sum_univ_two, Matrix.single]
    simp_rw [hUv]
    refine ⟨fun ⟨a, ha⟩ ↦ ?_, fun ⟨a, ha⟩ ↦ ?_⟩
    · have ha0 := congrFun ha 0
      have ha1 := congrFun ha 1
      simp only [Pi.smul_apply, Units.smul_def, smul_eq_mul, Matrix.cons_val_zero,
        Matrix.cons_val_one] at ha0 ha1
      have hv1 : v 1 = 0 := by
        by_contra h1_ne
        have ha_eq : (a : K) = 1 := mul_right_cancel₀ h1_ne (ha1.trans (one_mul _).symm)
        rw [ha_eq, one_mul, left_eq_add] at ha0
        exact h1_ne ha0
      have hv0 : v 0 ≠ 0 := fun h0 ↦ hv (funext fun i ↦ by fin_cases i <;> assumption)
      refine ⟨Units.mk0 (v 0) hv0, ?_⟩
      ext i; fin_cases i <;> simp [e₀, hv1]
    · refine ⟨1, ?_⟩
      have hv1 : v 1 = 0 := by simpa [e₀] using (congrFun ha 1).symm
      ext i; fin_cases i <;> simp [hv1]
  have hgp₀ : g • p₀ = p₀ := by
    refine (hu_fix_iff (g • p₀)).mp ?_
    rw [← mul_smul, ← hcomm_psl u_psl, mul_smul, (hu_fix_iff p₀).mpr rfl]
  let L : K → SpecialLinearGroup (Fin 2) K := fun c ↦
    SpecialLinearGroup.transvection (by decide : (1 : Fin 2) ≠ 0) c
  have hL1_fix_iff : ∀ y : Projectivization K (Fin 2 → K),
      ProjectiveSpecialLinearGroup.toProjectiveGammaLinear 2 K (L 1 :
        ProjectiveSpecialLinearGroup (Fin 2) K) • y = y ↔ y = p₁ := by
    intro y
    induction y using Projectivization.ind with | h v hv =>
    rw [ProjectiveSpecialLinearGroup.toProjectiveGammaLinear_mk, mk_smul_mk,
      Projectivization.mk_eq_mk_iff, Projectivization.mk_eq_mk_iff]
    have hLv : linearToGammaLinear 2 K (L 1).toGL • v = ![v 0, v 0 + v 1] := by
      ext i; change (L 1).val.mulVec v i = _
      fin_cases i <;>
        simp [L, SpecialLinearGroup.transvection, Matrix.transvection, Matrix.mulVec,
          dotProduct, Fin.sum_univ_two, Matrix.single]
    simp_rw [hLv]
    refine ⟨fun ⟨a, ha⟩ ↦ ?_, fun ⟨a, ha⟩ ↦ ?_⟩
    · have ha0 := congrFun ha 0
      have ha1 := congrFun ha 1
      simp only [Pi.smul_apply, Units.smul_def, smul_eq_mul, Matrix.cons_val_zero,
        Matrix.cons_val_one] at ha0 ha1
      have hv0 : v 0 = 0 := by
        by_contra h0_ne
        have ha_eq : (a : K) = 1 := mul_right_cancel₀ h0_ne (ha0.trans (one_mul _).symm)
        rw [ha_eq, one_mul, right_eq_add] at ha1
        exact h0_ne ha1
      have hv1 : v 1 ≠ 0 := fun h1 ↦ hv (funext fun i ↦ by fin_cases i <;> assumption)
      refine ⟨Units.mk0 (v 1) hv1, ?_⟩
      ext i; fin_cases i <;> simp [e₁, hv0]
    · refine ⟨1, ?_⟩
      have hv0 : v 0 = 0 := by simpa [e₁] using (congrFun ha 0).symm
      ext i; fin_cases i <;> simp [hv0]
  have hgp₁ : g • p₁ = p₁ := by
    refine (hL1_fix_iff (g • p₁)).mp ?_
    rw [← mul_smul, ← hcomm_psl (L 1), mul_smul, (hL1_fix_iff p₁).mpr rfl]
  induction x using Projectivization.ind with | h v hv =>
  by_cases hv0 : v 0 = 0
  · have hv1 : v 1 ≠ 0 := fun h1 ↦ hv (funext fun i ↦ by fin_cases i <;> assumption)
    have hx_eq : Projectivization.mk K v hv = p₁ :=
      (Projectivization.mk_eq_mk_iff K v e₁ hv he₁).mpr
        ⟨Units.mk0 (v 1) hv1, funext fun i ↦ by fin_cases i <;> simp [e₁, hv0]⟩
    rw [hx_eq, hgp₁]
  · set c : K := (v 0)⁻¹ * v 1
    have hLc_p₀ : ProjectiveSpecialLinearGroup.toProjectiveGammaLinear 2 K
        (L c : ProjectiveSpecialLinearGroup (Fin 2) K) • p₀ = Projectivization.mk K v hv := by
      rw [ProjectiveSpecialLinearGroup.toProjectiveGammaLinear_mk, mk_smul_mk,
        Projectivization.mk_eq_mk_iff]
      refine ⟨(Units.mk0 (v 0) hv0)⁻¹, ?_⟩
      ext i
      change ((Units.mk0 (v 0) hv0)⁻¹) • v i = (L c).val.mulVec e₀ i
      rw [Units.smul_def, smul_eq_mul, Units.val_inv_eq_inv_val, Units.val_mk0]
      fin_cases i
      · simp [L, SpecialLinearGroup.transvection, Matrix.transvection, Matrix.mulVec,
          dotProduct, Fin.sum_univ_two, Matrix.single, e₀, inv_mul_cancel₀ hv0]
      · simp [L, SpecialLinearGroup.transvection, Matrix.transvection, Matrix.mulVec,
          dotProduct, Fin.sum_univ_two, Matrix.single, e₀, c]
    rw [← hLc_p₀, ← mul_smul, hcomm_psl (L c), mul_smul, hgp₀]

/-- **Socle theorem for $\mathrm{PSL}_2(K) \le H \le \mathrm{P\Gamma L}_2(K)$**: over a finite
field $K$ with $|K| \ge 4$, every subgroup $H \le \mathrm{P\Gamma L}_2(K)$ containing the canonical
image of $\mathrm{PSL}_2(K)$ is almost simple and satisfies
$\mathrm{Soc}(H) \simeq^* \mathrm{PSL}_2(K)$. -/
theorem socle_of_psl_le_projectiveGamma_finTwo {K : Type*} [Field K]
    (hq : 4 ≤ Nat.card K) (H : Subgroup (ProjectiveGammaLinearGroup 2 K))
    (hPSL : (ProjectiveSpecialLinearGroup.toProjectiveGammaLinear 2 K).range ≤ H) :
    Group.IsAlmostSimple H ∧
      Nonempty (Subgroup.socle H ≃* ProjectiveSpecialLinearGroup (Fin 2) K) := by
  set S := (ProjectiveSpecialLinearGroup.toProjectiveGammaLinear 2 K).range
  let S_H : Subgroup H := S.subgroupOf H
  have hIsoS : ProjectiveSpecialLinearGroup (Fin 2) K ≃* S :=
    MulEquiv.ofBijective
      (ProjectiveSpecialLinearGroup.toProjectiveGammaLinear 2 K).rangeRestrict
      ⟨fun _ _ h ↦ ProjectiveSpecialLinearGroup.toProjectiveGammaLinear_injective 2 K
          (congrArg Subtype.val h),
        (ProjectiveSpecialLinearGroup.toProjectiveGammaLinear 2 K).rangeRestrict_surjective⟩
  have hIsoSH : S_H ≃* S := Subgroup.subgroupOfEquivOfLe hPSL
  have hSimplePSL : IsSimpleGroup (ProjectiveSpecialLinearGroup (Fin 2) K) :=
    ProjectiveSpecialLinearGroup.isSimpleGroup_of_four_le_natCard hq
  have hNonabPSL : Group.IsNonabelianSimple (ProjectiveSpecialLinearGroup (Fin 2) K) :=
    Group.isNonabelianSimple_iff.mpr
      ⟨hSimplePSL, ProjectiveSpecialLinearGroup.not_isMulCommutative_psl_finTwo K⟩
  have hNonabSH : Group.IsNonabelianSimple S_H :=
    Group.IsNonabelianSimple.of_mulEquiv (hIsoS.trans hIsoSH.symm)
  have hNormSH : S_H.Normal := Subgroup.normal_subgroupOf
  have hCentSH : Subgroup.centralizer (S_H : Set H) = ⊥ := by
    rw [eq_bot_iff]
    intro h hh
    rw [Subgroup.mem_bot]
    have hcent_global : h.val ∈ Subgroup.centralizer (S : Set
        (ProjectiveGammaLinearGroup 2 K)) := by
      rw [Subgroup.mem_centralizer_iff]
      intro s hs
      exact congrArg Subtype.val (Subgroup.mem_centralizer_iff.mp hh ⟨s, hPSL hs⟩ hs)
    rw [centralizer_psl_finTwo_eq_bot K, Subgroup.mem_bot] at hcent_global
    exact Subtype.ext hcent_global
  have hSocleSH : S_H.IsAlmostSimpleSocle := ⟨hNormSH, hNonabSH, hCentSH⟩
  exact ⟨⟨⟨S_H, hSocleSH⟩⟩, ⟨(MulEquiv.subgroupCongr hSocleSH.socle_eq).trans
    (hIsoSH.trans hIsoS.symm)⟩⟩

end Matrix.ProjectiveGammaLinearGroup
