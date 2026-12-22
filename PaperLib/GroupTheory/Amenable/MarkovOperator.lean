module

public import TauCeti.Algebra.MonoidAlgebra.Augmentation.Basic
public import TauCeti.Algebra.MonoidAlgebra.Augmentation.Nilpotent
public import TauCeti.Algebra.MonoidAlgebra.Augmentation.Quotient
public import TauCeti.RepresentationTheory.Continuous.LeftRegular.Basic

/-!
# Symmetric Random Walks, Return Probabilities, and Markov Averaging Operators

For a group $G$, this module formalizes finitely supported symmetric probability distributions
$\mu \in \mathbb{R}[G]$, $n$-step return probabilities $p_\mu^{(n)} = \mu^{* n}(1)$, the identity
unit point mass $\mathrm{e}_1 \in \ell^2(G, \mathbb{R})$, and the Markov averaging algebra
homomorphism $M_\mu : \ell^2(G, \mathbb{R}) \to \ell^2(G, \mathbb{R})$, establishing norm
contraction, self-adjointness, the discrete Dirichlet form identity, the two-step contraction bound,
and the $2n$-step return-probability identity
$p_\mu^{(2n)} = \lVert M_\mu^n \mathrm{e}_1 \rVert_2^2$.

## Main declarations

- `MeasureTheory.Measure.unitMassOne`, `MeasureTheory.Measure.unitMassOne_def`,
  `MeasureTheory.Measure.coeFn_unitMassOne_apply`, `MeasureTheory.Measure.norm_unitMassOne`,
  `MeasureTheory.Measure.inner_unitMassOne_left`:
  unit point mass $\mathrm{e}_1 \in \ell^2(G, \mathbb{R})$ at $1 \in G$.
- `MonoidAlgebra.IsSymmetricProb`, `MonoidAlgebra.isSymmetricProb_def`,
  `MonoidAlgebra.isSymmetricProb_iff`, `MonoidAlgebra.isSymmetricProb_one`,
  `MonoidAlgebra.IsSymmetricProb.pow`, `MonoidAlgebra.isSymmetricProb_mapDomainRingEquiv_iff`,
  `MonoidAlgebra.exists_isSymmetricProb`, `MonoidAlgebra.exists_not_isSymmetricProb`,
  `MonoidAlgebra.returnProb`, `MonoidAlgebra.returnProb_apply`:
  finitely supported symmetric probability distributions on $G$, convolution-power stability,
  isomorphism invariance, `[Nontrivial]` positive and negative witnesses, and return probabilities.
- `MonoidAlgebra.markovAlgHom`, `MonoidAlgebra.markovAlgHom_def`,
  `MonoidAlgebra.coeFn_markovAlgHom_apply`, `MonoidAlgebra.markovAlgHom_one`,
  `MonoidAlgebra.markovAlgHom_mul`, `MonoidAlgebra.markovAlgHom_pow`,
  `MonoidAlgebra.IsSymmetricProb.norm_markovAlgHom_le_one`,
  `MonoidAlgebra.IsSymmetricProb.isSelfAdjoint_markovAlgHom`,
  `MonoidAlgebra.IsSymmetricProb.inner_sub_markovAlgHom_self`,
  `MonoidAlgebra.IsSymmetricProb.norm_sub_markovAlgHom_sq_apply_sq_le`,
  `MonoidAlgebra.IsSymmetricProb.returnProb_two_mul`:
  Markov averaging operator algebra homomorphism, self-adjoint contraction, Dirichlet form identity,
  two-step contraction bound, and $2n$-step return-probability norm identity.
-/

public section

open Filter Finset Function MeasureTheory
open scoped ENNReal InnerProductSpace MonoidAlgebra Pointwise Topology

namespace MeasureTheory.Measure

section UnitMassOne

/-- The unit point mass $\mathrm{e}_1 \in \ell^2(G, \mathbb{R})$ supported at $1 \in G$. -/
noncomputable def unitMassOne (G : Type*) [One G] [MeasurableSpace G]
    [MeasurableSingletonClass G] : Lp ℝ 2 (count : Measure G) :=
  indicatorConstLp 2 (measurableSet_singleton (1 : G)) (by simp) (1 : ℝ)

/-- Unfolding identity for `MeasureTheory.Measure.unitMassOne`. -/
theorem unitMassOne_def (G : Type*) [One G] [MeasurableSpace G] [MeasurableSingletonClass G] :
    unitMassOne G = indicatorConstLp 2 (measurableSet_singleton (1 : G)) (by simp) (1 : ℝ) := (rfl)

/-- Pointwise evaluation of `MeasureTheory.Measure.unitMassOne G`. -/
@[simp, grind =]
theorem coeFn_unitMassOne_apply {G : Type*} [One G] [MeasurableSpace G]
    [MeasurableSingletonClass G] [DecidableEq G] (x : G) :
    (unitMassOne G : G → ℝ) x = if x = 1 then 1 else 0 := by
  simpa [unitMassOne_def, Set.indicator_apply] using ae_count_iff.mp
    (indicatorConstLp_coeFn (p := 2) (μ := (count : Measure G))
      (s := ({(1 : G)} : Set G)) (hs := measurableSet_singleton (1 : G))
      (hμs := by simp) (c := (1 : ℝ))) x

/-- The unit point mass `MeasureTheory.Measure.unitMassOne G` has $\ell^2$-norm $1$. -/
@[simp]
theorem norm_unitMassOne (G : Type*) [One G] [MeasurableSpace G] [MeasurableSingletonClass G] :
    ‖unitMassOne G‖ = 1 := by
  rw [unitMassOne_def, norm_indicatorConstLp (by simp) (by simp)]; simp [measureReal_def]

/-- The unit point mass `MeasureTheory.Measure.unitMassOne G` is nonzero. -/
theorem unitMassOne_ne_zero (G : Type*) [One G] [MeasurableSpace G] [MeasurableSingletonClass G] :
    unitMassOne G ≠ 0 := fun h ↦ by simpa [h] using norm_unitMassOne G

/-- Taking the $\ell^2$-inner product with `unitMassOne G` evaluates `f` at $1 \in G$. -/
@[simp]
theorem inner_unitMassOne_left {G : Type*} [One G] [MeasurableSpace G]
    [MeasurableSingletonClass G] (f : Lp ℝ 2 (count : Measure G)) :
    ⟪unitMassOne G, f⟫_ℝ = (f : G → ℝ) 1 := by
  rw [unitMassOne_def, L2.inner_indicatorConstLp_one (measurableSet_singleton (1 : G)) (by simp),
    integral_singleton]; simp

end UnitMassOne

end MeasureTheory.Measure

namespace MonoidAlgebra

open MeasureTheory.Measure

section SymmetricProb

variable {G H : Type*} [Group G] [Group H]

/-- A finitely supported element $\mu \in \mathbb{R}[G]$ is a *symmetric probability distribution*
if all coefficients are nonnegative, sum to $1$, and are invariant under group inversion. -/
def IsSymmetricProb (μ : ℝ[G]) : Prop :=
  (∀ g : G, 0 ≤ μ.coeff g) ∧ μ.coeff.sum (fun _ r ↦ r) = 1 ∧ ∀ g : G, μ.coeff g⁻¹ = μ.coeff g

/-- Definitional expansion of `MonoidAlgebra.IsSymmetricProb`. -/
theorem isSymmetricProb_def (μ : ℝ[G]) :
    μ.IsSymmetricProb = ((∀ g : G, 0 ≤ μ.coeff g) ∧ μ.coeff.sum (fun _ r ↦ r) = 1 ∧
      ∀ g : G, μ.coeff g⁻¹ = μ.coeff g) := (rfl)

/-- Equivalence characterization of `MonoidAlgebra.IsSymmetricProb`. -/
@[simp, grind =]
theorem isSymmetricProb_iff {μ : ℝ[G]} :
    μ.IsSymmetricProb ↔ (∀ g : G, 0 ≤ μ.coeff g) ∧ μ.coeff.sum (fun _ r ↦ r) = 1 ∧
      ∀ g : G, μ.coeff g⁻¹ = μ.coeff g := Iff.rfl

/-- The identity element $1 = \delta_1 \in \mathbb{R}[G]$ is a symmetric probability
distribution. -/
theorem isSymmetricProb_one : (1 : ℝ[G]).IsSymmetricProb := by
  classical
  refine ⟨fun g ↦ ?_, by simp [MonoidAlgebra.one_def], fun g ↦ ?_⟩
  · rw [MonoidAlgebra.one_def, MonoidAlgebra.coeff_single]; by_cases hg : g = 1 <;> simp [hg]
  · rw [MonoidAlgebra.one_def, MonoidAlgebra.coeff_single]
    by_cases hg : g = 1
    · subst hg; simp
    · simp [hg, inv_ne_one.mpr hg]

namespace IsSymmetricProb

/-- Every coefficient of a symmetric probability distribution is nonnegative. -/
theorem coeff_nonneg {μ : ℝ[G]} (hμ : μ.IsSymmetricProb) (g : G) : 0 ≤ μ.coeff g := hμ.1 g

/-- The coefficients of a symmetric probability distribution sum to $1$ over `Finsupp.sum`. -/
theorem sum_coeff {μ : ℝ[G]} (hμ : μ.IsSymmetricProb) : μ.coeff.sum (fun _ r ↦ r) = 1 := hμ.2.1

/-- The coefficients of a symmetric probability distribution sum to $1$ over its support. -/
theorem sum_support_coeff {μ : ℝ[G]} (hμ : μ.IsSymmetricProb) :
    ∑ g ∈ μ.coeff.support, μ.coeff g = 1 := hμ.2.1

/-- The augmentation of a symmetric probability distribution equals $1$. -/
theorem augmentation_eq_one {μ : ℝ[G]} (hμ : μ.IsSymmetricProb) :
    MonoidAlgebra.augmentation ℝ G μ = 1 := by
  conv_lhs => rw [← MonoidAlgebra.sum_coeff_single μ]
  rw [Finsupp.sum, _root_.map_sum]; simpa using hμ.sum_support_coeff

/-- Coefficients of a symmetric probability distribution are invariant under inversion. -/
theorem coeff_inv {μ : ℝ[G]} (hμ : μ.IsSymmetricProb) (g : G) : μ.coeff g⁻¹ = μ.coeff g := hμ.2.2 g

/-- Every element in the support of a symmetric probability distribution has strictly positive
coefficient. -/
theorem coeff_pos_of_mem_support {μ : ℝ[G]} (hμ : μ.IsSymmetricProb) {g : G}
    (hg : g ∈ μ.coeff.support) : 0 < μ.coeff g :=
  lt_of_le_of_ne (hμ.coeff_nonneg g) (Finsupp.mem_support_iff.mp hg).symm

/-- The support of a symmetric probability distribution is closed under group inversion. -/
theorem inv_mem_support_iff {μ : ℝ[G]} (hμ : μ.IsSymmetricProb) {g : G} :
    g⁻¹ ∈ μ.coeff.support ↔ g ∈ μ.coeff.support := by simp [Finsupp.mem_support_iff, hμ.coeff_inv]

/-- Every symmetric probability distribution has nonempty support. -/
theorem support_nonempty {μ : ℝ[G]} (hμ : μ.IsSymmetricProb) : μ.coeff.support.Nonempty := by
  by_contra h; simpa [Finset.not_nonempty_iff_eq_empty.mp h] using hμ.sum_support_coeff

/-- Every coefficient of a symmetric probability distribution is at most $1$. -/
theorem coeff_le_one {μ : ℝ[G]} (hμ : μ.IsSymmetricProb) (g : G) : μ.coeff g ≤ 1 := by
  by_cases hg : g ∈ μ.coeff.support
  · exact hμ.sum_support_coeff ▸ Finset.single_le_sum (fun x _ ↦ hμ.coeff_nonneg x) hg
  · simp [Finsupp.notMem_support_iff.mp hg]

/-- Convolution powers of a symmetric probability distribution remain symmetric probabilities. -/
theorem pow {μ : ℝ[G]} (hμ : μ.IsSymmetricProb) : ∀ n : ℕ, (μ ^ n).IsSymmetricProb
  | 0 => by simpa using isSymmetricProb_one (G := G)
  | n + 1 => by
      classical
      have hn := hμ.pow n
      refine ⟨fun g ↦ ?_, ?_, fun g ↦ ?_⟩
      · rw [pow_succ, MonoidAlgebra.coeff_mul, Finsupp.sum]
        refine Finset.sum_nonneg fun x _ ↦ ?_
        rw [Finsupp.sum]; refine Finset.sum_nonneg fun y _ ↦ ?_
        by_cases h : x * y = g <;> simp [h, mul_nonneg (hn.coeff_nonneg x) (hμ.coeff_nonneg y)]
      · have haug : MonoidAlgebra.augmentation ℝ G (μ ^ (n + 1)) = 1 := by
          rw [map_pow, hμ.augmentation_eq_one, one_pow]
        conv_lhs at haug => rw [← MonoidAlgebra.sum_coeff_single (μ ^ (n + 1))]
        rw [Finsupp.sum, _root_.map_sum] at haug; simpa [Finsupp.sum] using haug
      · calc (μ ^ (n + 1)).coeff g⁻¹ = (μ ^ n * μ).coeff g⁻¹ := by rw [pow_succ]
          _ = ∑ x ∈ (μ ^ n).coeff.support, ∑ y ∈ μ.coeff.support,
                if y⁻¹ * x⁻¹ = g then μ.coeff y⁻¹ * (μ ^ n).coeff x⁻¹ else 0 := by
              rw [MonoidAlgebra.coeff_mul, Finsupp.sum]
              refine Finset.sum_congr rfl fun x _ ↦ ?_
              rw [Finsupp.sum]; refine Finset.sum_congr rfl fun y _ ↦ ?_
              have hiff : (x * y = g⁻¹) ↔ (y⁻¹ * x⁻¹ = g) := by rw [← inv_inj, mul_inv_rev, inv_inv]
              simp [hiff, hn.coeff_inv x, hμ.coeff_inv y, mul_comm]
          _ = ∑ u ∈ (μ ^ n).coeff.support, ∑ v ∈ μ.coeff.support,
                if v * u = g then μ.coeff v * (μ ^ n).coeff u else 0 :=
              Finset.sum_bij (fun x _ ↦ x⁻¹) (fun _ hx ↦ hn.inv_mem_support_iff.mpr hx)
                (fun _ _ _ _ h ↦ inv_injective h)
                (fun u hu ↦ ⟨u⁻¹, hn.inv_mem_support_iff.mpr hu, inv_inv u⟩) fun _ _ ↦
                Finset.sum_bij (fun y _ ↦ y⁻¹) (fun _ hy ↦ hμ.inv_mem_support_iff.mpr hy)
                  (fun _ _ _ _ h ↦ inv_injective h)
                  (fun v hv ↦ ⟨v⁻¹, hμ.inv_mem_support_iff.mpr hv, inv_inv v⟩) fun _ _ ↦ rfl
          _ = (μ * μ ^ n).coeff g := by rw [Finset.sum_comm, MonoidAlgebra.coeff_mul]; rfl
          _ = (μ ^ (n + 1)).coeff g := by rw [← Commute.pow_self μ n, pow_succ]

end IsSymmetricProb

/-- The zero element $0 \in \mathbb{R}[G]$ is not a symmetric probability distribution. -/
theorem not_isSymmetricProb_zero : ¬ (0 : ℝ[G]).IsSymmetricProb := by simp

/-- Transport of `MonoidAlgebra.IsSymmetricProb` across a group isomorphism. -/
theorem isSymmetricProb_mapDomainRingEquiv_iff (e : G ≃* H) {μ : ℝ[G]} :
    (MonoidAlgebra.mapDomainRingEquiv ℝ e μ).IsSymmetricProb ↔ μ.IsSymmetricProb := by
  have hcoeff (g : G) : (MonoidAlgebra.mapDomainRingEquiv ℝ e μ).coeff (e g) = μ.coeff g :=
    Finsupp.mapDomain_apply_of_injective e.injective μ.coeff g
  refine ⟨fun h ↦ ⟨fun g ↦ by simpa [hcoeff g] using h.coeff_nonneg (e g), ?_,
    fun g ↦ by simpa [← map_inv, hcoeff] using h.coeff_inv (e g)⟩,
    fun h ↦ ⟨fun y ↦ ?_, ?_, fun y ↦ ?_⟩⟩
  · have hsum : (Finsupp.mapDomain e μ.coeff).sum (fun _ r ↦ r) = 1 := h.sum_coeff
    rwa [Finsupp.sum_mapDomain_index (fun _ ↦ rfl) (fun _ _ _ ↦ rfl)] at hsum
  · obtain ⟨g, rfl⟩ := e.surjective y; simpa [hcoeff g] using h.coeff_nonneg g
  · change (Finsupp.mapDomain e μ.coeff).sum (fun _ r ↦ r) = 1
    rw [Finsupp.sum_mapDomain_index (fun _ ↦ rfl) (fun _ _ _ ↦ rfl)]; exact h.sum_coeff
  · obtain ⟨g, rfl⟩ := e.surjective y; simpa [← map_inv, hcoeff] using h.coeff_inv g

/-- Every nontrivial group $G$ admits a symmetric probability distribution $\mu \neq 1$. -/
theorem exists_isSymmetricProb [Nontrivial G] : ∃ μ : ℝ[G], μ.IsSymmetricProb ∧ μ ≠ 1 := by
  classical
  obtain ⟨g, hg⟩ := exists_ne (1 : G)
  set μ : ℝ[G] := (2⁻¹ : ℝ) • (MonoidAlgebra.single g 1 + MonoidAlgebra.single g⁻¹ 1)
  refine ⟨μ, ⟨fun x ↦ ?_, ?_, fun x ↦ ?_⟩, fun hμ1 ↦ ?_⟩
  · simp only [μ, coeff_smul, coeff_add, coeff_single, _root_.smul_apply, _root_.add_apply,
      smul_eq_mul]
    have hx1 : 0 ≤ (Finsupp.single g (1 : ℝ)) x := by by_cases h : g = x <;> simp [h]
    have hx2 : 0 ≤ (Finsupp.single g⁻¹ (1 : ℝ)) x := by by_cases h : g⁻¹ = x <;> simp [h]
    positivity
  · have haug : MonoidAlgebra.augmentation ℝ G μ = 1 := by simp [μ, map_add]; norm_num
    conv_lhs at haug => rw [← MonoidAlgebra.sum_coeff_single μ]
    rw [Finsupp.sum, _root_.map_sum] at haug; simpa [Finsupp.sum] using haug
  · simp only [μ, coeff_smul, coeff_add, coeff_single, _root_.smul_apply, _root_.add_apply,
      smul_eq_mul, Finsupp.single_apply]
    simp [inv_eq_iff_eq_inv, add_comm]
  · have hc : μ.coeff 1 = (1 : ℝ[G]).coeff 1 := congrArg (fun z : ℝ[G] ↦ z.coeff 1) hμ1
    simp [μ, hg] at hc

/-- On $\mathbb{Z}$ (written multiplicatively), $\delta_1$ is normalized and nonnegative yet
asymmetric, hence is not `IsSymmetricProb`. -/
theorem not_isSymmetricProb_single_ofAdd_one :
    ¬ (MonoidAlgebra.single (Multiplicative.ofAdd (1 : ℤ)) (1 : ℝ)).IsSymmetricProb := by
  intro h
  have hinv := h.coeff_inv (Multiplicative.ofAdd (1 : ℤ))
  have hne : Multiplicative.ofAdd (1 : ℤ) ≠ (Multiplicative.ofAdd (1 : ℤ))⁻¹ := by decide
  simp [MonoidAlgebra.coeff_single, hne] at hinv

/-- Every nontrivial group $G$ admits a nonzero element $\mu \in \mathbb{R}[G]$ supported outside
$1$ failing `IsSymmetricProb`. -/
theorem exists_not_isSymmetricProb [Nontrivial G] :
    ∃ μ : ℝ[G], μ.coeff 1 = 0 ∧ μ ≠ 0 ∧ ¬ μ.IsSymmetricProb := by
  obtain ⟨g, hg⟩ := exists_ne (1 : G)
  refine ⟨MonoidAlgebra.single g (-1), by simp [hg],
    MonoidAlgebra.single_ne_zero.mpr (by norm_num), fun h ↦ ?_⟩
  have hnn := h.coeff_nonneg g
  simp only [coeff_single, Finsupp.single_eq_same] at hnn
  linarith

/-- The *$n$-step return probability* $p_\mu^{(n)} = \mu^{* n}(1)$ of $\mu \in \mathbb{R}[G]$ to
$1 \in G$. -/
noncomputable def returnProb (μ : ℝ[G]) (n : ℕ) : ℝ := (μ ^ n).coeff 1

/-- Definitional evaluation formula for `MonoidAlgebra.returnProb`. -/
@[grind =]
theorem returnProb_apply (μ : ℝ[G]) (n : ℕ) : μ.returnProb n = (μ ^ n).coeff 1 := (rfl)

/-- The $0$-step return probability of any $\mu \in \mathbb{R}[G]$ is $1$. -/
@[simp, grind =]
theorem returnProb_zero (μ : ℝ[G]) : μ.returnProb 0 = 1 := by simp [returnProb_apply]

/-- The $1$-step return probability of $\mu \in \mathbb{R}[G]$ equals $\mu(1)$. -/
@[simp, grind =]
theorem returnProb_one (μ : ℝ[G]) : μ.returnProb 1 = μ.coeff 1 := by simp [returnProb_apply]

/-- The $n$-step return probability of the identity distribution $1 \in \mathbb{R}[G]$ is $1$. -/
@[simp, grind =]
theorem one_returnProb (n : ℕ) : (1 : ℝ[G]).returnProb n = 1 := by simp [returnProb_apply]

/-- Every $n$-step return probability of a symmetric probability distribution is nonnegative. -/
theorem IsSymmetricProb.returnProb_nonneg {μ : ℝ[G]} (hμ : μ.IsSymmetricProb) (n : ℕ) :
    0 ≤ μ.returnProb n := (hμ.pow n).coeff_nonneg 1

/-- Every $n$-step return probability of a symmetric probability distribution is at most $1$. -/
theorem IsSymmetricProb.returnProb_le_one {μ : ℝ[G]} (hμ : μ.IsSymmetricProb) (n : ℕ) :
    μ.returnProb n ≤ 1 := (hμ.pow n).coeff_le_one 1

end SymmetricProb

section MarkovOperator

variable {G : Type*} [Group G] [MeasurableSpace G] [DiscreteMeasurableSpace G]

/-- The **Markov averaging algebra homomorphism** $M : \mathbb{R}[G] \to \mathcal{B}(\ell^2(G,
\mathbb{R}))$ sending $\mu \mapsto \sum_{g \in \mathrm{supp}(\mu)} \mu(g)\,\lambda_G(g)$. -/
noncomputable def markovAlgHom :
    ℝ[G] →ₐ[ℝ] (Lp ℝ 2 (count : Measure G) →L[ℝ] Lp ℝ 2 (count : Measure G)) :=
  MonoidAlgebra.lift ℝ (Lp ℝ 2 (count : Measure G) →L[ℝ] Lp ℝ 2 (count : Measure G)) G
    ((count : Measure G).leftRegular ℝ ℝ 2).toMonoidHom

/-- Definitional expansion of `MonoidAlgebra.markovAlgHom`. -/
theorem markovAlgHom_def :
    markovAlgHom (G := G) =
      MonoidAlgebra.lift ℝ (Lp ℝ 2 (count : Measure G) →L[ℝ] Lp ℝ 2 (count : Measure G)) G
        ((count : Measure G).leftRegular ℝ ℝ 2).toMonoidHom := (rfl)

/-- Value of `MonoidAlgebra.markovAlgHom` on a scaled point mass `MonoidAlgebra.single g r`. -/
@[simp, grind =]
theorem markovAlgHom_single (g : G) (r : ℝ) :
    markovAlgHom (MonoidAlgebra.single g r) = r • (count : Measure G).leftRegular ℝ ℝ 2 g := by
  rw [markovAlgHom_def, MonoidAlgebra.lift_single]; rfl

/-- Value of `MonoidAlgebra.markovAlgHom` on a group basis element `MonoidAlgebra.of ℝ G g`. -/
theorem markovAlgHom_of (g : G) :
    markovAlgHom (MonoidAlgebra.of ℝ G g) = (count : Measure G).leftRegular ℝ ℝ 2 g := by
  rw [markovAlgHom_def, MonoidAlgebra.lift_of]; rfl

/-- Expansion of `MonoidAlgebra.markovAlgHom` over $\mathrm{supp}(\mu)$. -/
theorem markovAlgHom_eq_sum (μ : ℝ[G]) :
    markovAlgHom μ =
      ∑ g ∈ μ.coeff.support, μ.coeff g • (count : Measure G).leftRegular ℝ ℝ 2 g := by
  rw [markovAlgHom_def, MonoidAlgebra.lift_apply, Finsupp.sum]; rfl

/-- Vector-applied expansion of `MonoidAlgebra.markovAlgHom` over $\mathrm{supp}(\mu)$. -/
theorem markovAlgHom_apply_eq_sum (μ : ℝ[G]) (ξ : Lp ℝ 2 (count : Measure G)) :
    markovAlgHom μ ξ =
      ∑ g ∈ μ.coeff.support, μ.coeff g • (count : Measure G).leftRegular ℝ ℝ 2 g ξ := by
  rw [markovAlgHom_eq_sum, sum_apply]; rfl

/-- Pointwise evaluation formula $(M_\mu \xi)(x) = \sum_{g \in \mathrm{supp}(\mu)} \mu(g)\,
\xi(g^{-1} x)$ on $\ell^2(G, \mathbb{R})$. -/
@[simp, grind =]
theorem coeFn_markovAlgHom_apply (μ : ℝ[G]) (ξ : Lp ℝ 2 (count : Measure G)) (x : G) :
    (markovAlgHom μ ξ : G → ℝ) x =
      ∑ g ∈ μ.coeff.support, μ.coeff g * (ξ : G → ℝ) (g⁻¹ * x) := by
  rw [markovAlgHom_apply_eq_sum, ae_count_iff.mp
    (Lp.coeFn_finsetSum μ.coeff.support fun g ↦
      μ.coeff g • (count : Measure G).leftRegular ℝ ℝ 2 g ξ) x, Finset.sum_apply]
  refine Finset.sum_congr rfl fun g _ ↦ ?_
  simp [ae_count_iff.mp (Lp.coeFn_smul (μ.coeff g) ((count : Measure G).leftRegular ℝ ℝ 2 g ξ)) x,
    ae_count_iff.mp (coeFn_leftRegular (𝕜 := ℝ) count 2 g ξ) x]

/-- The Markov operator of $\delta_1 = 1 \in \mathbb{R}[G]$ is
$\mathrm{id}_{\ell^2(G, \mathbb{R})}$. -/
theorem markovAlgHom_one :
    markovAlgHom (1 : ℝ[G]) = ContinuousLinearMap.id ℝ (Lp ℝ 2 (count : Measure G)) :=
  map_one markovAlgHom

/-- Convolution in $\mathbb{R}[G]$ maps to operator composition under `markovAlgHom`. -/
theorem markovAlgHom_mul (μ ν : ℝ[G]) :
    markovAlgHom (μ * ν) = (markovAlgHom μ).comp (markovAlgHom ν) := map_mul markovAlgHom μ ν

/-- Convolution powers $\mu^{* n}$ map to operator powers $M_\mu^n$ under `markovAlgHom`. -/
theorem markovAlgHom_pow (μ : ℝ[G]) (n : ℕ) :
    markovAlgHom (μ ^ n) = markovAlgHom μ ^ n := map_pow markovAlgHom μ n

/-- Matrix coefficient of `markovAlgHom` at $\mathrm{e}_1$ recovers $\nu(1)$. -/
theorem inner_unitMassOne_markovAlgHom_unitMassOne (ν : ℝ[G]) :
    ⟪unitMassOne G, markovAlgHom ν (unitMassOne G)⟫_ℝ = ν.coeff 1 := by
  classical
  rw [inner_unitMassOne_left, coeFn_markovAlgHom_apply]
  simp only [coeFn_unitMassOne_apply, mul_one, inv_eq_one, mul_ite, mul_zero, Finset.sum_ite_eq']
  by_cases h1 : (1 : G) ∈ ν.coeff.support
  · simp [h1]
  · simp [h1, Finsupp.notMem_support_iff.mp h1]

namespace IsSymmetricProb

variable {μ : ℝ[G]}

/-- A symmetric probability distribution acts as a norm contraction on $\ell^2(G, \mathbb{R})$. -/
theorem norm_markovAlgHom_apply_le (hμ : μ.IsSymmetricProb) (ξ : Lp ℝ 2 (count : Measure G)) :
    ‖markovAlgHom μ ξ‖ ≤ ‖ξ‖ := by
  calc ‖markovAlgHom μ ξ‖
      ≤ ∑ g ∈ μ.coeff.support, ‖μ.coeff g • (count : Measure G).leftRegular ℝ ℝ 2 g ξ‖ := by
        rw [markovAlgHom_apply_eq_sum]; exact norm_sum_le _ _
    _ = (∑ g ∈ μ.coeff.support, μ.coeff g) * ‖ξ‖ := by
        rw [Finset.sum_mul]
        exact Finset.sum_congr rfl fun g _ ↦ by
          rw [norm_smul, Real.norm_of_nonneg (hμ.coeff_nonneg g), norm_leftRegular_apply]
    _ = ‖ξ‖ := by rw [hμ.sum_support_coeff, one_mul]

/-- The Markov operator of a symmetric probability distribution has operator norm at most $1$. -/
theorem norm_markovAlgHom_le_one (hμ : μ.IsSymmetricProb) : ‖markovAlgHom μ‖ ≤ 1 :=
  ContinuousLinearMap.opNorm_le_bound _ zero_le_one fun ξ ↦ by
    simpa only [one_mul] using hμ.norm_markovAlgHom_apply_le ξ

/-- Symmetry of the Markov operator with respect to the $\ell^2(G, \mathbb{R})$ inner product. -/
theorem inner_markovAlgHom_left (hμ : μ.IsSymmetricProb) (ξ η : Lp ℝ 2 (count : Measure G)) :
    ⟪markovAlgHom μ ξ, η⟫_ℝ = ⟪ξ, markovAlgHom μ η⟫_ℝ := by
  have hunit := isUnitary_leftRegular (G := G) (𝕜 := ℝ) (E := ℝ) count
  rw [markovAlgHom_apply_eq_sum, markovAlgHom_apply_eq_sum, sum_inner, inner_sum]
  simp only [real_inner_smul_left, real_inner_smul_right]
  calc ∑ g ∈ μ.coeff.support, μ.coeff g * ⟪(count : Measure G).leftRegular ℝ ℝ 2 g ξ, η⟫_ℝ
      = ∑ g ∈ μ.coeff.support, μ.coeff g⁻¹ * ⟪ξ, (count : Measure G).leftRegular ℝ ℝ 2 g⁻¹ η⟫_ℝ :=
        Finset.sum_congr rfl fun g _ ↦ by rw [hunit.inner_map_left, hμ.coeff_inv]
    _ = ∑ h ∈ μ.coeff.support, μ.coeff h * ⟪ξ, (count : Measure G).leftRegular ℝ ℝ 2 h η⟫_ℝ :=
        Finset.sum_bij (fun g _ ↦ g⁻¹) (fun _ hg ↦ hμ.inv_mem_support_iff.mpr hg)
          (fun _ _ _ _ h ↦ inv_injective h)
          (fun h hh ↦ ⟨h⁻¹, hμ.inv_mem_support_iff.mpr hh, inv_inv h⟩) fun _ _ ↦ rfl

/-- The Markov operator of a symmetric probability distribution is self-adjoint. -/
theorem isSelfAdjoint_markovAlgHom (hμ : μ.IsSymmetricProb) : IsSelfAdjoint (markovAlgHom μ) := by
  rw [ContinuousLinearMap.isSelfAdjoint_iff', eq_comm, ContinuousLinearMap.eq_adjoint_iff]
  exact hμ.inner_markovAlgHom_left

/-- **Discrete Dirichlet Form Identity**:
$\langle \xi - M_\mu \xi, \xi \rangle = \frac{1}{2} \sum_{g \in \mathrm{supp}(\mu)} \mu(g)
\lVert \lambda_G(g)\xi - \xi \rVert_2^2$. -/
theorem inner_sub_markovAlgHom_self (hμ : μ.IsSymmetricProb) (ξ : Lp ℝ 2 (count : Measure G)) :
    ⟪ξ - markovAlgHom μ ξ, ξ⟫_ℝ =
      (1 / 2 : ℝ) * ∑ g ∈ μ.coeff.support,
        μ.coeff g * ‖(count : Measure G).leftRegular ℝ ℝ 2 g ξ - ξ‖ ^ 2 := by
  have hdisp (g : G) : ‖(count : Measure G).leftRegular ℝ ℝ 2 g ξ - ξ‖ ^ 2 =
      2 * ‖ξ‖ ^ 2 - 2 * ⟪(count : Measure G).leftRegular ℝ ℝ 2 g ξ, ξ⟫_ℝ := by
    rw [norm_sub_sq_real, norm_leftRegular_apply]; ring
  simp_rw [hdisp, mul_sub, Finset.sum_sub_distrib, ← Finset.sum_mul, hμ.sum_support_coeff, one_mul]
  have h2 : ∑ g ∈ μ.coeff.support,
      μ.coeff g * (2 * ⟪(count : Measure G).leftRegular ℝ ℝ 2 g ξ, ξ⟫_ℝ) =
        2 * ⟪markovAlgHom μ ξ, ξ⟫_ℝ := by
    rw [markovAlgHom_apply_eq_sum, sum_inner, Finset.mul_sum]
    exact Finset.sum_congr rfl fun g _ ↦ by rw [real_inner_smul_left]; ring
  rw [h2, inner_sub_left, real_inner_self_eq_norm_sq]; ring

/-- **Two-Step Contraction Bound**:
$\lVert \xi - M_\mu^2 \xi \rVert_2^2 \le \lVert \xi \rVert_2^2 - \lVert M_\mu \xi \rVert_2^2$. -/
theorem norm_sub_markovAlgHom_sq_apply_sq_le (hμ : μ.IsSymmetricProb)
    (ξ : Lp ℝ 2 (count : Measure G)) :
    ‖ξ - (markovAlgHom μ ^ 2) ξ‖ ^ 2 ≤ ‖ξ‖ ^ 2 - ‖markovAlgHom μ ξ‖ ^ 2 := by
  have hsq_apply : (markovAlgHom μ ^ 2) ξ = markovAlgHom μ (markovAlgHom μ ξ) := by
    rw [sq, ContinuousLinearMap.mul_def, ContinuousLinearMap.comp_apply]
  have hinner : ⟪ξ, markovAlgHom μ (markovAlgHom μ ξ)⟫_ℝ = ‖markovAlgHom μ ξ‖ ^ 2 := by
    rw [← hμ.inner_markovAlgHom_left, real_inner_self_eq_norm_sq]
  have hcontr :=
    pow_le_pow_left₀ (norm_nonneg _) (hμ.norm_markovAlgHom_apply_le (markovAlgHom μ ξ)) 2
  rw [hsq_apply, norm_sub_sq_real, hinner]; linarith

/-- **$2n$-Step Return Identity**: $p_\mu^{(2n)} = \lVert M_\mu^n \mathrm{e}_1 \rVert_2^2$. -/
theorem returnProb_two_mul (hμ : μ.IsSymmetricProb) (n : ℕ) :
    μ.returnProb (2 * n) = ‖(markovAlgHom μ ^ n) (unitMassOne G)‖ ^ 2 := by
  have hsym :=
    ContinuousLinearMap.isSelfAdjoint_iff_isSymmetric.mp (hμ.isSelfAdjoint_markovAlgHom.pow n)
  rw [returnProb_apply, ← inner_unitMassOne_markovAlgHom_unitMassOne (μ ^ (2 * n)),
    markovAlgHom_pow, two_mul, pow_add, ContinuousLinearMap.mul_def,
    ContinuousLinearMap.comp_apply, real_inner_comm]
  exact (hsym ((markovAlgHom μ ^ n) (unitMassOne G)) (unitMassOne G)).trans
    (real_inner_self_eq_norm_sq _)

end IsSymmetricProb

end MarkovOperator

end MonoidAlgebra
