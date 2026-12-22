module

public import PaperLib.Probability.ProbabilityMassFunction.Basic

/-!
# Product Type Profiles, Independent Product Distributions, and Coordinate Marginals

This module formalizes dependent product type profiles $\theta \in \prod_{j \in I} \Theta_j$,
complementary other-coordinate profiles (`ProbabilityTheory.OtherTypes`), coordinate extension and
restriction maps (`ProbabilityTheory.extendProfile`, `ProbabilityTheory.restrictOther`) realizing
`Equiv.piSplitAt`, real-valued independent product distributions
(`ProbabilityTheory.prodTypeDist`) and complementary marginal products
(`ProbabilityTheory.otherTypeDist`), coordinate factorization and Fubini summation, product
probability mass functions (`ProbabilityTheory.prodPMF`), and coordinate marginal recovery via
`PMF.map` (`ProbabilityTheory.map_eval_prodPMF`).

## Main declarations

- `ProbabilityTheory.OtherTypes`: complementary product $\prod_{j \ne i} \Theta_j$ of coordinates
  other than $i$.
- `ProbabilityTheory.extendProfile`, `ProbabilityTheory.restrictOther`: coordinate-splitting
  extension and restriction maps between $\Theta_i \times \prod_{j \ne i} \Theta_j$ and
  $\prod_{j \in I} \Theta_j$.
- `ProbabilityTheory.prodTypeDist`, `ProbabilityTheory.otherTypeDist`: independent product
  distributions on $\prod_{j \in I} \Theta_j$ and $\prod_{j \ne i} \Theta_j$.
- `ProbabilityTheory.prodTypeDist_extendProfile`,
  `ProbabilityTheory.prodTypeDist_eq_mul_otherTypeDist`,
  `ProbabilityTheory.sum_typeProfile_eq_sum_otherTypes`: coordinate factorization and Fubini
  summation across coordinate $i$ and complementary coordinates $j \ne i$.
- `ProbabilityTheory.isProbDist_prodTypeDist`, `ProbabilityTheory.isProbDist_otherTypeDist`:
  preservation of `ProbabilityTheory.IsProbDist` under finite products.
- `ProbabilityTheory.prodPMF`, `ProbabilityTheory.map_eval_prodPMF`: independent product
  probability mass function on $\prod_{j \in I} \Theta_j$ and recovery of its $i$-th coordinate
  marginal $P_i$ under projection $\theta \mapsto \theta_i$.

## References

* Shaojie Tang, *Stochastic Submodular Probing with State-Dependent Costs*, arXiv:1909.01795
  (2019) (source licensed under CC BY 4.0).
-/

@[expose] public section

open scoped BigOperators ENNReal

namespace ProbabilityTheory

section ProductProfiles

variable {I : Type*} (Θ : I → Type*)

/-- Complementary product profile $\theta_{-i} = (\theta_j)_{j \ne i} \in \prod_{j \ne i} \Theta_j$
assigning a coordinate $\theta_j \in \Theta_j$ to every index $j \ne i$. -/
abbrev OtherTypes (i : I) : Type _ :=
  ∀ j : {j : I // j ≠ i}, Θ j.val

variable {Θ}

/-- Combine coordinate $i$'s value $\theta_i \in \Theta_i$ and a complementary profile
$\theta_{-i} \in \prod_{j \ne i} \Theta_j$ into a full product profile in
$\prod_{j \in I} \Theta_j$. -/
def extendProfile [DecidableEq I] (i : I) (θi : Θ i) (θo : OtherTypes Θ i) :
    ∀ j : I, Θ j :=
  (Equiv.piSplitAt i Θ).symm (θi, θo)

/-- Unfolding formula for `ProbabilityTheory.extendProfile`. -/
lemma extendProfile_def [DecidableEq I] (i : I) (θi : Θ i) (θo : OtherTypes Θ i) :
    extendProfile i θi θo = (Equiv.piSplitAt i Θ).symm (θi, θo) :=
  rfl

/-- Evaluating the extended profile $\mathrm{ext}_i(\theta_i, \theta_{-i})$ at coordinate $i$
recovers $\theta_i$. -/
@[simp, grind =]
lemma extendProfile_self [DecidableEq I] (i : I) (θi : Θ i) (θo : OtherTypes Θ i) :
    extendProfile i θi θo i = θi := by
  simp [extendProfile, Equiv.piSplitAt]

/-- Evaluating the extended profile $\mathrm{ext}_i(\theta_i, \theta_{-i})$ at any coordinate
$j \ne i$ recovers $\theta_{-i, j}$. -/
@[simp, grind =]
lemma extendProfile_ne [DecidableEq I] {i j : I} (h : j ≠ i) (θi : Θ i) (θo : OtherTypes Θ i) :
    extendProfile i θi θo j = θo ⟨j, h⟩ := by
  simp [extendProfile, Equiv.piSplitAt, h]

/-- Restrict a full product profile $\theta \in \prod_{j \in I} \Theta_j$ to the complementary
profile $\theta_{-i} \in \prod_{j \ne i} \Theta_j$ indexed by $j \ne i$. -/
def restrictOther (i : I) (θ : ∀ j : I, Θ j) : OtherTypes Θ i :=
  fun j ↦ θ j.val

/-- Unfolding formula for `ProbabilityTheory.restrictOther`. -/
lemma restrictOther_def (i : I) (θ : ∀ j : I, Θ j) :
    restrictOther i θ = fun (j : {j : I // j ≠ i}) ↦ θ j.val :=
  rfl

/-- Evaluating the restricted profile $\mathrm{res}_i(\theta)$ at $j \ne i$ returns $\theta_j$. -/
@[simp, grind =]
lemma restrictOther_apply (i : I) (θ : ∀ k : I, Θ k) (j : {j : I // j ≠ i}) :
    restrictOther i θ j = θ j.val :=
  rfl

/-- Restricting the extended profile $\mathrm{ext}_i(\theta_i, \theta_{-i})$ to indices $j \ne i$
recovers $\theta_{-i}$. -/
@[simp, grind =]
lemma restrictOther_extendProfile [DecidableEq I] (i : I) (θi : Θ i) (θo : OtherTypes Θ i) :
    restrictOther i (extendProfile i θi θo) = θo := by
  ext ⟨j, hj⟩
  simp [hj]

/-- Recombining coordinate $\theta_i$ and the complementary profile $\mathrm{res}_i(\theta)$ via
$\mathrm{ext}_i$ recovers the full profile $\theta$. -/
@[simp, grind =]
lemma extendProfile_restrictOther_self [DecidableEq I] (i : I) (θ : ∀ j : I, Θ j) :
    extendProfile i (θ i) (restrictOther i θ) = θ :=
  (Equiv.piSplitAt i Θ).symm_apply_apply θ

/-- Replacing coordinate $i$ in a full profile $\theta$ via
$\mathrm{ext}_i(\theta'_i, \mathrm{res}_i(\theta))$ agrees with updating $\theta$ at $i$ to
$\theta'_i$. -/
lemma extendProfile_restrictOther_eq_update [DecidableEq I] (i : I) (θi' : Θ i)
    (θ : ∀ j : I, Θ j) :
    extendProfile i θi' (restrictOther i θ) = Function.update θ i θi' := by
  ext j
  rcases eq_or_ne j i with rfl | hne
  · simp
  · simp [hne]

/-- Forward evaluation of the dependent product coordinate-splitting equivalence at $i$ in terms
of `ProbabilityTheory.restrictOther`. -/
lemma piSplitAt_apply_eq_restrictOther [DecidableEq I] (i : I) (θ : ∀ j : I, Θ j) :
    Equiv.piSplitAt i Θ θ = (θ i, restrictOther i θ) :=
  rfl

/-- Inverse evaluation of the dependent product coordinate-splitting equivalence at $i$ in terms
of `ProbabilityTheory.extendProfile`. -/
lemma piSplitAt_symm_apply_eq_extendProfile [DecidableEq I] (i : I) (p : Θ i × OtherTypes Θ i) :
    (Equiv.piSplitAt i Θ).symm p = extendProfile i p.1 p.2 :=
  rfl

/-- The independent product distribution $F(\theta) = \prod_{j \in I} F_j(\theta_j)$ over full
product profiles $\theta \in \prod_{j \in I} \Theta_j$. -/
def prodTypeDist [Fintype I] (F : ∀ i, Θ i → ℝ) (θ : ∀ j : I, Θ j) : ℝ :=
  ∏ i : I, F i (θ i)

/-- Unfolding formula for `ProbabilityTheory.prodTypeDist`. -/
lemma prodTypeDist_def [Fintype I] (F : ∀ i, Θ i → ℝ) :
    prodTypeDist F = fun θ ↦ ∏ i : I, F i (θ i) :=
  rfl

/-- At any full profile $\theta \in \prod_{j \in I} \Theta_j$, `ProbabilityTheory.prodTypeDist F`
evaluates to $\prod_{j \in I} F_j(\theta_j)$. -/
@[simp, grind =]
lemma prodTypeDist_apply [Fintype I] (F : ∀ i, Θ i → ℝ) (θ : ∀ j : I, Θ j) :
    prodTypeDist F θ = ∏ i : I, F i (θ i) :=
  rfl

/-- The marginal product distribution $F_{-i}(\theta_{-i}) = \prod_{j \ne i} F_j(\theta_{-i, j})$
over complementary profiles $\theta_{-i} \in \prod_{j \ne i} \Theta_j$. -/
def otherTypeDist [Fintype I] [DecidableEq I] (F : ∀ i, Θ i → ℝ) (i : I)
    (θo : OtherTypes Θ i) : ℝ :=
  ∏ j : {j : I // j ≠ i}, F j.val (θo j)

/-- Unfolding formula for `ProbabilityTheory.otherTypeDist`. -/
lemma otherTypeDist_def [Fintype I] [DecidableEq I] (F : ∀ i, Θ i → ℝ) (i : I) :
    otherTypeDist F i = fun θo ↦ ∏ j : {j : I // j ≠ i}, F j.val (θo j) :=
  rfl

/-- At any complementary profile $\theta_{-i} \in \prod_{j \ne i} \Theta_j$,
`ProbabilityTheory.otherTypeDist F i` evaluates to $\prod_{j \ne i} F_j(\theta_{-i, j})$. -/
@[simp, grind =]
lemma otherTypeDist_apply [Fintype I] [DecidableEq I] (F : ∀ i, Θ i → ℝ) (i : I)
    (θo : OtherTypes Θ i) :
    otherTypeDist F i θo = ∏ j : {j : I // j ≠ i}, F j.val (θo j) :=
  rfl

/-- At an extended profile $\mathrm{ext}_i(\theta_i, \theta_{-i})$, the independent product
distribution factors as
$F(\mathrm{ext}_i(\theta_i, \theta_{-i})) = F_i(\theta_i) \, F_{-i}(\theta_{-i})$. -/
lemma prodTypeDist_extendProfile [Fintype I] [DecidableEq I] (F : ∀ i, Θ i → ℝ) (i : I)
    (θi : Θ i) (θo : OtherTypes Θ i) :
    prodTypeDist F (extendProfile i θi θo) = F i θi * otherTypeDist F i θo := by
  simp only [prodTypeDist_apply, otherTypeDist_apply]
  rw [← Finset.mul_prod_erase Finset.univ _ (Finset.mem_univ i), extendProfile_self]
  congr 1
  rw [Finset.prod_subtype (Finset.univ.erase i) (p := fun j ↦ j ≠ i) (by simp)]
  refine Finset.prod_congr rfl fun j _ ↦ ?_
  rw [extendProfile_ne j.property]

/-- For any full profile $\theta \in \prod_{j \in I} \Theta_j$ and coordinate $i \in I$, the
independent product distribution factors as
$F(\theta) = F_i(\theta_i) \, F_{-i}(\mathrm{res}_i(\theta))$. -/
lemma prodTypeDist_eq_mul_otherTypeDist [Fintype I] [DecidableEq I] (F : ∀ i, Θ i → ℝ) (i : I)
    (θ : ∀ j : I, Θ j) :
    prodTypeDist F θ = F i (θ i) * otherTypeDist F i (restrictOther i θ) := by
  conv_lhs => rw [← extendProfile_restrictOther_self i θ]
  exact prodTypeDist_extendProfile F i (θ i) (restrictOther i θ)

/-- Fubini summation over full product profiles $\theta \in \prod_{j \in I} \Theta_j$ decomposed
into coordinate $i$ and complementary coordinates $j \ne i$. -/
lemma sum_typeProfile_eq_sum_otherTypes [Fintype I] [DecidableEq I] [∀ i, Fintype (Θ i)]
    (i : I) (f : (∀ j : I, Θ j) → ℝ) :
    (∑ θ : ∀ j : I, Θ j, f θ) =
      ∑ θi : Θ i, ∑ θo : OtherTypes Θ i, f (extendProfile i θi θo) := by
  rw [← (Equiv.piSplitAt i Θ).symm.sum_comp f, Fintype.sum_prod_type]
  rfl

/-- If each factor function $F_i$ is nonnegative, then the independent product distribution
$F(\theta) = \prod_{j \in I} F_j(\theta_j)$ is nonnegative. -/
lemma prodTypeDist_nonneg [Fintype I] {F : ∀ i, Θ i → ℝ} (hF : ∀ i θi, 0 ≤ F i θi)
    (θ : ∀ j : I, Θ j) :
    0 ≤ prodTypeDist F θ :=
  Finset.prod_nonneg fun i _ ↦ hF i (θ i)

/-- If each factor function $F_j$ is nonnegative, then the marginal product distribution
$F_{-i}(\theta_{-i}) = \prod_{j \ne i} F_j(\theta_{-i, j})$ is nonnegative. -/
lemma otherTypeDist_nonneg [Fintype I] [DecidableEq I] {F : ∀ i, Θ i → ℝ}
    (hF : ∀ i θi, 0 ≤ F i θi) (i : I) (θo : OtherTypes Θ i) :
    0 ≤ otherTypeDist F i θo :=
  Finset.prod_nonneg fun j _ ↦ hF j.val (θo j)

/-- If each factor distribution $F_i$ on $\Theta_i$ is a probability distribution, then the
independent product distribution $F$ over $\prod_{j \in I} \Theta_j$ sums to $1$. -/
lemma sum_prodTypeDist [Fintype I] [DecidableEq I] [∀ i, Fintype (Θ i)] {F : ∀ i, Θ i → ℝ}
    (hF : ∀ i, IsProbDist (F i)) :
    (∑ θ : ∀ j : I, Θ j, prodTypeDist F θ) = 1 := by
  simp only [prodTypeDist_apply]
  rw [← Fintype.prod_sum]
  exact Finset.prod_eq_one fun i _ ↦ (hF i).sum_eq_one

/-- If each factor distribution $F_j$ on $\Theta_j$ is a probability distribution, then the
marginal product distribution $F_{-i}$ over $\prod_{j \ne i} \Theta_j$ sums to $1$. -/
lemma sum_otherTypeDist [Fintype I] [DecidableEq I] [∀ i, Fintype (Θ i)] {F : ∀ i, Θ i → ℝ}
    (hF : ∀ i, IsProbDist (F i)) (i : I) :
    (∑ θo : OtherTypes Θ i, otherTypeDist F i θo) = 1 := by
  simp only [otherTypeDist_apply]
  rw [← Fintype.prod_sum]
  exact Finset.prod_eq_one fun j _ ↦ (hF j.val).sum_eq_one

/-- If each factor distribution $F_i$ is a probability distribution on $\Theta_i$, then the
independent product distribution $F$ is a probability distribution on
$\prod_{j \in I} \Theta_j$. -/
lemma isProbDist_prodTypeDist [Fintype I] [DecidableEq I] [∀ i, Fintype (Θ i)] {F : ∀ i, Θ i → ℝ}
    (hF : ∀ i, IsProbDist (F i)) :
    IsProbDist (prodTypeDist F) :=
  isProbDist_iff.mpr ⟨prodTypeDist_nonneg fun i ↦ (hF i).nonneg, sum_prodTypeDist hF⟩

/-- If each factor distribution $F_j$ is a probability distribution on $\Theta_j$, then for every
$i \in I$, the marginal product distribution $F_{-i}$ is a probability distribution on
$\prod_{j \ne i} \Theta_j$. -/
lemma isProbDist_otherTypeDist [Fintype I] [DecidableEq I] [∀ i, Fintype (Θ i)] {F : ∀ i, Θ i → ℝ}
    (hF : ∀ i, IsProbDist (F i)) (i : I) :
    IsProbDist (otherTypeDist F i) :=
  isProbDist_iff.mpr ⟨otherTypeDist_nonneg (fun j ↦ (hF j).nonneg) i, sum_otherTypeDist hF i⟩

/-- The independent product probability mass function on $\prod_{j \in I} \Theta_j$ formed from a
finite family of marginal probability mass functions $(P_i)_{i \in I}$ on finite types
$(\Theta_i)_{i \in I}$. -/
noncomputable def prodPMF [Fintype I] [∀ i, Fintype (Θ i)]
    (P : ∀ i, PMF (Θ i)) : PMF (∀ j : I, Θ j) :=
  let _ : DecidableEq I := Classical.typeDecidableEq I
  (isProbDist_prodTypeDist fun i ↦ (P i).isProbDist_toProbDist).toPMF

/-- Characterization of `ProbabilityTheory.prodPMF` as `ProbabilityTheory.IsProbDist.toPMF`
applied to the independent product of the marginal real distributions. -/
lemma prodPMF_def [Fintype I] [DecidableEq I] [∀ i, Fintype (Θ i)]
    (P : ∀ i, PMF (Θ i)) :
    prodPMF P = (isProbDist_prodTypeDist fun i ↦ (P i).isProbDist_toProbDist).toPMF := by
  obtain rfl : ‹DecidableEq I› = Classical.typeDecidableEq I := Subsingleton.elim _ _
  rfl

/-- At each full profile $\theta \in \prod_{j \in I} \Theta_j$, the product probability mass
function evaluates to $\prod_{i \in I} P_i(\theta_i)$. -/
@[simp, grind =]
lemma prodPMF_apply [Fintype I] [∀ i, Fintype (Θ i)]
    (P : ∀ i, PMF (Θ i)) (θ : ∀ j : I, Θ j) :
    prodPMF P θ = ∏ i : I, P i (θ i) := by
  classical
  rw [prodPMF_def, IsProbDist.toPMF_apply, prodTypeDist_apply,
    ENNReal.ofReal_prod_of_nonneg fun i _ ↦ (P i).toProbDist_nonneg (θ i)]
  exact Finset.prod_congr rfl fun i _ ↦ by
    rw [PMF.toProbDist_apply, ENNReal.ofReal_toReal ((P i).apply_ne_top (θ i))]

/-- The real-valued probability distribution of the product probability mass function of
$(P_i)_{i \in I}$ equals the independent product distribution of $(P_i.\mathrm{toProbDist})$. -/
@[simp, grind =]
lemma toProbDist_prodPMF [Fintype I] [∀ i, Fintype (Θ i)]
    (P : ∀ i, PMF (Θ i)) :
    (prodPMF P).toProbDist = prodTypeDist fun i ↦ (P i).toProbDist := by
  classical
  rw [prodPMF_def, IsProbDist.toProbDist_toPMF]

/-- At each full profile $\theta \in \prod_{j \in I} \Theta_j$, the real part of the product
probability mass function evaluates to $\prod_{i \in I} (P_i(\theta_i)).\mathrm{toReal}$. -/
lemma toReal_prodPMF_apply [Fintype I] [∀ i, Fintype (Θ i)]
    (P : ∀ i, PMF (Θ i)) (θ : ∀ j : I, Θ j) :
    (prodPMF P θ).toReal = ∏ i : I, (P i (θ i)).toReal := by
  simpa only [PMF.toProbDist_apply, prodTypeDist_apply] using
    congr_fun (toProbDist_prodPMF P) θ

/-- Projecting the independent product probability mass function `ProbabilityTheory.prodPMF P`
onto coordinate $i \in I$ via `PMF.map` recovers the marginal probability mass function $P_i$. -/
@[simp]
theorem map_eval_prodPMF [Fintype I] [∀ j, Fintype (Θ j)] (P : ∀ j, PMF (Θ j)) (i : I) :
    (prodPMF P).map (fun θ ↦ θ i) = P i := by
  classical
  apply (probDistEquivPMF (Θ i)).symm.injective
  ext θi
  simp only [probDistEquivPMF_symm_apply, PMF.toProbDist_apply]
  rw [PMF.map_apply, tsum_fintype,
    ENNReal.toReal_sum fun θ _ ↦ by split_ifs; exacts [(prodPMF P).apply_ne_top θ, by simp],
    sum_typeProfile_eq_sum_otherTypes i, Finset.sum_eq_single θi]
  · simp only [extendProfile_self, ↓reduceIte]
    simp_rw [← PMF.toProbDist_apply, toProbDist_prodPMF, prodTypeDist_extendProfile,
      ← Finset.mul_sum, sum_otherTypeDist (fun j ↦ (P j).isProbDist_toProbDist) i, mul_one]
  · intro x _ hx
    exact Finset.sum_eq_zero fun θo _ ↦ by simp [hx.symm]
  · simp

end ProductProfiles

section Witness

/-- Nontrivial product witness on $\mathrm{Fin}\,2 \to \mathrm{Fin}\,2$: there exists a family of
marginal probability mass functions whose product probability mass function assigns nonzero mass to
an explicit profile. -/
lemma exists_nontrivial_prodPMF :
    ∃ P : Fin 2 → PMF (Fin 2), Nonempty {θ : Fin 2 → Fin 2 // prodPMF P θ ≠ 0} :=
  ⟨fun _ ↦ PMF.pure 0, ⟨⟨0, by simp⟩⟩⟩

end Witness

end ProbabilityTheory
