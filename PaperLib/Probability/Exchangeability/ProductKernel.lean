module

public import PaperLib.Probability.Exchangeability.Randomization
public import TauCeti.Algebra.GroupAction.FiniteSupportPerm

import Mathlib.Probability.Distributions.Gaussian.Real
import Mathlib.Probability.Independence.InfinitePi
import TauCeti.Probability.Exchangeability.MixedIID.Mixture

/-!
# Infinite Product Markov Kernels, Regular Conditional Distributions, and Finitary Exchangeability

This module develops almost everywhere Markov kernels, the infinite product Markov kernel
`ProbabilityTheory.Kernel.infinitePi`, and regular conditional distributions given a
sub-$\sigma$-algebra (`ProbabilityTheory.IsRegularCondDist`), establishes finitary permutation and
square-cylinder characterizations of sequence exchangeability bundled as a four-way `List.TFAE`
equivalence, and proves two-way bridges between `ProbabilityTheory.Kernel.infinitePi`,
`ProbabilityTheory.IsRegularCondDist`, and `TauCeti.Probability.MixedIID`.

## Main declarations

- `ProbabilityTheory.IsAEMarkovKernel`, `ProbabilityTheory.IsMarkovKernel.isAEMarkovKernel`:
  families of probability measures whose set evaluations are almost everywhere measurable.
- `ProbabilityTheory.measurable_infinitePi_of_measurable_coe`,
  `ProbabilityTheory.Kernel.infinitePi`, `ProbabilityTheory.Kernel.isMarkovKernel_infinitePi`:
  measurability of infinite product measures in the factor law and the induced infinite product
  Markov kernel $\kappa^{\otimes \iota}$.
- `ProbabilityTheory.IsRegularCondDist`, `ProbabilityTheory.IsRegularCondDist.isAEMarkovKernel`,
  `ProbabilityTheory.isRegularCondDist_condDistrib`: regular conditional distributions of a random
  variable given a sub-$\sigma$-algebra and their existence on nonempty standard Borel spaces.
- `ProbabilityTheory.exists_mem_finitary_extending_injection`,
  `ProbabilityTheory.isExchangeable_iff_forall_mem_finitary`,
  `ProbabilityTheory.isExchangeable_iff_squareCylinders_eq`,
  `ProbabilityTheory.isExchangeable_iff_forall_perm_fin`,
  `ProbabilityTheory.isExchangeable_tfae`: finitary extension of finite injections into $\mathbb{N}$
  and four equivalent characterizations of `ProbabilityTheory.IsExchangeable` for coordinatewise
  measurable sequences.
- `ProbabilityTheory.mixedIID_of_map_eq_bind_infinitePi`,
  `ProbabilityTheory.mixedIID_iff_exists_isMarkovKernel_bind_infinitePi`,
  `ProbabilityTheory.mixedIID_iff_exists_isMarkovKernel_lintegral_infinitePi`,
  `ProbabilityTheory.isExchangeable_of_mixedIID`,
  `ProbabilityTheory.IsRegularCondDist.mixedIID_of_infinitePi`,
  `ProbabilityTheory.IsRegularCondDist.isExchangeable_of_infinitePi`: characterizations of
  `TauCeti.Probability.MixedIID` via infinite-product Markov-kernel compositions and regular
  conditional distributions, together with Gaussian shift positive and negative witnesses.
-/

@[expose] public section

section RegularCondDist

open MeasureTheory Set MeasurableSpace
open scoped ENNReal

namespace ProbabilityTheory

variable {Ω₁ Ω₂ Ω S : Type*} [MeasurableSpace Ω₁] [MeasurableSpace Ω₂]
variable {𝒢 : MeasurableSpace Ω} [mΩ : MeasurableSpace Ω] [mS : MeasurableSpace S]

/-- A family $\kappa : \Omega_1 \to \mathrm{Measure}\,\Omega_2$ of measures is an **almost
everywhere Markov kernel** with respect to $\mu$ if every $\kappa(\omega_1)$ is a probability
measure and $\omega_1 \mapsto \kappa(\omega_1)(s)$ is $\mu$-almost everywhere measurable for every
measurable set $s \subseteq \Omega_2$. -/
def IsAEMarkovKernel (κ : Ω₁ → Measure Ω₂) (μ : Measure Ω₁) : Prop :=
  (∀ ω₁, IsProbabilityMeasure (κ ω₁)) ∧
    ∀ s : Set Ω₂, MeasurableSet s → AEMeasurable (fun ω₁ ↦ κ ω₁ s) μ

/-- Unfolding characterization of `ProbabilityTheory.IsAEMarkovKernel`. -/
@[simp, grind =]
lemma isAEMarkovKernel_iff {κ : Ω₁ → Measure Ω₂} {μ : Measure Ω₁} :
    IsAEMarkovKernel κ μ ↔ (∀ ω₁, IsProbabilityMeasure (κ ω₁)) ∧
      ∀ s : Set Ω₂, MeasurableSet s → AEMeasurable (fun ω₁ ↦ κ ω₁ s) μ :=
  Iff.rfl

/-- Every Markov kernel $\kappa : \mathrm{Kernel}\,\Omega_1\,\Omega_2$ defines an almost everywhere
Markov kernel with respect to any measure $\mu$ on $\Omega_1$. -/
theorem IsMarkovKernel.isAEMarkovKernel (κ : Kernel Ω₁ Ω₂) [IsMarkovKernel κ] (μ : Measure Ω₁) :
    IsAEMarkovKernel κ μ :=
  ⟨fun ω₁ ↦ IsMarkovKernel.isProbabilityMeasure ω₁, fun _ hs ↦ (κ.measurable_coe hs).aemeasurable⟩

private noncomputable def gaussianShiftKernel : Kernel ℝ ℝ where
  toFun ω := gaussianReal ω 1
  measurable' := measurable_gaussianReal.comp (measurable_id.prodMk measurable_const)

@[simp]
private lemma gaussianShiftKernel_apply (ω : ℝ) :
    gaussianShiftKernel ω = gaussianReal ω 1 :=
  rfl

private instance isMarkovKernel_gaussianShiftKernel : IsMarkovKernel gaussianShiftKernel :=
  ⟨fun ω ↦ by rw [gaussianShiftKernel_apply]; infer_instance⟩

private lemma gaussianReal_ne_of_ne {μ₁ μ₂ : ℝ} (h : μ₁ ≠ μ₂) (v : NNReal) :
    gaussianReal μ₁ v ≠ gaussianReal μ₂ v := fun heq ↦ h <| by
  simpa [integral_id_gaussianReal] using congr_arg (fun m : Measure ℝ ↦ ∫ x, x ∂m) heq

/-- Non-vacuity witness for `ProbabilityTheory.IsAEMarkovKernel`: on $(\mathbb{R},
\mathcal{N}(0, 1))$, the location-shifted Gaussian family $\omega \mapsto \mathcal{N}(\omega, 1)$ is
a non-constant almost everywhere Markov kernel. -/
theorem exists_isAEMarkovKernel :
    ∃ (P : Measure ℝ) (_ : IsProbabilityMeasure P) (κ : ℝ → Measure ℝ),
      κ 0 ≠ κ 1 ∧ IsAEMarkovKernel κ P :=
  ⟨gaussianReal 0 1, inferInstance, gaussianShiftKernel,
    gaussianReal_ne_of_ne zero_ne_one 1,
    IsMarkovKernel.isAEMarkovKernel gaussianShiftKernel (gaussianReal 0 1)⟩

/-- Non-tautology witness for `ProbabilityTheory.IsAEMarkovKernel`: on $(\mathbb{R},
\mathcal{N}(0, 1))$, the constant family $\omega \mapsto 2 \cdot \mathcal{N}(0, 1)$ of total mass
$2$ is not an almost everywhere Markov kernel. -/
theorem exists_not_isAEMarkovKernel :
    ∃ (P : Measure ℝ) (_ : IsProbabilityMeasure P) (κ : ℝ → Measure ℝ),
      ¬ IsAEMarkovKernel κ P := by
  refine ⟨gaussianReal 0 1, inferInstance, fun _ ↦ (2 : ℝ≥0∞) • gaussianReal 0 1, fun h ↦ ?_⟩
  have h1 := (h.1 0).measure_univ
  simp only [smul_apply, smul_eq_mul, measure_univ, mul_one] at h1
  norm_num at h1

/-- If $\kappa : \Omega_1 \to \mathrm{Measure}\,\Omega_2$ is a family of probability measures such
that $\omega_1 \mapsto \kappa(\omega_1)(s)$ is measurable for every measurable set
$s \subseteq \Omega_2$, then $\omega_1 \mapsto \bigotimes_{i \in \iota} \kappa(\omega_1)$ is
measurable for any index type $\iota$. -/
theorem measurable_infinitePi_of_measurable_coe (ι : Type*) {κ : Ω₁ → Measure Ω₂}
    [∀ ω₁, IsProbabilityMeasure (κ ω₁)]
    (hκ : ∀ s : Set Ω₂, MeasurableSet s → Measurable (fun ω₁ ↦ κ ω₁ s)) :
    Measurable (fun ω₁ ↦ Measure.infinitePi (fun _ : ι ↦ κ ω₁)) := by
  refine Measurable.measure_of_isPiSystem_of_isProbabilityMeasure
    generateFrom_squareCylinders.symm
    (isPiSystem_squareCylinders (fun _ ↦ isPiSystem_measurableSet) (by simp)) ?_
  rintro S ⟨s, t, ht, rfl⟩
  simp only [mem_univ_pi, Set.mem_ofPred_eq] at ht
  have heq : (fun ω₁ ↦ Measure.infinitePi (fun _ : ι ↦ κ ω₁) ((s : Set ι).pi t)) =
      fun ω₁ ↦ ∏ i ∈ s, κ ω₁ (t i) := by
    ext ω₁
    exact Measure.infinitePi_pi (fun _ ↦ κ ω₁) (fun i _ ↦ ht i)
  rw [heq]
  exact Finset.measurable_prod s (fun i _ ↦ hκ (t i) (ht i))

variable (ι : Type*) in
/-- The **infinite product Markov kernel** $\kappa^{\otimes \iota}$ from $\Omega_1$ to
$\iota \to \Omega_2$ associated to a Markov kernel $\kappa$, assigning to each $\omega_1$ the
infinite product probability measure $\bigotimes_{i \in \iota} \kappa(\omega_1)$. -/
noncomputable def Kernel.infinitePi (κ : Kernel Ω₁ Ω₂) [IsMarkovKernel κ] :
    Kernel Ω₁ (ι → Ω₂) where
  toFun ω₁ := Measure.infinitePi (fun _ : ι ↦ κ ω₁)
  measurable' := measurable_infinitePi_of_measurable_coe ι (fun _ hs ↦ κ.measurable_coe hs)

/-- Unfolding formula for `ProbabilityTheory.Kernel.infinitePi`. -/
lemma Kernel.infinitePi_def (ι : Type*) (κ : Kernel Ω₁ Ω₂) [IsMarkovKernel κ] :
    Kernel.infinitePi ι κ =
      ⟨fun ω₁ ↦ Measure.infinitePi (fun _ : ι ↦ κ ω₁),
        measurable_infinitePi_of_measurable_coe ι (fun _ hs ↦ κ.measurable_coe hs)⟩ :=
  rfl

/-- Evaluation of `ProbabilityTheory.Kernel.infinitePi` at $\omega_1 \in \Omega_1$ yields the
infinite product measure $\bigotimes_{i \in \iota} \kappa(\omega_1)$. -/
@[simp, grind =]
lemma Kernel.infinitePi_apply (ι : Type*) (κ : Kernel Ω₁ Ω₂) [IsMarkovKernel κ] (ω₁ : Ω₁) :
    Kernel.infinitePi ι κ ω₁ = Measure.infinitePi (fun _ : ι ↦ κ ω₁) :=
  rfl

namespace Kernel

/-- The infinite product kernel `ProbabilityTheory.Kernel.infinitePi` is a Markov kernel. -/
instance isMarkovKernel_infinitePi (ι : Type*) (κ : Kernel Ω₁ Ω₂) [IsMarkovKernel κ] :
    IsMarkovKernel (Kernel.infinitePi ι κ) :=
  ⟨fun ω₁ ↦ by rw [Kernel.infinitePi_apply]; infer_instance⟩

end Kernel

variable (𝒢) in
/-- A $(\mathcal{G}, \mathcal{S})$-measurable kernel $\kappa$ from $\Omega$ to $S$ is a **regular
conditional distribution** of $X : \Omega \to S$ given a sub-$\sigma$-algebra $\mathcal{G}$ under
$P$ if $\kappa$ is a Markov kernel and for every measurable set $B \subseteq S$,
$\omega \mapsto (\kappa(\omega))_{\mathbb{R}}(B)$ agrees $P$-almost everywhere with
$P(X^{-1}(B) \mid \mathcal{G})$. -/
def IsRegularCondDist (X : Ω → S) (κ : Kernel[𝒢, mS] Ω S) (P : Measure Ω) : Prop :=
  @IsMarkovKernel Ω S 𝒢 mS κ ∧
    ∀ B : Set S, MeasurableSet B → (fun ω ↦ (κ ω).real B) =ᵐ[P] P⟦X ⁻¹' B | 𝒢⟧

/-- Unfolding characterization of `ProbabilityTheory.IsRegularCondDist`. -/
@[simp, grind =]
lemma isRegularCondDist_iff {X : Ω → S} {κ : Kernel[𝒢, mS] Ω S} {P : Measure Ω} :
    IsRegularCondDist 𝒢 X κ P ↔ @IsMarkovKernel Ω S 𝒢 mS κ ∧
      ∀ B : Set S, MeasurableSet B → (fun ω ↦ (κ ω).real B) =ᵐ[P] P⟦X ⁻¹' B | 𝒢⟧ :=
  Iff.rfl

/-- Every regular conditional distribution given a sub-$\sigma$-algebra $\mathcal{G} \le m_\Omega$
defines an almost everywhere Markov kernel on $(\Omega, m_\Omega)$ with respect to $P$. -/
theorem IsRegularCondDist.isAEMarkovKernel {X : Ω → S} {κ : Kernel[𝒢, mS] Ω S} {P : Measure Ω}
    (h𝒢 : 𝒢 ≤ mΩ) (h : IsRegularCondDist 𝒢 X κ P) :
    IsAEMarkovKernel (fun ω ↦ κ ω) P :=
  ⟨fun ω ↦ @IsMarkovKernel.isProbabilityMeasure Ω S 𝒢 mS κ h.1 ω,
    fun s hs ↦ ((@Kernel.measurable_coe Ω S 𝒢 mS κ s hs).mono h𝒢 le_rfl).aemeasurable⟩

/-- On a nonempty standard Borel space $S$, the canonical conditional distribution kernel of a
measurable map $X : \Omega \to S$ given any sub-$\sigma$-algebra $\mathcal{G} \le m_\Omega$ on a
finite measure space $(\Omega, P)$ is a regular conditional distribution of $X$ given $\mathcal{G}$
under $P$. -/
theorem isRegularCondDist_condDistrib [StandardBorelSpace S] [Nonempty S]
    {P : Measure Ω} [IsFiniteMeasure P] {X : Ω → S} (h𝒢 : 𝒢 ≤ mΩ) (hX : Measurable X) :
    IsRegularCondDist 𝒢 X (@condDistrib Ω Ω S mS _ _ mΩ 𝒢 X id P _) P := by
  refine ⟨@instIsMarkovKernelCondDistrib Ω Ω S mS _ _ mΩ P _ id X 𝒢, fun B hB ↦ ?_⟩
  have hid : Measurable[mΩ, 𝒢] (id : Ω → Ω) := h𝒢
  simpa [MeasurableSpace.comap_id] using
    @condDistrib_ae_eq_condExp Ω Ω S mS _ _ mΩ P _ id X 𝒢 B hid hX hB

/-- Non-vacuity witness for `ProbabilityTheory.IsRegularCondDist`: on $\mathbb{R} \times \mathbb{R}$
under $\mathcal{N}(0, 1) \otimes \mathcal{N}(0, 1)$, `Prod.fst` admits a regular conditional
distribution given the full Borel $\sigma$-algebra. -/
theorem exists_isRegularCondDist :
    ∃ (P : Measure (ℝ × ℝ)) (_ : IsProbabilityMeasure P) (κ : Kernel (ℝ × ℝ) ℝ),
      IsRegularCondDist (inferInstance : MeasurableSpace (ℝ × ℝ)) Prod.fst κ P :=
  ⟨(gaussianReal 0 1).prod (gaussianReal 0 1), inferInstance, _,
    isRegularCondDist_condDistrib le_rfl measurable_fst⟩

/-- Non-tautology witness for `ProbabilityTheory.IsRegularCondDist`: on $\mathbb{R} \times
\mathbb{R}$ under $\mathcal{N}(0, 1) \otimes \mathcal{N}(0, 1)$, the constant Dirac kernel
$\delta_0$ is not a regular conditional distribution of `Prod.fst`. -/
theorem exists_not_isRegularCondDist :
    ∃ (P : Measure (ℝ × ℝ)) (_ : IsProbabilityMeasure P) (κ : Kernel (ℝ × ℝ) ℝ),
      ¬ IsRegularCondDist (inferInstance : MeasurableSpace (ℝ × ℝ)) Prod.fst κ P := by
  let P : Measure (ℝ × ℝ) := (gaussianReal 0 1).prod (gaussianReal 0 1)
  refine ⟨P, inferInstance, Kernel.const (ℝ × ℝ) (Measure.dirac 0), fun ⟨_, h⟩ ↦ ?_⟩
  have h1 := integral_congr_ae (h {0} (measurableSet_singleton 0))
  rw [integral_condExp le_rfl,
    integral_indicator (measurable_fst (measurableSet_singleton 0)),
    setIntegral_const, smul_eq_mul, mul_one] at h1
  have h0 : P ((Prod.fst : ℝ × ℝ → ℝ) ⁻¹' ({0} : Set ℝ)) = 0 := by
    have heq : (Prod.fst : ℝ × ℝ → ℝ) ⁻¹' ({0} : Set ℝ) =
        ({0} : Set ℝ) ×ˢ (Set.univ : Set ℝ) := by ext; simp
    have := nullSingletonClass_gaussianReal (μ := 0) (by norm_num : (1 : NNReal) ≠ 0)
    rw [heq, Measure.prod_prod, measure_singleton (0 : ℝ), zero_mul]
  simp [Kernel.const_apply, Measure.real, h0] at h1

end ProbabilityTheory

end RegularCondDist

section ExchangeableAndMixedIID

open MeasureTheory Set Filter MeasurableSpace
open scoped ENNReal

namespace ProbabilityTheory

variable {Ω S : Type*} {𝒢 : MeasurableSpace Ω} [mΩ : MeasurableSpace Ω] [mS : MeasurableSpace S]

/-- Every transposition `Equiv.swap i j` on $\mathbb{N}$ belongs to the finitary symmetric group
`Equiv.Perm.finitary ℕ`. -/
theorem mem_finitary_swap (i j : ℕ) : Equiv.swap i j ∈ Equiv.Perm.finitary ℕ := by
  rw [Equiv.Perm.mem_finitary, TauCeti.finite_compl_fixedBy_iff_eventually_eq_self]
  exact ⟨max i j + 1, fun k hk ↦ Equiv.swap_apply_of_ne_of_ne
    (ne_of_gt (lt_of_lt_of_le (Nat.lt_succ_of_le (le_max_left i j)) hk))
    (ne_of_gt (lt_of_lt_of_le (Nat.lt_succ_of_le (le_max_right i j)) hk))⟩

/-- Non-vacuity witness for `Equiv.Perm.finitary ℕ`: the transposition swapping $0$ and $1$ is a
non-identity finitely supported permutation of $\mathbb{N}$. -/
theorem exists_ne_one_mem_finitary :
    ∃ π : Equiv.Perm ℕ, π ≠ 1 ∧ π ∈ Equiv.Perm.finitary ℕ :=
  ⟨Equiv.swap 0 1, fun h ↦ by have := Equiv.Perm.ext_iff.mp h 0; simp at this,
    mem_finitary_swap 0 1⟩

/-- Non-tautology witness for `Equiv.Perm.finitary ℕ`: the involution swapping $2k$ and $2k + 1$ for
every $k \in \mathbb{N}$ does not belong to `Equiv.Perm.finitary ℕ`. -/
theorem exists_not_mem_finitary : ∃ π : Equiv.Perm ℕ, π ∉ Equiv.Perm.finitary ℕ := by
  let f : ℕ → ℕ := fun n ↦ if n % 2 = 0 then n + 1 else n - 1
  have h_inv (n : ℕ) : f (f n) = n := by dsimp only [f]; split_ifs <;> omega
  refine ⟨⟨f, f, h_inv, h_inv⟩, fun h ↦ ?_⟩
  rw [Equiv.Perm.mem_finitary, TauCeti.finite_compl_fixedBy_iff_eventually_eq_self] at h
  rcases h with ⟨N, hN⟩
  have h1 := hN (2 * N) (by omega)
  simp [f] at h1

/-- Every injective map $j : \mathrm{Fin}\,m \to \mathbb{N}$ extends to a finitely supported
permutation $\pi \in \mathrm{Perm}_{\mathrm{fin}}(\mathbb{N})$ (`Equiv.Perm.finitary ℕ`) satisfying
$\pi(i) = j(i)$ for all $i \in \mathrm{Fin}\,m$. -/
theorem exists_mem_finitary_extending_injection {m : ℕ} {j : Fin m → ℕ}
    (hj : Function.Injective j) :
    ∃ π ∈ Equiv.Perm.finitary ℕ, ∀ i : Fin m, π i = j i := by
  obtain ⟨π, hπfin, hπ⟩ := Equiv.Perm.exists_finite_compl_fixedBy_apply_eq Fin.valEmbedding ⟨j, hj⟩
  exact ⟨π, Equiv.Perm.mem_finitary.mpr hπfin, hπ⟩

omit mΩ mS in
private lemma preimage_finset_pi {ι : Type*} (Y : ι → Ω → S) (s : Finset ι) (t : ι → Set S) :
    (fun ω i ↦ Y i ω) ⁻¹' (s : Set ι).pi t = ⋂ i ∈ s, Y i ⁻¹' t i := by
  ext; simp

private lemma map_eq_of_iInter_preimage_eq {Y X : ℕ → Ω → S} {P : Measure Ω}
    [IsProbabilityMeasure P] (hY : ∀ n, Measurable (Y n)) (hX : ∀ n, Measurable (X n))
    (hcyl : ∀ (s : Finset ℕ) (t : ℕ → Set S), (∀ i, MeasurableSet (t i)) →
      P (⋂ i ∈ s, Y i ⁻¹' t i) = P (⋂ i ∈ s, X i ⁻¹' t i)) :
    P.map (fun ω n ↦ Y n ω) = P.map (fun ω n ↦ X n ω) := by
  have hmY : Measurable (fun ω n ↦ Y n ω) := Measurable.of_eval hY
  have hmX : Measurable (fun ω n ↦ X n ω) := Measurable.of_eval hX
  have : IsProbabilityMeasure (P.map (fun ω n ↦ Y n ω)) :=
    ⟨by rw [Measure.map_apply hmY .univ, preimage_univ, measure_univ]⟩
  have : IsProbabilityMeasure (P.map (fun ω n ↦ X n ω)) :=
    ⟨by rw [Measure.map_apply hmX .univ, preimage_univ, measure_univ]⟩
  refine ext_of_generate_finite _ generateFrom_squareCylinders.symm
    (isPiSystem_squareCylinders (fun _ ↦ isPiSystem_measurableSet) (fun _ ↦ MeasurableSet.univ))
    ?_ (by simp)
  rintro A ⟨s, t, ht, rfl⟩
  simp only [mem_univ_pi, mem_ofPred_eq] at ht
  have hm : MeasurableSet ((s : Set ℕ).pi t) :=
    MeasurableSet.pi s.countable_toSet fun i _ ↦ ht i
  rw [Measure.map_apply hmY hm, Measure.map_apply hmX hm, preimage_finset_pi, preimage_finset_pi]
  exact hcyl s t ht

private lemma iInter_preimage_eq_of_map_eq {Y X : ℕ → Ω → S} {P : Measure Ω}
    (hY : ∀ n, Measurable (Y n)) (hX : ∀ n, Measurable (X n))
    (hmap : P.map (fun ω n ↦ Y n ω) = P.map (fun ω n ↦ X n ω))
    (s : Finset ℕ) (t : ℕ → Set S) (ht : ∀ i, MeasurableSet (t i)) :
    P (⋂ i ∈ s, Y i ⁻¹' t i) = P (⋂ i ∈ s, X i ⁻¹' t i) := by
  have hm : MeasurableSet ((s : Set ℕ).pi t) :=
    MeasurableSet.pi s.countable_toSet fun i _ ↦ ht i
  rw [← preimage_finset_pi, ← preimage_finset_pi,
    ← Measure.map_apply (Measurable.of_eval hY) hm,
    ← Measure.map_apply (Measurable.of_eval hX) hm, hmap]

/-- Finitary-permutation characterization of exchangeability: a coordinatewise measurable sequence
$X : \mathbb{N} \to \Omega \to S$ on a probability space $(\Omega, P)$ is exchangeable under all
permutations of $\mathbb{N}$ if and only if its path law is invariant under every finitely supported
permutation $\pi \in \mathrm{Perm}_{\mathrm{fin}}(\mathbb{N})$ (`Equiv.Perm.finitary ℕ`). -/
theorem isExchangeable_iff_forall_mem_finitary {X : ℕ → Ω → S} {P : Measure Ω}
    [IsProbabilityMeasure P] (hX : ∀ n, Measurable (X n)) :
    IsExchangeable (fun ω n ↦ X n ω) P ↔
      ∀ π ∈ Equiv.Perm.finitary ℕ,
        P.map (fun ω n ↦ X (π n) ω) = P.map (fun ω n ↦ X n ω) := by
  rw [isExchangeable_iff]
  refine ⟨fun hexch π _ ↦ hexch π, fun hfin π ↦
    map_eq_of_iInter_preimage_eq (fun n ↦ hX (π n)) hX fun s t ht ↦ ?_⟩
  obtain ⟨π₀, hπ₀fin, hπ₀_eq⟩ := Equiv.Perm.exists_finite_compl_fixedBy_apply_eq_on_finset π s
  have hπ₀ : π₀ ∈ Equiv.Perm.finitary ℕ := Equiv.Perm.mem_finitary.mpr hπ₀fin
  have h_eq : (⋂ i ∈ s, X (π i) ⁻¹' t i) = ⋂ i ∈ s, X (π₀ i) ⁻¹' t i := by
    ext ω
    simp only [mem_iInter, mem_preimage]
    refine forall₂_congr fun k hk ↦ ?_
    rw [hπ₀_eq k hk]
  rw [h_eq]
  exact iInter_preimage_eq_of_map_eq (fun n ↦ hX (π₀ n)) hX (hfin π₀ hπ₀) s t ht

/-- Square-cylinder criterion for exchangeability: if $X : \mathbb{N} \to \Omega \to S$ has
measurable coordinates on a probability space $(\Omega, P)$ and every finite measurable square
cylinder has the same $P$-measure under every $\pi \in \mathrm{Perm}_{\mathrm{fin}}(\mathbb{N})$,
then $\omega \mapsto (n \mapsto X_n(\omega))$ is exchangeable under $P$. -/
theorem isExchangeable_of_squareCylinders_eq {X : ℕ → Ω → S} {P : Measure Ω}
    [IsProbabilityMeasure P] (hX : ∀ n, Measurable (X n))
    (hcyl : ∀ π ∈ Equiv.Perm.finitary ℕ,
      ∀ (s : Finset ℕ) (t : ℕ → Set S), (∀ i, MeasurableSet (t i)) →
        P (⋂ i ∈ s, X (π i) ⁻¹' t i) = P (⋂ i ∈ s, X i ⁻¹' t i)) :
    IsExchangeable (fun ω n ↦ X n ω) P :=
  (isExchangeable_iff_forall_mem_finitary hX).mpr fun π hπ ↦
    map_eq_of_iInter_preimage_eq (fun n ↦ hX (π n)) hX (hcyl π hπ)

/-- Square-cylinder characterization of exchangeability: a coordinatewise measurable sequence
$X : \mathbb{N} \to \Omega \to S$ on a probability space $(\Omega, P)$ is exchangeable if and only
if every finite measurable square cylinder has the same $P$-measure under every finitely supported
permutation $\pi \in \mathrm{Perm}_{\mathrm{fin}}(\mathbb{N})$. -/
theorem isExchangeable_iff_squareCylinders_eq {X : ℕ → Ω → S} {P : Measure Ω}
    [IsProbabilityMeasure P] (hX : ∀ n, Measurable (X n)) :
    IsExchangeable (fun ω n ↦ X n ω) P ↔
      ∀ π ∈ Equiv.Perm.finitary ℕ,
        ∀ (s : Finset ℕ) (t : ℕ → Set S), (∀ i, MeasurableSet (t i)) →
          P (⋂ i ∈ s, X (π i) ⁻¹' t i) = P (⋂ i ∈ s, X i ⁻¹' t i) :=
  ⟨fun hexch π _ ↦ iInter_preimage_eq_of_map_eq (fun n ↦ hX (π n)) hX
    (isExchangeable_iff.mp hexch π), isExchangeable_of_squareCylinders_eq hX⟩

/-- Finite-prefix characterization of exchangeability: a coordinatewise measurable sequence
$X : \mathbb{N} \to \Omega \to S$ on a probability space $(\Omega, P)$ is exchangeable if and only
if for every $n \in \mathbb{N}$ and every $\sigma \in \mathrm{Perm}(\mathrm{Fin}\,n)$,
$(X_{\sigma(0)}, \dots, X_{\sigma(n-1)})$ and $(X_0, \dots, X_{n-1})$ have the same pushforward law
under $P$. -/
theorem isExchangeable_iff_forall_perm_fin {X : ℕ → Ω → S} {P : Measure Ω}
    [IsProbabilityMeasure P] (hX : ∀ n, Measurable (X n)) :
    IsExchangeable (fun ω n ↦ X n ω) P ↔
      ∀ (n : ℕ) (σ : Equiv.Perm (Fin n)),
        P.map (fun ω (i : Fin n) ↦ X (σ i) ω) = P.map (fun ω (i : Fin n) ↦ X i ω) := by
  rw [isExchangeable_iff_exchangeable (fun n ↦ (hX n).aemeasurable)]
  constructor
  · intro h n σ
    have hσ := (h.exchangeableAt n).permute σ
    simpa only [TauCeti.Probability.prefixLaw_def, TauCeti.Probability.blockLaw_def] using hσ
  · intro h n σ
    simpa only [TauCeti.Probability.prefixLaw_def, TauCeti.Probability.blockLaw_def] using h n σ

/-- Four-way equivalence (`List.TFAE`) for exchangeability of a coordinatewise measurable sequence
$X : \mathbb{N} \to \Omega \to S$ on a probability space $(\Omega, P)$:
1. `ProbabilityTheory.IsExchangeable` (path-law invariance under all $\pi \in
   \mathrm{Perm}(\mathbb{N})$);
2. path-law invariance under all finitely supported permutations $\pi \in
   \mathrm{Perm}_{\mathrm{fin}}(\mathbb{N})$ (`Equiv.Perm.finitary ℕ`);
3. invariance of $P(\bigcap_{i \in s} X_{\pi(i)}^{-1}(t_i))$ for all finite $s \subseteq
   \mathbb{N}$, measurable $(t_i)_{i \in \mathbb{N}}$, and $\pi \in
   \mathrm{Perm}_{\mathrm{fin}}(\mathbb{N})$;
4. prefix-law invariance under all $\sigma \in \mathrm{Perm}(\mathrm{Fin}\,n)$ for every
   $n \in \mathbb{N}$. -/
theorem isExchangeable_tfae {X : ℕ → Ω → S} {P : Measure Ω}
    [IsProbabilityMeasure P] (hX : ∀ n, Measurable (X n)) :
    List.TFAE [
      IsExchangeable (fun ω n ↦ X n ω) P,
      ∀ π ∈ Equiv.Perm.finitary ℕ,
        P.map (fun ω n ↦ X (π n) ω) = P.map (fun ω n ↦ X n ω),
      ∀ π ∈ Equiv.Perm.finitary ℕ,
        ∀ (s : Finset ℕ) (t : ℕ → Set S), (∀ i, MeasurableSet (t i)) →
          P (⋂ i ∈ s, X (π i) ⁻¹' t i) = P (⋂ i ∈ s, X i ⁻¹' t i),
      ∀ (n : ℕ) (σ : Equiv.Perm (Fin n)),
        P.map (fun ω (i : Fin n) ↦ X (σ i) ω) = P.map (fun ω (i : Fin n) ↦ X i ω)] := by
  tfae_have 1 ↔ 2 := isExchangeable_iff_forall_mem_finitary hX
  tfae_have 1 ↔ 3 := isExchangeable_iff_squareCylinders_eq hX
  tfae_have 1 ↔ 4 := isExchangeable_iff_forall_perm_fin hX
  tfae_finish

/-- If $X : \mathbb{N} \to \Omega \to S$ has measurable coordinates and its path law under $P$
equals $P.\mathrm{bind}\,(\kappa^{\otimes \mathbb{N}})$ for a Markov kernel $\kappa :
\mathrm{Kernel}\,\Omega\,S$, then $X$ is mixed i.i.d. (`TauCeti.Probability.MixedIID`). -/
theorem mixedIID_of_map_eq_bind_infinitePi {X : ℕ → Ω → S} {P : Measure Ω}
    (hX : ∀ n, Measurable (X n)) (κ : Kernel Ω S) [IsMarkovKernel κ]
    (hmap : P.map (fun ω n ↦ X n ω) = P.bind (Kernel.infinitePi ℕ κ)) :
    TauCeti.Probability.MixedIID P X := by
  let ν : Ω → ProbabilityMeasure S := fun ω ↦ ⟨κ ω, IsMarkovKernel.isProbabilityMeasure ω⟩
  have hν : Measurable ν := κ.measurable.subtype_mk
  refine TauCeti.Probability.MixedIID.of_mixingRepresentative
    (TauCeti.Probability.MixedIIDWith.intro (fun i ↦ (hX i).aemeasurable) hν fun m k hk ↦ ?_)
  have hproj : Measurable fun (x : ℕ → S) (i : Fin m) ↦ x (k i) :=
    Measurable.of_eval fun i ↦ measurable_pi_apply (k i)
  have hcomp : (fun ω (i : Fin m) ↦ X (k i) ω) =
      (fun (x : ℕ → S) (i : Fin m) ↦ x (k i)) ∘ (fun ω n ↦ X n ω) := rfl
  rw [TauCeti.Probability.blockLaw_def, hcomp,
    ← Measure.map_map hproj (Measurable.of_eval hX), hmap,
    Measure.map_bind (Kernel.aemeasurable (Kernel.infinitePi ℕ κ)) hproj.aemeasurable]
  congr 1
  ext ω : 1
  rw [Kernel.infinitePi_apply, Measure.map_infinitePi_infinitePi_of_inj hk,
    Measure.infinitePi_eq_pi, ProbabilityMeasure.toMeasure_pi]
  rfl

/-- On a finite measure space $(\Omega, P)$, a coordinatewise measurable sequence
$X : \mathbb{N} \to \Omega \to S$ satisfies `TauCeti.Probability.MixedIID` if and only if there
exists a Markov kernel $\kappa : \mathrm{Kernel}\,\Omega\,S$ such that the path law of $X$ under $P$
equals $P.\mathrm{bind}\,(\kappa^{\otimes \mathbb{N}})$. -/
theorem mixedIID_iff_exists_isMarkovKernel_bind_infinitePi {X : ℕ → Ω → S} {P : Measure Ω}
    [IsFiniteMeasure P] (hX : ∀ n, Measurable (X n)) :
    TauCeti.Probability.MixedIID P X ↔
      ∃ κ : Kernel Ω S, ∃ (_ : IsMarkovKernel κ),
        P.map (fun ω n ↦ X n ω) = P.bind (Kernel.infinitePi ℕ κ) := by
  refine ⟨fun h ↦ ?_, fun ⟨κ, hκ, hmap⟩ ↦
    @mixedIID_of_map_eq_bind_infinitePi _ _ _ _ X P hX κ hκ hmap⟩
  obtain ⟨ν, hν⟩ := h.exists_mixingRepresentative
  let κ : Kernel Ω S :=
    ⟨fun ω ↦ (ν ω : Measure S), measurable_subtypeVal.comp hν.measurable_mixingRepresentative⟩
  have hκ : IsMarkovKernel κ :=
    ⟨fun ω ↦ by change IsProbabilityMeasure (ν ω : Measure S); infer_instance⟩
  refine ⟨κ, hκ, ?_⟩
  have hpath := TauCeti.Probability.pathLaw_eq_bind_infinitePi_of_mixedIIDWith hν
  rw [TauCeti.Probability.pathLaw_def,
    Measure.bind_map hν.measurable_mixingRepresentative.aemeasurable
      TauCeti.MeasureTheory.measurable_infinitePi_const.aemeasurable] at hpath
  exact hpath

/-- Lebesgue-integral characterization of `TauCeti.Probability.MixedIID` on a finite measure space:
for a coordinatewise measurable sequence $X : \mathbb{N} \to \Omega \to S$, `MixedIID P X` holds if
and only if there exists a Markov kernel $\kappa : \mathrm{Kernel}\,\Omega\,S$ such that
$P((n \mapsto X_n)^{-1}(B)) = \int_\Omega \kappa(\omega)^{\otimes \mathbb{N}}(B)\,\mathrm{d}P$ for
every measurable set $B \subseteq (\mathbb{N} \to S)$. -/
theorem mixedIID_iff_exists_isMarkovKernel_lintegral_infinitePi {X : ℕ → Ω → S} {P : Measure Ω}
    [IsFiniteMeasure P] (hX : ∀ n, Measurable (X n)) :
    TauCeti.Probability.MixedIID P X ↔
      ∃ κ : Kernel Ω S, IsMarkovKernel κ ∧
        ∀ B : Set (ℕ → S), MeasurableSet B →
          P ((fun ω n ↦ X n ω) ⁻¹' B) = ∫⁻ ω, Measure.infinitePi (fun _ : ℕ ↦ κ ω) B ∂P := by
  rw [mixedIID_iff_exists_isMarkovKernel_bind_infinitePi hX]
  have hmX : Measurable (fun ω n ↦ X n ω) := Measurable.of_eval hX
  refine ⟨fun ⟨κ, hκ, heq⟩ ↦ ⟨κ, hκ, fun B hmB ↦ ?_⟩,
    fun ⟨κ, hκ, hB⟩ ↦ ⟨κ, hκ, Measure.ext fun B hmB ↦ ?_⟩⟩
  · have h1 := congr_arg (fun μ : Measure (ℕ → S) ↦ μ B) heq
    rw [Measure.map_apply hmX hmB,
      Measure.bind_apply hmB (Kernel.aemeasurable (Kernel.infinitePi ℕ κ))] at h1
    exact h1
  · rw [Measure.map_apply hmX hmB, hB B hmB,
      Measure.bind_apply hmB (Kernel.aemeasurable (Kernel.infinitePi ℕ κ))]
    rfl

/-- Every `TauCeti.Probability.MixedIID` sequence on a finite measure space $(\Omega, P)$ induces an
exchangeable path map `ProbabilityTheory.IsExchangeable` under $P$. -/
theorem isExchangeable_of_mixedIID {X : ℕ → Ω → S} {P : Measure Ω} [IsFiniteMeasure P]
    (h : TauCeti.Probability.MixedIID P X) :
    IsExchangeable (fun ω n ↦ X n ω) P :=
  (isExchangeable_iff_exchangeable h.aemeasurable).mpr h.exchangeable

/-- If the infinite product kernel $\kappa^{\otimes \mathbb{N}}$ of a
$(\mathcal{G}, \mathcal{S})$-Markov kernel $\kappa$ is a regular conditional distribution of
$\omega \mapsto (n \mapsto X_n(\omega))$ given a sub-$\sigma$-algebra $\mathcal{G} \le m_\Omega$ on
a probability space $(\Omega, P)$, then $X$ satisfies `TauCeti.Probability.MixedIID` under $P$. -/
theorem IsRegularCondDist.mixedIID_of_infinitePi
    {P : Measure Ω} [IsProbabilityMeasure P] {X : ℕ → Ω → S}
    (h𝒢 : 𝒢 ≤ mΩ) (hX : ∀ n, Measurable (X n))
    (κ : Kernel[𝒢, mS] Ω S) (hκ : @IsMarkovKernel Ω S 𝒢 mS κ)
    (hrcd : IsRegularCondDist 𝒢 (fun ω n ↦ X n ω) (@Kernel.infinitePi Ω S 𝒢 mS ℕ κ hκ) P) :
    TauCeti.Probability.MixedIID P X := by
  let ν : Kernel Ω S := @Kernel.comap Ω S 𝒢 mS Ω mΩ κ id h𝒢
  have hν : IsMarkovKernel ν :=
    ⟨fun ω ↦ @IsMarkovKernel.isProbabilityMeasure Ω S 𝒢 mS κ hκ ω⟩
  have hprob (ω : Ω) : IsProbabilityMeasure (Measure.infinitePi (fun _ : ℕ ↦ ν ω)) :=
    IsMarkovKernel.isProbabilityMeasure (κ := Kernel.infinitePi ℕ ν) ω
  refine (mixedIID_iff_exists_isMarkovKernel_lintegral_infinitePi hX).mpr ⟨ν, hν, fun B hB ↦ ?_⟩
  have hmX : Measurable (fun ω n ↦ X n ω) := Measurable.of_eval hX
  have hint_eq : (∫ ω, (Measure.infinitePi (fun _ : ℕ ↦ ν ω)).real B ∂P) =
      ∫ ω, (P⟦(fun ω n ↦ X n ω) ⁻¹' B | 𝒢⟧) ω ∂P := integral_congr_ae (hrcd.2 B hB)
  rw [integral_condExp h𝒢] at hint_eq
  have hrhs : (∫ ω, ((fun ω n ↦ X n ω) ⁻¹' B).indicator (fun _ ↦ (1 : ℝ)) ω ∂P) =
      P.real ((fun ω n ↦ X n ω) ⁻¹' B) := by
    rw [integral_indicator (hmX hB), setIntegral_const, smul_eq_mul, mul_one]
  have hlhs : (∫ ω, (Measure.infinitePi (fun _ : ℕ ↦ ν ω)).real B ∂P) =
      (∫⁻ ω, Measure.infinitePi (fun _ : ℕ ↦ ν ω) B ∂P).toReal :=
    integral_toReal ((Kernel.infinitePi ℕ ν).measurable_coe hB).aemeasurable
      (Eventually.of_forall fun ω ↦ by have := hprob ω; exact measure_lt_top _ B)
  rw [hrhs, hlhs] at hint_eq
  have hfin_rhs : (∫⁻ ω, Measure.infinitePi (fun _ : ℕ ↦ ν ω) B ∂P) ≠ ⊤ :=
    ne_top_of_le_ne_top (by simp : ∫⁻ _ : Ω, (1 : ℝ≥0∞) ∂P ≠ ⊤)
      (lintegral_mono fun ω ↦ by have := hprob ω; exact prob_le_one)
  exact (ENNReal.toReal_eq_toReal_iff' (measure_ne_top P _) hfin_rhs).mp hint_eq.symm

/-- Any coordinatewise measurable sequence admitting an infinite product regular conditional
distribution $\kappa^{\otimes \mathbb{N}}$ given a sub-$\sigma$-algebra $\mathcal{G} \le m_\Omega$
on a probability space $(\Omega, P)$ is exchangeable under $P$. -/
theorem IsRegularCondDist.isExchangeable_of_infinitePi
    {P : Measure Ω} [IsProbabilityMeasure P] {X : ℕ → Ω → S}
    (h𝒢 : 𝒢 ≤ mΩ) (hX : ∀ n, Measurable (X n))
    (κ : Kernel[𝒢, mS] Ω S) (hκ : @IsMarkovKernel Ω S 𝒢 mS κ)
    (hrcd : IsRegularCondDist 𝒢 (fun ω n ↦ X n ω) (@Kernel.infinitePi Ω S 𝒢 mS ℕ κ hκ) P) :
    IsExchangeable (fun ω n ↦ X n ω) P :=
  isExchangeable_of_mixedIID (hrcd.mixedIID_of_infinitePi h𝒢 hX κ hκ)

/-- Non-vacuity witness for `TauCeti.Probability.MixedIID`: on $\mathbb{R} \times
\mathbb{R}^{\mathbb{N}}$ under the Gaussian location-mixture law $\mathcal{N}(0, 1) \otimes_m
(\theta \mapsto \mathcal{N}(\theta, 1)^{\otimes \mathbb{N}})$, the coordinate sequence
$X_n(\theta, x) = x_n$ is mixed i.i.d. -/
theorem exists_mixedIID_gaussianShift :
    ∃ (P : Measure (ℝ × (ℕ → ℝ))) (_ : IsProbabilityMeasure P)
      (X : ℕ → ℝ × (ℕ → ℝ) → ℝ),
      (∀ n, Measurable (X n)) ∧ TauCeti.Probability.MixedIID P X := by
  let P : Measure (ℝ × (ℕ → ℝ)) :=
    (gaussianReal 0 1) ⊗ₘ Kernel.infinitePi ℕ gaussianShiftKernel
  let ν : Kernel (ℝ × (ℕ → ℝ)) ℝ := Kernel.comap gaussianShiftKernel Prod.fst measurable_fst
  have hν : IsMarkovKernel ν := ⟨fun ω ↦ by rw [Kernel.comap_apply]; infer_instance⟩
  have hX : ∀ n : ℕ, Measurable (fun ω : ℝ × (ℕ → ℝ) ↦ ω.2 n) :=
    fun n ↦ (measurable_pi_apply n).comp measurable_snd
  refine ⟨P, inferInstance, fun n ω ↦ ω.2 n, hX,
    (mixedIID_iff_exists_isMarkovKernel_lintegral_infinitePi hX).mpr ⟨ν, hν, fun B hB ↦ ?_⟩⟩
  have hpre : ((fun ω : ℝ × (ℕ → ℝ) ↦ fun n ↦ ω.2 n) ⁻¹' B) = Set.univ ×ˢ B := by ext; simp
  have hm_int : Measurable (fun ω : ℝ × (ℕ → ℝ) ↦ Measure.infinitePi (fun _ : ℕ ↦ ν ω) B) :=
    (Kernel.infinitePi ℕ ν).measurable_coe hB
  dsimp only [P]
  rw [hpre, Measure.compProd_apply (MeasurableSet.univ.prod hB), Measure.lintegral_compProd hm_int]
  exact lintegral_congr fun θ ↦ by simp [ν, Kernel.infinitePi_apply]

/-- Non-tautology witness for `TauCeti.Probability.MixedIID`: on $(\mathbb{R}, \mathcal{N}(0, 1))$,
the non-identically distributed sequence $X_0(\omega) = \omega$ and $X_n(\omega) = \omega + 1$
($n \ge 1$) is not mixed i.i.d. -/
theorem exists_not_mixedIID :
    ∃ (P : Measure ℝ) (_ : IsProbabilityMeasure P) (X : ℕ → ℝ → ℝ),
      (∀ n, Measurable (X n)) ∧ ¬ TauCeti.Probability.MixedIID P X := by
  let P : Measure ℝ := gaussianReal 0 1
  let X : ℕ → ℝ → ℝ := fun n ω ↦ if n = 0 then ω else ω + 1
  have hX : ∀ n, Measurable (X n) := fun n ↦ by
    by_cases hn : n = 0 <;> simp only [X, hn, ↓reduceIte]
    · exact measurable_id
    · exact measurable_id.add_const 1
  refine ⟨P, inferInstance, X, hX, fun h ↦ ?_⟩
  have hexch := isExchangeable_iff.mp (isExchangeable_of_mixedIID h) (Equiv.swap 0 1)
  have heval := congr_arg (Measure.map (Function.eval 0)) hexch
  rw [Measure.map_map (measurable_pi_apply 0) (Measurable.of_eval fun j ↦ hX _),
    Measure.map_map (measurable_pi_apply 0) (Measurable.of_eval hX)] at heval
  have hcomp1 : (Function.eval 0 : (ℕ → ℝ) → ℝ) ∘ (fun ω j ↦ X (Equiv.swap 0 1 j) ω) =
      fun ω ↦ ω + 1 := by ext ω; simp [Function.eval, X]
  have hcomp2 : (Function.eval 0 : (ℕ → ℝ) → ℝ) ∘ (fun ω j ↦ X j ω) = id := by
    ext ω; simp [Function.eval, X]
  rw [hcomp1, hcomp2, Measure.map_id] at heval
  dsimp only [P] at heval
  rw [gaussianReal_map_add_const] at heval
  exact gaussianReal_ne_of_ne (by norm_num) 1 heval

end ProbabilityTheory

end ExchangeableAndMixedIID
