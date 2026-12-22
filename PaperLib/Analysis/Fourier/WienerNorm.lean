module

public import PaperLib.Analysis.Fourier.FiniteAbelian

/-!
# Expectation-Normalized Fourier Analysis, Wiener Spectral Norm, and Character Annihilators

On a finite additive abelian group $G$ with Pontryagin dual $\widehat{G} = \mathrm{AddChar}(G,
\mathbb{C})$, renormalizing the discrete Fourier transform by the uniform probability measure on
$G$ makes Fourier inversion purely additive on $\widehat{G}$ and makes the Wiener
$\ell^1(\widehat{G})$ spectral norm $\|f\|_A = \sum_{\chi \in \widehat{G}} |\widehat{f}(\chi)|$ a
submultiplicative Banach-algebra norm dominating $\|f\|_\infty$ with $\|1_{x + H}\|_A = 1$ on every
subgroup coset. Building directly on `PaperLib.Analysis.Fourier.FiniteAbelian`, this module
develops expectation-normalized Fourier inversion, Parseval, compact convolution, the Wiener
spectral norm, uniform subset and subgroup averages with exact spectral splitting, the dual
character kernel subgroup, and explicit witnesses on $\mathbb{Z}/2\mathbb{Z}$ and
$\mathbb{Z}/4\mathbb{Z}$.

## Main declarations

* `AddChar.fourierTransform`, `AddChar.invFourierTransform`, `AddChar.compactConv`:
  expectation-normalized Fourier transform, dual synthesis inverse, and compact convolution.
* `AddChar.expect_norm_sq_eq_sum_fourierTransform`, `AddChar.fourierTransform_compactConv`:
  expectation-normalized Parseval identity and convolution theorem.
* `AddChar.spectralNorm`, `AddChar.spectralNorm_mul_le`, `AddChar.norm_apply_le_spectralNorm`,
  `AddChar.spectralNorm_indicator_subgroup`, `AddChar.spectralNorm_indicator_vadd_subgroup`:
  Wiener spectral norm, submultiplicativity, supremum domination, and unit coset norm.
* `AddChar.subsetAvg`, `AddChar.subgroupAvg`, `AddChar.fourierTransform_subgroupAvg`,
  `AddChar.spectralNorm_eq_add_subgroupAvg`:
  subset/subgroup averages, frequency projection onto $H^\perp$, and exact Wiener-norm splitting.
* `AddChar.charKernel`, `AddChar.charKernel_closure`, `AddChar.le_charKernel_orthogonalAnnihilator`,
  `AddChar.charKernel_orthogonalAnnihilator`:
  dual character kernel subgroup and annihilator duality.
* `AddChar.zmodTwoSignChar`, `AddChar.zmodFourEvenSubgroup`, `AddChar.zmodFourSignChar`,
  `AddChar.zmodFourDelta`:
  explicit positive and negative witnesses on $\mathbb{Z}/2\mathbb{Z}$ and $\mathbb{Z}/4\mathbb{Z}$.
-/

public section

open scoped BigOperators Pointwise

namespace AddChar

/-! ### Expectation-Normalized Fourier Transform, Inverse, and Compact Convolution -/

section ExpectFourier

variable {G : Type*} [AddCommGroup G] [Fintype G]

/-- The expectation-normalized Fourier transform
$\widehat{f}(\chi) = \mathbb{E}_{x \in G}[f(x)\,\chi(-x)]$ on a finite additive abelian group. -/
noncomputable def fourierTransform (f : G → ℂ) (χ : AddChar G ℂ) : ℂ :=
  𝔼 x : G, f x * χ (-x)

theorem fourierTransform_def (f : G → ℂ) :
    fourierTransform f = fun χ : AddChar G ℂ ↦ 𝔼 x : G, f x * χ (-x) := by rfl

@[simp, grind =]
theorem fourierTransform_apply (f : G → ℂ) (χ : AddChar G ℂ) :
    fourierTransform f χ = 𝔼 x : G, f x * χ (-x) := by rfl

/-- Pointwise bridge to `AddChar.dft`: $\widehat{f}(\chi) = |G|^{-1}(\mathcal{F}_G f)(\chi)$. -/
theorem fourierTransform_apply_eq_inv_card_mul_dft (f : G → ℂ) (χ : AddChar G ℂ) :
    fourierTransform f χ = (Fintype.card G : ℂ)⁻¹ * dft f χ := by
  rw [fourierTransform_apply, Fintype.expect_eq_sum_div_card, div_eq_inv_mul, dft_apply]
  congr 1; exact Finset.sum_congr rfl fun x _ ↦ by rw [smul_eq_mul, mul_comm]

/-- Function-level bridge to `AddChar.dft`: $\widehat{f} = |G|^{-1} \cdot \mathcal{F}_G f$. -/
theorem fourierTransform_eq_inv_card_smul_dft (f : G → ℂ) :
    fourierTransform f = (Fintype.card G : ℂ)⁻¹ • dft f :=
  funext (fourierTransform_apply_eq_inv_card_mul_dft f)

@[simp]
theorem fourierTransform_zero : fourierTransform (0 : G → ℂ) = 0 := by
  rw [fourierTransform_eq_inv_card_smul_dft, dft_zero, smul_zero]

theorem fourierTransform_add (f g : G → ℂ) :
    fourierTransform (f + g) = fourierTransform f + fourierTransform g := by
  simp only [fourierTransform_eq_inv_card_smul_dft, dft_add, smul_add]

@[simp]
theorem fourierTransform_neg (f : G → ℂ) : fourierTransform (-f) = -fourierTransform f := by
  simp only [fourierTransform_eq_inv_card_smul_dft, dft_neg, smul_neg]

theorem fourierTransform_sub (f g : G → ℂ) :
    fourierTransform (f - g) = fourierTransform f - fourierTransform g := by
  simp only [fourierTransform_eq_inv_card_smul_dft, dft_sub, smul_sub]

theorem fourierTransform_smul (c : ℂ) (f : G → ℂ) :
    fourierTransform (c • f) = c • fourierTransform f := by
  rw [fourierTransform_eq_inv_card_smul_dft, fourierTransform_eq_inv_card_smul_dft,
    dft_smul, smul_comm]

theorem fourierTransform_sum {ι : Type*} (s : Finset ι) (f : ι → G → ℂ) :
    fourierTransform (∑ i ∈ s, f i) = ∑ i ∈ s, fourierTransform (f i) := by
  classical
  induction s using Finset.induction with
  | empty => simp
  | insert a s ha ih => rw [Finset.sum_insert ha, Finset.sum_insert ha, fourierTransform_add, ih]

theorem fourierTransform_zero_char (f : G → ℂ) : fourierTransform f 0 = 𝔼 x : G, f x := by
  simp [fourierTransform_apply]

/-- The Fourier transform of an additive character $\chi_0$ is the Kronecker delta at $\chi_0$. -/
theorem fourierTransform_addChar (χ₀ χ : AddChar G ℂ) [Decidable (χ = χ₀)] :
    fourierTransform (χ₀ : G → ℂ) χ = if χ = χ₀ then 1 else 0 := by
  classical
  rw [fourierTransform_apply]
  have hterm (x : G) : χ₀ x * χ (-x) = (χ₀ - χ) x := (sub_apply χ₀ χ x).symm
  simp_rw [hterm]; rw [expect_eq_ite]
  by_cases h : χ = χ₀
  · subst h; simp
  · have hne : χ₀ - χ ≠ 0 := sub_ne_zero.mpr (Ne.symm h); simp [h, hne]

/-- The Fourier transform of a constant $c$ is $c$ at the trivial character and $0$ elsewhere. -/
theorem fourierTransform_const (c : ℂ) (χ : AddChar G ℂ) [Decidable (χ = 0)] :
    fourierTransform (fun _ : G ↦ c) χ = if χ = 0 then c else 0 := by
  have hconst : (fun _ : G ↦ c) = c • ((0 : AddChar G ℂ) : G → ℂ) := by ext x; simp
  rw [hconst, fourierTransform_smul, Pi.smul_apply, fourierTransform_addChar, smul_eq_mul]
  split_ifs <;> simp

/-- Translating $f$ by $-x_0$ modulates its Fourier transform by $\chi(-x_0)$. -/
theorem fourierTransform_translate (f : G → ℂ) (x₀ : G) (χ : AddChar G ℂ) :
    fourierTransform (fun x ↦ f (x - x₀)) χ = χ (-x₀) * fourierTransform f χ := by
  rw [fourierTransform_apply_eq_inv_card_mul_dft, dft_translate, smul_eq_mul,
    fourierTransform_apply_eq_inv_card_mul_dft]; ring

/-- Translating $f$ by $+x_0$ modulates its Fourier transform by $\chi(x_0)$. -/
theorem fourierTransform_translate_add (f : G → ℂ) (x₀ : G) (χ : AddChar G ℂ) :
    fourierTransform (fun x ↦ f (x + x₀)) χ = χ x₀ * fourierTransform f χ := by
  simpa only [sub_neg_eq_add, neg_neg] using fourierTransform_translate f (-x₀) χ

/-- Pointwise $L^\infty$–$L^1$ bound: $\|\widehat{f}(\chi)\| \le \mathbb{E}_{x \in G}[\|f(x)\|]$. -/
theorem norm_fourierTransform_le_expect_norm (f : G → ℂ) (χ : AddChar G ℂ) :
    ‖fourierTransform f χ‖ ≤ 𝔼 x : G, ‖f x‖ := by
  rw [fourierTransform_apply, Fintype.expect_eq_sum_div_card, Fintype.expect_eq_sum_div_card,
    norm_div, Complex.norm_natCast]
  refine div_le_div_of_nonneg_right ?_ (Nat.cast_nonneg _)
  calc ‖∑ x : G, f x * χ (-x)‖
      ≤ ∑ x : G, ‖f x * χ (-x)‖ := norm_sum_le _ _
    _ = ∑ x : G, ‖f x‖ :=
        Finset.sum_congr rfl fun x _ ↦ by rw [norm_mul, AddChar.norm_apply, mul_one]

/-- The inverse expectation-normalized Fourier transform
$(\mathcal{F}^{-1} F)(x) = \sum_{\chi \in \widehat{G}} F(\chi)\,\chi(x)$. -/
noncomputable def invFourierTransform (F : AddChar G ℂ → ℂ) (x : G) : ℂ :=
  ∑ χ : AddChar G ℂ, F χ * χ x

theorem invFourierTransform_def (F : AddChar G ℂ → ℂ) :
    invFourierTransform F = fun x : G ↦ ∑ χ : AddChar G ℂ, F χ * χ x := by rfl

@[simp, grind =]
theorem invFourierTransform_apply (F : AddChar G ℂ → ℂ) (x : G) :
    invFourierTransform F x = ∑ χ : AddChar G ℂ, F χ * χ x := by rfl

/-- Bridge to `AddChar.dftInv`: $\mathcal{F}^{-1} F = |G| \cdot \mathcal{F}_G^{-1} F$. -/
theorem invFourierTransform_eq_card_smul_dftInv (F : AddChar G ℂ → ℂ) :
    invFourierTransform F = (Fintype.card G : ℂ) • dftInv F := by
  have hcard : (Fintype.card G : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr Fintype.card_ne_zero
  ext x
  rw [invFourierTransform_apply, Pi.smul_apply, dftInv_apply, smul_smul,
    mul_inv_cancel₀ hcard, one_smul]
  exact Finset.sum_congr rfl fun χ _ ↦ by rw [smul_eq_mul, mul_comm]

/-- Exact left Fourier inversion: `invFourierTransform (fourierTransform f) = f`. -/
@[simp]
theorem invFourierTransform_fourierTransform (f : G → ℂ) :
    invFourierTransform (fourierTransform f) = f := by
  have hcard : (Fintype.card G : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr Fintype.card_ne_zero
  rw [invFourierTransform_eq_card_smul_dftInv, fourierTransform_eq_inv_card_smul_dft,
    dftInv_smul, smul_smul, mul_inv_cancel₀ hcard, one_smul, dftInv_dft]

/-- Exact right Fourier inversion: `fourierTransform (invFourierTransform F) = F`. -/
@[simp]
theorem fourierTransform_invFourierTransform (F : AddChar G ℂ → ℂ) :
    fourierTransform (invFourierTransform F) = F := by
  have hcard : (Fintype.card G : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr Fintype.card_ne_zero
  rw [fourierTransform_eq_inv_card_smul_dft, invFourierTransform_eq_card_smul_dftInv,
    dft_smul, smul_smul, inv_mul_cancel₀ hcard, one_smul, dft_dftInv]

/-- Injectivity of `AddChar.fourierTransform`. -/
theorem fourierTransform_injective : Function.Injective (fourierTransform (G := G)) :=
  Function.LeftInverse.injective invFourierTransform_fourierTransform

/-- Expectation-normalized Parseval identity:
$\mathbb{E}_{x \in G}[\|f(x)\|^2] = \sum_{\chi \in \widehat{G}} \|\widehat{f}(\chi)\|^2$. -/
theorem expect_norm_sq_eq_sum_fourierTransform (f : G → ℂ) :
    𝔼 x : G, ‖f x‖ ^ 2 = ∑ χ : AddChar G ℂ, ‖fourierTransform f χ‖ ^ 2 := by
  have hcard : (Fintype.card G : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr Fintype.card_ne_zero
  have hrhs : ∑ χ : AddChar G ℂ, ‖fourierTransform f χ‖ ^ 2 =
      ((Fintype.card G : ℝ) ^ 2)⁻¹ * ∑ χ : AddChar G ℂ, ‖dft f χ‖ ^ 2 := by
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun χ _ ↦ ?_
    rw [fourierTransform_apply_eq_inv_card_mul_dft, norm_mul, norm_inv, Complex.norm_natCast,
      mul_pow, inv_pow]
  rw [hrhs, sum_norm_dft_sq_eq f, Fintype.expect_eq_sum_div_card]
  field_simp [hcard]

/-- Fourier transform of a pointwise product equals dual convolution:
$\widehat{f \cdot g}(\chi) =
\sum_{\psi \in \widehat{G}} \widehat{f}(\psi)\,\widehat{g}(\chi - \psi)$. -/
theorem fourierTransform_mul (f g : G → ℂ) (χ : AddChar G ℂ) :
    fourierTransform (f * g) χ =
      ∑ ψ : AddChar G ℂ, fourierTransform f ψ * fourierTransform g (χ - ψ) := by
  have hfg : f * g = ∑ ψ : AddChar G ℂ, fourierTransform f ψ • (fun x ↦ ψ x * g x) := by
    ext x
    have hf : f x = invFourierTransform (fourierTransform f) x :=
      (congrFun (invFourierTransform_fourierTransform f) x).symm
    rw [Pi.mul_apply, hf, invFourierTransform_apply, Finset.sum_mul, Finset.sum_apply]
    refine Finset.sum_congr rfl fun ψ _ ↦ by simp only [Pi.smul_apply, smul_eq_mul]; ring
  rw [hfg, fourierTransform_sum, Finset.sum_apply]
  refine Finset.sum_congr rfl fun ψ _ ↦ ?_
  rw [fourierTransform_smul, Pi.smul_apply, smul_eq_mul]
  congr 1
  rw [fourierTransform_apply_eq_inv_card_mul_dft, fourierTransform_apply_eq_inv_card_mul_dft]
  congr 1; simpa only [smul_eq_mul] using dft_char_smul ψ g χ

/-- Probability-normalized compact convolution
$(f *_{\mathrm{c}} g)(x) = \mathbb{E}_{y \in G}[f(x - y)\,g(y)]$ on a finite abelian group $G$. -/
noncomputable def compactConv (f g : G → ℂ) (x : G) : ℂ :=
  𝔼 y : G, f (x - y) * g y

theorem compactConv_def (f g : G → ℂ) :
    compactConv f g = fun x : G ↦ 𝔼 y : G, f (x - y) * g y := by rfl

@[simp, grind =]
theorem compactConv_apply (f g : G → ℂ) (x : G) :
    compactConv f g x = 𝔼 y : G, f (x - y) * g y := by rfl

/-- Bridge to `AddChar.discreteConv`: $f *_{\mathrm{c}} g = |G|^{-1} \cdot (f * g)$. -/
theorem compactConv_eq_inv_card_smul_discreteConv (f g : G → ℂ) :
    compactConv f g = (Fintype.card G : ℂ)⁻¹ • discreteConv f g := by
  ext x
  rw [compactConv_apply, Fintype.expect_eq_sum_div_card, div_eq_inv_mul, Pi.smul_apply,
    smul_eq_mul, discreteConv_comm, discreteConv_apply]
  congr 1; exact Finset.sum_congr rfl fun y _ ↦ mul_comm _ _

/-- Commutativity of `AddChar.compactConv`. -/
theorem compactConv_comm (f g : G → ℂ) : compactConv f g = compactConv g f := by
  rw [compactConv_eq_inv_card_smul_discreteConv, compactConv_eq_inv_card_smul_discreteConv,
    discreteConv_comm]

/-- Multiplicativity of `AddChar.fourierTransform` under `AddChar.compactConv`:
$\widehat{f *_{\mathrm{c}} g} = \widehat{f} \cdot \widehat{g}$. -/
@[simp]
theorem fourierTransform_compactConv (f g : G → ℂ) :
    fourierTransform (compactConv f g) = fourierTransform f * fourierTransform g := by
  rw [fourierTransform_eq_inv_card_smul_dft, compactConv_eq_inv_card_smul_discreteConv,
    dft_smul, dft_discreteConv, fourierTransform_eq_inv_card_smul_dft,
    fourierTransform_eq_inv_card_smul_dft]
  ext χ; simp only [Pi.smul_apply, Pi.mul_apply, smul_eq_mul]; ring

end ExpectFourier

/-! ### Wiener Spectral Norm `AddChar.spectralNorm` -/

section SpectralNorm

variable {G : Type*} [AddCommGroup G] [Fintype G]

/-- The Wiener spectral norm $\|f\|_A = \sum_{\chi \in \widehat{G}} \|\widehat{f}(\chi)\|$ on a
finite additive abelian group $G$. -/
noncomputable def spectralNorm (f : G → ℂ) : ℝ :=
  ∑ χ : AddChar G ℂ, ‖fourierTransform f χ‖

theorem spectralNorm_def (f : G → ℂ) :
    spectralNorm f = ∑ χ : AddChar G ℂ, ‖fourierTransform f χ‖ := by rfl

/-- Nonnegativity of `AddChar.spectralNorm`. -/
theorem spectralNorm_nonneg (f : G → ℂ) : 0 ≤ spectralNorm f :=
  Finset.sum_nonneg fun _ _ ↦ norm_nonneg _

@[simp, grind =]
theorem spectralNorm_zero : spectralNorm (0 : G → ℂ) = 0 := by simp [spectralNorm_def]

/-- Definiteness of `AddChar.spectralNorm`: $\|f\|_A = 0 \iff f = 0$. -/
@[simp, grind =]
theorem spectralNorm_eq_zero_iff (f : G → ℂ) : spectralNorm f = 0 ↔ f = 0 := by
  rw [spectralNorm_def, Finset.sum_eq_zero_iff_of_nonneg fun _ _ ↦ norm_nonneg _]
  refine ⟨fun h ↦ fourierTransform_injective (funext fun χ ↦ ?_), fun h ↦ by subst h; simp⟩
  simpa only [fourierTransform_zero, Pi.zero_apply] using norm_eq_zero.mp (h χ (Finset.mem_univ χ))

@[simp]
theorem spectralNorm_neg (f : G → ℂ) : spectralNorm (-f) = spectralNorm f := by
  simp [spectralNorm_def]

/-- Triangle inequality for `AddChar.spectralNorm`: $\|f + g\|_A \le \|f\|_A + \|g\|_A$. -/
theorem spectralNorm_add_le (f g : G → ℂ) :
    spectralNorm (f + g) ≤ spectralNorm f + spectralNorm g := by
  rw [spectralNorm_def, spectralNorm_def, spectralNorm_def, ← Finset.sum_add_distrib]
  refine Finset.sum_le_sum fun χ _ ↦ ?_
  rw [fourierTransform_add, Pi.add_apply]; exact norm_add_le _ _

theorem spectralNorm_sub_le (f g : G → ℂ) :
    spectralNorm (f - g) ≤ spectralNorm f + spectralNorm g := by
  rw [sub_eq_add_neg, ← spectralNorm_neg g]; exact spectralNorm_add_le f (-g)

theorem spectralNorm_sum_le {ι : Type*} (s : Finset ι) (f : ι → G → ℂ) :
    spectralNorm (∑ i ∈ s, f i) ≤ ∑ i ∈ s, spectralNorm (f i) := by
  classical
  induction s using Finset.induction with
  | empty => simp
  | insert a s ha ih =>
    rw [Finset.sum_insert ha, Finset.sum_insert ha]
    exact (spectralNorm_add_le _ _).trans (by gcongr)

theorem spectralNorm_smul (c : ℂ) (f : G → ℂ) :
    spectralNorm (c • f) = ‖c‖ * spectralNorm f := by
  rw [spectralNorm_def, spectralNorm_def, Finset.mul_sum]
  exact Finset.sum_congr rfl fun χ _ ↦ by rw [fourierTransform_smul, Pi.smul_apply, norm_smul]

/-- Banach-algebra submultiplicativity: $\|f \cdot g\|_A \le \|f\|_A \|g\|_A$. -/
theorem spectralNorm_mul_le (f g : G → ℂ) :
    spectralNorm (f * g) ≤ spectralNorm f * spectralNorm g := by
  calc spectralNorm (f * g)
      = ∑ χ : AddChar G ℂ,
          ‖∑ ψ : AddChar G ℂ, fourierTransform f ψ * fourierTransform g (χ - ψ)‖ := by
        simp_rw [spectralNorm_def, fourierTransform_mul]
    _ ≤ ∑ χ : AddChar G ℂ,
          ∑ ψ : AddChar G ℂ, ‖fourierTransform f ψ‖ * ‖fourierTransform g (χ - ψ)‖ :=
        Finset.sum_le_sum fun χ _ ↦
          (norm_sum_le _ _).trans_eq (Finset.sum_congr rfl fun _ _ ↦ norm_mul _ _)
    _ = ∑ ψ : AddChar G ℂ,
          ∑ χ : AddChar G ℂ, ‖fourierTransform f ψ‖ * ‖fourierTransform g (χ - ψ)‖ :=
        Finset.sum_comm
    _ = ∑ ψ : AddChar G ℂ, ‖fourierTransform f ψ‖ * spectralNorm g := by
        refine Finset.sum_congr rfl fun ψ _ ↦ ?_
        rw [← Finset.mul_sum, spectralNorm_def]
        congr 1; exact Fintype.sum_equiv (Equiv.subRight ψ) _ _ fun _ ↦ rfl
    _ = spectralNorm f * spectralNorm g := by rw [← Finset.sum_mul, ← spectralNorm_def]

/-- Supremum domination by the Wiener spectral norm: $\|f(x)\| \le \|f\|_A$. -/
theorem norm_apply_le_spectralNorm (f : G → ℂ) (x : G) : ‖f x‖ ≤ spectralNorm f := by
  have hinv : f x = invFourierTransform (fourierTransform f) x :=
    (congrFun (invFourierTransform_fourierTransform f) x).symm
  rw [hinv, invFourierTransform_apply, spectralNorm_def]
  calc ‖∑ χ : AddChar G ℂ, fourierTransform f χ * χ x‖
      ≤ ∑ χ : AddChar G ℂ, ‖fourierTransform f χ * χ x‖ := norm_sum_le _ _
    _ = ∑ χ : AddChar G ℂ, ‖fourierTransform f χ‖ :=
        Finset.sum_congr rfl fun χ _ ↦ by rw [norm_mul, AddChar.norm_apply, mul_one]

/-- The Wiener spectral norm of a constant function $c$ equals $\|c\|$. -/
@[simp]
theorem spectralNorm_const (c : ℂ) : spectralNorm (fun _ : G ↦ c) = ‖c‖ := by
  classical
  rw [spectralNorm_def]; simp_rw [fourierTransform_const]
  rw [Finset.sum_eq_single (0 : AddChar G ℂ)]
  · simp
  · intro χ _ hχ; simp [hχ]
  · intro hmem; exact absurd (Finset.mem_univ _) hmem

/-- Every additive character $\chi_0 \in \widehat{G}$ has unit Wiener spectral norm. -/
@[simp, grind =]
theorem spectralNorm_addChar (χ₀ : AddChar G ℂ) : spectralNorm (χ₀ : G → ℂ) = 1 := by
  classical
  rw [spectralNorm_def]; simp_rw [fourierTransform_addChar]
  rw [Finset.sum_eq_single χ₀]
  · simp
  · intro χ _ hχ; simp [hχ]
  · intro hmem; exact absurd (Finset.mem_univ _) hmem

/-- Translation invariance of `AddChar.spectralNorm` under subtraction shifts. -/
theorem spectralNorm_translate (f : G → ℂ) (x₀ : G) :
    spectralNorm (fun x ↦ f (x - x₀)) = spectralNorm f := by
  rw [spectralNorm_def, spectralNorm_def]
  exact Finset.sum_congr rfl fun χ _ ↦ by
    rw [fourierTransform_translate, norm_mul, AddChar.norm_apply, one_mul]

theorem spectralNorm_translate_add (f : G → ℂ) (x₀ : G) :
    spectralNorm (fun x ↦ f (x + x₀)) = spectralNorm f := by
  simpa only [sub_neg_eq_add] using spectralNorm_translate f (-x₀)

/-- Explicit Fourier transform of a subgroup indicator:
$\widehat{\mathbf{1}_H}(\chi) = \frac{|H|}{|G|}\,\mathbf{1}_{H^\perp}(\chi)$. -/
theorem fourierTransform_indicator_subgroup (H : AddSubgroup G) (χ : AddChar G ℂ) :
    fourierTransform ((H : Set G).indicator (1 : G → ℂ)) χ =
      ((Nat.card H : ℂ) / (Fintype.card G : ℂ)) *
        (H.orthogonalAnnihilator : Set (AddChar G ℂ)).indicator 1 χ := by
  rw [fourierTransform_apply_eq_inv_card_mul_dft, dft_indicator_subgroup_apply, div_eq_inv_mul]
  ring

/-- Every additive subgroup indicator $\mathbf{1}_H$ has unit Wiener spectral norm. -/
theorem spectralNorm_indicator_subgroup (H : AddSubgroup G) :
    spectralNorm ((H : Set G).indicator (1 : G → ℂ)) = 1 := by
  classical
  rw [spectralNorm_def]
  set S_ann := Finset.univ.filter (fun χ : AddChar G ℂ ↦ χ ∈ H.orthogonalAnnihilator)
  have hsum : ∑ χ : AddChar G ℂ, ‖fourierTransform ((H : Set G).indicator (1 : G → ℂ)) χ‖ =
      ∑ _χ ∈ S_ann, ((Nat.card H : ℝ) / (Fintype.card G : ℝ)) := by
    rw [Finset.sum_filter]
    refine Finset.sum_congr rfl fun χ _ ↦ ?_
    rw [fourierTransform_indicator_subgroup]
    by_cases hχ : χ ∈ H.orthogonalAnnihilator
    · have hmem : χ ∈ (H.orthogonalAnnihilator : Set (AddChar G ℂ)) := hχ
      simp only [Set.indicator_of_mem hmem, Pi.one_apply, mul_one, norm_div, Complex.norm_natCast,
        hχ, ↓reduceIte]
    · have hmem : χ ∉ (H.orthogonalAnnihilator : Set (AddChar G ℂ)) := hχ
      simp only [Set.indicator_of_notMem hmem, mul_zero, norm_zero, hχ, ↓reduceIte]
  have hcard : S_ann.card = Nat.card H.orthogonalAnnihilator := by
    rw [Nat.card_eq_fintype_card, Fintype.card_of_subtype S_ann (by simp [S_ann])]
  have hG : (Fintype.card G : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr Fintype.card_ne_zero
  have hlag : (Nat.card H.orthogonalAnnihilator : ℝ) * (Nat.card H : ℝ) =
      (Fintype.card G : ℝ) := by
    rw [mul_comm]; exact_mod_cast H.card_mul_card_orthogonalAnnihilator
  rw [hsum, Finset.sum_const, hcard, nsmul_eq_mul, mul_div_assoc', hlag, div_self hG]

/-- Every translated subgroup coset indicator $\mathbf{1}_{x + H}$ has unit Wiener spectral norm. -/
theorem spectralNorm_indicator_vadd_subgroup (x : G) (H : AddSubgroup G) :
    spectralNorm ((x +ᵥ (H : Set G)).indicator (1 : G → ℂ)) = 1 := by
  have hind : (x +ᵥ (H : Set G)).indicator (1 : G → ℂ) =
      fun y : G ↦ (H : Set G).indicator (1 : G → ℂ) (y - x) := by
    ext y
    by_cases hy : y - x ∈ H
    · have h1 : y ∈ x +ᵥ (H : Set G) := ⟨y - x, hy, add_sub_cancel x y⟩
      have h2 : y - x ∈ (H : Set G) := hy; simp [h1, h2]
    · have h1 : y ∉ x +ᵥ (H : Set G) := by rintro ⟨h, hh, rfl⟩; exact hy (by simpa using hh)
      have h2 : y - x ∉ (H : Set G) := hy; simp [h1, h2]
  rw [hind, spectralNorm_translate, spectralNorm_indicator_subgroup]

end SpectralNorm

/-! ### Uniform Subset and Subgroup Averages and Spectral Splitting -/

section SubsetAvgMonoid

variable {G : Type*} [AddCommMonoid G]

/-- The uniform subset average $(A_S f)(x) = \mathbb{E}_{s \in S}[f(x + s)]$ over $S$. -/
noncomputable def subsetAvg (f : G → ℂ) (S : Finset G) (x : G) : ℂ :=
  𝔼 s ∈ S, f (x + s)

theorem subsetAvg_def (f : G → ℂ) (S : Finset G) :
    subsetAvg f S = fun x : G ↦ 𝔼 s ∈ S, f (x + s) := by rfl

@[simp, grind =]
theorem subsetAvg_apply (f : G → ℂ) (S : Finset G) (x : G) :
    subsetAvg f S x = 𝔼 s ∈ S, f (x + s) := by rfl

@[simp]
theorem subsetAvg_empty (f : G → ℂ) : subsetAvg f ∅ = 0 := by ext x; simp

@[simp]
theorem subsetAvg_singleton (f : G → ℂ) (s : G) : subsetAvg f {s} = fun x ↦ f (x + s) := by
  ext x; simp

@[simp]
theorem subsetAvg_zero (S : Finset G) : subsetAvg (0 : G → ℂ) S = 0 := by ext x; simp

theorem subsetAvg_const (c : ℂ) {S : Finset G} (hS : S.Nonempty) :
    subsetAvg (fun _ : G ↦ c) S = fun _ ↦ c := by ext x; simp [Finset.expect_const hS]

theorem subsetAvg_add (f g : G → ℂ) (S : Finset G) :
    subsetAvg (f + g) S = subsetAvg f S + subsetAvg g S := by
  ext x; simp [Finset.expect_add_distrib]

@[simp]
theorem subsetAvg_neg (f : G → ℂ) (S : Finset G) : subsetAvg (-f) S = -subsetAvg f S := by
  ext x; simp

theorem subsetAvg_sub (f g : G → ℂ) (S : Finset G) :
    subsetAvg (f - g) S = subsetAvg f S - subsetAvg g S := by
  ext x; simp [Finset.expect_sub_distrib]

theorem subsetAvg_smul (c : ℂ) (f : G → ℂ) (S : Finset G) :
    subsetAvg (c • f) S = c • subsetAvg f S := by
  ext x; rw [subsetAvg_apply, Pi.smul_apply, subsetAvg_apply, Finset.smul_expect]; rfl

/-- Uniform pointwise norm bound for `AddChar.subsetAvg`: if $\|f(y)\| \le C$ for all $y \in G$,
then $\|(A_S f)(x)\| \le C$ for every $S$ and $x$. -/
theorem norm_subsetAvg_le_of_forall_norm_le {f : G → ℂ} {S : Finset G} {C : ℝ}
    (hf : ∀ y : G, ‖f y‖ ≤ C) (x : G) :
    ‖subsetAvg f S x‖ ≤ C := by
  obtain rfl | hS := S.eq_empty_or_nonempty
  · rw [subsetAvg_empty, Pi.zero_apply, norm_zero]; exact (norm_nonneg (f 0)).trans (hf 0)
  · rw [subsetAvg_apply, Finset.expect_eq_sum_div_card, norm_div, Complex.norm_natCast]
    rw [div_le_iff₀ (Nat.cast_pos.mpr hS.card_pos)]
    calc ‖∑ s ∈ S, f (x + s)‖
        ≤ ∑ s ∈ S, ‖f (x + s)‖ := norm_sum_le _ _
      _ ≤ ∑ _s ∈ S, C := Finset.sum_le_sum fun s _ ↦ hf (x + s)
      _ = C * (S.card : ℝ) := by rw [Finset.sum_const, nsmul_eq_mul, mul_comm]

end SubsetAvgMonoid

section SubsetAvgFourier

variable {G : Type*} [AddCommGroup G] [Fintype G]

/-- Fourier multiplier identity for `AddChar.subsetAvg`:
$\widehat{A_S f}(\chi) = \bigl(\mathbb{E}_{s \in S}[\chi(s)]\bigr)\,\widehat{f}(\chi)$. -/
theorem fourierTransform_subsetAvg (f : G → ℂ) (S : Finset G) (χ : AddChar G ℂ) :
    fourierTransform (subsetAvg f S) χ = (𝔼 s ∈ S, χ s) * fourierTransform f χ := by
  rw [fourierTransform_apply]
  simp_rw [subsetAvg_apply, Finset.expect_mul]
  rw [Finset.expect_comm]
  exact Finset.expect_congr rfl fun s _ ↦ fourierTransform_translate_add f s χ

/-- Spectral contractivity of `AddChar.subsetAvg`: $\|A_S f\|_A \le \|f\|_A$. -/
theorem spectralNorm_subsetAvg_le (f : G → ℂ) (S : Finset G) :
    spectralNorm (subsetAvg f S) ≤ spectralNorm f := by
  rw [spectralNorm_def, spectralNorm_def]
  refine Finset.sum_le_sum fun χ _ ↦ ?_
  rw [fourierTransform_subsetAvg, norm_mul]
  have hmult : ‖𝔼 s ∈ S, χ s‖ ≤ 1 := by
    simpa [subsetAvg_apply] using norm_subsetAvg_le_of_forall_norm_le
      (f := (χ : G → ℂ)) (S := S) (C := 1) (fun y ↦ by rw [AddChar.norm_apply]) (0 : G)
  calc ‖𝔼 s ∈ S, χ s‖ * ‖fourierTransform f χ‖
      ≤ 1 * ‖fourierTransform f χ‖ := mul_le_mul_of_nonneg_right hmult (norm_nonneg _)
    _ = ‖fourierTransform f χ‖ := one_mul _

end SubsetAvgFourier

section SubgroupAvg

variable {G : Type*} [AddCommGroup G]

/-- The uniform subgroup average
$(A_H f)(x) = |H|^{-1} \sum_{h \in H} f(x + h)$ over an additive subgroup $H \le G$. -/
noncomputable def subgroupAvg (f : G → ℂ) (H : AddSubgroup G) (x : G) : ℂ :=
  (Nat.card H : ℂ)⁻¹ * ∑ᶠ h : H, f (x + h.val)

theorem subgroupAvg_def (f : G → ℂ) (H : AddSubgroup G) :
    subgroupAvg f H = fun x : G ↦ (Nat.card H : ℂ)⁻¹ * ∑ᶠ h : H, f (x + h.val) := by rfl

@[simp, grind =]
theorem subgroupAvg_apply (f : G → ℂ) (H : AddSubgroup G) (x : G) :
    subgroupAvg f H x = (Nat.card H : ℂ)⁻¹ * ∑ᶠ h : H, f (x + h.val) := by rfl

/-- Bridge from `AddChar.subgroupAvg` to `AddChar.subsetAvg` for any `Finset` with carrier `H`. -/
theorem subgroupAvg_eq_subsetAvg (f : G → ℂ) {H : AddSubgroup G} {S : Finset G}
    (hS : (S : Set G) = H) :
    subgroupAvg f H = subsetAvg f S := by
  have hfin : (H : Set G).Finite := hS ▸ S.finite_toSet
  have : Fintype H := hfin.fintype
  have hcard : Nat.card H = S.card := by
    rw [← Set.ncard_coe_finset S, hS]; exact (Set.ncard_ofPred (· ∈ H)).symm
  ext x
  rw [subgroupAvg_apply, subsetAvg_apply, Finset.expect_eq_sum_div_card, div_eq_inv_mul,
    finsum_eq_sum_of_fintype, hcard]
  congr 1
  refine Finset.sum_bij (fun (h : H) _ ↦ h.val) (fun h _ ↦ Finset.mem_coe.mp (hS.symm ▸ h.property))
    (fun _ _ _ _ heq ↦ Subtype.ext heq)
    (fun s hs ↦ ⟨⟨s, by change s ∈ (H : Set G); rw [← hS]; exact hs⟩, Finset.mem_univ _, rfl⟩)
    (fun _ _ ↦ rfl)

/-- Bridge from `AddChar.subgroupAvg` to `AddChar.subsetAvg` over `(H : Set G).toFinset`. -/
theorem subgroupAvg_eq_subsetAvg_toFinset (f : G → ℂ) (H : AddSubgroup G) [Fintype H] :
    subgroupAvg f H = subsetAvg f (H : Set G).toFinset :=
  subgroupAvg_eq_subsetAvg f (Set.coe_toFinset (H : Set G))

@[simp]
theorem subgroupAvg_bot (f : G → ℂ) : subgroupAvg f (⊥ : AddSubgroup G) = f := by
  have hS : (({0} : Finset G) : Set G) = ((⊥ : AddSubgroup G) : Set G) := by ext x; simp
  rw [subgroupAvg_eq_subsetAvg f hS, subsetAvg_singleton]; ext x; simp

@[simp]
theorem subgroupAvg_zero (H : AddSubgroup G) : subgroupAvg (0 : G → ℂ) H = 0 := by ext x; simp

theorem subgroupAvg_const (c : ℂ) (H : AddSubgroup G) [Finite H] :
    subgroupAvg (fun _ : G ↦ c) H = fun _ ↦ c := by
  have hfin : (H : Set G).Finite := Set.toFinite (H : Set G)
  have hne : hfin.toFinset.Nonempty := ⟨0, hfin.mem_toFinset.mpr H.zero_mem⟩
  rw [subgroupAvg_eq_subsetAvg _ hfin.coe_toFinset, subsetAvg_const c hne]

theorem subgroupAvg_add (f g : G → ℂ) (H : AddSubgroup G) [Finite H] :
    subgroupAvg (f + g) H = subgroupAvg f H + subgroupAvg g H := by
  have hfin : (H : Set G).Finite := Set.toFinite (H : Set G)
  rw [subgroupAvg_eq_subsetAvg _ hfin.coe_toFinset, subgroupAvg_eq_subsetAvg _ hfin.coe_toFinset,
    subgroupAvg_eq_subsetAvg _ hfin.coe_toFinset, subsetAvg_add]

@[simp]
theorem subgroupAvg_neg (f : G → ℂ) (H : AddSubgroup G) :
    subgroupAvg (-f) H = -subgroupAvg f H := by
  ext x; simp only [subgroupAvg_apply, Pi.neg_apply, finsum_neg_distrib, mul_neg]

theorem subgroupAvg_sub (f g : G → ℂ) (H : AddSubgroup G) [Finite H] :
    subgroupAvg (f - g) H = subgroupAvg f H - subgroupAvg g H := by
  rw [sub_eq_add_neg, subgroupAvg_add, subgroupAvg_neg, ← sub_eq_add_neg]

theorem subgroupAvg_smul (c : ℂ) (f : G → ℂ) (H : AddSubgroup G) :
    subgroupAvg (c • f) H = c • subgroupAvg f H := by
  ext x; simp only [subgroupAvg_apply, Pi.smul_apply, smul_eq_mul]; rw [← mul_finsum]; ring

/-- Translation invariance of `AddChar.subgroupAvg` along elements of `H`. -/
theorem subgroupAvg_add_mem (f : G → ℂ) (H : AddSubgroup G) (x : G) {h : G} (hh : h ∈ H) :
    subgroupAvg f H (x + h) = subgroupAvg f H x := by
  rw [subgroupAvg_apply, subgroupAvg_apply]
  congr 1
  have hcomp := finsum_comp_equiv (Equiv.addLeft (⟨h, hh⟩ : H)) (f := fun k : H ↦ f (x + k.val))
  refine (finsum_congr fun k ↦ ?_).trans hcomp
  change f (x + h + k.val) = f (x + (h + k.val)); rw [add_assoc]

/-- Coset constancy of `AddChar.subgroupAvg`: if $x - y \in H$, then $(A_H f)(x) = (A_H f)(y)$. -/
theorem subgroupAvg_eq_of_sub_mem (f : G → ℂ) (H : AddSubgroup G) {x y : G} (hxy : x - y ∈ H) :
    subgroupAvg f H x = subgroupAvg f H y := by
  rw [← add_sub_cancel y x, subgroupAvg_add_mem f H y hxy]

theorem subgroupAvg_translate_left (f : G → ℂ) (H : AddSubgroup G) (a x : G) :
    subgroupAvg (fun y ↦ f (a + y)) H x = subgroupAvg f H (a + x) := by
  rw [subgroupAvg_apply, subgroupAvg_apply]
  congr 1; exact finsum_congr fun h ↦ by rw [add_assoc]

/-- Idempotence of `AddChar.subgroupAvg` over a finite subgroup: $A_H(A_H f) = A_H f$. -/
theorem subgroupAvg_subgroupAvg (f : G → ℂ) (H : AddSubgroup G) [Finite H] :
    subgroupAvg (subgroupAvg f H) H = subgroupAvg f H := by
  ext x
  rw [subgroupAvg_apply, finsum_congr fun h : H ↦ subgroupAvg_add_mem f H x h.property]
  simpa only [subgroupAvg_apply] using congrFun (subgroupAvg_const (subgroupAvg f H x) H) x

end SubgroupAvg

section SubgroupAvgFourier

variable {G : Type*} [AddCommGroup G] [Fintype G]

/-- On a finite abelian group $G$, subgroup averaging $A_H$ acts as frequency projection onto the
orthogonal annihilator $H^\perp$. -/
theorem fourierTransform_subgroupAvg (f : G → ℂ) (H : AddSubgroup G) (χ : AddChar G ℂ)
    [Decidable (χ ∈ H.orthogonalAnnihilator)] :
    fourierTransform (subgroupAvg f H) χ =
      if χ ∈ H.orthogonalAnnihilator then fourierTransform f χ else 0 := by
  classical
  have hfin : (H : Set G).Finite := Set.toFinite (H : Set G)
  rw [subgroupAvg_eq_subsetAvg f hfin.coe_toFinset, fourierTransform_subsetAvg]
  have hcard_eq : (hfin.toFinset.card : ℂ) = (Nat.card H : ℂ) := by
    have : hfin.toFinset.card = Nat.card H := by
      rw [← Set.ncard_coe_finset hfin.toFinset, hfin.coe_toFinset]
      exact Set.ncard_ofPred (· ∈ H)
    exact_mod_cast this
  have hsum_eq : ∑ s ∈ hfin.toFinset, χ s = dft ((H : Set G).indicator (1 : G → ℂ)) (-χ) := by
    rw [dft_apply]
    have h1 : ∑ x : G, (-χ) (-x) • (H : Set G).indicator (1 : G → ℂ) x =
        ∑ x ∈ Finset.univ.filter (fun x : G ↦ x ∈ H), χ x := by
      rw [Finset.sum_filter]
      refine Finset.sum_congr rfl fun x _ ↦ ?_
      by_cases hx : x ∈ H
      · have hmem : x ∈ (H : Set G) := hx; simp [hx, hmem, neg_apply, neg_neg]
      · have hmem : x ∉ (H : Set G) := hx; simp [hx, hmem]
    rw [h1]; exact Finset.sum_congr (by ext x; simp) fun _ _ ↦ rfl
  have hexp : 𝔼 s ∈ hfin.toFinset, χ s = if χ ∈ H.orthogonalAnnihilator then 1 else 0 := by
    have hHne : (Nat.card H : ℂ) ≠ 0 := by
      rw [Nat.cast_ne_zero, Nat.card_eq_fintype_card]; exact Fintype.card_ne_zero
    rw [Finset.expect_eq_sum_div_card, hcard_eq, hsum_eq, dft_indicator_subgroup_apply,
      mul_div_cancel_left₀ _ hHne]
    by_cases hχ : χ ∈ H.orthogonalAnnihilator
    · have hmem : -χ ∈ (H.orthogonalAnnihilator : Set (AddChar G ℂ)) :=
        H.orthogonalAnnihilator.neg_mem hχ
      simp [hχ, hmem]
    · have hmem : -χ ∉ (H.orthogonalAnnihilator : Set (AddChar G ℂ)) := fun hneg ↦
        hχ (by simpa using H.orthogonalAnnihilator.neg_mem hneg)
      simp [hχ, hmem]
  rw [hexp]; split_ifs <;> simp

/-- Spectral contractivity of `AddChar.subgroupAvg`: $\|A_H f\|_A \le \|f\|_A$. -/
theorem spectralNorm_subgroupAvg_le (f : G → ℂ) (H : AddSubgroup G) :
    spectralNorm (subgroupAvg f H) ≤ spectralNorm f := by
  have hfin : (H : Set G).Finite := Set.toFinite (H : Set G)
  rw [subgroupAvg_eq_subsetAvg f hfin.coe_toFinset]
  exact spectralNorm_subsetAvg_le f hfin.toFinset

/-- Exact Wiener-norm spectral splitting along any additive subgroup $H \le G$:
$\|f\|_A = \|A_H f\|_A + \|f - A_H f\|_A$. -/
theorem spectralNorm_eq_add_subgroupAvg (f : G → ℂ) (H : AddSubgroup G) :
    spectralNorm f = spectralNorm (subgroupAvg f H) + spectralNorm (f - subgroupAvg f H) := by
  classical
  rw [spectralNorm_def, spectralNorm_def, spectralNorm_def, ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun χ _ ↦ ?_
  rw [fourierTransform_sub, Pi.sub_apply, fourierTransform_subgroupAvg]
  by_cases hχ : χ ∈ H.orthogonalAnnihilator <;> simp [hχ]

end SubgroupAvgFourier

/-! ### Dual Character Kernel `AddChar.charKernel` -/

section CharKernel

variable {G : Type*} [AddCommGroup G]

/-- The dual character kernel $\ker(S) = \{x \in G : \forall \chi \in S,\; \chi(x) = 1\}$ of a set
$S \subseteq \widehat{G}$ of additive characters, bundled as an additive subgroup of $G$. -/
def charKernel (S : Set (AddChar G ℂ)) : AddSubgroup G where
  carrier := {x : G | ∀ χ ∈ S, χ x = 1}
  zero_mem' χ _ := map_zero_eq_one χ
  add_mem' {x y} hx hy χ hχ := by rw [map_add_eq_mul, hx χ hχ, hy χ hχ, mul_one]
  neg_mem' {x} hx χ hχ := by rw [map_neg_eq_inv, hx χ hχ, inv_one]

theorem charKernel_def (S : Set (AddChar G ℂ)) :
    (charKernel S : Set G) = {x : G | ∀ χ ∈ S, χ x = 1} := by rfl

@[simp, grind =]
theorem mem_charKernel_iff {S : Set (AddChar G ℂ)} {x : G} :
    x ∈ charKernel S ↔ ∀ χ ∈ S, χ x = 1 := by rfl

@[simp]
theorem charKernel_empty : charKernel (∅ : Set (AddChar G ℂ)) = ⊤ := by ext x; simp

/-- Inclusion-reversing monotonicity of `AddChar.charKernel`. -/
theorem charKernel_anti : Antitone (charKernel (G := G)) :=
  fun _ _ hsub _ hx χ hχ ↦ hx χ (hsub hχ)

/-- Passing to the subgroup generated by `S` does not change `AddChar.charKernel`. -/
@[simp]
theorem charKernel_closure (S : Set (AddChar G ℂ)) :
    charKernel (AddSubgroup.closure S : Set (AddChar G ℂ)) = charKernel S := by
  refine le_antisymm (charKernel_anti AddSubgroup.subset_closure) ?_
  intro x hx χ hχ
  induction hχ using AddSubgroup.closure_induction with
  | mem ψ hψ => exact hx ψ hψ
  | zero => exact AddChar.zero_apply x
  | add ψ₁ ψ₂ _ _ ih₁ ih₂ => rw [AddChar.add_apply, ih₁, ih₂, mul_one]
  | neg ψ _ ih => rw [AddChar.neg_apply, map_neg_eq_inv, ih, inv_one]

/-- The dual character kernel sends unions to subgroup intersections. -/
theorem charKernel_union (S T : Set (AddChar G ℂ)) :
    charKernel (S ∪ T) = charKernel S ⊓ charKernel T := by
  ext x
  simp only [mem_charKernel_iff, Set.mem_union, AddSubgroup.mem_inf]
  exact ⟨fun h ↦ ⟨fun χ hχ ↦ h χ (Or.inl hχ), fun χ hχ ↦ h χ (Or.inr hχ)⟩,
    fun ⟨hS, hT⟩ χ hχ ↦ hχ.elim (hS χ) (hT χ)⟩

/-- Galois inclusion: every subgroup $H \le G$ is contained in $\ker(H^\perp)$. -/
theorem le_charKernel_orthogonalAnnihilator (H : AddSubgroup G) :
    H ≤ charKernel (H.orthogonalAnnihilator : Set (AddChar G ℂ)) :=
  fun x hx _ hχ ↦ AddSubgroup.mem_orthogonalAnnihilator_iff.mp hχ x hx

/-- On a finite additive abelian group $G$, biduality holds: $\ker(H^\perp) = H$. -/
theorem charKernel_orthogonalAnnihilator [Finite G] (H : AddSubgroup G) :
    charKernel (H.orthogonalAnnihilator : Set (AddChar G ℂ)) = H := by
  classical
  have := Fintype.ofFinite G
  refine le_antisymm ?_ (le_charKernel_orthogonalAnnihilator H)
  intro x hx
  have hind : ((H : Set G).indicator (1 : G → ℂ)) x = 1 := by
    have hinv := congrFun
      (invFourierTransform_fourierTransform ((H : Set G).indicator (1 : G → ℂ))) x
    rw [← hinv, invFourierTransform_apply]
    set S_ann := Finset.univ.filter (fun χ : AddChar G ℂ ↦ χ ∈ H.orthogonalAnnihilator)
    have hsum : ∑ χ : AddChar G ℂ, fourierTransform ((H : Set G).indicator (1 : G → ℂ)) χ * χ x =
        ∑ _χ ∈ S_ann, ((Nat.card H : ℂ) / (Fintype.card G : ℂ)) := by
      rw [Finset.sum_filter]
      refine Finset.sum_congr rfl fun χ _ ↦ ?_
      rw [fourierTransform_indicator_subgroup]
      by_cases hχ : χ ∈ H.orthogonalAnnihilator
      · have hmem : χ ∈ (H.orthogonalAnnihilator : Set (AddChar G ℂ)) := hχ
        simp [hχ, hmem, hx χ hχ]
      · have hmem : χ ∉ (H.orthogonalAnnihilator : Set (AddChar G ℂ)) := hχ
        simp [hχ, hmem]
    have hcard : S_ann.card = Nat.card H.orthogonalAnnihilator := by
      rw [Nat.card_eq_fintype_card, Fintype.card_of_subtype S_ann (by simp [S_ann])]
    have hG : (Fintype.card G : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr Fintype.card_ne_zero
    have hlag : (Nat.card H.orthogonalAnnihilator : ℂ) * (Nat.card H : ℂ) =
        (Fintype.card G : ℂ) := by
      rw [mul_comm]; exact_mod_cast H.card_mul_card_orthogonalAnnihilator
    rw [hsum, Finset.sum_const, hcard, nsmul_eq_mul, mul_div_assoc', hlag, div_self hG]
  by_contra hxH
  have hmem : x ∉ (H : Set G) := hxH
  rw [Set.indicator_of_notMem hmem] at hind
  exact zero_ne_one hind

end CharKernel

/-! ### Explicit Positive and Negative Witnesses on `ZMod 2` and `ZMod 4` -/

section Witnesses

private theorem neg_one_pow_zmod_val_add {n : ℕ} [NeZero n] (heven : 2 ∣ n) (x y : ZMod n) :
    (-1 : ℂ) ^ (x + y).val = (-1 : ℂ) ^ x.val * (-1 : ℂ) ^ y.val := by
  obtain ⟨k, rfl⟩ := heven
  rw [ZMod.val_add, ← pow_add]
  conv_rhs => rw [← Nat.div_add_mod (x.val + y.val) (2 * k)]
  rw [pow_add, mul_assoc, pow_mul]; norm_num

/-- The nontrivial sign character on $\mathbb{Z}/2\mathbb{Z}$ given by $x \mapsto (-1)^{x}$. -/
def zmodTwoSignChar : AddChar (ZMod 2) ℂ where
  toFun x := (-1 : ℂ) ^ x.val
  map_zero_eq_one' := by simp
  map_add_eq_mul' := neg_one_pow_zmod_val_add ⟨1, rfl⟩

@[simp, grind =]
theorem zmodTwoSignChar_apply (x : ZMod 2) : zmodTwoSignChar x = (-1 : ℂ) ^ x.val := by rfl

/-- `AddChar.zmodTwoSignChar` is a nontrivial character on `ZMod 2`. -/
theorem zmodTwoSignChar_ne_zero : zmodTwoSignChar ≠ 0 := by
  intro h
  have h1 := congrArg (fun χ : AddChar (ZMod 2) ℂ ↦ χ 1) h
  have hv : (1 : ZMod 2).val = 1 := rfl
  simp only [zmodTwoSignChar_apply, AddChar.zero_apply, hv, pow_one] at h1; norm_num at h1

/-- The dual kernel of `{zmodTwoSignChar}` in `ZMod 2` is `⊥`. -/
theorem charKernel_zmodTwoSignChar :
    charKernel ({zmodTwoSignChar} : Set (AddChar (ZMod 2) ℂ)) = ⊥ := by
  ext x
  rw [mem_charKernel_iff, AddSubgroup.mem_bot]
  simp only [Set.mem_singleton_iff, forall_eq, zmodTwoSignChar_apply]
  have hlt := ZMod.val_lt x
  have hcast := ZMod.natCast_zmod_val x
  rcases (by omega : x.val = 0 ∨ x.val = 1) with hv | hv
  · have hx0 : x = 0 := by rw [← hcast, hv, Nat.cast_zero]
    simp [hx0]
  · have hx : x ≠ 0 := fun h0 ↦ by rw [h0, ZMod.val_zero] at hv; omega
    simp only [hv, pow_one, hx, iff_false]; norm_num

/-- Negative membership witness in `ZMod 2`: `1 ∉ charKernel {zmodTwoSignChar}`. -/
theorem one_notMem_charKernel_zmodTwoSignChar :
    (1 : ZMod 2) ∉ charKernel ({zmodTwoSignChar} : Set (AddChar (ZMod 2) ℂ)) := by
  rw [charKernel_zmodTwoSignChar]; simp

/-- The even subgroup $\{0, 2\} \le \mathbb{Z}/4\mathbb{Z}$. -/
def zmodFourEvenSubgroup : AddSubgroup (ZMod 4) where
  carrier := {x : ZMod 4 | x = 0 ∨ x = 2}
  zero_mem' := Or.inl rfl
  add_mem' {x y} hx hy := by rcases hx with rfl | rfl <;> rcases hy with rfl | rfl <;> decide
  neg_mem' {x} hx := by rcases hx with rfl | rfl <;> decide

@[simp, grind =]
theorem mem_zmodFourEvenSubgroup_iff (x : ZMod 4) :
    x ∈ zmodFourEvenSubgroup ↔ x = 0 ∨ x = 2 := by rfl

/-- The order-$2$ character on $\mathbb{Z}/4\mathbb{Z}$ given by $x \mapsto (-1)^{x}$. -/
def zmodFourSignChar : AddChar (ZMod 4) ℂ where
  toFun x := (-1 : ℂ) ^ x.val
  map_zero_eq_one' := by simp
  map_add_eq_mul' := neg_one_pow_zmod_val_add ⟨2, rfl⟩

@[simp, grind =]
theorem zmodFourSignChar_apply (x : ZMod 4) : zmodFourSignChar x = (-1 : ℂ) ^ x.val := by rfl

/-- The dual kernel of `{zmodFourSignChar}` in `ZMod 4` is `{0, 2}` (positive witness `2 ∈ ker`,
negative witness `1 ∉ ker`). -/
theorem charKernel_zmodFourSignChar :
    charKernel ({zmodFourSignChar} : Set (AddChar (ZMod 4) ℂ)) = zmodFourEvenSubgroup := by
  ext x
  rw [mem_charKernel_iff, mem_zmodFourEvenSubgroup_iff]
  simp only [Set.mem_singleton_iff, forall_eq, zmodFourSignChar_apply]
  have hlt := ZMod.val_lt x
  have hcast := ZMod.natCast_zmod_val x
  rcases (by omega : x.val = 0 ∨ x.val = 1 ∨ x.val = 2 ∨ x.val = 3) with hv | hv | hv | hv
  · have hx0 : x = 0 := by rw [← hcast, hv, Nat.cast_zero]
    simp [hx0]
  · have hx1 : x = 1 := by rw [← hcast, hv, Nat.cast_one]
    have hne : ¬((1 : ZMod 4) = 0 ∨ (1 : ZMod 4) = 2) := by decide
    rw [hv, hx1]; simp only [pow_one, hne, iff_false]; norm_num
  · have hx2 : x = 2 := by rw [← hcast, hv, Nat.cast_ofNat]
    rw [hv, hx2]; simp only [or_true, iff_true]; norm_num
  · have hx3 : x = 3 := by rw [← hcast, hv, Nat.cast_ofNat]
    have hne : ¬((3 : ZMod 4) = 0 ∨ (3 : ZMod 4) = 2) := by decide
    rw [hv, hx3]; simp only [hne, iff_false]; norm_num

/-- The point indicator $\delta_0 = \mathbf{1}_{\{0\}}$ on $\mathbb{Z}/4\mathbb{Z}$. -/
noncomputable def zmodFourDelta : ZMod 4 → ℂ := ({0} : Set (ZMod 4)).indicator 1

theorem zmodFourDelta_def :
    zmodFourDelta = ({0} : Set (ZMod 4)).indicator (1 : ZMod 4 → ℂ) := by rfl

@[simp, grind =]
theorem zmodFourDelta_apply (x : ZMod 4) :
    zmodFourDelta x = ({0} : Set (ZMod 4)).indicator (1 : ZMod 4 → ℂ) x := by rfl

/-- The Dirac delta on `ZMod 4` has unit Wiener spectral norm. -/
theorem spectralNorm_zmodFourDelta : spectralNorm zmodFourDelta = 1 := by
  have hbot : ({0} : Set (ZMod 4)) = ((⊥ : AddSubgroup (ZMod 4)) : Set (ZMod 4)) := by ext x; simp
  rw [zmodFourDelta_def, hbot, spectralNorm_indicator_subgroup]

/-- Averaging `zmodFourDelta` over `{0, 2}` yields $\frac{1}{2}\mathbf{1}_{\{0, 2\}}$. -/
theorem subgroupAvg_zmodFourDelta_even :
    subgroupAvg zmodFourDelta zmodFourEvenSubgroup =
      ((2 : ℂ)⁻¹) • ((zmodFourEvenSubgroup : Set (ZMod 4)).indicator (1 : ZMod 4 → ℂ)) := by
  have hS : (({0, 2} : Finset (ZMod 4)) : Set (ZMod 4)) =
      (zmodFourEvenSubgroup : Set (ZMod 4)) := by ext x; simp
  rw [subgroupAvg_eq_subsetAvg zmodFourDelta hS]
  ext x
  have h02 : (0 : ZMod 4) ≠ 2 := by decide
  rw [subsetAvg_apply, Finset.expect_eq_sum_div_card, Finset.sum_pair h02, Finset.card_pair h02,
    Pi.smul_apply, smul_eq_mul]
  by_cases h0 : x = 0
  · subst h0; have h20 : (2 : ZMod 4) ≠ 0 := by decide
    simp [zmodFourDelta_apply, h20, div_eq_inv_mul]
  · by_cases h2 : x = 2
    · subst h2; have h22 : (2 : ZMod 4) + 2 = 0 := by decide
      simp [zmodFourDelta_apply, h0, h22, div_eq_inv_mul]
    · have hx2 : x + 2 ≠ 0 := fun heq ↦ h2 (by
        have hneg : (-2 : ZMod 4) = 2 := by decide
        have := eq_neg_of_add_eq_zero_left heq; rwa [hneg] at this)
      have hxm : x ∉ (zmodFourEvenSubgroup : Set (ZMod 4)) := by
        rw [SetLike.mem_coe, mem_zmodFourEvenSubgroup_iff]; exact not_or.mpr ⟨h0, h2⟩
      simp [zmodFourDelta_apply, h0, hx2, hxm]

/-- Strict spectral-norm decrease under subgroup averaging on `ZMod 4`:
$\|A_{\{0, 2\}} \delta_0\|_A = 1/2 < 1 = \|\delta_0\|_A$. -/
theorem spectralNorm_subgroupAvg_zmodFourDelta_lt :
    spectralNorm (subgroupAvg zmodFourDelta zmodFourEvenSubgroup) < spectralNorm zmodFourDelta := by
  rw [subgroupAvg_zmodFourDelta_even, spectralNorm_smul, spectralNorm_indicator_subgroup,
    spectralNorm_zmodFourDelta]
  norm_num

/-- Strict submultiplicativity witness on `ZMod 4`:
$\|\delta_0 \cdot \delta_1\|_A = 0 < 1 = \|\delta_0\|_A \|\delta_1\|_A$. -/
theorem spectralNorm_mul_strict_witness :
    spectralNorm (zmodFourDelta * (fun x : ZMod 4 ↦ zmodFourDelta (x - 1))) <
      spectralNorm zmodFourDelta * spectralNorm (fun x : ZMod 4 ↦ zmodFourDelta (x - 1)) := by
  have hprod : zmodFourDelta * (fun x : ZMod 4 ↦ zmodFourDelta (x - 1)) = 0 := by
    ext x; rw [Pi.mul_apply, Pi.zero_apply]
    by_cases hx : x = 0
    · subst hx; have h : (-1 : ZMod 4) ≠ 0 := by decide
      simp [zmodFourDelta_apply, h]
    · simp [zmodFourDelta_apply, hx]
  rw [hprod, spectralNorm_zero, spectralNorm_translate, spectralNorm_zmodFourDelta]
  norm_num

end Witnesses

end AddChar
