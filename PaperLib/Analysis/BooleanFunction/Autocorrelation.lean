module

public import PaperLib.Analysis.BooleanFunction.SpectralDecomposition
public import PaperLib.Combinatorics.BooleanFunction.BentFunction
public import TauCeti.InformationTheory.Coding.EuclideanDual

/-!
# Discrete Autocorrelation, Poisson Summation, and Cryptographic Boolean Functions

Discrete autocorrelation on finite $\mathbb{F}_2$-vector spaces, coordinate-space Walsh–Fourier
transforms, Wiener–Khintchine identities, first-order and restriction Poisson summation formulas,
and autocorrelation/spectral characterizations of propagation-characteristic, balanced, resilient,
and bent Boolean functions over $\mathrm{ZMod}\,2$.

## Main declarations

- `BooleanFunction.autoCorrG`, `autoCorrG_zero`, `abs_autoCorrG_le_one`, `autoCorrG_add_const`,
  `autoCorrG_eq_one_sub_two_mul_prob`, `autoCorrG_eq_one_iff`,
  `autoCorrG_eq_one_sub_two_div_card_mul_hammingDist`,
  `walshFourier_zmod2Sign_sq_eq_walshFourier_autoCorrG`, `autoCorrG_eq_sum_walshFourier_sq`:
  discrete autocorrelation on $\mathbb{F}_2$-vector spaces and Wiener–Khintchine identities.
- `BooleanFunction.zmodFourier`, `zmodWalshTransform`, `zmodAutoCorr`,
  `zmodWalshTransform_fin_eq`, `zmodFourier_inversion`, `sum_zmodFourier_mul`,
  `sum_zmodWalshTransform_sq`, `abs_zmodWalshTransform_le_one`,
  `zmodWalshTransform_sq_eq_one_iff`, `abs_zmodWalshTransform_eq_one_iff`,
  `zmodWalshTransform_zero_eq_one_sub_two_mul_prob`, `wienerKhintchine_zmodWalshTransform`,
  `zmodAutoCorr_eq_sum_zmodWalshTransform_sq`: coordinate-space Fourier/Walsh/autocorrelation
  calculus on $\iota \to \mathrm{ZMod}\,2$.
- `BooleanFunction.poissonSummation_f2`, `sum_zmodWalshTransform_sq_submodule`, `restrictZMod`,
  `sum_zmodAutoCorr_restrict_eq`, `sum_zmodWalshTransform_sq_restrict`: first-order and
  restriction Poisson summation formulas and coordinate restrictions.
- `BooleanFunction.SatisfiesPC`, `IsResilient`, `IsZModBalanced`, `IsZModBent`,
  `isZModBalanced_iff_two_mul_card`, `zmodWalshTransform_eq_zero_iff_isZModBalanced`,
  `isZModBent_iff_isBentFunction`, `IsZModBent.even_card`, `exists_isZModBent_fin_iff_even`,
  `exists_isZModBent_iff_even`, `isZModBent_iff_forall_ne_zero_zmodAutoCorr_eq_zero`,
  `IsZModBent.satisfiesPC`, `satisfiesPC_iff_isZModBent`,
  `isResilient_iff_forall_restrictZMod_balanced`: cryptographic classes, Walsh–balancedness
  characterization, combinatorial bentness bridge, even-dimension existence criterion for bent
  functions, autocorrelation bentness, and Sarkar's characterization.
- `BooleanFunction.andTwoZMod`, `isZModBent_andTwoZMod`, `satisfiesPC_two_andTwoZMod`,
  `xorTwoZMod`, `isResilient_one_xorTwoZMod`, `not_isZModBent_xorTwoZMod`,
  `not_satisfiesPC_one_const_zero`, `not_isZModBalanced_const_zero`: separating witnesses.

## References

* Aniruddha Biswas, Palash Sarkar, *Influence of a Set of Variables on a Boolean Function*,
  arXiv:2107.08676 (2021) (source licensed under CC BY 4.0).
-/

@[expose] public section
noncomputable section

namespace BooleanFunction

open scoped BigOperators Pointwise

/-- Scoped `Fintype` instance on `κ → ZMod 2` over `[Fintype κ]` without `[DecidableEq κ]`. -/
scoped instance (priority := 900) instFintypeZModCube {κ : Type*} [Fintype κ] :
    Fintype (κ → ZMod 2) := by
  classical exact inferInstance

/-- Scoped `Fintype` instance on `{i : ι // i ∉ T}` without `[DecidableEq ι]`. -/
scoped instance (priority := 900) instFintypeSubtypeNotMem {ι : Type*} [Fintype ι]
    (T : Finset ι) : Fintype {i : ι // i ∉ T} := by
  classical exact inferInstance

private lemma add_self_eq_zero_zmod2 {G : Type*} [AddCommGroup G] [Module (ZMod 2) G]
    (x : G) : x + x = 0 := by
  simpa [add_smul] using
    (by rw [show (1 : ZMod 2) + 1 = 0 by decide, zero_smul] : ((1 : ZMod 2) + 1) • x = 0)

private lemma zmod2_add_add_cancel {G : Type*} [AddCommGroup G] [Module (ZMod 2) G]
    (a b : G) : a + (a + b) = b := by rw [← add_assoc, add_self_eq_zero_zmod2, zero_add]

private lemma zmod2_eq_zero_or_one : ∀ a : ZMod 2, a = 0 ∨ a = 1
  | ⟨0, _⟩ => Or.inl rfl
  | ⟨1, _⟩ => Or.inr rfl

private lemma sum_zmod2 (g : ZMod 2 → ℝ) : ∑ c : ZMod 2, g c = g 0 + g 1 := Fin.sum_univ_two g

private lemma zmod2Sign_eq_one_sub_two_ite (z : ZMod 2) :
    zmod2Sign z = 1 - 2 * (if z ≠ 0 then (1 : ℝ) else 0) := by
  rcases zmod2_eq_zero_or_one z with rfl | rfl <;> norm_num [zmod2Sign_zero, zmod2Sign_one]

private lemma zmod2_add_ne_zero_iff (a b : ZMod 2) : a + b ≠ 0 ↔ a ≠ b := by
  rcases zmod2_eq_zero_or_one a with rfl | rfl <;>
    rcases zmod2_eq_zero_or_one b with rfl | rfl <;> decide

private lemma sum_subtype_eq_sum_ite {α : Type*} [Fintype α] (p : α → Prop) [DecidablePred p]
    (g : α → ℝ) : (∑ x : Subtype p, g x.val) = ∑ x : α, if p x then g x else 0 := by
  rw [← Finset.sum_filter]
  exact Finset.sum_bij (fun x _ ↦ x.val)
      (fun x _ ↦ Finset.mem_filter.mpr ⟨Finset.mem_univ _, x.property⟩)
    (fun _ _ _ _ h ↦ Subtype.ext h)
    (fun y hy ↦ ⟨⟨y, (Finset.mem_filter.mp hy).2⟩, Finset.mem_univ _, rfl⟩) (fun _ _ ↦ rfl)

private lemma ite_eq_ite_of_iff {P Q : Prop} {_ : Decidable P} {_ : Decidable Q}
    (h : P ↔ Q) (a b : ℝ) : (if P then a else b) = (if Q then a else b) := by
  split_ifs <;> first | rfl | exact absurd (h.mp ‹_›) ‹_› | exact absurd (h.mpr ‹_›) ‹_›

private lemma sum_zmodCube_eq_pi {κ : Type*} [Fintype κ] [DecidableEq κ] (g : (κ → ZMod 2) → ℝ) :
    (@Finset.univ (κ → ZMod 2) instFintypeZModCube).sum g =
      (@Finset.univ (κ → ZMod 2) Pi.instFintype).sum g := by
  rw [Subsingleton.elim (instFintypeZModCube (κ := κ)) Pi.instFintype]

/-! ### Discrete Autocorrelation and Wiener–Khintchine on $\mathbb{F}_2$-Vector Spaces -/

section AutocorrelationG

variable {G : Type*} [AddCommGroup G] [Fintype G]

/-- Normalized discrete autocorrelation
$C_f(\alpha) := |G|^{-1} \sum_{x \in G} \sigma(f(x) + f(x + \alpha))$ on $G$. -/
def autoCorrG (f : G → ZMod 2) (α : G) : ℝ :=
  (Fintype.card G : ℝ)⁻¹ * ∑ x : G, zmod2Sign (f x + f (x + α))

lemma autoCorrG_def (f : G → ZMod 2) :
    autoCorrG f = fun α ↦ (Fintype.card G : ℝ)⁻¹ * ∑ x : G, zmod2Sign (f x + f (x + α)) := rfl

lemma autoCorrG_apply (f : G → ZMod 2) (α : G) :
    autoCorrG f α = (Fintype.card G : ℝ)⁻¹ * ∑ x : G, zmod2Sign (f x + f (x + α)) := rfl

/-- Discrete autocorrelation at the zero shift equals $1$. -/
@[simp, grind =]
theorem autoCorrG_zero (f : G → ZMod 2) : autoCorrG f 0 = 1 := by
  have hpos : (Fintype.card G : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr Fintype.card_pos.ne'
  have hself : ∀ a : ZMod 2, a + a = 0 := fun a ↦ by
    rcases zmod2_eq_zero_or_one a with rfl | rfl <;> decide
  simp only [autoCorrG_apply, add_zero, hself, zmod2Sign_zero, Finset.sum_const,
    Finset.card_univ, nsmul_eq_mul, mul_one]
  exact inv_mul_cancel₀ hpos

/-- Discrete autocorrelation lies in $[-1, 1]$: $|C_f(\alpha)| \le 1$. -/
theorem abs_autoCorrG_le_one (f : G → ZMod 2) (α : G) : |autoCorrG f α| ≤ 1 := by
  have hpos : (0 : ℝ) < Fintype.card G := Nat.cast_pos.mpr Fintype.card_pos
  rw [autoCorrG_apply, abs_mul, abs_of_pos (inv_pos.mpr hpos)]
  calc
    (Fintype.card G : ℝ)⁻¹ * |∑ x : G, zmod2Sign (f x + f (x + α))|
      ≤ (Fintype.card G : ℝ)⁻¹ * ∑ x : G, |zmod2Sign (f x + f (x + α))| :=
        mul_le_mul_of_nonneg_left (Finset.abs_sum_le_sum_abs _ _) (inv_pos.mpr hpos).le
    _ = 1 := by simp [abs_zmod2Sign]

/-- Upper bound $C_f(\alpha) \le 1$ on discrete autocorrelation. -/
theorem autoCorrG_le_one (f : G → ZMod 2) (α : G) : autoCorrG f α ≤ 1 :=
  (abs_le.mp (abs_autoCorrG_le_one f α)).2

/-- Lower bound $-1 \le C_f(\alpha)$ on discrete autocorrelation. -/
theorem neg_one_le_autoCorrG (f : G → ZMod 2) (α : G) : -1 ≤ autoCorrG f α :=
  (abs_le.mp (abs_autoCorrG_le_one f α)).1

/-- Adding a constant in $\mathrm{ZMod}\,2$ leaves discrete autocorrelation unchanged. -/
theorem autoCorrG_add_const (f : G → ZMod 2) (c : ZMod 2) (α : G) :
    autoCorrG (fun x ↦ f x + c) α = autoCorrG f α := by
  rw [autoCorrG_apply, autoCorrG_apply]; congr 1
  refine Finset.sum_congr rfl fun x _ ↦ ?_
  have hc : c + c = 0 := by rcases zmod2_eq_zero_or_one c with rfl | rfl <;> decide
  rw [show (f x + c) + (f (x + α) + c) = f x + f (x + α) + (c + c) by ring, hc, add_zero]

/-- Disagreement-probability formula:
$C_f(\alpha) = 1 - 2\,\Pr_{x \in G}[f(x) \ne f(x + \alpha)]$. -/
theorem autoCorrG_eq_one_sub_two_mul_prob (f : G → ZMod 2) (α : G) :
    autoCorrG f α =
      1 - 2 * ((Finset.univ.filter (fun x : G ↦ f x ≠ f (x + α))).card : ℝ) / Fintype.card G := by
  have hpos : (Fintype.card G : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr Fintype.card_pos.ne'
  rw [autoCorrG_apply]
  simp_rw [zmod2Sign_eq_one_sub_two_ite, zmod2_add_ne_zero_iff, Finset.sum_sub_distrib,
    Finset.sum_const, Finset.card_univ, nsmul_eq_mul, mul_one, ← Finset.mul_sum, Finset.sum_boole]
  field_simp [hpos]

/-- Discrete autocorrelation at $\alpha$ equals $1$ iff $f$ is invariant under translation by
$\alpha$. -/
theorem autoCorrG_eq_one_iff (f : G → ZMod 2) (α : G) :
    autoCorrG f α = 1 ↔ ∀ x : G, f x = f (x + α) := by
  have hpos : (0 : ℝ) < Fintype.card G := Nat.cast_pos.mpr Fintype.card_pos
  rw [autoCorrG_eq_one_sub_two_mul_prob]
  constructor
  · intro h x
    have hdiv : 2 * ((Finset.univ.filter (fun y : G ↦ f y ≠ f (y + α))).card : ℝ) /
        Fintype.card G = 0 := by linarith
    have hcard : (Finset.univ.filter (fun y : G ↦ f y ≠ f (y + α))).card = 0 := by
      exact_mod_cast (by linarith [(div_eq_zero_iff.mp hdiv).resolve_right hpos.ne'] :
        ((Finset.univ.filter (fun y : G ↦ f y ≠ f (y + α))).card : ℝ) = 0)
    rw [Finset.card_eq_zero, Finset.filter_eq_empty_iff] at hcard
    by_contra hne; exact hcard (Finset.mem_univ x) hne
  · intro hall
    have hcard : (Finset.univ.filter (fun x : G ↦ f x ≠ f (x + α))).card = 0 := by
      rw [Finset.card_eq_zero, Finset.filter_eq_empty_iff]; exact fun x _ hne ↦ hne (hall x)
    simp [hcard]

/-- Hamming-distance formula:
$C_f(\alpha) = 1 - \frac{2}{|G|}\,\mathrm{d}_H(f, f(\cdot + \alpha))$. -/
theorem autoCorrG_eq_one_sub_two_div_card_mul_hammingDist (f : G → ZMod 2) (α : G) :
    autoCorrG f α =
      1 - 2 / (Fintype.card G : ℝ) * (hammingDist f (fun x ↦ f (x + α)) : ℝ) := by
  rw [autoCorrG_eq_one_sub_two_mul_prob]
  have hcard : (Finset.univ.filter (fun x : G ↦ f x ≠ f (x + α))).card =
      hammingDist f (fun x ↦ f (x + α)) := rfl
  rw [hcard]; ring

section WienerKhintchineG

variable [Module (ZMod 2) G]

/-- Wiener–Khintchine Fourier identity on a finite $\mathbb{F}_2$-vector space:
$(\widehat{\sigma \circ f}(\gamma))^2 = \widehat{C_f}(\gamma)$. -/
theorem walshFourier_zmod2Sign_sq_eq_walshFourier_autoCorrG
    (f : G → ZMod 2) (γ : Module.Dual (ZMod 2) G) :
    walshFourier (fun x ↦ zmod2Sign (f x)) γ ^ 2 = walshFourier (autoCorrG f) γ := by
  rw [sq, walshFourier_apply, walshFourier_apply]; simp_rw [autoCorrG_apply]
  have hshift : ∀ x : G,
      (∑ y : G, zmod2Sign (f y) * zmod2Sign (γ y)) =
        ∑ α : G, zmod2Sign (f (x + α)) * zmod2Sign (γ (x + α)) := fun x ↦
    (Equiv.sum_comp (Equiv.addLeft x : G ≃ G)
      (fun y ↦ zmod2Sign (f y) * zmod2Sign (γ y))).symm
  calc
    ((Fintype.card G : ℝ)⁻¹ * ∑ x : G, zmod2Sign (f x) * zmod2Sign (γ x)) *
        ((Fintype.card G : ℝ)⁻¹ * ∑ y : G, zmod2Sign (f y) * zmod2Sign (γ y))
      = (Fintype.card G : ℝ)⁻¹ * (Fintype.card G : ℝ)⁻¹ * ∑ x : G, ∑ y : G,
          (zmod2Sign (f x) * zmod2Sign (γ x)) * (zmod2Sign (f y) * zmod2Sign (γ y)) := by
        rw [mul_mul_mul_comm, Finset.sum_mul]; simp_rw [Finset.mul_sum]
    _ = (Fintype.card G : ℝ)⁻¹ * (Fintype.card G : ℝ)⁻¹ *
          ∑ x : G, ∑ α : G, zmod2Sign (f x + f (x + α)) * zmod2Sign (γ α) := by
        congr 1; refine Finset.sum_congr rfl fun x _ ↦ ?_
        rw [← Finset.mul_sum, hshift x, Finset.mul_sum]
        refine Finset.sum_congr rfl fun α _ ↦ ?_
        rw [map_add, zmod2Sign_add (f x) (f (x + α)), zmod2Sign_add (γ x) (γ α)]
        have hself : zmod2Sign (γ x) * zmod2Sign (γ x) = 1 := zmod2Sign_mul_self _
        linear_combination (zmod2Sign (f x) * zmod2Sign (f (x + α)) * zmod2Sign (γ α)) * hself
    _ = (Fintype.card G : ℝ)⁻¹ *
          ∑ α : G, ((Fintype.card G : ℝ)⁻¹ * ∑ x : G, zmod2Sign (f x + f (x + α))) *
            zmod2Sign (γ α) := by
        rw [Finset.sum_comm, mul_assoc]; congr 1
        rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun α _ ↦ ?_
        rw [← Finset.sum_mul, ← mul_assoc, Finset.mul_sum]

/-- Autocorrelation inverse Wiener–Khintchine formula on a finite $\mathbb{F}_2$-vector space:
$C_f(\alpha) = \sum_{\gamma \in G^\vee}
(\widehat{\sigma \circ f}(\gamma))^2\,\sigma(\gamma(\alpha))$. -/
theorem autoCorrG_eq_sum_walshFourier_sq [Fintype (Module.Dual (ZMod 2) G)]
    (f : G → ZMod 2) (α : G) :
    autoCorrG f α =
      ∑ γ : Module.Dual (ZMod 2) G,
        walshFourier (fun x ↦ zmod2Sign (f x)) γ ^ 2 * zmod2Sign (γ α) := by
  simp_rw [walshFourier_zmod2Sign_sq_eq_walshFourier_autoCorrG]
  exact (sum_walshFourier_mul_zmod2Sign (autoCorrG f) α).symm

end WienerKhintchineG

end AutocorrelationG

/-! ### Coordinate-Space Fourier, Walsh, and Autocorrelation over $\iota \to \mathrm{ZMod}\,2$ -/

section ZModSpaceFourier

private def piDotProductDualEquiv (ι : Type*) [Fintype ι] [DecidableEq ι] :
    (ι → ZMod 2) ≃ₗ[ZMod 2] Module.Dual (ZMod 2) (ι → ZMod 2) where
  toFun r :=
    { toFun := fun x ↦ dotProduct r x, map_add' := fun x y ↦ dotProduct_add r x y
      map_smul' := fun c x ↦ by simp [dotProduct_smul] }
  map_add' r s := LinearMap.ext fun x ↦ add_dotProduct r s x
  map_smul' c r := LinearMap.ext fun x ↦ by simp [smul_dotProduct]
  invFun γ i := γ (Pi.single i 1)
  left_inv r := by ext i; simp [dotProduct_single]
  right_inv γ := LinearMap.ext fun x ↦ by
    change ∑ i : ι, γ (Pi.single i 1) * x i = γ x
    have hx : x = ∑ i : ι, x i • Pi.single i (1 : ZMod 2) := by
      ext j; simp [Finset.sum_apply, Pi.single_apply]
    conv_rhs => rw [hx, map_sum]
    exact Finset.sum_congr rfl fun i _ ↦ by rw [map_smul, smul_eq_mul, mul_comm]

private lemma card_pi_zmod2 (ι : Type*) [Fintype ι] [instF : Fintype (ι → ZMod 2)] :
    (Fintype.card (ι → ZMod 2) : ℝ) = (2 : ℝ) ^ Fintype.card ι := by
  classical
  rw [Subsingleton.elim instF Pi.instFintype, Fintype.card_fun, ZMod.card]; norm_cast

variable {ι : Type*} [Fintype ι]

/-- Normalized coordinate-space Fourier transform on $\iota \to \mathrm{ZMod}\,2$:
$\widehat{\psi}(\alpha) := 2^{-|\iota|} \sum_{x} \psi(x)\,\sigma(x \cdot \alpha)$. -/
def zmodFourier (ψ : (ι → ZMod 2) → ℝ) (α : ι → ZMod 2) : ℝ :=
  ((2 : ℝ) ^ Fintype.card ι)⁻¹ * ∑ x : ι → ZMod 2, ψ x * zmod2Sign (dotProduct x α)

lemma zmodFourier_def (ψ : (ι → ZMod 2) → ℝ) :
    zmodFourier ψ = fun α ↦
      ((2 : ℝ) ^ Fintype.card ι)⁻¹ * ∑ x : ι → ZMod 2, ψ x * zmod2Sign (dotProduct x α) := rfl

lemma zmodFourier_apply (ψ : (ι → ZMod 2) → ℝ) (α : ι → ZMod 2) :
    zmodFourier ψ α =
      ((2 : ℝ) ^ Fintype.card ι)⁻¹ * ∑ x : ι → ZMod 2, ψ x * zmod2Sign (dotProduct x α) := rfl

@[simp, grind =]
lemma zmodFourier_zero (α : ι → ZMod 2) : zmodFourier (0 : (ι → ZMod 2) → ℝ) α = 0 := by
  simp [zmodFourier_apply]

lemma zmodFourier_add (ψ₁ ψ₂ : (ι → ZMod 2) → ℝ) (α : ι → ZMod 2) :
    zmodFourier (ψ₁ + ψ₂) α = zmodFourier ψ₁ α + zmodFourier ψ₂ α := by
  simp only [zmodFourier_apply, Pi.add_apply, add_mul, Finset.sum_add_distrib, mul_add]

lemma zmodFourier_smul (c : ℝ) (ψ : (ι → ZMod 2) → ℝ) (α : ι → ZMod 2) :
    zmodFourier (c • ψ) α = c * zmodFourier ψ α := by
  simp only [zmodFourier_apply, Pi.smul_apply, smul_eq_mul, mul_assoc, ← Finset.mul_sum]; ring

/-- Normalized coordinate-space Walsh transform
$W_f(\alpha) := 2^{-|\iota|} \sum_{x} \sigma(f(x)) \sigma(x \cdot \alpha)$. -/
def zmodWalshTransform (f : (ι → ZMod 2) → ZMod 2) (α : ι → ZMod 2) : ℝ :=
  zmodFourier (fun x ↦ zmod2Sign (f x)) α

lemma zmodWalshTransform_def (f : (ι → ZMod 2) → ZMod 2) :
    zmodWalshTransform f = fun α ↦ zmodFourier (fun x ↦ zmod2Sign (f x)) α := rfl

lemma zmodWalshTransform_apply (f : (ι → ZMod 2) → ZMod 2) (α : ι → ZMod 2) :
    zmodWalshTransform f α = zmodFourier (fun x ↦ zmod2Sign (f x)) α := rfl

/-- Normalized coordinate-space autocorrelation
$C_f(\alpha) := 2^{-|\iota|} \sum_{x} \sigma(f(x) + f(x + \alpha))$ on
$\iota \to \mathrm{ZMod}\,2$. -/
def zmodAutoCorr (f : (ι → ZMod 2) → ZMod 2) (α : ι → ZMod 2) : ℝ :=
  autoCorrG f α

lemma zmodAutoCorr_def (f : (ι → ZMod 2) → ZMod 2) : zmodAutoCorr f = autoCorrG f := rfl

lemma zmodAutoCorr_apply (f : (ι → ZMod 2) → ZMod 2) (α : ι → ZMod 2) :
    zmodAutoCorr f α = autoCorrG f α := rfl

/-- Coordinate-space autocorrelation at the zero shift equals $1$. -/
@[simp, grind =]
theorem zmodAutoCorr_zero (f : (ι → ZMod 2) → ZMod 2) : zmodAutoCorr f 0 = 1 :=
  autoCorrG_zero f

/-- Coordinate-space autocorrelation lies in $[-1, 1]$. -/
theorem abs_zmodAutoCorr_le_one (f : (ι → ZMod 2) → ZMod 2) (α : ι → ZMod 2) :
    |zmodAutoCorr f α| ≤ 1 :=
  abs_autoCorrG_le_one f α

/-- Coordinate-space autocorrelation at $\alpha$ equals $1$ iff $f$ is invariant under shift
by $\alpha$. -/
theorem zmodAutoCorr_eq_one_iff (f : (ι → ZMod 2) → ZMod 2) (α : ι → ZMod 2) :
    zmodAutoCorr f α = 1 ↔ ∀ x : ι → ZMod 2, f x = f (x + α) :=
  autoCorrG_eq_one_iff f α

private lemma zmodFourier_eq_walshFourier [DecidableEq ι] (ψ : (ι → ZMod 2) → ℝ)
    (α : ι → ZMod 2) :
    zmodFourier ψ α = walshFourier ψ (piDotProductDualEquiv ι α) := by
  rw [zmodFourier_apply, walshFourier_apply, card_pi_zmod2]
  congr 1; refine Finset.sum_congr (by ext x; simp) fun x _ ↦ ?_
  change ψ x * zmod2Sign (dotProduct x α) = ψ x * zmod2Sign (dotProduct α x)
  rw [dotProduct_comm]

/-- Bridge on $\mathrm{Fin}\,n \to \mathrm{ZMod}\,2$ identifying
`BooleanFunction.zmodWalshTransform` with `BooleanFunction.walshFourier`. -/
theorem zmodWalshTransform_fin_eq {n : ℕ} (f : (Fin n → ZMod 2) → ZMod 2)
    (α : Fin n → ZMod 2) :
    zmodWalshTransform f α =
      walshFourier (fun x ↦ zmod2Sign (f x)) (dotProductDualEquiv n α) := by
  rw [zmodWalshTransform_apply, zmodFourier_apply, walshFourier_apply, card_pi_zmod2,
    Fintype.card_fin]
  congr 1; refine Finset.sum_congr (by ext x; simp) fun x _ ↦ ?_
  rw [dotProductDualEquiv_apply, dotProduct_comm]

/-- Coordinate-space Fourier inversion:
$\sum_{\alpha} \widehat{\psi}(\alpha)\,\sigma(x \cdot \alpha) = \psi(x)$. -/
theorem zmodFourier_inversion (ψ : (ι → ZMod 2) → ℝ) (x : ι → ZMod 2) :
    ∑ α : ι → ZMod 2, zmodFourier ψ α * zmod2Sign (dotProduct x α) = ψ x := by
  classical
  let e := piDotProductDualEquiv ι
  have instDual : Fintype (Module.Dual (ZMod 2) (ι → ZMod 2)) :=
    Fintype.ofEquiv (ι → ZMod 2) e.toEquiv
  have hsum :
      (∑ α : ι → ZMod 2, zmodFourier ψ α * zmod2Sign (dotProduct x α)) =
        ∑ γ : Module.Dual (ZMod 2) (ι → ZMod 2), walshFourier ψ γ * zmod2Sign (γ x) := by
    rw [sum_zmodCube_eq_pi]
    refine Fintype.sum_equiv e.toEquiv _ _ fun α ↦ ?_
    rw [zmodFourier_eq_walshFourier]
    change walshFourier ψ (e α) * zmod2Sign (dotProduct x α) =
      walshFourier ψ (e α) * zmod2Sign (dotProduct α x)
    rw [dotProduct_comm]
  rw [hsum]
  exact @sum_walshFourier_mul_zmod2Sign (ι → ZMod 2) _ _ instFintypeZModCube instDual ψ x

/-- Coordinate-space Plancherel identity:
$\sum_{\alpha} \widehat{\psi_1}(\alpha)\,\widehat{\psi_2}(\alpha)
  = 2^{-|\iota|} \sum_x \psi_1(x)\,\psi_2(x)$. -/
theorem sum_zmodFourier_mul (ψ₁ ψ₂ : (ι → ZMod 2) → ℝ) :
    ∑ α : ι → ZMod 2, zmodFourier ψ₁ α * zmodFourier ψ₂ α =
      ((2 : ℝ) ^ Fintype.card ι)⁻¹ * ∑ x : ι → ZMod 2, ψ₁ x * ψ₂ x := by
  classical
  let e := piDotProductDualEquiv ι
  have instDual : Fintype (Module.Dual (ZMod 2) (ι → ZMod 2)) :=
    Fintype.ofEquiv (ι → ZMod 2) e.toEquiv
  have hsum :
      (∑ α : ι → ZMod 2, zmodFourier ψ₁ α * zmodFourier ψ₂ α) =
        ∑ γ : Module.Dual (ZMod 2) (ι → ZMod 2), walshFourier ψ₁ γ * walshFourier ψ₂ γ := by
    rw [sum_zmodCube_eq_pi]
    refine Fintype.sum_equiv e.toEquiv _ _ fun α ↦ ?_
    rw [zmodFourier_eq_walshFourier, zmodFourier_eq_walshFourier]; rfl
  rw [hsum, @sum_walshFourier_mul_walshFourier (ι → ZMod 2) _ _ instFintypeZModCube instDual ψ₁ ψ₂,
    card_pi_zmod2]

/-- Parseval identity for the normalized coordinate-space Walsh transform:
$\sum_{\alpha \in (\mathrm{ZMod}\,2)^\iota} W_f(\alpha)^2 = 1$. -/
theorem sum_zmodWalshTransform_sq (f : (ι → ZMod 2) → ZMod 2) :
    ∑ α : ι → ZMod 2, zmodWalshTransform f α ^ 2 = 1 := by
  simp_rw [zmodWalshTransform_apply, sq]; rw [sum_zmodFourier_mul]
  simp_rw [zmod2Sign_mul_self, Finset.sum_const, Finset.card_univ, nsmul_eq_mul, mul_one,
    card_pi_zmod2]
  exact inv_mul_cancel₀ (by positivity)

/-- The normalized coordinate-space Walsh transform satisfies $|W_f(\alpha)| \le 1$. -/
theorem abs_zmodWalshTransform_le_one (f : (ι → ZMod 2) → ZMod 2) (α : ι → ZMod 2) :
    |zmodWalshTransform f α| ≤ 1 := by
  have hpos : (0 : ℝ) < (2 : ℝ) ^ Fintype.card ι := by positivity
  rw [zmodWalshTransform_apply, zmodFourier_apply, abs_mul, abs_of_pos (inv_pos.mpr hpos)]
  calc
    ((2 : ℝ) ^ Fintype.card ι)⁻¹ *
        |∑ x : ι → ZMod 2, zmod2Sign (f x) * zmod2Sign (dotProduct x α)|
      ≤ ((2 : ℝ) ^ Fintype.card ι)⁻¹ *
          ∑ x : ι → ZMod 2, |zmod2Sign (f x) * zmod2Sign (dotProduct x α)| :=
        mul_le_mul_of_nonneg_left (Finset.abs_sum_le_sum_abs _ _) (inv_pos.mpr hpos).le
    _ = ((2 : ℝ) ^ Fintype.card ι)⁻¹ * (2 : ℝ) ^ Fintype.card ι := by
        simp only [abs_mul, abs_zmod2Sign, mul_one, Finset.sum_const, Finset.card_univ,
          nsmul_eq_mul, card_pi_zmod2]
    _ = 1 := inv_mul_cancel₀ hpos.ne'

/-- Hamming-weight formula for the normalized coordinate-space Walsh transform:
$W_f(\alpha) = 1 - \frac{2}{2^{|\iota|}}\,\mathrm{wt}_H(x \mapsto f(x) + \alpha \cdot x)$. -/
theorem zmodWalshTransform_eq_one_sub_two_div_two_pow_mul_hammingNorm
    (f : (ι → ZMod 2) → ZMod 2) (α : ι → ZMod 2) :
    zmodWalshTransform f α =
      1 - 2 / (2 : ℝ) ^ Fintype.card ι *
        (hammingNorm (fun x : ι → ZMod 2 ↦ f x + dotProduct α x) : ℝ) := by
  have hpos : (2 : ℝ) ^ Fintype.card ι ≠ 0 := by positivity
  have hpt : ∀ x : ι → ZMod 2,
      zmod2Sign (f x) * zmod2Sign (dotProduct x α) =
        1 - 2 * (if f x + dotProduct α x ≠ 0 then (1 : ℝ) else 0) := fun x ↦ by
    rw [dotProduct_comm x α, ← zmod2Sign_add, zmod2Sign_eq_one_sub_two_ite]
  rw [zmodWalshTransform_apply, zmodFourier_apply]
  simp_rw [hpt, Finset.sum_sub_distrib, Finset.sum_const, Finset.card_univ, nsmul_eq_mul,
    mul_one, ← Finset.mul_sum, Finset.sum_boole, card_pi_zmod2]
  have hnorm : (Finset.univ.filter (fun x : ι → ZMod 2 ↦ f x + dotProduct α x ≠ 0)).card =
      hammingNorm (fun x : ι → ZMod 2 ↦ f x + dotProduct α x) := rfl
  rw [hnorm]; field_simp [hpos]

/-- Zero-frequency Walsh transform expressed via the support fraction:
$W_f(0) = 1 - 2\,\Pr_x[f(x) = 1]$. -/
theorem zmodWalshTransform_zero_eq_one_sub_two_mul_prob (f : (ι → ZMod 2) → ZMod 2) :
    zmodWalshTransform f 0 =
      1 - 2 * ((Finset.univ.filter (fun x : ι → ZMod 2 ↦ f x = 1)).card : ℝ) /
        (2 : ℝ) ^ Fintype.card ι := by
  rw [zmodWalshTransform_eq_one_sub_two_div_two_pow_mul_hammingNorm]
  have hnorm : hammingNorm (fun x : ι → ZMod 2 ↦ f x + dotProduct 0 x) =
      (Finset.univ.filter (fun x : ι → ZMod 2 ↦ f x = 1)).card := by
    have hneq : ∀ z : ZMod 2, (z ≠ 0) ↔ (z = 1) := by decide
    simp_rw [zero_dotProduct, add_zero]
    change (Finset.univ.filter (fun x : ι → ZMod 2 ↦ f x ≠ 0)).card = _
    congr 1; ext x; simp [hneq]
  rw [hnorm]; ring

private lemma zmodWalshTransform_eq_one_iff (f : (ι → ZMod 2) → ZMod 2) (α : ι → ZMod 2) :
    zmodWalshTransform f α = 1 ↔ ∀ x : ι → ZMod 2, f x = dotProduct α x := by
  rw [zmodWalshTransform_eq_one_sub_two_div_two_pow_mul_hammingNorm]
  constructor
  · intro h x
    have hmul : 2 / (2 : ℝ) ^ Fintype.card ι *
        (hammingNorm (fun y : ι → ZMod 2 ↦ f y + dotProduct α y) : ℝ) = 0 := by linarith
    have hnat : hammingNorm (fun y : ι → ZMod 2 ↦ f y + dotProduct α y) = 0 := by
      exact_mod_cast (mul_eq_zero.mp hmul).resolve_left (by positivity)
    have hx := funext_iff.mp (hammingNorm_eq_zero.mp hnat) x
    simp only [Pi.zero_apply] at hx
    calc f x = (f x + dotProduct α x) + dotProduct α x := by
          rw [add_assoc, add_self_eq_zero_zmod2, add_zero]
      _ = dotProduct α x := by rw [hx, zero_add]
  · intro hall
    have hnat : hammingNorm (fun x : ι → ZMod 2 ↦ f x + dotProduct α x) = 0 :=
      hammingNorm_eq_zero.mpr (funext fun x ↦ by simp [hall x, add_self_eq_zero_zmod2])
    simp [hnat]

private lemma zmodWalshTransform_eq_neg_one_iff (f : (ι → ZMod 2) → ZMod 2) (α : ι → ZMod 2) :
    zmodWalshTransform f α = -1 ↔ ∀ x : ι → ZMod 2, f x = dotProduct α x + 1 := by
  have hneg : zmodWalshTransform (fun x ↦ f x + 1) α = -zmodWalshTransform f α := by
    simp_rw [zmodWalshTransform_apply, zmodFourier_apply, zmod2Sign_add, zmod2Sign_one,
      mul_neg_one, neg_mul, Finset.sum_neg_distrib, mul_neg]
  rw [show (zmodWalshTransform f α = -1) ↔ zmodWalshTransform (fun x ↦ f x + 1) α = 1 by
    rw [hneg]; constructor <;> intro h <;> linarith, zmodWalshTransform_eq_one_iff]
  refine forall_congr' fun x ↦ ?_
  rcases zmod2_eq_zero_or_one (f x) with ha | ha <;>
    rcases zmod2_eq_zero_or_one (dotProduct α x) with hb | hb <;>
    simp [ha, hb, show (1 : ZMod 2) + 1 = 0 by decide]

/-- Squared Walsh transform equals $1$ at $\alpha$ iff $f$ is affine of slope $\alpha$. -/
theorem zmodWalshTransform_sq_eq_one_iff (f : (ι → ZMod 2) → ZMod 2) (α : ι → ZMod 2) :
    zmodWalshTransform f α ^ 2 = 1 ↔
      ∃ c : ZMod 2, ∀ x : ι → ZMod 2, f x = dotProduct α x + c := by
  rw [sq_eq_one_iff, zmodWalshTransform_eq_one_iff, zmodWalshTransform_eq_neg_one_iff]
  constructor
  · rintro (h0 | h1)
    · exact ⟨0, fun x ↦ by simp [h0 x]⟩
    · exact ⟨1, h1⟩
  · rintro ⟨c, hc⟩
    rcases zmod2_eq_zero_or_one c with rfl | rfl
    · exact Or.inl fun x ↦ by simpa using hc x
    · exact Or.inr hc

/-- Absolute Walsh transform equals $1$ at $\alpha$ iff $f$ is affine of slope $\alpha$. -/
theorem abs_zmodWalshTransform_eq_one_iff (f : (ι → ZMod 2) → ZMod 2) (α : ι → ZMod 2) :
    |zmodWalshTransform f α| = 1 ↔
      ∃ c : ZMod 2, ∀ x : ι → ZMod 2, f x = dotProduct α x + c := by
  rw [abs_eq zero_le_one, ← sq_eq_one_iff, zmodWalshTransform_sq_eq_one_iff]

/-- Zero-frequency squared Walsh transform equals $1$ iff $f$ is constant. -/
theorem zmodWalshTransform_zero_sq_eq_one_iff (f : (ι → ZMod 2) → ZMod 2) :
    zmodWalshTransform f 0 ^ 2 = 1 ↔ ∃ c : ZMod 2, ∀ x : ι → ZMod 2, f x = c := by
  simpa using zmodWalshTransform_sq_eq_one_iff f 0

/-- Coordinate-space Wiener–Khintchine theorem: $W_f(\alpha)^2 = \widehat{C_f}(\alpha)$. -/
theorem wienerKhintchine_zmodWalshTransform (f : (ι → ZMod 2) → ZMod 2) (α : ι → ZMod 2) :
    zmodWalshTransform f α ^ 2 = zmodFourier (zmodAutoCorr f) α := by
  classical
  let e := piDotProductDualEquiv ι
  rw [zmodWalshTransform_apply, zmodFourier_eq_walshFourier, zmodFourier_eq_walshFourier,
    zmodAutoCorr_def]
  exact @walshFourier_zmod2Sign_sq_eq_walshFourier_autoCorrG (ι → ZMod 2) _ instFintypeZModCube
    _ f (e α)

/-- Coordinate-space inverse Wiener–Khintchine formula:
$C_f(x) = \sum_{\alpha \in (\mathrm{ZMod}\,2)^\iota} W_f(\alpha)^2\,\sigma(\alpha \cdot x)$. -/
theorem zmodAutoCorr_eq_sum_zmodWalshTransform_sq (f : (ι → ZMod 2) → ZMod 2)
    (x : ι → ZMod 2) :
    zmodAutoCorr f x =
      ∑ α : ι → ZMod 2, zmodWalshTransform f α ^ 2 * zmod2Sign (dotProduct α x) := by
  simp_rw [wienerKhintchine_zmodWalshTransform, dotProduct_comm _ x]
  exact (zmodFourier_inversion (zmodAutoCorr f) x).symm

end ZModSpaceFourier

/-! ### Poisson Summation Formulas and Coordinate Restrictions -/

section RestrictDef

variable {ι : Type*}

/-- Coordinate restriction of $f : (\iota \to \mathrm{ZMod}\,2) \to \mathrm{ZMod}\,2$ to $T$,
fixing the remaining coordinates $\iota \setminus T$ to $\alpha$. -/
def restrictZMod (f : (ι → ZMod 2) → ZMod 2) (T : Finset ι)
    (α : {i : ι // i ∉ T} → ZMod 2) (x : {i : ι // i ∈ T} → ZMod 2) : ZMod 2 := by
  classical exact f (fun i ↦ if hi : i ∈ T then x ⟨i, hi⟩ else α ⟨i, hi⟩)

lemma restrictZMod_def (f : (ι → ZMod 2) → ZMod 2) (T : Finset ι)
    (α : {i : ι // i ∉ T} → ZMod 2) (x : {i : ι // i ∈ T} → ZMod 2) :
    restrictZMod f T α x =
      by classical exact f (fun i ↦ if hi : i ∈ T then x ⟨i, hi⟩ else α ⟨i, hi⟩) := rfl

lemma restrictZMod_apply [DecidableEq ι] (f : (ι → ZMod 2) → ZMod 2) (T : Finset ι)
    (α : {i : ι // i ∉ T} → ZMod 2) (x : {i : ι // i ∈ T} → ZMod 2) :
    restrictZMod f T α x = f (fun i ↦ if hi : i ∈ T then x ⟨i, hi⟩ else α ⟨i, hi⟩) := by
  rw [restrictZMod_def]; congr 1; ext i; split_ifs <;> rfl

/-- Evaluation of `BooleanFunction.restrictZMod` against any global vector agreeing with $x$ on
$T$ and with $\alpha$ outside $T$. -/
lemma restrictZMod_eq_of_eq (f : (ι → ZMod 2) → ZMod 2) (T : Finset ι)
    (α : {i : ι // i ∉ T} → ZMod 2) (x : {i : ι // i ∈ T} → ZMod 2) {y : ι → ZMod 2}
    (hT : ∀ i (hi : i ∈ T), y i = x ⟨i, hi⟩) (hTc : ∀ i (hi : i ∉ T), y i = α ⟨i, hi⟩) :
    restrictZMod f T α x = f y := by
  classical
  rw [restrictZMod_apply]; congr 1; ext i; by_cases hi : i ∈ T <;> simp [hi, hT, hTc]

private def splitCoordsEquiv (T : Finset ι) [DecidableEq ι] :
    (({i : ι // i ∈ T} → ZMod 2) × ({i : ι // i ∉ T} → ZMod 2)) ≃ (ι → ZMod 2) where
  toFun p i := if hi : i ∈ T then p.1 ⟨i, hi⟩ else p.2 ⟨i, hi⟩
  invFun z := (fun i ↦ z i.val, fun j ↦ z j.val)
  left_inv := fun ⟨x, α⟩ ↦ by ext i <;> simp [i.property]
  right_inv z := by ext i; dsimp only; split_ifs <;> rfl

private lemma splitCoordsEquiv_add (T : Finset ι) [DecidableEq ι]
    (x δ : {i : ι // i ∈ T} → ZMod 2) (α : {i : ι // i ∉ T} → ZMod 2) :
    splitCoordsEquiv T (x + δ, α) = splitCoordsEquiv T (x, α) + splitCoordsEquiv T (δ, 0) := by
  ext i; simp only [splitCoordsEquiv, Equiv.coe_fn_mk, Pi.add_apply, Pi.zero_apply]
  split_ifs <;> simp

end RestrictDef

section PoissonSummationAndRestriction

variable {ι : Type*} [Fintype ι]

/-- First-order $\mathbb{F}_2$-subspace Poisson summation formula:
$$\sum_{w \in a + E} \sigma(b \cdot w)\,\widehat{\psi}(w)
  = \frac{|E|}{2^{|\iota|}}\,\sigma(a \cdot b)
    \sum_{u \in b + E^\perp} \sigma(a \cdot u)\,\psi(u).$$ -/
theorem poissonSummation_f2 (ψ : (ι → ZMod 2) → ℝ)
    (E : Submodule (ZMod 2) (ι → ZMod 2)) (a b : ι → ZMod 2) :
    ∑ w : ι → ZMod 2,
        (a +ᵥ (E : Set (ι → ZMod 2))).indicator
          (fun w ↦ zmod2Sign (dotProduct b w) * zmodFourier ψ w) w =
      ((Nat.card E : ℝ) / (2 : ℝ) ^ Fintype.card ι) * zmod2Sign (dotProduct a b) *
        ∑ u : ι → ZMod 2,
          (b +ᵥ ((Submodule.euclideanDual E : Submodule (ZMod 2) (ι → ZMod 2)) :
            Set (ι → ZMod 2))).indicator (fun u ↦ zmod2Sign (dotProduct a u) * ψ u) u := by
  classical
  let Eperp : Set (ι → ZMod 2) := (Submodule.euclideanDual E : Submodule (ZMod 2) (ι → ZMod 2))
  have hcoset_mem : ∀ (S : Set (ι → ZMod 2)) (c y : ι → ZMod 2), c + y ∈ c +ᵥ S ↔ y ∈ S :=
    fun S c y ↦ by
      simp only [Set.mem_vadd_set, vadd_eq_add]
      exact ⟨fun ⟨z, _, hzy⟩ ↦ by rwa [← add_left_cancel hzy], fun hy ↦ ⟨y, hy, rfl⟩⟩
  have hcoset_shift : ∀ (S : Set (ι → ZMod 2)) (c y : ι → ZMod 2), y ∈ c +ᵥ S ↔ c + y ∈ S :=
    fun S c y ↦ by rw [← hcoset_mem S c (c + y), zmod2_add_add_cancel]
  have hLHS_shift :
      (∑ w : ι → ZMod 2,
          (a +ᵥ (E : Set (ι → ZMod 2))).indicator
            (fun w ↦ zmod2Sign (dotProduct b w) * zmodFourier ψ w) w) =
        ∑ e : E, zmod2Sign (dotProduct b (a + e)) * zmodFourier ψ (a + e) := by
    rw [sum_zmodCube_eq_pi, ← Equiv.sum_comp (Equiv.addLeft a)]
    have hind : ∀ y : ι → ZMod 2,
        (a +ᵥ (E : Set (ι → ZMod 2))).indicator
          (fun w ↦ zmod2Sign (dotProduct b w) * zmodFourier ψ w) (a + y) =
          if y ∈ E then zmod2Sign (dotProduct b (a + y)) * zmodFourier ψ (a + y) else 0 :=
      fun y ↦ by rw [Set.indicator_apply, hcoset_mem, SetLike.mem_coe]
    simp_rw [Equiv.coe_addLeft, hind]
    exact (sum_subtype_eq_sum_ite (· ∈ E)
      (fun y ↦ zmod2Sign (dotProduct b (a + y)) * zmodFourier ψ (a + y))).symm
  have hchar_sum : ∀ u : ι → ZMod 2,
      (∑ e : E, zmod2Sign (dotProduct (b + u) e)) =
        if u ∈ b +ᵥ Eperp then (Nat.card E : ℝ) else 0 := fun u ↦ by
    let φ : Module.Dual (ZMod 2) E :=
      { toFun := fun e ↦ dotProduct (b + u) e.val
        map_add' := fun e₁ e₂ ↦ dotProduct_add (b + u) e₁.val e₂.val
        map_smul' := fun c e ↦ by simp [dotProduct_smul] }
    by_cases hu : u ∈ b +ᵥ Eperp
    · simp only [hu, ↓reduceIte]
      have h0 : ∀ e : E, dotProduct (b + u) e.val = 0 := fun e ↦ by
        rw [dotProduct_comm]
        exact Submodule.mem_euclideanDual.mp ((hcoset_shift Eperp b u).mp hu) e.val e.property
      simp_rw [h0, zmod2Sign_zero, Finset.sum_const, Finset.card_univ, nsmul_eq_mul, mul_one,
        Nat.card_eq_fintype_card]
    · simp only [hu, ↓reduceIte]
      have hφ : φ ≠ 0 := by
        intro hzero
        apply hu ((hcoset_shift Eperp b u).mpr (Submodule.mem_euclideanDual.mpr fun e he ↦ ?_))
        rw [dotProduct_comm]; exact LinearMap.congr_fun hzero ⟨e, he⟩
      exact sum_zmod2Sign_eq_zero_of_ne hφ
  simp_rw [sum_zmodCube_eq_pi]
  calc
    ∑ w : ι → ZMod 2,
        (a +ᵥ (E : Set (ι → ZMod 2))).indicator
          (fun w ↦ zmod2Sign (dotProduct b w) * zmodFourier ψ w) w
      = ∑ e : E, zmod2Sign (dotProduct b (a + e)) * zmodFourier ψ (a + e) := by
          simpa [← sum_zmodCube_eq_pi] using hLHS_shift
    _ = ((2 : ℝ) ^ Fintype.card ι)⁻¹ *
          ∑ u : ι → ZMod 2, ψ u *
            ∑ e : E, zmod2Sign (dotProduct b (a + e)) * zmod2Sign (dotProduct u (a + e)) := by
        simp_rw [zmodFourier_apply, sum_zmodCube_eq_pi, ← mul_assoc,
          mul_comm _ ((2 : ℝ) ^ Fintype.card ι)⁻¹, mul_assoc, ← Finset.mul_sum]
        congr 1; simp_rw [Finset.mul_sum]; rw [Finset.sum_comm]
        exact Finset.sum_congr rfl fun u _ ↦ Finset.sum_congr rfl fun e _ ↦ by ring
    _ = ((2 : ℝ) ^ Fintype.card ι)⁻¹ * zmod2Sign (dotProduct a b) *
          ∑ u : ι → ZMod 2, (zmod2Sign (dotProduct a u) * ψ u) *
            ∑ e : E, zmod2Sign (dotProduct (b + u) e) := by
        rw [mul_assoc ((2 : ℝ) ^ Fintype.card ι)⁻¹]; congr 1
        rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun u _ ↦ ?_
        rw [Finset.mul_sum]; simp_rw [Finset.mul_sum]
        refine Finset.sum_congr rfl fun e _ ↦ ?_
        have hdot : dotProduct b (a + e.val) + dotProduct u (a + e.val) =
            dotProduct a b + (dotProduct a u + dotProduct (b + u) e.val) := by
          rw [dotProduct_add, dotProduct_add, add_dotProduct, dotProduct_comm b a,
            dotProduct_comm u a]; ring
        rw [← zmod2Sign_add, hdot, zmod2Sign_add, zmod2Sign_add]; ring
    _ = ((Nat.card E : ℝ) / (2 : ℝ) ^ Fintype.card ι) * zmod2Sign (dotProduct a b) *
          ∑ u : ι → ZMod 2,
            (b +ᵥ Eperp).indicator (fun u ↦ zmod2Sign (dotProduct a u) * ψ u) u := by
        simp_rw [hchar_sum]
        rw [div_eq_mul_inv, mul_comm (Nat.card E : ℝ), mul_assoc ((2 : ℝ) ^ Fintype.card ι)⁻¹,
          mul_assoc _ (zmod2Sign (dotProduct a b)), mul_assoc ((2 : ℝ) ^ Fintype.card ι)⁻¹]
        congr 1; rw [Finset.mul_sum]; conv_rhs => rw [Finset.mul_sum, Finset.mul_sum]
        refine Finset.sum_congr rfl fun u _ ↦ ?_; rw [Set.indicator_apply]; split_ifs <;> ring

/-- Subspace Parseval–autocorrelation identity:
$\sum_{w \in E} W_f(w)^2 = \frac{|E|}{2^{|\iota|}} \sum_{u \in E^\perp} C_f(u)$. -/
theorem sum_zmodWalshTransform_sq_submodule (f : (ι → ZMod 2) → ZMod 2)
    (E : Submodule (ZMod 2) (ι → ZMod 2)) :
    ∑ w : ι → ZMod 2,
        (E : Set (ι → ZMod 2)).indicator (fun w ↦ zmodWalshTransform f w ^ 2) w =
      ((Nat.card E : ℝ) / (2 : ℝ) ^ Fintype.card ι) *
        ∑ u : ι → ZMod 2,
          ((Submodule.euclideanDual E : Submodule (ZMod 2) (ι → ZMod 2)) :
            Set (ι → ZMod 2)).indicator (zmodAutoCorr f) u := by
  simpa [wienerKhintchine_zmodWalshTransform] using poissonSummation_f2 (zmodAutoCorr f) E 0 0

private def zeroOnSubmodule (T : Finset ι) : Submodule (ZMod 2) (ι → ZMod 2) where
  carrier := {w | ∀ i ∈ T, w i = 0}
  zero_mem' := fun _ _ ↦ rfl
  add_mem' := fun hu hv i hi ↦ by simp [hu i hi, hv i hi]
  smul_mem' := fun _ _ hx i hi ↦ by simp [hx i hi]

private def zeroOnComplSubmodule (T : Finset ι) : Submodule (ZMod 2) (ι → ZMod 2) where
  carrier := {u | ∀ i ∉ T, u i = 0}
  zero_mem' := fun _ _ ↦ rfl
  add_mem' := fun hu hv i hi ↦ by simp [hu i hi, hv i hi]
  smul_mem' := fun _ _ hx i hi ↦ by simp [hx i hi]

private lemma euclideanDual_zeroOnSubmodule (T : Finset ι) :
    Submodule.euclideanDual (zeroOnSubmodule T) = zeroOnComplSubmodule T := by
  classical
  ext u; rw [Submodule.mem_euclideanDual]
  change (∀ w : ι → ZMod 2, (∀ i ∈ T, w i = 0) → dotProduct w u = 0) ↔ ∀ i ∉ T, u i = 0
  constructor
  · intro h i hi
    have hw : ∀ j ∈ T, (Pi.single i (1 : ZMod 2) : ι → ZMod 2) j = 0 := fun j hj ↦ by
      simp [show j ≠ i from fun heq ↦ hi (heq ▸ hj)]
    simpa [dotProduct_single] using h (Pi.single i 1) hw
  · intro hu w hw
    rw [dotProduct]; exact Finset.sum_eq_zero fun i _ ↦ by by_cases hi : i ∈ T <;> simp [hi, hw, hu]

private def zeroOnSubmoduleEquiv (T : Finset ι) [DecidableEq ι] :
    zeroOnSubmodule T ≃ ({i : ι // i ∉ T} → ZMod 2) where
  toFun w j := w.val j.val
  invFun α := ⟨splitCoordsEquiv T (0, α), fun i hi ↦ by simp [splitCoordsEquiv, hi]⟩
  left_inv w := Subtype.ext (by
    ext i; dsimp [splitCoordsEquiv]; split_ifs with hi <;> [exact (w.property i hi).symm; rfl])
  right_inv α := by ext j; simp [splitCoordsEquiv, j.property]

private def zeroOnComplEquiv (T : Finset ι) [DecidableEq ι] :
    ({i : ι // i ∈ T} → ZMod 2) ≃ zeroOnComplSubmodule T where
  toFun δ := ⟨splitCoordsEquiv T (δ, 0), fun i hi ↦ by simp [splitCoordsEquiv, hi]⟩
  invFun u i := u.val i.val
  left_inv δ := by ext i; simp [splitCoordsEquiv, i.property]
  right_inv u := Subtype.ext (by
    ext i; dsimp [splitCoordsEquiv]; split_ifs with hi <;> [rfl; exact (u.property i hi).symm])

private lemma natCard_zeroOnSubmodule (T : Finset ι) :
    Nat.card (zeroOnSubmodule T) = 2 ^ (Fintype.card ι - T.card) := by
  classical
  rw [Nat.card_congr (zeroOnSubmoduleEquiv T), @Nat.card_eq_fintype_card _ Pi.instFintype,
    Fintype.card_fun, ZMod.card, Fintype.card_subtype_compl, Fintype.card_coe]

/-- Dual autocorrelation restriction identity for a coordinate subset $T \subseteq \iota$:
$$2^{-|T|} \sum_{\alpha : \forall i \notin T,\, \alpha_i = 0} C_f(\alpha)
  = 2^{-(|\iota| - |T|)} \sum_{\beta : (\iota \setminus T) \to \mathrm{ZMod}\,2}
    W_{f|_{T, \beta}}(0)^2.$$ -/
theorem sum_zmodAutoCorr_restrict_eq (f : (ι → ZMod 2) → ZMod 2) (T : Finset ι) :
    ((2 : ℝ) ^ T.card)⁻¹ *
        ∑ α : ι → ZMod 2,
          (by classical exact if ∀ i ∉ T, α i = 0 then zmodAutoCorr f α else 0) =
      ((2 : ℝ) ^ (Fintype.card ι - T.card))⁻¹ *
        ∑ β : {i : ι // i ∉ T} → ZMod 2, zmodWalshTransform (restrictZMod f T β) 0 ^ 2 := by
  classical
  simp_rw [sum_zmodCube_eq_pi]
  have hTcard : Fintype.card {i : ι // i ∈ T} = T.card := Fintype.card_coe T
  have hrestrict_zero : ∀ (β : {i : ι // i ∉ T} → ZMod 2),
      zmodWalshTransform (restrictZMod f T β) 0 ^ 2 =
        (((2 : ℝ) ^ T.card)⁻¹) ^ 2 *
          ∑ x : {i : ι // i ∈ T} → ZMod 2, ∑ δ : {i : ι // i ∈ T} → ZMod 2,
            zmod2Sign (f (splitCoordsEquiv T (x, β)) +
              f (splitCoordsEquiv T (x, β) + splitCoordsEquiv T (δ, 0))) := fun β ↦ by
    rw [zmodWalshTransform_apply, zmodFourier_apply, hTcard, sum_zmodCube_eq_pi, sq,
      mul_mul_mul_comm, ← sq]
    congr 1
    have hterm : ∀ x : {i : ι // i ∈ T} → ZMod 2,
        zmod2Sign (restrictZMod f T β x) * zmod2Sign (dotProduct x 0) =
          zmod2Sign (f (splitCoordsEquiv T (x, β))) := fun x ↦ by
      simp [dotProduct, restrictZMod_apply, splitCoordsEquiv]
    simp_rw [hterm]; rw [Finset.sum_mul]; refine Finset.sum_congr rfl fun x _ ↦ ?_
    rw [Finset.mul_sum, ← Equiv.sum_comp (Equiv.addLeft x)]
    refine Finset.sum_congr rfl fun δ _ ↦ ?_
    rw [Equiv.coe_addLeft, ← zmod2Sign_add, splitCoordsEquiv_add]
  have hLHS_sum :
      (∑ α : ι → ZMod 2,
          (by classical exact if ∀ i ∉ T, α i = 0 then zmodAutoCorr f α else 0)) =
        ∑ δ : {i : ι // i ∈ T} → ZMod 2, zmodAutoCorr f (splitCoordsEquiv T (δ, 0)) := by
    have hfilt :
        (∑ α : ι → ZMod 2,
            (by classical exact if ∀ i ∉ T, α i = 0 then zmodAutoCorr f α else 0)) =
          ∑ α : zeroOnComplSubmodule T, zmodAutoCorr f α.val := by
      rw [sum_subtype_eq_sum_ite (· ∈ zeroOnComplSubmodule T) (zmodAutoCorr f)]
      exact Finset.sum_congr rfl fun α _ ↦ ite_eq_ite_of_iff Iff.rfl _ _
    rw [hfilt, ← Equiv.sum_comp (zeroOnComplEquiv T)]; rfl
  have hpow : (2 : ℝ) ^ (Fintype.card ι - T.card) * (2 : ℝ) ^ T.card =
      (2 : ℝ) ^ Fintype.card ι := by
    rw [← pow_add, Nat.sub_add_cancel (Finset.card_le_univ T)]
  have hcoef : ((2 : ℝ) ^ T.card)⁻¹ * ((2 : ℝ) ^ Fintype.card ι)⁻¹ =
      ((2 : ℝ) ^ (Fintype.card ι - T.card))⁻¹ * (((2 : ℝ) ^ T.card)⁻¹) ^ 2 := by
    rw [← hpow]; field_simp
  calc
    ((2 : ℝ) ^ T.card)⁻¹ *
        ∑ α : ι → ZMod 2,
          (by classical exact if ∀ i ∉ T, α i = 0 then zmodAutoCorr f α else 0)
      = ((2 : ℝ) ^ T.card)⁻¹ * ((2 : ℝ) ^ Fintype.card ι)⁻¹ *
          ∑ δ : {i : ι // i ∈ T} → ZMod 2,
            ∑ z : ι → ZMod 2, zmod2Sign (f z + f (z + splitCoordsEquiv T (δ, 0))) := by
        rw [hLHS_sum]
        simp_rw [zmodAutoCorr_apply, autoCorrG_apply, card_pi_zmod2, sum_zmodCube_eq_pi,
          ← Finset.mul_sum]; ring
    _ = ((2 : ℝ) ^ (Fintype.card ι - T.card))⁻¹ * (((2 : ℝ) ^ T.card)⁻¹) ^ 2 *
          ∑ δ : {i : ι // i ∈ T} → ZMod 2,
            ∑ x : {i : ι // i ∈ T} → ZMod 2, ∑ β : {i : ι // i ∉ T} → ZMod 2,
              zmod2Sign (f (splitCoordsEquiv T (x, β)) +
                f (splitCoordsEquiv T (x, β) + splitCoordsEquiv T (δ, 0))) := by
        rw [hcoef]; congr 1; refine Finset.sum_congr rfl fun δ _ ↦ ?_
        rw [← Equiv.sum_comp (splitCoordsEquiv T), Fintype.sum_prod_type]
    _ = ((2 : ℝ) ^ (Fintype.card ι - T.card))⁻¹ *
          ∑ β : {i : ι // i ∉ T} → ZMod 2, zmodWalshTransform (restrictZMod f T β) 0 ^ 2 := by
        simp_rw [hrestrict_zero, ← Finset.mul_sum, ← mul_assoc]; congr 1
        have hswap1 :
            (∑ δ : {i : ι // i ∈ T} → ZMod 2, ∑ x : {i : ι // i ∈ T} → ZMod 2,
                ∑ β : {i : ι // i ∉ T} → ZMod 2, zmod2Sign (f (splitCoordsEquiv T (x, β)) +
                  f (splitCoordsEquiv T (x, β) + splitCoordsEquiv T (δ, 0)))) =
              ∑ δ : {i : ι // i ∈ T} → ZMod 2, ∑ β : {i : ι // i ∉ T} → ZMod 2,
                ∑ x : {i : ι // i ∈ T} → ZMod 2, zmod2Sign (f (splitCoordsEquiv T (x, β)) +
                  f (splitCoordsEquiv T (x, β) + splitCoordsEquiv T (δ, 0))) :=
          Finset.sum_congr rfl fun δ _ ↦ Finset.sum_comm
        rw [hswap1, Finset.sum_comm]; exact Finset.sum_congr rfl fun β _ ↦ Finset.sum_comm

/-- Second-order restriction Poisson summation formula for $T \subseteq \iota$:
$$\sum_{w : \forall i \in T,\, w_i = 0} W_f(w)^2
  = 2^{-(|\iota| - |T|)} \sum_{\alpha : (\iota \setminus T) \to \mathrm{ZMod}\,2}
    W_{f|_{T, \alpha}}(0)^2.$$ -/
theorem sum_zmodWalshTransform_sq_restrict (f : (ι → ZMod 2) → ZMod 2) (T : Finset ι) :
    ∑ w : ι → ZMod 2, (if ∀ i ∈ T, w i = 0 then zmodWalshTransform f w ^ 2 else 0) =
      ((2 : ℝ) ^ (Fintype.card ι - T.card))⁻¹ *
        ∑ α : {i : ι // i ∉ T} → ZMod 2, zmodWalshTransform (restrictZMod f T α) 0 ^ 2 := by
  have hLHS :
      (∑ w : ι → ZMod 2, (if ∀ i ∈ T, w i = 0 then zmodWalshTransform f w ^ 2 else 0)) =
        ∑ w : ι → ZMod 2,
          ((zeroOnSubmodule T : Submodule (ZMod 2) (ι → ZMod 2)) :
            Set (ι → ZMod 2)).indicator (fun w ↦ zmodWalshTransform f w ^ 2) w := by
    classical
    simp_rw [sum_zmodCube_eq_pi]
    refine Finset.sum_congr rfl fun w _ ↦ ?_
    rw [Set.indicator_apply, SetLike.mem_coe]; exact ite_eq_ite_of_iff Iff.rfl _ _
  have hRHS :
      (∑ u : ι → ZMod 2,
          ((Submodule.euclideanDual (zeroOnSubmodule T) :
              Submodule (ZMod 2) (ι → ZMod 2)) : Set (ι → ZMod 2)).indicator
            (zmodAutoCorr f) u) =
        ∑ u : ι → ZMod 2,
          (by classical exact if ∀ i ∉ T, u i = 0 then zmodAutoCorr f u else 0) := by
    classical
    simp_rw [sum_zmodCube_eq_pi, euclideanDual_zeroOnSubmodule]
    refine Finset.sum_congr rfl fun u _ ↦ ?_
    rw [Set.indicator_apply, SetLike.mem_coe]; exact ite_eq_ite_of_iff Iff.rfl _ _
  classical
  have hsub := sum_zmodWalshTransform_sq_submodule f (zeroOnSubmodule T)
  have hdual := sum_zmodAutoCorr_restrict_eq f T
  have hcoef : ((Nat.card (zeroOnSubmodule T) : ℝ) / (2 : ℝ) ^ Fintype.card ι) =
      ((2 : ℝ) ^ T.card)⁻¹ := by
    rw [natCard_zeroOnSubmodule, Nat.cast_pow, Nat.cast_ofNat]
    have hpow : (2 : ℝ) ^ (Fintype.card ι - T.card) * (2 : ℝ) ^ T.card =
        (2 : ℝ) ^ Fintype.card ι := by rw [← pow_add, Nat.sub_add_cancel (Finset.card_le_univ T)]
    rw [← hpow]; field_simp
  rw [hLHS, hsub, hRHS, hcoef, hdual]

end PoissonSummationAndRestriction

/-! ### Propagation Characteristics, Resiliency, Balancedness, and Bentness -/

section CryptographicClasses

variable {ι : Type*} [Fintype ι]

/-- Propagation characteristic of degree $k$ ($\mathrm{PC}(k)$): $C_f(u) = 0$ for every
$u : \iota \to \mathrm{ZMod}\,2$ with $1 \le \mathrm{wt}_H(u) \le k$. -/
def SatisfiesPC (k : ℕ) (f : (ι → ZMod 2) → ZMod 2) : Prop :=
  ∀ u : ι → ZMod 2, 1 ≤ hammingDist u 0 → hammingDist u 0 ≤ k → zmodAutoCorr f u = 0

lemma satisfiesPC_def (k : ℕ) (f : (ι → ZMod 2) → ZMod 2) :
    SatisfiesPC k f =
      (∀ u : ι → ZMod 2, 1 ≤ hammingDist u 0 → hammingDist u 0 ≤ k → zmodAutoCorr f u = 0) := rfl

@[simp, grind =]
lemma satisfiesPC_iff {k : ℕ} {f : (ι → ZMod 2) → ZMod 2} :
    SatisfiesPC k f ↔
      ∀ u : ι → ZMod 2, 1 ≤ hammingDist u 0 → hammingDist u 0 ≤ k → zmodAutoCorr f u = 0 := Iff.rfl

lemma SatisfiesPC.mono {k₁ k₂ : ℕ} (hk : k₁ ≤ k₂) {f : (ι → ZMod 2) → ZMod 2}
    (hf : SatisfiesPC k₂ f) : SatisfiesPC k₁ f := fun u h1 hle ↦ hf u h1 (hle.trans hk)

/-- Resiliency of order $m$: $W_f(\alpha) = 0$ for every $\alpha : \iota \to \mathrm{ZMod}\,2$ with
$\mathrm{wt}_H(\alpha) \le m$. -/
def IsResilient (m : ℕ) (f : (ι → ZMod 2) → ZMod 2) : Prop :=
  ∀ α : ι → ZMod 2, hammingDist α 0 ≤ m → zmodWalshTransform f α = 0

lemma isResilient_def (m : ℕ) (f : (ι → ZMod 2) → ZMod 2) :
    IsResilient m f = (∀ α : ι → ZMod 2, hammingDist α 0 ≤ m → zmodWalshTransform f α = 0) := rfl

@[simp, grind =]
lemma isResilient_iff {m : ℕ} {f : (ι → ZMod 2) → ZMod 2} :
    IsResilient m f ↔ ∀ α : ι → ZMod 2, hammingDist α 0 ≤ m → zmodWalshTransform f α = 0 := Iff.rfl

lemma IsResilient.mono {m₁ m₂ : ℕ} (hm : m₁ ≤ m₂) {f : (ι → ZMod 2) → ZMod 2}
    (hf : IsResilient m₂ f) : IsResilient m₁ f := fun α hle ↦ hf α (hle.trans hm)

/-- Balancedness of $f : (\iota \to \mathrm{ZMod}\,2) \to \mathrm{ZMod}\,2$: $W_f(0) = 0$. -/
def IsZModBalanced (f : (ι → ZMod 2) → ZMod 2) : Prop := zmodWalshTransform f 0 = 0

lemma isZModBalanced_def (f : (ι → ZMod 2) → ZMod 2) :
    IsZModBalanced f = (zmodWalshTransform f 0 = 0) := rfl

@[simp, grind =]
lemma isZModBalanced_iff {f : (ι → ZMod 2) → ZMod 2} :
    IsZModBalanced f ↔ zmodWalshTransform f 0 = 0 := Iff.rfl

/-- A Boolean function on $\iota \to \mathrm{ZMod}\,2$ is balanced iff
$2 \cdot |\{x \mid f(x) = 1\}| = 2^{|\iota|}$. -/
theorem isZModBalanced_iff_two_mul_card (f : (ι → ZMod 2) → ZMod 2) :
    IsZModBalanced f ↔
      2 * (Finset.univ.filter (fun x : ι → ZMod 2 ↦ f x = 1)).card = 2 ^ Fintype.card ι := by
  have hpos : (0 : ℝ) < (2 : ℝ) ^ Fintype.card ι := by positivity
  rw [isZModBalanced_iff, zmodWalshTransform_zero_eq_one_sub_two_mul_prob]
  constructor
  · intro h
    have hdiv : 2 * ((Finset.univ.filter (fun x : ι → ZMod 2 ↦ f x = 1)).card : ℝ) /
        (2 : ℝ) ^ Fintype.card ι = 1 := by linarith
    exact_mod_cast (div_eq_one_iff_eq hpos.ne').mp hdiv
  · intro h
    have hmul : 2 * ((Finset.univ.filter (fun x : ι → ZMod 2 ↦ f x = 1)).card : ℝ) =
        (2 : ℝ) ^ Fintype.card ι := by exact_mod_cast h
    rw [hmul, div_self hpos.ne', sub_self]

/-- Zero-order resiliency is equivalent to balancedness. -/
theorem isResilient_zero_iff_isZModBalanced (f : (ι → ZMod 2) → ZMod 2) :
    IsResilient 0 f ↔ IsZModBalanced f := by
  rw [isResilient_iff, isZModBalanced_iff]
  refine ⟨fun h ↦ h 0 (by simp), fun h α hle ↦ ?_⟩
  have h0 : α = 0 := hammingDist_eq_zero.mp (Nat.eq_zero_of_le_zero hle)
  simpa [h0] using h

/-- The normalized coordinate-space Walsh transform of $f$ vanishes at $\alpha$ if and only if
the linear shift $x \mapsto f(x) + \alpha \cdot x$ is balanced. -/
theorem zmodWalshTransform_eq_zero_iff_isZModBalanced (f : (ι → ZMod 2) → ZMod 2)
    (α : ι → ZMod 2) :
    zmodWalshTransform f α = 0 ↔ IsZModBalanced (fun x ↦ f x + dotProduct α x) := by
  rw [isZModBalanced_iff, zmodWalshTransform_eq_one_sub_two_div_two_pow_mul_hammingNorm,
    zmodWalshTransform_eq_one_sub_two_div_two_pow_mul_hammingNorm]
  simp [zero_dotProduct]

/-- Bentness on $\iota \to \mathrm{ZMod}\,2$: $|W_f(\alpha)| = 2^{-|\iota| / 2}$ for all
$\alpha : \iota \to \mathrm{ZMod}\,2$. -/
def IsZModBent (f : (ι → ZMod 2) → ZMod 2) : Prop :=
  ∀ α : ι → ZMod 2, |zmodWalshTransform f α| = (2 : ℝ) ^ (-(Fintype.card ι : ℝ) / 2)

lemma isZModBent_def (f : (ι → ZMod 2) → ZMod 2) :
    IsZModBent f =
      (∀ α : ι → ZMod 2, |zmodWalshTransform f α| = (2 : ℝ) ^ (-(Fintype.card ι : ℝ) / 2)) := rfl

@[simp, grind =]
lemma isZModBent_iff {f : (ι → ZMod 2) → ZMod 2} :
    IsZModBent f ↔
      ∀ α : ι → ZMod 2, |zmodWalshTransform f α| = (2 : ℝ) ^ (-(Fintype.card ι : ℝ) / 2) :=
  Iff.rfl

/-- Bridge between coordinate-space bentness on $\mathrm{Fin}\,m \to \mathrm{ZMod}\,2$ and
combinatorial bentness `BooleanFunction.IsBentFunction`. -/
theorem isZModBent_iff_isBentFunction {m : ℕ} (f : (Fin m → ZMod 2) → ZMod 2) :
    IsZModBent f ↔ IsBentFunction (fun x ↦ f (boolVecEquivZMod2 m x) == 1) := by
  have hscale : ∀ ω : Fin m → Bool,
      walshHadamardTransform (fun x ↦ f (boolVecEquivZMod2 m x) == 1) ω =
        (2 : ℝ) ^ ((m : ℝ) / 2) * zmodWalshTransform f (boolVecEquivZMod2 m ω) := fun ω ↦ by
    have hpos : (2 : ℝ) ^ m ≠ 0 := by positivity
    have hpow : (2 : ℝ) ^ (-(m : ℝ) / 2) * (2 : ℝ) ^ m = (2 : ℝ) ^ ((m : ℝ) / 2) := by
      rw [← Real.rpow_natCast (2 : ℝ) m, ← Real.rpow_add (by norm_num : (0 : ℝ) < 2)]
      congr 1; ring
    rw [walshHadamardTransform_def, sum_boolSign_mul_walshChar_eq_two_pow_sub_two_mul_hammingNorm,
      zmodWalshTransform_eq_one_sub_two_div_two_pow_mul_hammingNorm, Fintype.card_fin, ← hpow,
      @Subsingleton.elim _ _ instFintypeZModCube Pi.instFintype]
    field_simp [hpos]
  have hrpow_inv : ((2 : ℝ) ^ ((m : ℝ) / 2))⁻¹ = (2 : ℝ) ^ (-(m : ℝ) / 2) := by
    rw [← Real.rpow_neg (by norm_num : (0 : ℝ) ≤ 2)]; congr 1; ring
  rw [isZModBent_iff, isBentFunction_iff, Fintype.card_fin]
  constructor
  · intro hbent ω
    rw [hscale ω, abs_mul, abs_of_pos (Real.rpow_pos_of_pos (by norm_num : (0 : ℝ) < 2) _),
      hbent (boolVecEquivZMod2 m ω), ← Real.rpow_add (by norm_num : (0 : ℝ) < 2),
      show (m : ℝ) / 2 + -(m : ℝ) / 2 = 0 by ring, Real.rpow_zero]
  · intro hbent α
    have hω := hbent ((boolVecEquivZMod2 m).symm α)
    rw [hscale, Equiv.apply_symm_apply, abs_mul,
      abs_of_pos (Real.rpow_pos_of_pos (by norm_num : (0 : ℝ) < 2) _)] at hω
    calc |zmodWalshTransform f α|
        = ((2 : ℝ) ^ ((m : ℝ) / 2))⁻¹ *
            ((2 : ℝ) ^ ((m : ℝ) / 2) * |zmodWalshTransform f α|) := by
          rw [inv_mul_cancel_left₀ (Real.rpow_pos_of_pos (by norm_num : (0 : ℝ) < 2) _).ne']
      _ = (2 : ℝ) ^ (-(m : ℝ) / 2) := by rw [hω, mul_one, hrpow_inv]

/-- Autocorrelation characterization of bent Boolean functions:
$f$ is bent iff $C_f(u) = 0$ for every nonzero $u : \iota \to \mathrm{ZMod}\,2$. -/
theorem isZModBent_iff_forall_ne_zero_zmodAutoCorr_eq_zero (f : (ι → ZMod 2) → ZMod 2) :
    IsZModBent f ↔ ∀ u : ι → ZMod 2, u ≠ 0 → zmodAutoCorr f u = 0 := by
  have hrpow_sq : ((2 : ℝ) ^ (-(Fintype.card ι : ℝ) / 2)) ^ 2 = ((2 : ℝ) ^ Fintype.card ι)⁻¹ := by
    rw [← Real.rpow_natCast ((2 : ℝ) ^ (-(Fintype.card ι : ℝ) / 2)) 2,
      ← Real.rpow_mul (by norm_num : (0 : ℝ) ≤ 2),
      show -(Fintype.card ι : ℝ) / 2 * (2 : ℕ) = -(Fintype.card ι : ℝ) by push_cast; ring,
      Real.rpow_neg (by norm_num : (0 : ℝ) ≤ 2), Real.rpow_natCast]
  constructor
  · intro hbent u hu
    have hsq : ∀ α : ι → ZMod 2, zmodWalshTransform f α ^ 2 = ((2 : ℝ) ^ Fintype.card ι)⁻¹ :=
      fun α ↦ by rw [← sq_abs, hbent α, hrpow_sq]
    rw [zmodAutoCorr_eq_sum_zmodWalshTransform_sq]; simp_rw [hsq, ← Finset.mul_sum]
    let γ : Module.Dual (ZMod 2) (ι → ZMod 2) :=
      { toFun := fun α ↦ dotProduct α u, map_add' := fun α₁ α₂ ↦ add_dotProduct α₁ α₂ u
        map_smul' := fun c α ↦ by simp [smul_dotProduct] }
    have hγ : γ ≠ 0 := by
      classical
      intro h0; apply hu; ext i
      simpa [γ, single_dotProduct] using LinearMap.congr_fun h0 (Pi.single i 1)
    rw [show (∑ α : ι → ZMod 2, zmod2Sign (dotProduct α u)) = 0 from
      sum_zmod2Sign_eq_zero_of_ne hγ, mul_zero]
  · intro hac α
    have hpt : ∀ u : ι → ZMod 2, zmodAutoCorr f u = if u = 0 then 1 else 0 := fun u ↦ by
      by_cases hu : u = 0 <;> simp [hu, hac]
    have hsq : zmodWalshTransform f α ^ 2 = ((2 : ℝ) ^ Fintype.card ι)⁻¹ := by
      classical
      rw [wienerKhintchine_zmodWalshTransform, zmodFourier_apply, sum_zmodCube_eq_pi]; simp [hpt]
    rw [← sq_abs, ← hrpow_sq] at hsq
    exact (sq_eq_sq₀ (abs_nonneg _) (Real.rpow_nonneg (by norm_num) _)).mp hsq

private lemma nat_even_of_two_pow_eq_sq : ∀ {n m : ℕ}, 2 ^ n = m ^ 2 → Even n
  | 0, _, _ => Even.zero
  | 1, m, h => by
    have hm : m ≤ 1 := by nlinarith
    interval_cases m <;> omega
  | n + 2, m, h => by
    have hmod : (m * m) % 2 = 0 := by
      rw [← sq, ← h, pow_succ]
      omega
    have heven_m : ∃ k : ℕ, m = 2 * k := by
      rcases Nat.mod_two_eq_zero_or_one m with hm0 | hm1
      · exact ⟨m / 2, by omega⟩
      · exfalso
        have : (m * m) % 2 = 1 := by rw [Nat.mul_mod, hm1]
        omega
    obtain ⟨k, rfl⟩ := heven_m
    have h4 : 2 ^ n * 4 = k ^ 2 * 4 := by
      calc 2 ^ n * 4 = 2 ^ (n + 2) := by ring
        _ = (2 * k) ^ 2 := h
        _ = k ^ 2 * 4 := by ring
    have hn : 2 ^ n = k ^ 2 := Nat.eq_of_mul_eq_mul_right (by decide : 0 < 4) h4
    obtain ⟨r, hr⟩ := nat_even_of_two_pow_eq_sq hn
    exact ⟨r + 1, by omega⟩

/-- Every bent Boolean function $f : (\iota \to \mathrm{ZMod}\,2) \to \mathrm{ZMod}\,2$ has an
even number of variables $|\iota|$. -/
theorem IsZModBent.even_card {f : (ι → ZMod 2) → ZMod 2} (hf : IsZModBent f) :
    Even (Fintype.card ι) := by
  let n := Fintype.card ι
  let w := (Finset.univ.filter (fun x : ι → ZMod 2 ↦ f x = 1)).card
  have hw0 := zmodWalshTransform_zero_eq_one_sub_two_mul_prob f
  have hbent0 := isZModBent_iff.mp hf 0
  have hrpow_sq : ((2 : ℝ) ^ (-(n : ℝ) / 2)) ^ 2 = ((2 : ℝ) ^ n)⁻¹ := by
    rw [← Real.rpow_natCast ((2 : ℝ) ^ (-(n : ℝ) / 2)) 2,
      ← Real.rpow_mul (by norm_num : (0 : ℝ) ≤ 2),
      show -(n : ℝ) / 2 * (2 : ℕ) = -(n : ℝ) by push_cast; ring,
      Real.rpow_neg (by norm_num : (0 : ℝ) ≤ 2), Real.rpow_natCast]
  have hsq : zmodWalshTransform f 0 ^ 2 = ((2 : ℝ) ^ n)⁻¹ := by
    rw [← sq_abs, hbent0, hrpow_sq]
  have hpow_ne : (2 : ℝ) ^ n ≠ 0 := by positivity
  have hint_real : (((2 : ℤ) ^ n - 2 * (w : ℤ) : ℤ) : ℝ) ^ 2 = ((2 ^ n : ℕ) : ℝ) := by
    have h1 : (((2 : ℤ) ^ n - 2 * (w : ℤ) : ℤ) : ℝ) = (2 : ℝ) ^ n * zmodWalshTransform f 0 := by
      push_cast
      rw [hw0]
      dsimp only [n, w]
      field_simp [hpow_ne]
    rw [h1, mul_pow, hsq]
    push_cast
    field_simp [hpow_ne]
  have hint : ((2 : ℤ) ^ n - 2 * (w : ℤ)).natAbs ^ 2 = 2 ^ n := by
    have hz : ((2 : ℤ) ^ n - 2 * (w : ℤ)) ^ 2 = (2 ^ n : ℕ) := by
      exact_mod_cast hint_real
    have hna : (((2 : ℤ) ^ n - 2 * (w : ℤ)).natAbs ^ 2 : ℤ) = ((2 : ℤ) ^ n - 2 * (w : ℤ)) ^ 2 :=
      Int.natAbs_pow_two _
    exact_mod_cast hna.trans hz
  exact nat_even_of_two_pow_eq_sq hint.symm

/-- Bent Boolean functions on $\mathrm{Fin}\,n \to \mathrm{ZMod}\,2$ exist if and only if $n$ is
even. -/
theorem exists_isZModBent_fin_iff_even (n : ℕ) :
    (∃ f : (Fin n → ZMod 2) → ZMod 2, IsZModBent f) ↔ Even n := by
  refine ⟨fun ⟨f, hf⟩ ↦ by simpa [Fintype.card_fin] using hf.even_card, fun hn ↦ ?_⟩
  rcases Nat.eq_zero_or_pos n with rfl | hpos
  · refine ⟨fun _ ↦ 0, ?_⟩
    rw [isZModBent_iff_forall_ne_zero_zmodAutoCorr_eq_zero]
    intro u hu
    exact absurd (Subsingleton.elim u 0) hu
  · have hn2 : 2 ≤ n := by
      rcases hn with ⟨k, rfl⟩
      omega
    refine ⟨weightModFourBool 2 3, ?_⟩
    rw [isZModBent_iff_isBentFunction]
    exact isBentFunction_weightModFourBool hn hn2 (by decide)

/-- Bent Boolean functions on $\iota \to \mathrm{ZMod}\,2$ exist if and only if $|\iota|$ is
even. -/
theorem exists_isZModBent_iff_even :
    (∃ f : (ι → ZMod 2) → ZMod 2, IsZModBent f) ↔ Even (Fintype.card ι) := by
  refine ⟨fun ⟨f, hf⟩ ↦ hf.even_card, fun heven ↦ ?_⟩
  obtain ⟨g, hg⟩ := (exists_isZModBent_fin_iff_even (Fintype.card ι)).mpr heven
  let e : ι ≃ Fin (Fintype.card ι) := Fintype.equivFin ι
  refine ⟨fun x ↦ g (x ∘ e.symm), ?_⟩
  rw [isZModBent_iff_forall_ne_zero_zmodAutoCorr_eq_zero]
  intro u hu
  have hu' : u ∘ e.symm ≠ 0 := by
    intro h0
    apply hu
    ext i
    simpa using congrFun h0 (e i)
  have hgu := (isZModBent_iff_forall_ne_zero_zmodAutoCorr_eq_zero g).mp hg (u ∘ e.symm) hu'
  have heq : zmodAutoCorr (fun x : ι → ZMod 2 ↦ g (x ∘ e.symm)) u =
      zmodAutoCorr g (u ∘ e.symm) := by
    classical
    rw [zmodAutoCorr_apply, zmodAutoCorr_apply,
      @autoCorrG_apply _ _ instFintypeZModCube, @autoCorrG_apply _ _ instFintypeZModCube,
      Subsingleton.elim (instFintypeZModCube (κ := ι)) Pi.instFintype,
      Subsingleton.elim (instFintypeZModCube (κ := Fin (Fintype.card ι))) Pi.instFintype]
    let eCube : (ι → ZMod 2) ≃ (Fin (Fintype.card ι) → ZMod 2) :=
      Equiv.arrowCongr e (Equiv.refl (ZMod 2))
    rw [Fintype.card_congr eCube]
    congr 1
    rw [← Equiv.sum_comp eCube]
    refine Finset.sum_congr rfl fun x _ ↦ ?_
    rfl
  rw [heq, hgu]

/-- Every bent Boolean function satisfies $\mathrm{PC}(k)$ for every $k \in \mathbb{N}$. -/
theorem IsZModBent.satisfiesPC {f : (ι → ZMod 2) → ZMod 2} (hf : IsZModBent f) (k : ℕ) :
    SatisfiesPC k f := fun u h1 _ ↦
  (isZModBent_iff_forall_ne_zero_zmodAutoCorr_eq_zero f).mp hf u (hammingDist_pos.mp h1)

/-- Propagation characteristic of order $k \ge |\iota|$ is equivalent to bentness. -/
theorem satisfiesPC_iff_isZModBent {k : ℕ} (hk : Fintype.card ι ≤ k)
    (f : (ι → ZMod 2) → ZMod 2) :
    SatisfiesPC k f ↔ IsZModBent f := by
  rw [isZModBent_iff_forall_ne_zero_zmodAutoCorr_eq_zero]
  refine ⟨fun hpc u hu ↦ hpc u (hammingDist_pos.mpr hu)
    (hammingDist_le_card_fintype.trans hk), fun hbent u h1 _ ↦ hbent u (hammingDist_pos.mp h1)⟩

/-- Sarkar's subfunction characterization of resiliency: for $m \le |\iota|$, $f$ is $m$-resilient
iff every restriction of $f$ to $T \subseteq \iota$ of size $|\iota| - m$ is balanced for every
assignment to $\iota \setminus T$. -/
theorem isResilient_iff_forall_restrictZMod_balanced {m : ℕ} (hm : m ≤ Fintype.card ι)
    (f : (ι → ZMod 2) → ZMod 2) :
    IsResilient m f ↔
      ∀ T : Finset ι, T.card = Fintype.card ι - m →
        ∀ α : {i : ι // i ∉ T} → ZMod 2, IsZModBalanced (restrictZMod f T α) := by
  constructor
  · intro hres T hT α
    have hsum := sum_zmodWalshTransform_sq_restrict f T
    have hLHS :
        (∑ w : ι → ZMod 2, (if ∀ i ∈ T, w i = 0 then zmodWalshTransform f w ^ 2 else 0)) = 0 := by
      classical
      refine Finset.sum_eq_zero fun w _ ↦ ?_
      split_ifs with hw
      · have hdisj : Disjoint (Finset.univ.filter (fun i : ι ↦ w i ≠ 0)) T := by
          rw [Finset.disjoint_left]
          exact fun i hi hTmem ↦ (Finset.mem_filter.mp hi).2 (hw i hTmem)
        have hle_card : (Finset.univ.filter (fun i : ι ↦ w i ≠ 0)).card + T.card ≤
            Fintype.card ι := by
          rw [← Finset.card_union_of_disjoint hdisj]; exact Finset.card_le_univ _
        have hdist : hammingDist w 0 ≤ m := by
          have hd : hammingDist w 0 = (Finset.univ.filter (fun i : ι ↦ w i ≠ 0)).card := rfl
          omega
        simp [hres w hdist]
      · rfl
    rw [hLHS, eq_comm, mul_eq_zero] at hsum
    have hRHS0 := hsum.resolve_left (by positivity)
    rw [Finset.sum_eq_zero_iff_of_nonneg (fun _ _ ↦ sq_nonneg _)] at hRHS0
    exact isZModBalanced_iff.mpr (sq_eq_zero_iff.mp (hRHS0 α (Finset.mem_univ α)))
  · intro hbal w hw
    classical
    let U : Finset ι := Finset.univ.filter (fun i : ι ↦ w i = 0)
    have hpart : (Finset.univ.filter (fun i : ι ↦ w i ≠ 0)).card + U.card = Fintype.card ι := by
      simpa [U, not_ne_iff] using
        Finset.card_filter_add_card_filter_not (fun i : ι ↦ w i ≠ 0) (s := (Finset.univ : Finset ι))
    have hdist : hammingDist w 0 = (Finset.univ.filter (fun i : ι ↦ w i ≠ 0)).card := rfl
    obtain ⟨T, hTU, hTcard⟩ := Finset.exists_subset_card_eq (by omega : Fintype.card ι - m ≤ U.card)
    have hwT : ∀ i ∈ T, w i = 0 := fun i hi ↦ (Finset.mem_filter.mp (hTU hi)).2
    have hsum := sum_zmodWalshTransform_sq_restrict f T
    have hRHS :
        (∑ α : {i : ι // i ∉ T} → ZMod 2, zmodWalshTransform (restrictZMod f T α) 0 ^ 2) = 0 :=
      Finset.sum_eq_zero fun α _ ↦ by rw [isZModBalanced_iff.mp (hbal T hTcard α), sq, mul_zero]
    simp_rw [sum_zmodCube_eq_pi] at hsum; rw [hRHS, mul_zero] at hsum
    have hLHS0 :=
      (Finset.sum_eq_zero_iff_of_nonneg (fun u _ ↦ by split_ifs <;> positivity)).mp hsum w
        (Finset.mem_univ w)
    split_ifs at hLHS0; exact sq_eq_zero_iff.mp hLHS0

end CryptographicClasses

/-! ### Non-Vacuity and Separation Witnesses on $\mathrm{Fin}\,2 \to \mathrm{ZMod}\,2$ -/

section Witnesses

private lemma sum_fin2_zmod2_cube (g : (Fin 2 → ZMod 2) → ℝ) :
    (@Finset.univ (Fin 2 → ZMod 2) instFintypeZModCube).sum g =
      ∑ a : ZMod 2, ∑ b : ZMod 2, g ((finTwoArrowEquiv (ZMod 2)).symm (a, b)) := by
  rw [sum_zmodCube_eq_pi, ← (finTwoArrowEquiv (ZMod 2)).symm.sum_comp, Fintype.sum_prod_type]

/-- Canonical $2$-variable bent quadratic function $f(x_0, x_1) = x_0 x_1$ over
$\mathrm{ZMod}\,2$. -/
def andTwoZMod (x : Fin 2 → ZMod 2) : ZMod 2 := x 0 * x 1

lemma andTwoZMod_def (x : Fin 2 → ZMod 2) : andTwoZMod x = x 0 * x 1 := rfl

/-- `BooleanFunction.andTwoZMod` is bent on $\mathrm{Fin}\,2 \to \mathrm{ZMod}\,2$. -/
theorem isZModBent_andTwoZMod : IsZModBent andTwoZMod := by
  rw [isZModBent_iff_forall_ne_zero_zmodAutoCorr_eq_zero]; intro u hu
  rw [zmodAutoCorr_apply, @autoCorrG_apply _ _ instFintypeZModCube, sum_fin2_zmod2_cube]
  have hu01 : u 0 ≠ 0 ∨ u 1 ≠ 0 := by
    by_contra! h; exact hu (funext fun i ↦ by fin_cases i <;> [exact h.1; exact h.2])
  simp_rw [andTwoZMod_def, Pi.add_apply, finTwoArrowEquiv_symm_apply]
  generalize u 0 = c0, u 1 = c1 at hu01 ⊢
  rcases hu01 with hc0 | hc1
  · rcases zmod2_eq_zero_or_one c0 with rfl | rfl
    · exact absurd rfl hc0
    · rcases zmod2_eq_zero_or_one c1 with rfl | rfl <;>
        simp [sum_zmod2, zmod2Sign_zero, zmod2Sign_one, show (1 : ZMod 2) + 1 = 0 by decide]
  · rcases zmod2_eq_zero_or_one c1 with rfl | rfl
    · exact absurd rfl hc1
    · rcases zmod2_eq_zero_or_one c0 with rfl | rfl <;>
        simp [sum_zmod2, zmod2Sign_zero, zmod2Sign_one, show (1 : ZMod 2) + 1 = 0 by decide]

/-- `BooleanFunction.andTwoZMod` satisfies propagation characteristic $\mathrm{PC}(2)$. -/
theorem satisfiesPC_two_andTwoZMod : SatisfiesPC 2 andTwoZMod :=
  isZModBent_andTwoZMod.satisfiesPC 2

/-- Canonical $2$-variable $1$-resilient linear function $f(x_0, x_1) = x_0 + x_1$ over
$\mathrm{ZMod}\,2$. -/
def xorTwoZMod (x : Fin 2 → ZMod 2) : ZMod 2 := x 0 + x 1

lemma xorTwoZMod_def (x : Fin 2 → ZMod 2) : xorTwoZMod x = x 0 + x 1 := rfl

/-- `BooleanFunction.xorTwoZMod` is $1$-resilient on $\mathrm{Fin}\,2 \to \mathrm{ZMod}\,2$. -/
theorem isResilient_one_xorTwoZMod : IsResilient 1 xorTwoZMod := by
  intro α hα
  have hlt : α 0 = 0 ∨ α 1 = 0 := by
    by_contra! h
    have hnorm : hammingDist α 0 = 2 := by
      change (Finset.univ.filter (fun i : Fin 2 ↦ α i ≠ 0)).card = 2
      rw [Finset.filter_true_of_mem (fun i _ ↦ by fin_cases i <;> [exact h.1; exact h.2]),
        Finset.card_univ, Fintype.card_fin]
    omega
  rw [zmodWalshTransform_apply, zmodFourier_apply, sum_fin2_zmod2_cube]
  simp_rw [xorTwoZMod_def, dotProduct, Fin.sum_univ_two, finTwoArrowEquiv_symm_apply]
  generalize α 0 = c0, α 1 = c1 at hlt ⊢
  rcases hlt with rfl | rfl
  · rcases zmod2_eq_zero_or_one c1 with rfl | rfl <;>
      simp [sum_zmod2, zmod2Sign_zero, zmod2Sign_one, show (1 : ZMod 2) + 1 = 0 by decide]
  · rcases zmod2_eq_zero_or_one c0 with rfl | rfl <;>
      simp [sum_zmod2, zmod2Sign_zero, zmod2Sign_one, show (1 : ZMod 2) + 1 = 0 by decide]

/-- `BooleanFunction.xorTwoZMod` is not bent on $\mathrm{Fin}\,2 \to \mathrm{ZMod}\,2$. -/
theorem not_isZModBent_xorTwoZMod : ¬ IsZModBent xorTwoZMod := by
  intro hbent; have h1 := hbent (fun _ ↦ 1)
  have hval : zmodWalshTransform xorTwoZMod (fun _ ↦ 1) = 1 := by
    rw [zmodWalshTransform_eq_one_iff]; intro x; simp [xorTwoZMod_def, dotProduct, Fin.sum_univ_two]
  rw [hval, abs_one, Fintype.card_fin] at h1
  have hlt : (2 : ℝ) ^ (-((2 : ℕ) : ℝ) / 2) < 1 := by
    rw [show -((2 : ℕ) : ℝ) / 2 = (-1 : ℝ) by norm_num, Real.rpow_neg_one]; norm_num
  linarith

/-- The constant zero function on $\mathrm{Fin}\,2 \to \mathrm{ZMod}\,2$ fails $\mathrm{PC}(1)$. -/
theorem not_satisfiesPC_one_const_zero : ¬ SatisfiesPC 1 (fun _ : Fin 2 → ZMod 2 ↦ 0) := by
  intro hpc
  let e0 : Fin 2 → ZMod 2 := Pi.single 0 1
  have hd : hammingDist e0 0 = 1 := by
    change (Finset.univ.filter
      (fun i : Fin 2 ↦ (Pi.single 0 (1 : ZMod 2) : Fin 2 → ZMod 2) i ≠ 0)).card = 1
    have hfilt : Finset.univ.filter
        (fun i : Fin 2 ↦ (Pi.single 0 (1 : ZMod 2) : Fin 2 → ZMod 2) i ≠ 0) = {0} := by
      ext i; fin_cases i <;> decide
    rw [hfilt, Finset.card_singleton]
  have h0 := hpc e0 (by omega) (by omega)
  have h1 : zmodAutoCorr (fun _ : Fin 2 → ZMod 2 ↦ 0) e0 = 1 :=
    (zmodAutoCorr_eq_one_iff _ _).mpr fun _ ↦ rfl
  linarith

/-- The constant zero function on $\mathrm{Fin}\,2 \to \mathrm{ZMod}\,2$ is not balanced. -/
theorem not_isZModBalanced_const_zero : ¬ IsZModBalanced (fun _ : Fin 2 → ZMod 2 ↦ 0) := by
  rw [isZModBalanced_iff, zmodWalshTransform_zero_eq_one_sub_two_mul_prob]; norm_num

end Witnesses

end BooleanFunction
