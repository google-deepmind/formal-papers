module

public import Mathlib.Analysis.SpecialFunctions.Log.Basic
public import Mathlib.Data.ZMod.Basic
public import Mathlib.LinearAlgebra.Dimension.Finrank

import Mathlib.Algebra.Field.ZMod
import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.FieldTheory.Finiteness
import Mathlib.LinearAlgebra.Dual.Lemmas
import Mathlib.Tactic.Positivity

/-!
# Walsh–Fourier Spectral Norm and Signed Subspace Decompositions
Walsh–Fourier analysis, spectral norm $\|f\|_A = \sum_\gamma |\widehat{f}(\gamma)|$,
$\{0, 1\}$-valued Boolean functions, signed linear subspace decompositions, and the unconditional
Shpilka–Tal–Volk theorem on finite $\mathbb{F}_2$-vector spaces.

## Main declarations
- `zmod2Sign`, `sum_zmod2Sign_eq_zero_of_ne`, `submoduleOrderIsoAddSubgroup`,
  `card_eq_two_pow_finrank`, `spanSingletonSup_eq_union_vadd`, `dotProductDualEquiv`.
- `walshFourier`, `sum_walshFourier_mul_zmod2Sign`, `sum_walshFourier_sq`,
  `sum_walshFourier_mul_walshFourier`, `spectralNorm`, `abs_apply_le_spectralNorm`.
- `IsBooleanValued`, `IsSignedSubspaceSum`, `isSignedSubspaceSum_indicator_vadd_submodule`,
  `exists_isSignedSubspaceSum_of_isBooleanValued`,
  `exists_constant_isSignedSubspaceSum_of_isBooleanValued`.
-/

@[expose] public section
noncomputable section

namespace BooleanFunction
open scoped BigOperators Pointwise
universe u

/-! ### Sign Character on `ZMod 2` and $\mathbb{F}_2$-Vector Space Bridges -/

section ZMod2Sign
private lemma zmod2_eq_zero_or_one : ∀ a : ZMod 2, a = 0 ∨ a = 1
  | ⟨0, _⟩ => Or.inl rfl
  | ⟨1, _⟩ => Or.inr rfl

private lemma sum_zmod2 (g : ZMod 2 → ℝ) : ∑ c : ZMod 2, g c = g 0 + g 1 := Fin.sum_univ_two g

private lemma add_self_eq_zero_zmod2 {G : Type*} [AddCommGroup G] [Module (ZMod 2) G] (x : G) :
    x + x = 0 := by
  simpa [add_smul] using (by rw [show (1 : ZMod 2) + 1 = 0 by decide, zero_smul] :
    ((1 : ZMod 2) + 1) • x = 0)

/-- Additive sign character $\sigma \colon \mathbb{F}_2 \to \{-1, +1\}$ ($0 \mapsto 1$,
$1 \mapsto -1$). -/
def zmod2Sign (a : ZMod 2) : ℝ := if a = 0 then 1 else -1

lemma zmod2Sign_def (a : ZMod 2) : zmod2Sign a = if a = 0 then 1 else -1 := rfl

@[simp, grind =] lemma zmod2Sign_zero : zmod2Sign 0 = 1 := by simp [zmod2Sign_def]

@[simp, grind =] lemma zmod2Sign_one : zmod2Sign 1 = -1 := by simp [zmod2Sign_def]

lemma zmod2Sign_eq_one_or_neg_one (a : ZMod 2) : zmod2Sign a = 1 ∨ zmod2Sign a = -1 := by
  rcases zmod2_eq_zero_or_one a with rfl | rfl <;> simp

lemma zmod2Sign_add (a b : ZMod 2) : zmod2Sign (a + b) = zmod2Sign a * zmod2Sign b := by
  rcases zmod2_eq_zero_or_one a with rfl | rfl <;> rcases zmod2_eq_zero_or_one b with rfl | rfl <;>
    simp [show (1 : ZMod 2) + 1 = 0 by decide]

lemma zmod2Sign_neg (a : ZMod 2) : zmod2Sign (-a) = zmod2Sign a := by
  simp [ZMod.neg_eq_self_mod_two]

@[simp, grind =] lemma zmod2Sign_mul_self (a : ZMod 2) : zmod2Sign a * zmod2Sign a = 1 := by
  rcases zmod2_eq_zero_or_one a with rfl | rfl <;> norm_num

@[simp, grind =] lemma abs_zmod2Sign (a : ZMod 2) : |zmod2Sign a| = 1 := by
  rcases zmod2_eq_zero_or_one a with rfl | rfl <;> norm_num

private lemma sum_zmod2Sign_addHom_eq_zero {H : Type*} [AddCommGroup H] [Fintype H]
    (φ : H →+ ZMod 2) {a : H} (ha : φ a ≠ 0) : ∑ x : H, zmod2Sign (φ x) = 0 := by
  have ha1 : φ a = 1 := (zmod2_eq_zero_or_one (φ a)).resolve_left ha
  have hshift : ∑ x : H, zmod2Sign (φ (x + a)) = ∑ x : H, zmod2Sign (φ x) :=
    Fintype.sum_equiv (Equiv.addRight a) _ _ (fun _ ↦ rfl)
  have hneg : ∑ x : H, zmod2Sign (φ (x + a)) = -∑ x : H, zmod2Sign (φ x) := by
    rw [← Finset.sum_neg_distrib]
    exact Finset.sum_congr rfl fun x _ ↦ by
      rw [map_add, ha1, zmod2Sign_add, zmod2Sign_one, mul_neg_one]
  linarith

/-- Orthogonality of nontrivial characters: $\sum_{x \in G} \sigma(\gamma(x)) = 0$ for
$\gamma \neq 0$. -/
lemma sum_zmod2Sign_eq_zero_of_ne {G : Type*} [AddCommGroup G] [Module (ZMod 2) G] [Fintype G]
    {γ : Module.Dual (ZMod 2) G} (hγ : γ ≠ 0) : ∑ x : G, zmod2Sign (γ x) = 0 := by
  obtain ⟨a, ha⟩ : ∃ a : G, γ a ≠ 0 := by by_contra h; push Not at h; exact hγ (LinearMap.ext h)
  exact sum_zmod2Sign_addHom_eq_zero γ.toAddMonoidHom ha
end ZMod2Sign

section F2Bridges
/-- Order isomorphism between $\mathbb{F}_2$-subspaces and additive subgroups of $G$. -/
def submoduleOrderIsoAddSubgroup (G : Type*) [AddCommGroup G] [Module (ZMod 2) G] :
    Submodule (ZMod 2) G ≃o AddSubgroup G where
  toFun V := V.toAddSubgroup
  invFun H :=
    { carrier := H, add_mem' := H.add_mem', zero_mem' := H.zero_mem'
      smul_mem' := fun c _ hx ↦ by
        rcases zmod2_eq_zero_or_one c with rfl | rfl <;> [simp [H.zero_mem]; simpa using hx] }
  left_inv _ := by ext; rfl
  right_inv _ := by ext; rfl
  map_rel_iff' := Iff.rfl

lemma submoduleOrderIsoAddSubgroup_def (G : Type*) [AddCommGroup G] [Module (ZMod 2) G]
    (V : Submodule (ZMod 2) G) : submoduleOrderIsoAddSubgroup G V = V.toAddSubgroup := rfl

/-- Cardinality of a finite $\mathbb{F}_2$-vector space equals
$2^{\mathrm{finrank}_{\mathbb{F}_2} G}$. -/
theorem card_eq_two_pow_finrank (G : Type*) [AddCommGroup G] [Module (ZMod 2) G] [Fintype G] :
    Fintype.card G = 2 ^ Module.finrank (ZMod 2) G := by
  simpa [ZMod.card] using Module.card_eq_pow_finrank (K := ZMod 2) (V := G)

section
variable {G : Type*} [AddCommGroup G] [Module (ZMod 2) G]
@[simp, grind =] lemma coe_submoduleOrderIsoAddSubgroup (V : Submodule (ZMod 2) G) :
    (submoduleOrderIsoAddSubgroup G V : Set G) = (V : Set G) := rfl

@[simp, grind =] lemma coe_submoduleOrderIsoAddSubgroup_symm (H : AddSubgroup G) :
    ((submoduleOrderIsoAddSubgroup G).symm H : Set G) = (H : Set G) := rfl

@[simp, grind =] lemma mem_submoduleOrderIsoAddSubgroup_symm (H : AddSubgroup G) (x : G) :
    x ∈ (submoduleOrderIsoAddSubgroup G).symm H ↔ x ∈ H := Iff.rfl

/-- Adjoining a vector $x$ to an $\mathbb{F}_2$-subspace $V$ yields $V \cup (x + V)$. -/
lemma spanSingletonSup_eq_union_vadd (V : Submodule (ZMod 2) G) (x : G) :
    ((V ⊔ Submodule.span (ZMod 2) {x} : Submodule (ZMod 2) G) : Set G) =
      (V : Set G) ∪ (x +ᵥ (V : Set G)) := by
  ext y; simp only [SetLike.mem_coe, Submodule.mem_sup, Submodule.mem_span_singleton, Set.mem_union,
    Set.mem_vadd_set]; constructor
  · rintro ⟨v, hv, _, ⟨c, rfl⟩, rfl⟩
    rcases zmod2_eq_zero_or_one c with rfl | rfl <;>
      [exact Or.inl (by simpa using hv); exact Or.inr ⟨v, hv, by simp [add_comm]⟩]
  · rintro (hy | ⟨v, hv, rfl⟩)
    · exact ⟨y, hy, 0, ⟨0, by simp⟩, by simp⟩
    · exact ⟨v, hv, x, ⟨1, by simp⟩, by simp [add_comm]⟩
end

/-- Canonical linear isomorphism $\mathbb{F}_2^n \simeq_{\mathbb{F}_2} (\mathbb{F}_2^n)^\vee$
sending $r$ to the dot-product functional $x \mapsto r \cdot x$. -/
def dotProductDualEquiv (n : ℕ) :
    (Fin n → ZMod 2) ≃ₗ[ZMod 2] Module.Dual (ZMod 2) (Fin n → ZMod 2) where
  toFun r :=
    { toFun := fun x ↦ dotProduct r x, map_add' := fun x y ↦ dotProduct_add r x y
      map_smul' := fun c x ↦ by simp [dotProduct_smul] }
  map_add' r s := LinearMap.ext fun x ↦ add_dotProduct r s x
  map_smul' c r := LinearMap.ext fun x ↦ by simp [smul_dotProduct]
  invFun γ i := γ (Pi.single i 1)
  left_inv r := by ext i; simp [dotProduct_single]
  right_inv γ := LinearMap.ext fun x ↦ by
    change ∑ i : Fin n, γ (Pi.single i 1) * x i = γ x
    have hx : x = ∑ i : Fin n, x i • Pi.single i (1 : ZMod 2) := by
      ext j; simp [Finset.sum_apply, Pi.single_apply]
    conv_rhs => rw [hx, map_sum]
    exact Finset.sum_congr rfl fun i _ ↦ by rw [map_smul, smul_eq_mul, mul_comm]

lemma dotProductDualEquiv_def (n : ℕ) (r : Fin n → ZMod 2) :
    dotProductDualEquiv n r =
      { toFun := fun x ↦ dotProduct r x, map_add' := fun x y ↦ dotProduct_add r x y
        map_smul' := fun c x ↦ by simp [dotProduct_smul] } := rfl

@[simp, grind =] lemma dotProductDualEquiv_apply (n : ℕ) (r x : Fin n → ZMod 2) :
    dotProductDualEquiv n r x = dotProduct r x := rfl

@[simp, grind =] lemma dotProductDualEquiv_symm_apply (n : ℕ)
    (γ : Module.Dual (ZMod 2) (Fin n → ZMod 2)) (i : Fin n) :
    (dotProductDualEquiv n).symm γ i = γ (Pi.single i 1) := rfl
end F2Bridges

/-! ### Walsh–Fourier Transform and Spectral Norm on Finite $\mathbb{F}_2$-Vector Spaces -/

section WalshFourier
variable {G : Type*} [AddCommGroup G] [Module (ZMod 2) G]

@[instance_reducible] private def fintypeDual [Finite G] : Fintype (Module.Dual (ZMod 2) G) :=
  @Fintype.ofFinite _ (Finite.of_injective (DFunLike.coe : Module.Dual (ZMod 2) G → G → ZMod 2)
    DFunLike.coe_injective)

private lemma sum_dual_zmod2Sign_eq_zero_of_ne [Fintype (Module.Dual (ZMod 2) G)]
    {x : G} (hx : x ≠ 0) : ∑ γ : Module.Dual (ZMod 2) G, zmod2Sign (γ x) = 0 := by
  obtain ⟨γ₀, hγ₀⟩ : ∃ γ₀ : Module.Dual (ZMod 2) G, γ₀ x ≠ 0 := by
    by_contra h; push Not at h; exact hx ((Module.forall_dual_apply_eq_zero_iff (ZMod 2) x).mp h)
  exact sum_zmod2Sign_addHom_eq_zero
    { toFun := fun γ : Module.Dual (ZMod 2) G ↦ γ x, map_zero' := rfl, map_add' := fun _ _ ↦ rfl }
    hγ₀

variable [Fintype G]
private lemma card_dual_eq_card [Fintype (Module.Dual (ZMod 2) G)] :
    Fintype.card (Module.Dual (ZMod 2) G) = Fintype.card G := by
  rw [card_eq_two_pow_finrank, card_eq_two_pow_finrank, Subspace.dual_finrank_eq]

/-- Walsh–Fourier coefficient
$\widehat{f}(\gamma) \coloneqq |G|^{-1} \sum_{x \in G} f(x)\,\sigma(\gamma(x))$. -/
def walshFourier (f : G → ℝ) (γ : Module.Dual (ZMod 2) G) : ℝ :=
  (Fintype.card G : ℝ)⁻¹ * ∑ x : G, f x * zmod2Sign (γ x)

lemma walshFourier_def (f : G → ℝ) :
    walshFourier f = fun γ ↦ (Fintype.card G : ℝ)⁻¹ * ∑ x : G, f x * zmod2Sign (γ x) := rfl

lemma walshFourier_apply (f : G → ℝ) (γ : Module.Dual (ZMod 2) G) :
    walshFourier f γ = (Fintype.card G : ℝ)⁻¹ * ∑ x : G, f x * zmod2Sign (γ x) := rfl

@[simp, grind =] lemma walshFourier_zero (γ : Module.Dual (ZMod 2) G) :
    walshFourier (0 : G → ℝ) γ = 0 := by simp [walshFourier_apply]

lemma walshFourier_add (f g : G → ℝ) (γ : Module.Dual (ZMod 2) G) :
    walshFourier (f + g) γ = walshFourier f γ + walshFourier g γ := by
  simp only [walshFourier_apply, Pi.add_apply, add_mul, Finset.sum_add_distrib, mul_add]

@[simp, grind =] lemma walshFourier_neg (f : G → ℝ) (γ : Module.Dual (ZMod 2) G) :
    walshFourier (-f) γ = -walshFourier f γ := by simp [walshFourier_apply, Finset.sum_neg_distrib]

lemma walshFourier_sub (f g : G → ℝ) (γ : Module.Dual (ZMod 2) G) :
    walshFourier (f - g) γ = walshFourier f γ - walshFourier g γ := by
  simp only [walshFourier_apply, Pi.sub_apply, sub_mul, Finset.sum_sub_distrib, mul_sub]

lemma walshFourier_smul (c : ℝ) (f : G → ℝ) (γ : Module.Dual (ZMod 2) G) :
    walshFourier (c • f) γ = c * walshFourier f γ := by
  simp only [walshFourier_apply, Pi.smul_apply, smul_eq_mul, mul_assoc, ← Finset.mul_sum]; ring

lemma walshFourier_const_zero (c : ℝ) : walshFourier (fun _ : G ↦ c) 0 = c := by
  simp [walshFourier_apply]

lemma walshFourier_const_of_ne (c : ℝ) {γ : Module.Dual (ZMod 2) G} (hγ : γ ≠ 0) :
    walshFourier (fun _ : G ↦ c) γ = 0 := by
  rw [walshFourier_apply, ← Finset.mul_sum, sum_zmod2Sign_eq_zero_of_ne hγ, mul_zero, mul_zero]

/-- Walsh–Fourier inversion:
$f(x) = \sum_{\gamma \in G^\vee} \widehat{f}(\gamma)\,\sigma(\gamma(x))$. -/
theorem sum_walshFourier_mul_zmod2Sign [Fintype (Module.Dual (ZMod 2) G)] (f : G → ℝ) (x : G) :
    ∑ γ : Module.Dual (ZMod 2) G, walshFourier f γ * zmod2Sign (γ x) = f x := by
  classical
  calc ∑ γ : Module.Dual (ZMod 2) G, walshFourier f γ * zmod2Sign (γ x)
      = (Fintype.card G : ℝ)⁻¹ *
          ∑ y : G, f y * ∑ γ : Module.Dual (ZMod 2) G, zmod2Sign (γ (y + x)) := by
        simp_rw [walshFourier_apply, mul_assoc, Finset.sum_mul, ← Finset.mul_sum]; congr 1
        rw [Finset.sum_comm]; refine Finset.sum_congr rfl fun y _ ↦ ?_
        rw [Finset.mul_sum]
        exact Finset.sum_congr rfl fun γ _ ↦ by rw [map_add, zmod2Sign_add]; ring
    _ = (Fintype.card G : ℝ)⁻¹ * ∑ y : G, if y = x then f y * (Fintype.card G : ℝ) else 0 := by
        congr 1; refine Finset.sum_congr rfl fun y _ ↦ ?_; split_ifs with hyx
        · subst hyx; rw [add_self_eq_zero_zmod2]; simp [card_dual_eq_card]
        · rw [sum_dual_zmod2Sign_eq_zero_of_ne (fun h ↦ hyx (by
            simpa [add_assoc, add_self_eq_zero_zmod2] using congrArg (· + x) h)), mul_zero]
    _ = f x := by simp [mul_comm (f x)]

/-- Plancherel identity on a finite $\mathbb{F}_2$-vector space. -/
theorem sum_walshFourier_mul_walshFourier [Fintype (Module.Dual (ZMod 2) G)] (f g : G → ℝ) :
    ∑ γ : Module.Dual (ZMod 2) G, walshFourier f γ * walshFourier g γ =
      (Fintype.card G : ℝ)⁻¹ * ∑ x : G, f x * g x := by
  calc ∑ γ : Module.Dual (ZMod 2) G, walshFourier f γ * walshFourier g γ
      = (Fintype.card G : ℝ)⁻¹ *
          ∑ x : G, (∑ γ : Module.Dual (ZMod 2) G, walshFourier f γ * zmod2Sign (γ x)) * g x := by
        simp_rw [walshFourier_apply g, ← mul_assoc, mul_comm (walshFourier f _), mul_assoc,
          ← Finset.mul_sum]; congr 1; simp_rw [Finset.mul_sum]; rw [Finset.sum_comm]
        exact Finset.sum_congr rfl fun x _ ↦ by
          rw [Finset.sum_mul]; exact Finset.sum_congr rfl fun _ _ ↦ by ring
    _ = (Fintype.card G : ℝ)⁻¹ * ∑ x : G, f x * g x := by
        congr 1; exact Finset.sum_congr rfl fun _ _ ↦ by rw [sum_walshFourier_mul_zmod2Sign]

/-- Parseval identity on a finite $\mathbb{F}_2$-vector space. -/
theorem sum_walshFourier_sq [Fintype (Module.Dual (ZMod 2) G)] (f : G → ℝ) :
    ∑ γ : Module.Dual (ZMod 2) G, (walshFourier f γ) ^ 2 =
      (Fintype.card G : ℝ)⁻¹ * ∑ x : G, (f x) ^ 2 := by
  simpa [sq] using sum_walshFourier_mul_walshFourier f f

/-- Walsh–Fourier spectral norm (Wiener algebra norm)
$\|f\|_A \coloneqq \sum_{\gamma \in G^\vee} |\widehat{f}(\gamma)|$. -/
def spectralNorm (f : G → ℝ) : ℝ :=
  have : Finite (Module.Dual (ZMod 2) G) :=
    Finite.of_injective (DFunLike.coe : Module.Dual (ZMod 2) G → G → ZMod 2) DFunLike.coe_injective
  @Finset.sum _ _ _ (@Finset.univ _ (Fintype.ofFinite _)) (fun γ ↦ |walshFourier f γ|)

lemma spectralNorm_def (f : G → ℝ) :
    spectralNorm f =
      have : Finite (Module.Dual (ZMod 2) G) :=
        Finite.of_injective (DFunLike.coe : Module.Dual (ZMod 2) G → G → ZMod 2)
          DFunLike.coe_injective
      @Finset.sum _ _ _ (@Finset.univ _ (Fintype.ofFinite _)) (fun γ ↦ |walshFourier f γ|) := rfl

lemma spectralNorm_eq_sum [inst : Fintype (Module.Dual (ZMod 2) G)] (f : G → ℝ) :
    spectralNorm f = ∑ γ : Module.Dual (ZMod 2) G, |walshFourier f γ| := by
  rw [spectralNorm_def]
  cases (Subsingleton.elim (@Fintype.ofFinite (Module.Dual (ZMod 2) G)
    (Finite.of_injective DFunLike.coe DFunLike.coe_injective)) inst); rfl

lemma spectralNorm_nonneg (f : G → ℝ) : 0 ≤ spectralNorm f := by
  let _ := fintypeDual (G := G); rw [spectralNorm_eq_sum]
  exact Finset.sum_nonneg fun _ _ ↦ abs_nonneg _

@[simp, grind =] lemma spectralNorm_zero : spectralNorm (0 : G → ℝ) = 0 := by
  let _ := fintypeDual (G := G); simp [spectralNorm_eq_sum]

@[simp, grind =] lemma spectralNorm_neg (f : G → ℝ) : spectralNorm (-f) = spectralNorm f := by
  let _ := fintypeDual (G := G); simp [spectralNorm_eq_sum]

lemma spectralNorm_smul (c : ℝ) (f : G → ℝ) : spectralNorm (c • f) = |c| * spectralNorm f := by
  let _ := fintypeDual (G := G)
  simp [spectralNorm_eq_sum, walshFourier_smul, abs_mul, Finset.mul_sum]

lemma spectralNorm_add_le (f g : G → ℝ) :
    spectralNorm (f + g) ≤ spectralNorm f + spectralNorm g := by
  let _ := fintypeDual (G := G)
  simp only [spectralNorm_eq_sum, walshFourier_add, ← Finset.sum_add_distrib]
  exact Finset.sum_le_sum fun _ _ ↦ abs_add_le _ _

lemma spectralNorm_sub_le (f g : G → ℝ) :
    spectralNorm (f - g) ≤ spectralNorm f + spectralNorm g := by
  simpa [sub_eq_add_neg, spectralNorm_neg] using spectralNorm_add_le f (-g)

@[simp] lemma spectralNorm_const (c : ℝ) : spectralNorm (fun _ : G ↦ c) = |c| := by
  let _ := fintypeDual (G := G)
  rw [spectralNorm_eq_sum, Finset.sum_eq_single (0 : Module.Dual (ZMod 2) G)
    (fun γ _ hγ ↦ by rw [walshFourier_const_of_ne c hγ, abs_zero])
    (fun h ↦ (h (Finset.mem_univ 0)).elim), walshFourier_const_zero]

/-- Pointwise values are dominated by the spectral norm: $|f(x)| \le \|f\|_A$. -/
lemma abs_apply_le_spectralNorm (f : G → ℝ) (x : G) : |f x| ≤ spectralNorm f := by
  let _ := fintypeDual (G := G)
  rw [← sum_walshFourier_mul_zmod2Sign f x, spectralNorm_eq_sum]
  exact (Finset.abs_sum_le_sum_abs _ _).trans (by simp [abs_mul])
end WalshFourier

/-! ### Boolean-Valued Functions and Signed Subspace Sums -/

section BooleanAndSubspaceSum
section
variable {α : Type*}
/-- Predicate asserting that $f \colon \alpha \to \mathbb{R}$ takes values in $\{0, 1\}$. -/
def IsBooleanValued (f : α → ℝ) : Prop := ∀ x, f x = 0 ∨ f x = 1

lemma isBooleanValued_def (f : α → ℝ) : IsBooleanValued f = (∀ x, f x = 0 ∨ f x = 1) := rfl

@[simp, grind =] lemma isBooleanValued_iff {f : α → ℝ} :
    IsBooleanValued f ↔ ∀ x, f x = 0 ∨ f x = 1 := Iff.rfl

lemma isBooleanValued_zero : IsBooleanValued (0 : α → ℝ) := fun _ ↦ Or.inl rfl

lemma isBooleanValued_one : IsBooleanValued (1 : α → ℝ) := fun _ ↦ Or.inr rfl

lemma isBooleanValued_indicator_one (s : Set α) : IsBooleanValued (s.indicator (1 : α → ℝ)) :=
  fun x ↦ by by_cases hx : x ∈ s <;> simp [hx]

lemma IsBooleanValued.nonneg {f : α → ℝ} (hf : IsBooleanValued f) (x : α) : 0 ≤ f x := by
  rcases hf x with h | h <;> simp [h]

lemma IsBooleanValued.le_one {f : α → ℝ} (hf : IsBooleanValued f) (x : α) : f x ≤ 1 := by
  rcases hf x with h | h <;> simp [h]

lemma IsBooleanValued.sq_eq_self {f : α → ℝ} (hf : IsBooleanValued f) (x : α) : f x ^ 2 = f x := by
  rcases hf x with h | h <;> simp [h]
end

section SignedSubspaceSum
variable {G : Type*} [AddCommGroup G] [Module (ZMod 2) G]

/-- Predicate asserting that $f \colon G \to \mathbb{R}$ is a signed sum of $L$ linear subspace
indicators $f = \sum_{i=1}^L \varepsilon_i \mathbf{1}_{V_i}$ with $\varepsilon_i \in \{-1, +1\}$. -/
def IsSignedSubspaceSum (L : ℕ) (f : G → ℝ) : Prop :=
  ∃ (V : Fin L → Submodule (ZMod 2) G) (ε : Fin L → ℝ),
    (∀ i, ε i = 1 ∨ ε i = -1) ∧
    f = fun x ↦ ∑ i : Fin L, ε i * (V i : Set G).indicator (1 : G → ℝ) x

lemma isSignedSubspaceSum_def (L : ℕ) (f : G → ℝ) :
    IsSignedSubspaceSum L f =
      (∃ (V : Fin L → Submodule (ZMod 2) G) (ε : Fin L → ℝ), (∀ i, ε i = 1 ∨ ε i = -1) ∧
        f = fun x ↦ ∑ i : Fin L, ε i * (V i : Set G).indicator (1 : G → ℝ) x) := rfl

@[simp, grind =] lemma isSignedSubspaceSum_iff (L : ℕ) (f : G → ℝ) :
    IsSignedSubspaceSum L f ↔
      ∃ (V : Fin L → Submodule (ZMod 2) G) (ε : Fin L → ℝ), (∀ i, ε i = 1 ∨ ε i = -1) ∧
        f = fun x ↦ ∑ i : Fin L, ε i * (V i : Set G).indicator (1 : G → ℝ) x := Iff.rfl

lemma isSignedSubspaceSum_zero : IsSignedSubspaceSum 0 (0 : G → ℝ) :=
  ⟨Fin.elim0, Fin.elim0, fun i ↦ i.elim0, by ext x; simp⟩

lemma isSignedSubspaceSum_indicator_submodule (V : Submodule (ZMod 2) G) :
    IsSignedSubspaceSum 1 ((V : Set G).indicator (1 : G → ℝ)) :=
  ⟨fun _ ↦ V, fun _ ↦ 1, fun _ ↦ Or.inl rfl, by ext x; simp⟩

lemma isSignedSubspaceSum_neg {L : ℕ} {f : G → ℝ} (hf : IsSignedSubspaceSum L f) :
    IsSignedSubspaceSum L (-f) := by
  obtain ⟨V, ε, hε, rfl⟩ := hf
  refine ⟨V, fun i ↦ -ε i, fun i ↦ ?_, by ext x; simp [Finset.sum_neg_distrib]⟩
  rcases hε i with h | h <;> [exact Or.inr (by simp [h]); exact Or.inl (by simp [h])]

lemma IsSignedSubspaceSum.add {L₁ L₂ : ℕ} {f g : G → ℝ}
    (hf : IsSignedSubspaceSum L₁ f) (hg : IsSignedSubspaceSum L₂ g) :
    IsSignedSubspaceSum (L₁ + L₂) (f + g) := by
  obtain ⟨V₁, ε₁, hε₁, rfl⟩ := hf; obtain ⟨V₂, ε₂, hε₂, rfl⟩ := hg
  refine ⟨Fin.append V₁ V₂, Fin.append ε₁ ε₂, Fin.addCases
    (fun j ↦ by simpa [Fin.append_left] using hε₁ j)
    (fun j ↦ by simpa [Fin.append_right] using hε₂ j), by
    ext x; simp [Fin.sum_univ_add, Fin.append_left, Fin.append_right]⟩

lemma IsSignedSubspaceSum.add_two {L : ℕ} {f : G → ℝ} (hf : IsSignedSubspaceSum L f) :
    IsSignedSubspaceSum (L + 2) f := by
  have h0 : IsSignedSubspaceSum 2 (0 : G → ℝ) :=
    ⟨fun _ ↦ ⊥, ![1, -1], fun i ↦ by fin_cases i <;> simp, by ext x; simp [Fin.sum_univ_two]⟩
  simpa using hf.add h0

/-- Parity-preserving monotonicity of signed subspace decomposition length ($f(0) \equiv L$
mod $2$). -/
lemma IsSignedSubspaceSum.mono {L₁ L₂ : ℕ} {f : G → ℝ} (hf : IsSignedSubspaceSum L₁ f)
    (hle : L₁ ≤ L₂) (heven : Even (L₂ - L₁)) : IsSignedSubspaceSum L₂ f := by
  obtain ⟨k, hk⟩ := heven; rw [show L₂ = L₁ + 2 * k by omega]; clear hle hk
  induction k with
  | zero => simpa using hf
  | succ k ih => simpa [Nat.mul_succ, Nat.add_assoc] using ih.add_two

lemma IsSignedSubspaceSum.smul_int {L : ℕ} {f : G → ℝ} (hf : IsSignedSubspaceSum L f) (k : ℤ) :
    IsSignedSubspaceSum (k.natAbs * L) ((k : ℝ) • f) := by
  have hnat : ∀ n : ℕ, IsSignedSubspaceSum (n * L) ((n : ℝ) • f) := fun n ↦ by
    induction n with
    | zero => simpa using isSignedSubspaceSum_zero (G := G)
    | succ n ih =>
      rw [show ((n + 1 : ℕ) : ℝ) • f = (n : ℝ) • f + f by ext x; simp [add_mul], Nat.succ_mul]
      exact ih.add hf
  cases k with
  | ofNat n => simpa using hnat n
  | negSucc n =>
    rw [show ((Int.negSucc n : ℤ) : ℝ) • f = -(((n + 1 : ℕ) : ℝ) • f) by
      ext x; simp [Int.cast_negSucc]; ring]
    simpa [Int.natAbs_negSucc] using isSignedSubspaceSum_neg (hnat (n + 1))

lemma isSignedSubspaceSum_indicator_vadd_submodule_of_mem (V : Submodule (ZMod 2) G) {x : G}
    (hx : x ∈ V) : IsSignedSubspaceSum 1 ((x +ᵥ (V : Set G)).indicator (1 : G → ℝ)) := by
  rw [show x +ᵥ (V : Set G) = (V : Set G) by
    ext y; simp only [Set.mem_vadd_set, SetLike.mem_coe, vadd_eq_add]
    exact ⟨by rintro ⟨v, hv, rfl⟩; exact V.add_mem hx hv, fun hy ↦
      ⟨x + y, V.add_mem hx hy, by rw [← add_assoc, add_self_eq_zero_zmod2, zero_add]⟩⟩]
  exact isSignedSubspaceSum_indicator_submodule V

lemma isSignedSubspaceSum_indicator_vadd_submodule_of_notMem (V : Submodule (ZMod 2) G) {x : G}
    (hx : x ∉ V) : IsSignedSubspaceSum 2 ((x +ᵥ (V : Set G)).indicator (1 : G → ℝ)) := by
  have hdisj : Disjoint (V : Set G) (x +ᵥ (V : Set G)) := by
    rw [Set.disjoint_left]; rintro y hy ⟨v, hv, rfl⟩
    exact hx (by rw [show x = x + v - v by abel]; exact V.sub_mem hy hv)
  rw [show (x +ᵥ (V : Set G)).indicator (1 : G → ℝ) =
      ((V ⊔ Submodule.span (ZMod 2) {x} : Submodule (ZMod 2) G) : Set G).indicator (1 : G → ℝ) +
        -(V : Set G).indicator (1 : G → ℝ) by
    rw [spanSingletonSup_eq_union_vadd]
    ext y; rw [Pi.add_apply, Pi.neg_apply, Set.indicator_union_of_disjoint hdisj]; ring]
  exact (isSignedSubspaceSum_indicator_submodule _).add
    (isSignedSubspaceSum_neg (isSignedSubspaceSum_indicator_submodule V))

/-- Every affine coset indicator $\mathbf{1}_{x + V}$ is a signed sum of at most $2$ subspace
indicators. -/
lemma isSignedSubspaceSum_indicator_vadd_submodule (V : Submodule (ZMod 2) G) (x : G) :
    ∃ L ≤ 2, IsSignedSubspaceSum L ((x +ᵥ (V : Set G)).indicator (1 : G → ℝ)) := by
  by_cases hx : x ∈ V
  · exact ⟨1, by omega, isSignedSubspaceSum_indicator_vadd_submodule_of_mem V hx⟩
  · exact ⟨2, le_rfl, isSignedSubspaceSum_indicator_vadd_submodule_of_notMem V hx⟩
end SignedSubspaceSum
end BooleanAndSubspaceSum

/-! ### Hyperplane Spectral-Norm Drop and Shpilka–Tal–Volk Theorem -/

section ShpilkaTalVolk
section Hyperplane
variable {G : Type u} [AddCommGroup G] [Module (ZMod 2) G]

private def hyperplaneEquiv (γ₀ : Module.Dual (ZMod 2) G) (a : G) (ha : γ₀ a = 1) :
    G ≃ₗ[ZMod 2] LinearMap.ker γ₀ × ZMod 2 where
  toFun x := (⟨x + γ₀ x • a, by
    rw [LinearMap.mem_ker, map_add, map_smul, ha, smul_eq_mul, mul_one]
    exact add_self_eq_zero_zmod2 (γ₀ x)⟩, γ₀ x)
  map_add' _ _ := Prod.ext (Subtype.ext (by simp [add_smul]; abel)) (by simp)
  map_smul' _ _ := Prod.ext (Subtype.ext (by simp [smul_add, mul_smul])) (by simp)
  invFun p := (p.1 : G) + p.2 • a
  left_inv x := by dsimp only; rw [add_assoc, add_self_eq_zero_zmod2, add_zero]
  right_inv := fun ⟨⟨y, hy⟩, c⟩ ↦ by
    rw [LinearMap.mem_ker] at hy; refine Prod.ext (Subtype.ext ?_) (by simp [hy, ha])
    simp only [map_add, hy, map_smul, ha, smul_eq_mul, mul_one, zero_add]
    rw [add_assoc, add_self_eq_zero_zmod2, add_zero]

private def dualHyperplaneEquiv (γ₀ : Module.Dual (ZMod 2) G) (a : G) (ha : γ₀ a = 1) :
    Module.Dual (ZMod 2) G ≃ Module.Dual (ZMod 2) (LinearMap.ker γ₀) × ZMod 2 where
  toFun γ := (γ.comp (LinearMap.ker γ₀).subtype, γ a)
  invFun p := (p.1.comp (LinearMap.fst (ZMod 2) (LinearMap.ker γ₀) (ZMod 2))).comp
    (hyperplaneEquiv γ₀ a ha).toLinearMap + p.2 • γ₀
  left_inv γ := LinearMap.ext fun x ↦ by
    change γ (x + γ₀ x • a) + γ a * γ₀ x = γ x
    rw [map_add, map_smul, smul_eq_mul, mul_comm (γ a), add_assoc, add_self_eq_zero_zmod2, add_zero]
  right_inv := fun ⟨η, c⟩ ↦ Prod.ext (LinearMap.ext fun y ↦ by
    have hy : γ₀ y = 0 := y.property; change η (hyperplaneEquiv γ₀ a ha (y : G)).1 + c * γ₀ y = η y
    rw [hy, mul_zero, add_zero, show (hyperplaneEquiv γ₀ a ha (y : G)).1 = y from
      Subtype.ext (by simp [hyperplaneEquiv, hy])]) (by
    change η (hyperplaneEquiv γ₀ a ha a).1 + c * γ₀ a = c
    rw [show (hyperplaneEquiv γ₀ a ha a).1 = 0 from
      Subtype.ext (by simp [hyperplaneEquiv, ha, add_self_eq_zero_zmod2]),
      map_zero, ha, mul_one, zero_add])

private lemma finrank_ker_dual_succ [Finite G] (γ₀ : Module.Dual (ZMod 2) G) (a : G)
    (ha : γ₀ a = 1) :
    Module.finrank (ZMod 2) (LinearMap.ker γ₀) + 1 = Module.finrank (ZMod 2) G := by
  have h1 := (hyperplaneEquiv γ₀ a ha).finrank_eq
  rw [Module.finrank_prod, Module.finrank_self] at h1; exact h1.symm

private lemma walshFourier_ker_add_sub [Fintype G] (γ₀ : Module.Dual (ZMod 2) G) (a : G)
    (ha : γ₀ a = 1) [Fintype (LinearMap.ker γ₀)] (h : G → ℝ) (γ : Module.Dual (ZMod 2) G) :
    walshFourier h γ + walshFourier h (γ + γ₀) =
      walshFourier (fun y : LinearMap.ker γ₀ ↦ h y) (γ.comp (LinearMap.ker γ₀).subtype) ∧
    walshFourier h γ - walshFourier h (γ + γ₀) = zmod2Sign (γ a) *
      walshFourier (fun y : LinearMap.ker γ₀ ↦ h (a + y)) (γ.comp (LinearMap.ker γ₀).subtype) := by
  have hcard : (Fintype.card G : ℝ) = 2 * (Fintype.card (LinearMap.ker γ₀) : ℝ) := by
    have hc := Fintype.card_congr (hyperplaneEquiv γ₀ a ha).toEquiv
    rw [Fintype.card_prod, ZMod.card, mul_comm] at hc; exact_mod_cast hc
  have hcomb : ∀ s : ℝ, walshFourier h γ + s * walshFourier h (γ + γ₀) =
      (2 * (Fintype.card (LinearMap.ker γ₀) : ℝ))⁻¹ * ∑ y : LinearMap.ker γ₀,
        ((1 + s) * (h y * zmod2Sign (γ y)) +
          (1 - s) * zmod2Sign (γ a) * (h (a + y) * zmod2Sign (γ y))) := fun s ↦ by
    rw [walshFourier_apply, walshFourier_apply, hcard, ← mul_assoc, mul_comm s, mul_assoc,
      ← mul_add, Finset.mul_sum, ← Finset.sum_add_distrib]; congr 1
    have hsymm : ∀ x, ((hyperplaneEquiv γ₀ a ha x).1 : G) + (hyperplaneEquiv γ₀ a ha x).2 • a = x :=
      (hyperplaneEquiv γ₀ a ha).symm_apply_apply
    rw [Fintype.sum_equiv (hyperplaneEquiv γ₀ a ha).toEquiv _ (fun p ↦
      h ((p.1 : G) + p.2 • a) * zmod2Sign (γ ((p.1 : G) + p.2 • a)) +
        s * (h ((p.1 : G) + p.2 • a) * zmod2Sign ((γ + γ₀) ((p.1 : G) + p.2 • a))))
      (fun x ↦ by dsimp only [LinearEquiv.coe_toEquiv]; rw [hsymm x]), Fintype.sum_prod_type]
    refine Finset.sum_congr rfl fun y _ ↦ ?_
    have hy : γ₀ y = 0 := y.property
    rw [sum_zmod2]; simp only [zero_smul, add_zero, one_smul, LinearMap.add_apply, map_add,
      hy, ha, add_zero, add_comm (y : G) a, zmod2Sign_add, zmod2Sign_one]; ring
  constructor
  · have h1 := hcomb 1; simp only [one_mul, sub_self, zero_mul, add_zero, ← Finset.mul_sum] at h1
    rw [h1, walshFourier_apply]; simp only [LinearMap.comp_apply, Submodule.coe_subtype]
    norm_num; field_simp
  · have hm := hcomb (-1)
    simp only [neg_one_mul, ← sub_eq_add_neg, sub_self, zero_mul, zero_add, sub_neg_eq_add,
      show (1 : ℝ) + 1 = 2 by norm_num, mul_assoc, ← Finset.mul_sum] at hm
    rw [hm, walshFourier_apply]; simp only [LinearMap.comp_apply, Submodule.coe_subtype]; field_simp

private lemma two_mul_spectralNorm_ker [Fintype G] [Fintype (Module.Dual (ZMod 2) G)]
    (γ₀ : Module.Dual (ZMod 2) G) (a : G) (ha : γ₀ a = 1)
    [Fintype (LinearMap.ker γ₀)] (h : G → ℝ) :
    2 * spectralNorm (fun y : LinearMap.ker γ₀ ↦ h y) =
      ∑ γ : Module.Dual (ZMod 2) G, |walshFourier h γ + walshFourier h (γ + γ₀)| ∧
    2 * spectralNorm (fun y : LinearMap.ker γ₀ ↦ h (a + y)) =
      ∑ γ : Module.Dual (ZMod 2) G, |walshFourier h γ - walshFourier h (γ + γ₀)| := by
  let _ := fintypeDual (G := LinearMap.ker γ₀)
  have hcomp : ∀ (η : Module.Dual (ZMod 2) (LinearMap.ker γ₀)) (c : ZMod 2),
      ((dualHyperplaneEquiv γ₀ a ha).symm (η, c)).comp (LinearMap.ker γ₀).subtype = η := fun η c ↦
    congrArg Prod.fst ((dualHyperplaneEquiv γ₀ a ha).apply_symm_apply (η, c))
  have haux : ∀ (g : LinearMap.ker γ₀ → ℝ) (F : Module.Dual (ZMod 2) G → ℝ),
      (∀ γ, |F γ| = |walshFourier g (γ.comp (LinearMap.ker γ₀).subtype)|) →
      2 * spectralNorm g = ∑ γ, |F γ| := fun g F hF ↦ by
    rw [spectralNorm_eq_sum, Fintype.sum_equiv (dualHyperplaneEquiv γ₀ a ha) (fun γ ↦ |F γ|)
      (fun p ↦ |F ((dualHyperplaneEquiv γ₀ a ha).symm p)|) (fun _ ↦ by rw [Equiv.symm_apply_apply]),
      Fintype.sum_prod_type, Finset.mul_sum]
    exact (Finset.sum_congr rfl fun η _ ↦ by
      rw [sum_zmod2, hF, hF, hcomp η 0, hcomp η 1, two_mul]).symm
  exact ⟨haux _ _ fun γ ↦ by rw [(walshFourier_ker_add_sub γ₀ a ha h γ).1],
    haux _ _ fun γ ↦ by
      rw [(walshFourier_ker_add_sub γ₀ a ha h γ).2, abs_mul, abs_zmod2Sign, one_mul]⟩

private lemma sum_walshFourier_mul_shift_eq_zero [Fintype G] [Fintype (Module.Dual (ZMod 2) G)]
    {h : G → ℝ} (hh : ∀ x, h x ^ 2 = 1) {γ₀ : Module.Dual (ZMod 2) G} (hγ₀ : γ₀ ≠ 0) :
    ∑ γ : Module.Dual (ZMod 2) G, walshFourier h γ * walshFourier h (γ + γ₀) = 0 := by
  simp_rw [show ∀ γ, walshFourier h (γ + γ₀) =
      walshFourier (fun x ↦ h x * zmod2Sign (γ₀ x)) γ from fun γ ↦ by
    simp only [walshFourier_apply]; congr 1
    exact Finset.sum_congr rfl fun _ _ ↦ by rw [LinearMap.add_apply, zmod2Sign_add]; ring]
  rw [sum_walshFourier_mul_walshFourier]
  simp_rw [show ∀ x : G, h x * (h x * zmod2Sign (γ₀ x)) = zmod2Sign (γ₀ x) from fun x ↦ by
    rw [← mul_assoc, ← sq, hh x, one_mul]]
  rw [sum_zmod2Sign_eq_zero_of_ne hγ₀, mul_zero]

private lemma real_abs_add_drop_ge {α u v : ℝ} (hu : |u| ≤ α) (hv : |v| ≤ α) :
    |u * v| - u * v ≤ α * (|u| + |v| - |u + v|) := by
  rcases abs_cases u with ⟨_, _⟩ | ⟨_, _⟩ <;> rcases abs_cases v with ⟨_, _⟩ | ⟨_, _⟩ <;>
    rcases abs_cases (u + v) with ⟨_, _⟩ | ⟨_, _⟩ <;>
    rcases abs_cases (u * v) with ⟨_, _⟩ | ⟨_, _⟩ <;> nlinarith

private lemma real_abs_add_sub_drop_eq (u v : ℝ) :
    (|u| + |v| - |u + v|) + (|u| + |v| - |u - v|) = 2 * min |u| |v| := by
  rcases abs_cases u with ⟨_, _⟩ | ⟨_, _⟩ <;> rcases abs_cases v with ⟨_, _⟩ | ⟨_, _⟩ <;>
    rcases abs_cases (u + v) with ⟨_, _⟩ | ⟨_, _⟩ <;>
    rcases abs_cases (u - v) with ⟨_, _⟩ | ⟨_, _⟩ <;>
    rcases min_cases |u| |v| with ⟨_, _⟩ | ⟨_, _⟩ <;> linarith

private lemma real_mul_min_ge {β u v : ℝ} (hu : |u| ≤ β) (hv : |v| ≤ β) :
    |u * v| ≤ β * min |u| |v| := by
  rw [abs_mul]; rcases le_total |u| |v| with h | h
  · rw [min_eq_left h, mul_comm β]; exact mul_le_mul_of_nonneg_left hv (abs_nonneg u)
  · rw [min_eq_right h]; exact mul_le_mul_of_nonneg_right hu (abs_nonneg v)

private lemma hyperplane_spectralNorm_drop [Fintype G] {h : G → ℝ} (hh : ∀ x, h x ^ 2 = 1)
    {γ₁ γ₂ : Module.Dual (ZMod 2) G} (hne : γ₁ ≠ γ₂)
    (hmax₁ : ∀ γ, |walshFourier h γ| ≤ |walshFourier h γ₁|)
    (hmax₂ : ∀ γ, γ ≠ γ₁ → |walshFourier h γ| ≤ |walshFourier h γ₂|)
    (hβpos : 0 < |walshFourier h γ₂|) :
    let γ₀ := γ₁ + γ₂
    ∃ a : G, γ₀ a = 1 ∧ ∀ [Fintype (LinearMap.ker γ₀)],
      let M₀ := spectralNorm (fun y : LinearMap.ker γ₀ ↦ h y)
      let M₁ := spectralNorm (fun y : LinearMap.ker γ₀ ↦ h (a + y))
      M₀ ≤ spectralNorm h - 2 * |walshFourier h γ₂| ∧
      M₁ ≤ spectralNorm h - 2 * |walshFourier h γ₂| ∧
      M₀ + M₁ ≤ 2 * spectralNorm h - 2 * |walshFourier h γ₁| := by
  classical
  let _ := fintypeDual (G := G); intro γ₀
  have hγ₀ : γ₀ ≠ 0 := fun h0 ↦ hne (by
    simpa [γ₀, add_assoc, add_self_eq_zero_zmod2] using congrArg (· + γ₂) h0)
  obtain ⟨a, ha⟩ : ∃ a : G, γ₀ a = 1 := by
    by_contra hc; push Not at hc
    exact hγ₀ (LinearMap.ext fun x ↦ (zmod2_eq_zero_or_one (γ₀ x)).resolve_right (hc x))
  refine ⟨a, ha, ?_⟩; intro _ M₀ M₁
  set u := fun γ ↦ walshFourier h γ; set v := fun γ ↦ walshFourier h (γ + γ₀)
  set α : ℝ := |u γ₁|; set β : ℝ := |u γ₂|
  have hαpos : 0 < α := lt_of_lt_of_le hβpos (hmax₁ γ₂)
  have hsum_u : ∑ γ, |u γ| = spectralNorm h := (spectralNorm_eq_sum h).symm
  have hsum_v : ∑ γ, |v γ| = spectralNorm h :=
    (Fintype.sum_equiv (Equiv.addRight γ₀) _ _ fun _ ↦ rfl).trans hsum_u
  have hker := two_mul_spectralNorm_ker γ₀ a ha h
  have hdrop0 : 2 * (spectralNorm h - M₀) = ∑ γ, (|u γ| + |v γ| - |u γ + v γ|) := by
    rw [Finset.sum_sub_distrib, Finset.sum_add_distrib, hsum_u, hsum_v, ← hker.1]; ring
  have hdrop1 : 2 * (spectralNorm h - M₁) = ∑ γ, (|u γ| + |v γ| - |u γ - v γ|) := by
    rw [Finset.sum_sub_distrib, Finset.sum_add_distrib, hsum_u, hsum_v, ← hker.2]; ring
  have huv0 : ∑ γ, u γ * v γ = 0 := sum_walshFourier_mul_shift_eq_zero hh hγ₀
  have hv1 : v γ₁ = u γ₂ := by simp [u, v, γ₀, ← add_assoc, add_self_eq_zero_zmod2]
  have hv2 : v γ₂ = u γ₁ := by simp [u, v, γ₀, add_comm γ₁ γ₂, ← add_assoc, add_self_eq_zero_zmod2]
  let S : Finset (Module.Dual (ZMod 2) G) := {γ₁, γ₂}
  have hcomp_abs : 2 * (α * β) ≤ ∑ γ ∈ Finset.univ \ S, |u γ * v γ| := by
    have hcs : ∑ γ ∈ Finset.univ \ S, u γ * v γ = -(2 * (u γ₁ * u γ₂)) := by
      have := Finset.sum_sdiff (Finset.subset_univ S) (f := fun γ ↦ u γ * v γ)
      rw [Finset.sum_pair hne, hv1, hv2] at this; linarith
    rw [show 2 * (α * β) = |∑ γ ∈ Finset.univ \ S, u γ * v γ| by
      rw [hcs, abs_neg, abs_mul, abs_of_nonneg (by norm_num : (0 : ℝ) ≤ 2), abs_mul]]
    exact Finset.abs_sum_le_sum_abs _ _
  have hall_abs : 4 * (α * β) ≤ ∑ γ, |u γ * v γ| := by
    have := Finset.sum_sdiff (Finset.subset_univ S) (f := fun γ ↦ |u γ * v γ|)
    rw [Finset.sum_pair hne, hv1, hv2, abs_mul, abs_mul] at this; linarith
  refine ⟨?_, ?_, ?_⟩
  · have hle : ∑ γ, (|u γ * v γ| - u γ * v γ) ≤ α * (2 * (spectralNorm h - M₀)) := by
      rw [hdrop0, Finset.mul_sum]
      exact Finset.sum_le_sum fun γ _ ↦ real_abs_add_drop_ge (hmax₁ γ) (hmax₁ (γ + γ₀))
    rw [Finset.sum_sub_distrib, huv0, sub_zero] at hle; nlinarith
  · have hle : ∑ γ, (|u γ * v γ| + u γ * v γ) ≤ α * (2 * (spectralNorm h - M₁)) := by
      rw [hdrop1, Finset.mul_sum]; exact Finset.sum_le_sum fun γ _ ↦ by
        simpa [sub_eq_add_neg, mul_neg, abs_neg] using
          real_abs_add_drop_ge (hmax₁ γ) (v := -v γ) (by simpa using hmax₁ (γ + γ₀))
    rw [Finset.sum_add_distrib, huv0, add_zero] at hle; nlinarith
  · have htot : (spectralNorm h - M₀) + (spectralNorm h - M₁) = ∑ γ, min |u γ| |v γ| := by
      have : 2 * (spectralNorm h - M₀) + 2 * (spectralNorm h - M₁) = 2 * ∑ γ, min |u γ| |v γ| := by
        rw [hdrop0, hdrop1, ← Finset.sum_add_distrib, Finset.mul_sum]
        exact Finset.sum_congr rfl fun γ _ ↦ real_abs_add_sub_drop_eq (u γ) (v γ)
      linarith
    have hmin_ge : 2 * (α * β) ≤ β * ∑ γ ∈ Finset.univ \ S, min |u γ| |v γ| := by
      rw [Finset.mul_sum]; refine le_trans hcomp_abs (Finset.sum_le_sum fun γ hγ ↦ ?_)
      simp only [Finset.mem_sdiff, Finset.mem_univ, true_and, S, Finset.mem_insert,
        Finset.mem_singleton, not_or] at hγ
      refine real_mul_min_ge (hmax₂ γ hγ.1) (hmax₂ (γ + γ₀) fun heq ↦ hγ.2 ?_)
      have h1 := congrArg (· + γ₀) heq
      simp only [γ₀, add_assoc, add_self_eq_zero_zmod2, add_zero] at h1
      simpa [← add_assoc, add_self_eq_zero_zmod2] using h1
    have := Finset.sum_le_univ_sum_of_nonneg (s := Finset.univ \ S)
      (f := fun γ ↦ min |u γ| |v γ|) fun _ ↦ le_min (abs_nonneg _) (abs_nonneg _)
    nlinarith

private def IsCosetSum (K : ℕ) (f : G → ℝ) : Prop :=
  ∃ (a : Fin K → G) (V : Fin K → Submodule (ZMod 2) G),
    f = fun x ↦ ∑ i : Fin K, (a i +ᵥ (V i : Set G)).indicator (1 : G → ℝ) x

private lemma isCosetSum_lift {γ₀ : Module.Dual (ZMod 2) G} {b : G} {f : G → ℝ} {K : ℕ}
    (hf : IsCosetSum K (fun y : LinearMap.ker γ₀ ↦ f (b + y))) :
    ∃ (a' : Fin K → G) (V' : Fin K → Submodule (ZMod 2) G), ∀ x : G,
      ∑ i : Fin K, (a' i +ᵥ (V' i : Set G)).indicator (1 : G → ℝ) x =
        if γ₀ x = γ₀ b then f x else 0 := by
  let H := LinearMap.ker γ₀; obtain ⟨a, V, hEq⟩ := hf
  refine ⟨fun i ↦ b + (a i : G), fun i ↦ (V i).map H.subtype, fun x ↦ ?_⟩
  have hmem : ∀ i, x ∈ (b + (a i : G)) +ᵥ (((V i).map H.subtype : Submodule (ZMod 2) G) : Set G) ↔
      ∃ v ∈ V i, b + (a i : G) + (v : G) = x := fun i ↦ by
    simp only [Set.mem_vadd_set, SetLike.mem_coe, Submodule.mem_map, Submodule.coe_subtype,
      vadd_eq_add]
    exact ⟨by rintro ⟨_, ⟨v, hv, rfl⟩, rfl⟩; exact ⟨v, hv, rfl⟩,
      by rintro ⟨v, hv, rfl⟩; exact ⟨v, ⟨v, hv, rfl⟩, rfl⟩⟩
  split_ifs with hxb
  · let y : H := ⟨b + x, by rw [LinearMap.mem_ker, map_add, hxb]; exact add_self_eq_zero_zmod2 _⟩
    have hy := congrFun hEq y
    rw [show b + (y : G) = x by simp [y, ← add_assoc, add_self_eq_zero_zmod2]] at hy
    rw [hy]; refine Finset.sum_congr rfl fun i _ ↦ ?_
    have hiff : x ∈ (b + (a i : G)) +ᵥ (((V i).map H.subtype : Submodule (ZMod 2) G) : Set G) ↔
        y ∈ a i +ᵥ (V i : Set H) := by
      rw [hmem, Set.mem_vadd_set]; refine ⟨fun ⟨v, hv, hxy⟩ ↦ ⟨v, hv, Subtype.ext ?_⟩,
        fun ⟨v, hv, hyv⟩ ↦ ⟨v, hv, ?_⟩⟩
      · change (a i : G) + (v : G) = b + x
        rw [← hxy, ← add_assoc, ← add_assoc, add_self_eq_zero_zmod2, zero_add]
      · rw [add_assoc, show (a i : G) + (v : G) = b + x from congrArg Subtype.val hyv,
          ← add_assoc, add_self_eq_zero_zmod2, zero_add]
    by_cases hm : y ∈ a i +ᵥ (V i : Set H)
    · rw [Set.indicator_of_mem (hiff.mpr hm), Set.indicator_of_mem hm]; rfl
    · rw [Set.indicator_of_notMem (mt hiff.mp hm), Set.indicator_of_notMem hm]
  · exact Finset.sum_eq_zero fun i _ ↦ Set.indicator_of_notMem (fun hx' ↦ by
      obtain ⟨v, _, rfl⟩ := (hmem i).mp hx'
      exact hxb (by simp [map_add, LinearMap.mem_ker.mp (a i).property,
        LinearMap.mem_ker.mp v.property])) _

private lemma isCosetSum_of_hyperplane {γ₀ : Module.Dual (ZMod 2) G} {a : G} (ha : γ₀ a = 1)
    {f : G → ℝ} {K₀ K₁ : ℕ} (hf₀ : IsCosetSum K₀ (fun y : LinearMap.ker γ₀ ↦ f y))
    (hf₁ : IsCosetSum K₁ (fun y : LinearMap.ker γ₀ ↦ f (a + y))) : IsCosetSum (K₀ + K₁) f := by
  obtain ⟨a₀, V₀, h0⟩ := isCosetSum_lift (b := (0 : G)) (by simpa using hf₀)
  obtain ⟨a₁, V₁, h1⟩ := isCosetSum_lift (b := a) hf₁
  exact ⟨Fin.append a₀ a₁, Fin.append V₀ V₁, by
    ext x; rw [Fin.sum_univ_add]
    simp only [Fin.append_left, Fin.append_right, h0 x, h1 x, map_zero, ha]
    rcases zmod2_eq_zero_or_one (γ₀ x) with hx | hx <;> simp [hx]⟩

private lemma isCosetSum_of_char {f : G → ℝ} (hf : IsBooleanValued f) (c : ℝ)
    (γ₁ : Module.Dual (ZMod 2) G) (hchar : ∀ x, 1 - 2 * f x = c * zmod2Sign (γ₁ x)) :
    ∃ K ≤ 1, IsCosetSum K f := by
  have hc : c = 1 ∨ c = -1 := by
    have h0 := hchar 0; rw [map_zero, zmod2Sign_zero, mul_one] at h0
    rcases hf 0 with hf0 | hf0 <;> [exact Or.inl (by linarith); exact Or.inr (by linarith)]
  have hcoset : ∀ (t : ZMod 2) (a : G), γ₁ a = t →
      (∀ x, f x = if γ₁ x = t then 1 else 0) → IsCosetSum 1 f := fun t a ha hft ↦ by
    refine ⟨fun _ ↦ a, fun _ ↦ LinearMap.ker γ₁, ?_⟩
    ext x; simp only [Finset.univ_unique, Fin.default_eq_zero, Finset.sum_singleton, hft x]
    have hiff : x ∈ a +ᵥ ((LinearMap.ker γ₁ : Submodule (ZMod 2) G) : Set G) ↔ γ₁ x = t := by
      simp only [Set.mem_vadd_set, SetLike.mem_coe, LinearMap.mem_ker, vadd_eq_add]
      exact ⟨by rintro ⟨y, hy, rfl⟩; simp [map_add, ha, hy], fun hx ↦
        ⟨a + x, by rw [map_add, ha, hx]; exact add_self_eq_zero_zmod2 t,
          by rw [← add_assoc, add_self_eq_zero_zmod2, zero_add]⟩⟩
    simp only [Set.indicator, hiff, Pi.one_apply]
  rcases hc with rfl | rfl
  · by_cases hγ₁0 : γ₁ = 0
    · exact ⟨0, Nat.zero_le 1, Fin.elim0, Fin.elim0, by
        ext x; have hx := hchar x; rw [hγ₁0] at hx; simp at hx ⊢; linarith⟩
    · obtain ⟨a, ha0⟩ : ∃ a, γ₁ a ≠ 0 := by
        by_contra h; push Not at h; exact hγ₁0 (LinearMap.ext h)
      exact ⟨1, le_rfl, hcoset 1 a ((zmod2_eq_zero_or_one (γ₁ a)).resolve_left ha0) fun x ↦ by
        have hx := hchar x
        rcases zmod2_eq_zero_or_one (γ₁ x) with hγx | hγx <;> simp [hγx] at hx ⊢ <;> linarith⟩
  · exact ⟨1, le_rfl, hcoset 0 0 (map_zero γ₁) fun x ↦ by
      have hx := hchar x
      rcases zmod2_eq_zero_or_one (γ₁ x) with hγx | hγx <;> simp [hγx] at hx ⊢ <;> linarith⟩

private lemma exists_isSignedSubspaceSum_of_isCosetSum {K : ℕ} {f : G → ℝ} (hf : IsCosetSum K f) :
    ∃ L ≤ 2 * K, IsSignedSubspaceSum L f := by
  obtain ⟨a, V, rfl⟩ := hf
  induction K with
  | zero => exact ⟨0, by simp, by convert isSignedSubspaceSum_zero (G := G) using 1; ext x; simp⟩
  | succ K ih =>
    obtain ⟨L₁, hL₁, hg₁⟩ := ih (fun i ↦ a i.castSucc) (fun i ↦ V i.castSucc)
    obtain ⟨L₂, hL₂, hg₂⟩ := isSignedSubspaceSum_indicator_vadd_submodule (V (Fin.last K))
      (a (Fin.last K))
    exact ⟨L₁ + L₂, by omega, by convert hg₁.add hg₂ using 1; ext x; simp [Fin.sum_univ_castSucc]⟩
end Hyperplane

private def stvBound (n : ℕ) (M : ℝ) : ℝ :=
  (2 : ℝ) ^ (2 * M ^ 2) * ((n + 1 : ℕ) : ℝ) ^ (4 * M)

private lemma stvBound_mono {n : ℕ} {M₁ M₂ : ℝ} (h0 : 0 ≤ M₁) (hle : M₁ ≤ M₂) :
    stvBound n M₁ ≤ stvBound n M₂ :=
  mul_le_mul (Real.rpow_le_rpow_of_exponent_le (by norm_num) (by nlinarith))
    (Real.rpow_le_rpow_of_exponent_le (by exact_mod_cast Nat.succ_pos n) (by linarith))
    (by positivity) (by positivity)

private lemma stvBound_ge_one {n : ℕ} {M : ℝ} (hM : 0 ≤ M) : 1 ≤ stvBound n M :=
  one_le_mul_of_one_le_of_one_le (Real.one_le_rpow (by norm_num) (by positivity))
    (Real.one_le_rpow (by exact_mod_cast Nat.succ_pos n) (by linarith))

private lemma stvBound_step_balanced (n : ℕ) {M : ℝ} (hM : 1 < M) :
    2 * stvBound n (M - 1 / M) ≤ stvBound (n + 1) M := by
  set M' := M - 1 / M; have hinv_pos : 0 ≤ 1 / M := by positivity
  have hinv_le : 1 / M ≤ 1 := (div_le_one (by linarith)).mpr hM.le
  have hM'sq : M' ^ 2 ≤ M ^ 2 - 1 := by
    have : M * (1 / M) = 1 := mul_one_div_cancel (by linarith); nlinarith
  unfold stvBound; rw [← mul_assoc]; refine mul_le_mul ?_ ?_ (by positivity) (by positivity)
  · rw [← Real.rpow_one_add' (by norm_num : (0 : ℝ) ≤ 2) (by positivity)]
    exact Real.rpow_le_rpow_of_exponent_le (by norm_num) (by linarith)
  · exact le_trans
      (Real.rpow_le_rpow (by positivity) (by exact_mod_cast Nat.le_succ _) (by linarith))
      (Real.rpow_le_rpow_of_exponent_le (by exact_mod_cast Nat.succ_pos _) (by linarith))

private lemma stvBound_step_heavy (n : ℕ) {M : ℝ} (hM : 1 < M) :
    stvBound n M + stvBound n (M - 1 / 2) ≤ stvBound (n + 1) M := by
  unfold stvBound; set b : ℝ := ((n + 1 : ℕ) : ℝ); set c : ℝ := ((n + 1 + 1 : ℕ) : ℝ)
  have hb_pos : 0 < b := Nat.cast_pos.mpr (Nat.succ_pos n)
  have hc_pos : 0 < c := Nat.cast_pos.mpr (Nat.succ_pos _)
  have hcb : c = b + 1 := by simp only [b, c]; push_cast; ring
  have hterm1 : (2 : ℝ) ^ (2 * M ^ 2) * b ^ (4 * M) ≤
      (b / c) ^ 2 * ((2 : ℝ) ^ (2 * M ^ 2) * c ^ (4 * M)) := by
    have hdiv := Real.rpow_le_rpow_of_exponent_ge (div_pos hb_pos hc_pos)
      ((div_le_one hc_pos).mpr (by linarith)) (show (2 : ℝ) ≤ 4 * M by linarith)
    rw [Real.div_rpow hb_pos.le hc_pos.le, Real.rpow_two] at hdiv
    have := mul_le_mul_of_nonneg_left ((div_le_iff₀ (Real.rpow_pos_of_pos hc_pos _)).mp hdiv)
      (by positivity : 0 ≤ (2 : ℝ) ^ (2 * M ^ 2)); linarith
  have hterm2 : (2 : ℝ) ^ (2 * (M - 1 / 2) ^ 2) * b ^ (4 * (M - 1 / 2)) ≤
      (1 / c) ^ 2 * ((2 : ℝ) ^ (2 * M ^ 2) * c ^ (4 * M)) := by
    have hsub : c ^ (4 * (M - 1 / 2)) = (1 / c) ^ 2 * c ^ (4 * M) := by
      rw [show 4 * (M - 1 / 2) = 4 * M - 2 by ring, Real.rpow_sub hc_pos, Real.rpow_two]; field_simp
    have := mul_le_mul (Real.rpow_le_rpow_of_exponent_le (by norm_num : (1 : ℝ) ≤ 2)
        (show 2 * (M - 1 / 2) ^ 2 ≤ 2 * M ^ 2 by nlinarith))
      (le_trans (Real.rpow_le_rpow hb_pos.le (by linarith) (by linarith)) hsub.le)
      (by positivity) (by positivity); linarith
  have hfrac : (b / c) ^ 2 + (1 / c) ^ 2 ≤ 1 := by
    rw [div_pow, div_pow, ← add_div, div_le_one (sq_pos_of_pos hc_pos), hcb]; nlinarith
  nlinarith [show 0 ≤ (2 : ℝ) ^ (2 * M ^ 2) * c ^ (4 * M) by positivity]

private lemma exists_cosetSum_of_isBooleanValued :
    ∀ (n : ℕ) {G : Type u} [AddCommGroup G] [Module (ZMod 2) G] [Fintype G],
      Module.finrank (ZMod 2) G = n → ∀ (f : G → ℝ), IsBooleanValued f →
        ∃ K : ℕ, IsCosetSum K f ∧ (K : ℝ) ≤ stvBound n (spectralNorm (fun x ↦ 1 - 2 * f x)) := by
  intro n; induction n with
  | zero =>
    intro G _ _ _ hfin f hf
    have hsub : Subsingleton G := Fintype.card_le_one_iff_subsingleton.mp
      (le_of_eq (by rw [card_eq_two_pow_finrank, hfin]; norm_num))
    have h1 := stvBound_ge_one (n := 0) (spectralNorm_nonneg (fun x ↦ 1 - 2 * f x))
    rcases hf 0 with h0 | h0
    · exact ⟨0, ⟨Fin.elim0, Fin.elim0, by ext x; rw [Subsingleton.elim x 0, h0]; simp⟩, by
        simp; linarith⟩
    · exact ⟨1, ⟨fun _ ↦ 0, fun _ ↦ ⊤, by ext x; rw [Subsingleton.elim x 0, h0]; simp⟩, by
        simpa using h1⟩
  | succ n ih =>
    intro G _ _ _ hfin f hf
    classical
    let _ := fintypeDual (G := G); let h : G → ℝ := fun x ↦ 1 - 2 * f x
    have hh : ∀ x, h x ^ 2 = 1 := fun x ↦ by
      rcases hf x with h0 | h1 <;> [simp [h, h0]; (simp only [h, h1]; norm_num)]
    obtain ⟨γ₁, _, hmax₁⟩ := Finset.exists_max_image Finset.univ
      (fun γ : Module.Dual (ZMod 2) G ↦ |walshFourier h γ|) Finset.univ_nonempty
    have hrest_ne : (Finset.univ.erase γ₁).Nonempty := by
      refine Finset.card_pos.mp ?_
      rw [Finset.card_erase_of_mem (Finset.mem_univ _), Finset.card_univ, card_dual_eq_card,
        card_eq_two_pow_finrank, hfin]
      exact Nat.sub_pos_of_lt (Nat.one_lt_two_pow (Nat.succ_ne_zero n))
    obtain ⟨γ₂, hγ₂mem, hmax₂'⟩ := Finset.exists_max_image (Finset.univ.erase γ₁)
      (fun γ : Module.Dual (ZMod 2) G ↦ |walshFourier h γ|) hrest_ne
    have hne : γ₁ ≠ γ₂ := (Finset.mem_erase.mp hγ₂mem).1.symm
    have hmax₂ : ∀ γ, γ ≠ γ₁ → |walshFourier h γ| ≤ |walshFourier h γ₂| := fun γ hγ ↦
      hmax₂' γ (Finset.mem_erase.mpr ⟨hγ, Finset.mem_univ γ⟩)
    by_cases hβ0 : |walshFourier h γ₂| = 0
    · obtain ⟨K, hKle, hpart⟩ := isCosetSum_of_char hf (walshFourier h γ₁) γ₁ fun x ↦ by
        change h x = _; rw [← sum_walshFourier_mul_zmod2Sign h x, Finset.sum_eq_single γ₁]
        · intro γ _ hγ; have hle := hmax₂ γ hγ; rw [hβ0] at hle
          rw [abs_nonpos_iff.mp hle, zero_mul]
        · intro habs; exact (habs (Finset.mem_univ γ₁)).elim
      exact ⟨K, hpart, le_trans (by exact_mod_cast hKle) (stvBound_ge_one (spectralNorm_nonneg h))⟩
    · have hβpos : 0 < |walshFourier h γ₂| := lt_of_le_of_ne (abs_nonneg _) (Ne.symm hβ0)
      set γ₀ := γ₁ + γ₂
      obtain ⟨a, ha, hdrop⟩ :=
        hyperplane_spectralNorm_drop hh hne (fun γ ↦ hmax₁ γ (Finset.mem_univ γ)) hmax₂ hβpos
      let _ : Fintype (LinearMap.ker γ₀) := Fintype.ofFinite (LinearMap.ker γ₀)
      obtain ⟨hM0_beta, hM1_beta, hsum_alpha⟩ := hdrop
      have hfinH : Module.finrank (ZMod 2) (LinearMap.ker γ₀) = n := by
        have := finrank_ker_dual_succ γ₀ a ha; omega
      let h₀ := fun y : LinearMap.ker γ₀ ↦ h y; let h₁ := fun y : LinearMap.ker γ₀ ↦ h (a + y)
      obtain ⟨K₀, hp₀, hK0⟩ := ih hfinH (fun y ↦ f y) (fun y ↦ hf y)
      obtain ⟨K₁, hp₁, hK1⟩ := ih hfinH (fun y ↦ f (a + y)) (fun y ↦ hf (a + y))
      refine ⟨K₀ + K₁, isCosetSum_of_hyperplane ha hp₀ hp₁, ?_⟩
      set M := spectralNorm h; set α := |walshFourier h γ₁|; set β := |walshFourier h γ₂|
      have hparseval : ∑ γ : Module.Dual (ZMod 2) G, (walshFourier h γ) ^ 2 = 1 := by
        rw [sum_walshFourier_sq]; simp_rw [hh]; simp [Nat.cast_ne_zero.mpr Fintype.card_ne_zero]
      have hM_gt_one : 1 < M := by
        have hsum_pair : α ^ 2 + β ^ 2 ≤ 1 := by
          rw [← hparseval, show α ^ 2 + β ^ 2 = ∑ γ ∈ ({γ₁, γ₂} : Finset _), (walshFourier h γ) ^ 2
            by rw [Finset.sum_pair hne, sq_abs, sq_abs]]
          exact Finset.sum_le_sum_of_subset_of_nonneg (Finset.subset_univ _) fun _ _ _ ↦ sq_nonneg _
        have hαlt1 : α < 1 := by nlinarith
        have hstrict := Finset.sum_lt_sum (s := Finset.univ)
          (f := fun γ ↦ (walshFourier h γ) ^ 2) (g := fun γ ↦ |walshFourier h γ|)
          (fun γ _ ↦ by
            have := le_trans (hmax₁ γ (Finset.mem_univ γ)) hαlt1.le
            rw [← sq_abs]; nlinarith [abs_nonneg (walshFourier h γ)])
          ⟨γ₂, Finset.mem_univ γ₂, by
            have := lt_of_le_of_lt (hmax₁ γ₂ (Finset.mem_univ γ₂)) hαlt1; rw [← sq_abs]; nlinarith⟩
        rwa [hparseval, ← spectralNorm_eq_sum] at hstrict
      refine le_trans (show ((K₀ + K₁ : ℕ) : ℝ) ≤
          stvBound n (spectralNorm h₀) + stvBound n (spectralNorm h₁) by push_cast; linarith) ?_
      by_cases hα : α ≤ 1 / 2
      · have h2β : 1 / M ≤ 2 * β := by
          have hrest : ∑ γ ∈ Finset.univ.erase γ₁, (walshFourier h γ) ^ 2 = 1 - α ^ 2 := by
            have := Finset.add_sum_erase Finset.univ (fun γ ↦ (walshFourier h γ) ^ 2)
              (Finset.mem_univ γ₁)
            rw [hparseval, ← sq_abs (walshFourier h γ₁)] at this; linarith
          have hle1 : ∑ γ ∈ Finset.univ.erase γ₁, (walshFourier h γ) ^ 2 ≤ β * M := by
            refine le_trans (Finset.sum_le_sum (g := fun γ ↦ β * |walshFourier h γ|) fun γ hγ ↦ ?_)
              ?_
            · rw [← sq_abs]; have := hmax₂ γ (Finset.mem_erase.mp hγ).1
              nlinarith [abs_nonneg (walshFourier h γ)]
            · rw [← Finset.mul_sum]; refine mul_le_mul_of_nonneg_left ?_ hβpos.le
              change _ ≤ spectralNorm h; rw [spectralNorm_eq_sum]
              exact Finset.sum_le_sum_of_subset_of_nonneg (Finset.erase_subset _ _)
                fun _ _ _ ↦ abs_nonneg _
          rw [div_le_iff₀ (by linarith : 0 < M)]; nlinarith [abs_nonneg (walshFourier h γ₁)]
        linarith [stvBound_mono (n := n) (spectralNorm_nonneg h₀)
            (show spectralNorm h₀ ≤ M - 1 / M by linarith),
          stvBound_mono (n := n) (spectralNorm_nonneg h₁)
            (show spectralNorm h₁ ≤ M - 1 / M by linarith), stvBound_step_balanced n hM_gt_one]
      · push Not at hα
        have hstep := stvBound_step_heavy n hM_gt_one
        rcases (show spectralNorm h₀ ≤ M - 1 / 2 ∨ spectralNorm h₁ ≤ M - 1 / 2 by
          by_contra hcon; push Not at hcon; linarith) with h0 | h1
        · linarith [stvBound_mono (n := n) (spectralNorm_nonneg h₀) h0,
            stvBound_mono (n := n) (spectralNorm_nonneg h₁) (show spectralNorm h₁ ≤ M by linarith)]
        · linarith [stvBound_mono (n := n) (spectralNorm_nonneg h₀)
              (show spectralNorm h₀ ≤ M by linarith),
            stvBound_mono (n := n) (spectralNorm_nonneg h₁) h1]

private lemma log_succ_le_one_add_log (n : ℕ) :
    Real.log ((n + 1 : ℕ) : ℝ) ≤ 1 + Real.log (n : ℝ) := by
  have hexp : (2 : ℝ) ≤ Real.exp 1 := by linarith [Real.add_one_le_exp (1 : ℝ)]
  cases n with
  | zero => simp
  | succ m =>
    have hm : (0 : ℝ) < ((m + 1 : ℕ) : ℝ) := by positivity
    have hlog := Real.log_le_log (by positivity)
      (show ((m + 1 + 1 : ℕ) : ℝ) ≤ Real.exp 1 * ((m + 1 : ℕ) : ℝ) by
        have : ((m + 1 + 1 : ℕ) : ℝ) ≤ 2 * ((m + 1 : ℕ) : ℝ) := by push_cast; linarith
        nlinarith)
    rwa [Real.log_mul (Real.exp_pos 1).ne' hm.ne', Real.log_exp] at hlog

/-- **Shpilka–Tal–Volk Theorem (explicit constant)**: every $\{0, 1\}$-valued Boolean function
$f \colon G \to \mathbb{R}$ on a finite $\mathbb{F}_2$-vector space $G$ with spectral norm
$\|f\|_A \le M$ admits a signed subspace decomposition of length
$L \le \exp(31 M (M + \log(\mathrm{finrank}_{\mathbb{F}_2} G)))$. -/
theorem exists_isSignedSubspaceSum_of_isBooleanValued
    {G : Type u} [AddCommGroup G] [Module (ZMod 2) G] [Fintype G]
    (f : G → ℝ) {M : ℝ} (hf : IsBooleanValued f) (hM : spectralNorm f ≤ M) :
    ∃ L : ℕ, IsSignedSubspaceSum L f ∧
      (L : ℝ) ≤ Real.exp (31 * M * (M + Real.log (Module.finrank (ZMod 2) G : ℝ))) := by
  by_cases hf0 : f = 0
  · subst hf0; exact ⟨0, isSignedSubspaceSum_zero, by simp [(Real.exp_pos _).le]⟩
  · obtain ⟨x₀, hx₀⟩ : ∃ x₀ : G, f x₀ ≠ 0 := by by_contra h; push Not at h; exact hf0 (funext h)
    have hM1 : 1 ≤ M := by
      have : |f x₀| = 1 := by simp [(hf x₀).resolve_left hx₀]
      linarith [abs_apply_le_spectralNorm f x₀]
    have hh_norm : spectralNorm (fun x ↦ 1 - 2 * f x) ≤ 3 * M := by
      rw [show (fun x ↦ 1 - 2 * f x) = (fun _ ↦ (1 : ℝ)) - (2 : ℝ) • f by ext x; simp]
      have h1 := spectralNorm_sub_le (fun _ : G ↦ (1 : ℝ)) ((2 : ℝ) • f)
      rw [spectralNorm_const, spectralNorm_smul] at h1; norm_num at h1; linarith
    set n := Module.finrank (ZMod 2) G
    obtain ⟨K, hKcoset, hK⟩ := exists_cosetSum_of_isBooleanValued n rfl f hf
    obtain ⟨L, hLle, hLsum⟩ := exists_isSignedSubspaceSum_of_isCosetSum hKcoset
    refine ⟨L, hLsum, ?_⟩
    have hL2K : (L : ℝ) ≤ 2 * (K : ℝ) := by exact_mod_cast hLle
    have hB := stvBound_mono (n := n) (spectralNorm_nonneg _) hh_norm
    have hlog2 : Real.log 2 ≤ 1 := by
      simpa using Real.log_le_log (by norm_num : (0 : ℝ) < 2)
        (show (2 : ℝ) ≤ Real.exp 1 by linarith [Real.add_one_le_exp (1 : ℝ)])
    have hlogn0 : 0 ≤ Real.log (n : ℝ) := by
      cases n <;> [simp; exact Real.log_nonneg (Nat.one_le_cast.mpr (Nat.succ_pos _))]
    have h2B : 2 * stvBound n (3 * M) ≤ Real.exp (31 * M * (M + Real.log (n : ℝ))) := by
      unfold stvBound
      rw [show 2 * ((2 : ℝ) ^ (2 * (3 * M) ^ 2) * ((n + 1 : ℕ) : ℝ) ^ (4 * (3 * M))) =
          Real.exp (Real.log 2 * (18 * M ^ 2 + 1) + Real.log ((n + 1 : ℕ) : ℝ) * (12 * M)) by
        rw [Real.exp_add, ← Real.rpow_def_of_pos (by norm_num : (0 : ℝ) < 2),
          ← Real.rpow_def_of_pos (by positivity : (0 : ℝ) < ((n + 1 : ℕ) : ℝ)),
          Real.rpow_add (by norm_num : (0 : ℝ) < 2), Real.rpow_one]
        ring_nf]
      refine Real.exp_le_exp.mpr ?_
      have : 0 ≤ 18 * M ^ 2 + 1 := by positivity
      have := mul_le_mul_of_nonneg_right (log_succ_le_one_add_log n) (by linarith : 0 ≤ 12 * M)
      nlinarith
    linarith

/-- **Shpilka–Tal–Volk Theorem**: there exists an absolute constant $C > 0$ such that every
$\{0, 1\}$-valued function $f \colon G \to \mathbb{R}$ on a finite $\mathbb{F}_2$-vector space $G$
with spectral norm $\|f\|_A \le M$ is a signed sum of at most
$\exp(C M (M + \log(\mathrm{finrank}_{\mathbb{F}_2} G)))$ linear subspace indicators. -/
theorem exists_constant_isSignedSubspaceSum_of_isBooleanValued :
    ∃ C : ℝ, 0 < C ∧
      ∀ {G : Type u} [AddCommGroup G] [Module (ZMod 2) G] [Fintype G]
        (f : G → ℝ) {M : ℝ},
        IsBooleanValued f → spectralNorm f ≤ M →
        ∃ L : ℕ, IsSignedSubspaceSum L f ∧
          (L : ℝ) ≤ Real.exp (C * M * (M + Real.log (Module.finrank (ZMod 2) G : ℝ))) :=
  ⟨31, by norm_num, fun f _ hf hM ↦ exists_isSignedSubspaceSum_of_isBooleanValued f hf hM⟩
end ShpilkaTalVolk

/-! ### Non-Vacuity and Separation Witnesses -/

section Witnesses
lemma exists_isBooleanValued {α : Type*} [Nontrivial α] :
    ∃ f : α → ℝ, (∃ x y, f x ≠ f y) ∧ IsBooleanValued f := by
  classical
  obtain ⟨x, y, hxy⟩ := exists_pair_ne α
  exact ⟨({x} : Set α).indicator (1 : α → ℝ), ⟨x, y, by simp [hxy.symm]⟩,
    isBooleanValued_indicator_one {x}⟩

lemma exists_not_isBooleanValued {α : Type*} [Nontrivial α] :
    ∃ f : α → ℝ, ¬ IsBooleanValued f := by
  obtain ⟨x, _, _⟩ := exists_pair_ne α
  exact ⟨fun _ ↦ 2, fun h ↦ by rcases h x with h0 | h1 <;> norm_num at *⟩

lemma exists_isSignedSubspaceSum_zmod2 :
    ∃ L : ℕ, ∃ f : ZMod 2 → ℝ, f ≠ 0 ∧ IsSignedSubspaceSum L f :=
  ⟨1, ((⊥ : Submodule (ZMod 2) (ZMod 2)) : Set (ZMod 2)).indicator (1 : ZMod 2 → ℝ),
    fun h ↦ by have h0 := congrFun h 0; simp at h0, isSignedSubspaceSum_indicator_submodule ⊥⟩

lemma exists_not_isSignedSubspaceSum_zmod2 :
    ∃ f : ZMod 2 → ℝ, ∀ L : ℕ, ¬ IsSignedSubspaceSum L f := by
  refine ⟨fun _ ↦ (1 : ℝ) / 2, fun L ⟨V, ε, hε, hEq⟩ ↦ ?_⟩
  choose z hz using (fun i ↦ by
    rcases hε i with h1 | hm1 <;> [exact ⟨1, by simpa using h1⟩; exact ⟨-1, by simpa using hm1⟩] :
      ∀ i : Fin L, ∃ z : ℤ, ε i = (z : ℝ))
  have h0 : (1 : ℝ) / 2 = ((∑ i : Fin L, z i : ℤ) : ℝ) := by simpa [hz] using congrFun hEq 0
  have h2k : (2 * ∑ i : Fin L, z i : ℤ) = 1 := by
    exact_mod_cast (show ((2 * ∑ i : Fin L, z i : ℤ) : ℝ) = 1 by
      rw [Int.cast_mul, Int.cast_ofNat]; linarith)
  omega
end Witnesses
end BooleanFunction
