module

public import Mathlib.Algebra.MonoidAlgebra.Basic
public import Mathlib.Analysis.CStarAlgebra.Classes
public import TauCeti.Algebra.Star.StarPolynomial

/-!
# Free Unital Complex $\ast$-Algebras and Word-Length Norm Bounds

This module packages the free unital complex $\ast$-algebra `CStarAlgebra.FreeStarAlgebra G`
($\mathbb{C}\langle G, G^*\rangle$) on an arbitrary generator type `G : Type u` as an alias for
`TauCeti.StarPolynomial ℂ G`, exports its word-coefficient API over `FreeMonoid (G ⊕ G)` together
with its canonical generator embedding `of`, universal property `lift`, and $\ast$-homomorphism
extensionality `starAlgHom_ext`, proves generator injectivity and unconditional nontriviality,
and develops the explicit $\ell^1$-weighted word-length norm bound
`CStarAlgebra.FreeStarAlgebra.normBound` for homomorphisms into unital $C^*$-algebras.

## Main declarations

- `CStarAlgebra.FreeStarAlgebra`, `CStarAlgebra.FreeStarAlgebra.instRing`,
  `CStarAlgebra.FreeStarAlgebra.instAlgebra`, `CStarAlgebra.FreeStarAlgebra.instNontrivial`,
  `CStarAlgebra.FreeStarAlgebra.instStar`, `CStarAlgebra.FreeStarAlgebra.instStarRing`,
  `CStarAlgebra.FreeStarAlgebra.instStarModule`:
  the free unital complex $\ast$-algebra $\mathbb{C}\langle G, G^*\rangle$ backed by
  `TauCeti.StarPolynomial ℂ G`.
- `CStarAlgebra.FreeStarAlgebra.coeff`, `CStarAlgebra.FreeStarAlgebra.support`,
  `CStarAlgebra.FreeStarAlgebra.single`, `CStarAlgebra.FreeStarAlgebra.starWord`,
  `CStarAlgebra.FreeStarAlgebra.induction_linear`: word-coefficient API over `FreeMonoid (G ⊕ G)`,
  monomials, word involution, and linear induction principle.
- `CStarAlgebra.FreeStarAlgebra.of`, `CStarAlgebra.FreeStarAlgebra.of_ne_zero`,
  `CStarAlgebra.FreeStarAlgebra.of_injective`, `CStarAlgebra.FreeStarAlgebra.lift`,
  `CStarAlgebra.FreeStarAlgebra.lift_of`, `CStarAlgebra.FreeStarAlgebra.lift_symm_apply`,
  `CStarAlgebra.FreeStarAlgebra.starAlgHom_ext`: canonical generator embedding, nondegeneracy, and
  universal property backed by `TauCeti.StarPolynomial.X`, `TauCeti.StarPolynomial.lift`, and
  `TauCeti.StarPolynomial.hom_ext`.
- `CStarAlgebra.FreeStarAlgebra.normBound`, `CStarAlgebra.FreeStarAlgebra.normBound_def`,
  `CStarAlgebra.FreeStarAlgebra.normBound_nonneg`,
  `CStarAlgebra.FreeStarAlgebra.norm_map_le_normBound`: explicit word-length $\ell^1$ norm bound
  for generator-bounded $\ast$-homomorphisms into unital $C^*$-algebras.

## References

* Laura Mančinska, Jitendra Prakash, Christopher Schafhauser, *Constant-sized robust self-tests
  for states and measurements of unbounded dimension*, arXiv:2103.01729 (2021) (source licensed
  under CC BY 4.0).
-/

public noncomputable section

namespace CStarAlgebra

universe u v

/-- The free unital complex $\ast$-algebra $\mathbb{C}\langle G, G^*\rangle$ on a generator type
`G : Type u`, realized as `TauCeti.StarPolynomial ℂ G`. -/
@[expose] def FreeStarAlgebra (G : Type u) : Type u :=
  TauCeti.StarPolynomial ℂ G

namespace FreeStarAlgebra

section AlgebraStructure

variable {G : Type u}

/-- Ring structure on `FreeStarAlgebra G` inherited from `TauCeti.StarPolynomial ℂ G`. -/
instance instRing : Ring (FreeStarAlgebra G) :=
  inferInstanceAs (Ring (TauCeti.StarPolynomial ℂ G))

/-- Complex algebra structure on `FreeStarAlgebra G`. -/
instance instAlgebra : Algebra ℂ (FreeStarAlgebra G) :=
  inferInstanceAs (Algebra ℂ (TauCeti.StarPolynomial ℂ G))

/-- `FreeStarAlgebra G` is unconditionally nontrivial for every generator type `G`. -/
instance instNontrivial : Nontrivial (FreeStarAlgebra G) :=
  (TauCeti.StarPolynomial.toFreeAlgebra ℂ G).toEquiv.nontrivial

/-- `StarRing` structure on `FreeStarAlgebra G` inherited from `TauCeti.StarPolynomial ℂ G`. -/
instance instStarRing : StarRing (FreeStarAlgebra G) :=
  inferInstanceAs (StarRing (TauCeti.StarPolynomial ℂ G))

/-- Involution on `FreeStarAlgebra G` inherited from `TauCeti.StarPolynomial ℂ G`. -/
@[instance_reducible, expose] def instStar : Star (FreeStarAlgebra G) :=
  inferInstance

/-- Conjugate-linear `StarModule ℂ` structure on `FreeStarAlgebra G`. -/
instance instStarModule : StarModule ℂ (FreeStarAlgebra G) :=
  inferInstanceAs (StarModule ℂ (TauCeti.StarPolynomial ℂ G))

private def letterEquiv (G : Type u) : G × Bool ≃ G ⊕ G where
  toFun
    | (g, false) => Sum.inl g
    | (g, true) => Sum.inr g
  invFun
    | Sum.inl g => (g, false)
    | Sum.inr g => (g, true)
  left_inv x := by rcases x with ⟨g, _ | _⟩ <;> rfl
  right_inv x := by cases x <;> rfl

private def wordMulEquiv (G : Type u) : FreeMonoid (G × Bool) ≃* FreeMonoid (G ⊕ G) where
  toFun := FreeMonoid.map (letterEquiv G)
  invFun := FreeMonoid.map (letterEquiv G).symm
  left_inv _ := FreeMonoid.map_symm_apply_map_eq (letterEquiv G)
  right_inv _ := FreeMonoid.map_apply_map_symm_eq (letterEquiv G)
  map_mul' := map_mul (FreeMonoid.map (letterEquiv G))

private def toMonoidAlgebra {G : Type u} :
    FreeStarAlgebra G ≃ₐ[ℂ] MonoidAlgebra ℂ (FreeMonoid (G ⊕ G)) :=
  ((TauCeti.StarPolynomial.toFreeAlgebra ℂ G).trans
    FreeAlgebra.equivMonoidAlgebraFreeMonoid).trans
    (MonoidAlgebra.domCongr ℂ ℂ (wordMulEquiv G))

/-- The coefficient of a word `w : FreeMonoid (G ⊕ G)` in `a : FreeStarAlgebra G`. -/
def coeff (a : FreeStarAlgebra G) (w : FreeMonoid (G ⊕ G)) : ℂ :=
  MonoidAlgebra.coeff (toMonoidAlgebra a) w

/-- The finite support of `a : FreeStarAlgebra G` in `FreeMonoid (G ⊕ G)`. -/
def support (a : FreeStarAlgebra G) : Finset (FreeMonoid (G ⊕ G)) :=
  (MonoidAlgebra.coeff (toMonoidAlgebra a)).support

/-- The monomial `c • w` in `FreeStarAlgebra G`. -/
def single (w : FreeMonoid (G ⊕ G)) (c : ℂ) : FreeStarAlgebra G :=
  toMonoidAlgebra.symm (MonoidAlgebra.single w c)

/-- Two elements of `FreeStarAlgebra G` are equal iff all their word coefficients agree. -/
@[ext]
theorem ext {a b : FreeStarAlgebra G} (h : ∀ w : FreeMonoid (G ⊕ G), a.coeff w = b.coeff w) :
    a = b :=
  toMonoidAlgebra.injective (MonoidAlgebra.ext (Finsupp.ext h))

@[simp]
theorem mem_support_iff {a : FreeStarAlgebra G} {w : FreeMonoid (G ⊕ G)} :
    w ∈ a.support ↔ a.coeff w ≠ 0 :=
  Finsupp.mem_support_iff

@[simp]
theorem support_zero : (0 : FreeStarAlgebra G).support = ∅ := by
  simp [support]

@[simp]
theorem coeff_zero (w : FreeMonoid (G ⊕ G)) : (0 : FreeStarAlgebra G).coeff w = 0 := by
  simp [coeff]

@[simp]
theorem coeff_add (a b : FreeStarAlgebra G) (w : FreeMonoid (G ⊕ G)) :
    (a + b).coeff w = a.coeff w + b.coeff w := by
  simp [coeff]

@[simp]
theorem coeff_neg (a : FreeStarAlgebra G) (w : FreeMonoid (G ⊕ G)) :
    (-a).coeff w = -a.coeff w := by
  simp [coeff]

@[simp]
theorem coeff_sub (a b : FreeStarAlgebra G) (w : FreeMonoid (G ⊕ G)) :
    (a - b).coeff w = a.coeff w - b.coeff w := by
  simp [coeff]

@[simp]
theorem coeff_smul (c : ℂ) (a : FreeStarAlgebra G) (w : FreeMonoid (G ⊕ G)) :
    (c • a).coeff w = c * a.coeff w := by
  simp [coeff]

@[simp]
theorem coeff_single_self (w : FreeMonoid (G ⊕ G)) (c : ℂ) :
    (single w c).coeff w = c := by
  simp [coeff, single]

/-- Off-diagonal word coefficients of a monomial `single w c` vanish. -/
theorem coeff_single_of_ne {w v : FreeMonoid (G ⊕ G)} (h : v ≠ w) (c : ℂ) :
    (single w c).coeff v = 0 := by
  simp [coeff, single, Finsupp.single_eq_of_ne h]

@[simp]
theorem single_zero (w : FreeMonoid (G ⊕ G)) : single w 0 = 0 := by
  simp [single]

@[simp]
theorem smul_single (c₁ c₂ : ℂ) (w : FreeMonoid (G ⊕ G)) :
    c₁ • single w c₂ = single w (c₁ * c₂) := by
  simp [single, ← map_smul, MonoidAlgebra.smul_single]

@[simp]
theorem single_mul_single (w₁ w₂ : FreeMonoid (G ⊕ G)) (c₁ c₂ : ℂ) :
    single w₁ c₁ * single w₂ c₂ = single (w₁ * w₂) (c₁ * c₂) := by
  simp [single, ← map_mul, MonoidAlgebra.single_mul_single]

/-- The multiplicative identity of `FreeStarAlgebra G` is `single 1 1`. -/
theorem one_def : (1 : FreeStarAlgebra G) = single 1 1 := by
  apply toMonoidAlgebra.injective
  simp [single, MonoidAlgebra.one_def]

/-- Expansion of any element of `FreeStarAlgebra G` over its finite word support. -/
theorem eq_sum_support_smul_single_one (a : FreeStarAlgebra G) :
    a = ∑ w ∈ a.support, a.coeff w • single w 1 := by
  have h1 : toMonoidAlgebra a = ∑ w ∈ a.support, MonoidAlgebra.single w (a.coeff w) :=
    (MonoidAlgebra.sum_coeff_single (toMonoidAlgebra a)).symm
  apply toMonoidAlgebra.injective
  rw [h1, map_sum]
  refine Finset.sum_congr rfl fun w _ ↦ ?_
  rw [smul_single, mul_one, single, AlgEquiv.apply_symm_apply]

/-- Linear induction principle on `FreeStarAlgebra G`. -/
@[elab_as_elim]
theorem induction_linear {P : FreeStarAlgebra G → Prop} (a : FreeStarAlgebra G)
    (zero : P 0) (add : ∀ x y, P x → P y → P (x + y))
    (single_case : ∀ (w : FreeMonoid (G ⊕ G)) (c : ℂ), P (single w c)) : P a := by
  rw [← toMonoidAlgebra.symm_apply_apply a]
  induction toMonoidAlgebra a using MonoidAlgebra.induction_linear with
  | zero => simpa using zero
  | add x y hx hy => simpa [map_add] using add _ _ hx hy
  | single w c => exact single_case w c

private def starWordHom {G : Type u} : FreeMonoid (G ⊕ G) →* (FreeMonoid (G ⊕ G))ᵐᵒᵖ :=
  FreeMonoid.lift fun x ↦ MulOpposite.op (FreeMonoid.of (Sum.swap x))

/-- Word-reversal and `Sum.swap` involution on `FreeMonoid (G ⊕ G)`. -/
def starWord {G : Type u} (w : FreeMonoid (G ⊕ G)) : FreeMonoid (G ⊕ G) :=
  (starWordHom w).unop

@[simp]
theorem starWord_one : starWord (1 : FreeMonoid (G ⊕ G)) = 1 := by
  simp [starWord, starWordHom]

@[simp]
theorem starWord_of (x : G ⊕ G) :
    starWord (FreeMonoid.of x) = FreeMonoid.of (Sum.swap x) := by
  simp [starWord, starWordHom]

/-- `starWord` reverses multiplication on `FreeMonoid (G ⊕ G)`. -/
theorem starWord_mul (u v : FreeMonoid (G ⊕ G)) :
    starWord (u * v) = starWord v * starWord u := by
  simp [starWord, starWordHom]

/-- `starWord` is involutive on `FreeMonoid (G ⊕ G)`. -/
@[simp]
theorem starWord_involutive (w : FreeMonoid (G ⊕ G)) :
    starWord (starWord w) = w := by
  induction w using FreeMonoid.inductionOn with
  | one => simp
  | of x => simp
  | mul u v hu hv => rw [starWord_mul, starWord_mul, hu, hv]

end AlgebraStructure

section GeneratorsAndLift

/-- Canonical embedding of a generator `g : G` into `FreeStarAlgebra G`. -/
@[expose] def of {G : Type u} (g : G) : FreeStarAlgebra G :=
  TauCeti.StarPolynomial.X g

private lemma toMonoidAlgebra_of {G : Type u} (g : G) :
    toMonoidAlgebra (of g) = MonoidAlgebra.single (FreeMonoid.of (Sum.inl g)) 1 := by
  change MonoidAlgebra.domCongr ℂ ℂ (wordMulEquiv G)
    (FreeAlgebra.equivMonoidAlgebraFreeMonoid
      (TauCeti.StarPolynomial.toFreeAlgebra ℂ G (TauCeti.StarPolynomial.X g))) = _
  rw [TauCeti.StarPolynomial.toFreeAlgebra_X]
  have h : FreeAlgebra.equivMonoidAlgebraFreeMonoid (FreeAlgebra.ι ℂ (g, false)) =
      MonoidAlgebra.single (FreeMonoid.of (g, false)) (1 : ℂ) := by
    rw [FreeAlgebra.equivMonoidAlgebraFreeMonoid, AlgEquiv.ofAlgHom_apply,
      FreeAlgebra.lift_ι_apply]
    rfl
  rw [h, MonoidAlgebra.domCongr_single]
  rfl

private lemma toMonoidAlgebra_star_of {G : Type u} (g : G) :
    toMonoidAlgebra (star (of g)) = MonoidAlgebra.single (FreeMonoid.of (Sum.inr g)) 1 := by
  change MonoidAlgebra.domCongr ℂ ℂ (wordMulEquiv G)
    (FreeAlgebra.equivMonoidAlgebraFreeMonoid
      (TauCeti.StarPolynomial.toFreeAlgebra ℂ G (star (TauCeti.StarPolynomial.X g)))) = _
  rw [TauCeti.StarPolynomial.toFreeAlgebra_star_X]
  have h : FreeAlgebra.equivMonoidAlgebraFreeMonoid (FreeAlgebra.ι ℂ (g, true)) =
      MonoidAlgebra.single (FreeMonoid.of (g, true)) (1 : ℂ) := by
    rw [FreeAlgebra.equivMonoidAlgebraFreeMonoid, AlgEquiv.ofAlgHom_apply,
      FreeAlgebra.lift_ι_apply]
    rfl
  rw [h, MonoidAlgebra.domCongr_single]
  rfl

/-- Definitional formula for `FreeStarAlgebra.of`. -/
theorem of_def {G : Type u} (g : G) :
    of g = single (FreeMonoid.of (Sum.inl g)) 1 := by
  apply toMonoidAlgebra.injective
  simp [single, toMonoidAlgebra_of]

/-- Evaluation of `FreeStarAlgebra.of g` at its defining generator word. -/
@[simp, grind =]
theorem coeff_of_self {G : Type u} (g : G) :
    (of g).coeff (FreeMonoid.of (Sum.inl g)) = 1 := by
  rw [of_def, coeff_single_self]

/-- Off-diagonal word coefficients of `FreeStarAlgebra.of g` vanish. -/
theorem coeff_of_of_ne {G : Type u} {g : G} {w : FreeMonoid (G ⊕ G)}
    (hw : w ≠ FreeMonoid.of (Sum.inl g)) :
    (of g).coeff w = 0 := by
  rw [of_def, coeff_single_of_ne hw]

/-- The formal adjoint `star (of g)` corresponds to the singleton word `Sum.inr g`. -/
theorem star_of {G : Type u} (g : G) :
    star (of g) = single (FreeMonoid.of (Sum.inr g)) 1 := by
  apply toMonoidAlgebra.injective
  simp [single, toMonoidAlgebra_star_of]

@[simp]
theorem star_single {G : Type u} (w : FreeMonoid (G ⊕ G)) (c : ℂ) :
    star (single w c) = single (starWord w) (star c) := by
  rw [← mul_one c, ← smul_single, star_smul]
  suffices h : star (single w 1) = single (starWord w) 1 by
    simp [h, smul_single]
  induction w using FreeMonoid.inductionOn with
  | one => rw [← one_def, star_one, starWord_one, one_def]
  | of x =>
    cases x with
    | inl g => rw [← of_def, star_of, starWord_of, Sum.swap_inl]
    | inr g => rw [← star_of, star_star, starWord_of, Sum.swap_inr, of_def]
  | mul u v hu hv =>
    rw [← mul_one (1 : ℂ), ← single_mul_single, star_mul, hu, hv, single_mul_single,
      one_mul, starWord_mul]

@[simp]
theorem coeff_star {G : Type u} (a : FreeStarAlgebra G) (w : FreeMonoid (G ⊕ G)) :
    (star a).coeff w = star (a.coeff (starWord w)) := by
  induction a using induction_linear with
  | zero => simp
  | add x y hx hy => simp [hx, hy]
  | single_case v c =>
    rw [star_single]
    by_cases hwv : w = starWord v
    · subst hwv
      rw [starWord_involutive, coeff_single_self, coeff_single_self]
    · have hvw : starWord w ≠ v := fun h ↦ hwv (by rw [← h, starWord_involutive])
      rw [coeff_single_of_ne hvw, coeff_single_of_ne hwv, star_zero]

/-- Every canonical generator `of g` in `FreeStarAlgebra G` is nonzero. -/
theorem of_ne_zero {G : Type u} (g : G) : of g ≠ 0 := fun h ↦ by
  have hc := congrArg (fun a : FreeStarAlgebra G ↦ a.coeff (FreeMonoid.of (Sum.inl g))) h
  simp at hc

/-- The canonical generator map `of : G → FreeStarAlgebra G` is injective. -/
theorem of_injective {G : Type u} : Function.Injective (of : G → FreeStarAlgebra G) := by
  intro g₁ g₂ h
  by_contra hne
  have hw : FreeMonoid.of (Sum.inl g₁ : G ⊕ G) ≠ FreeMonoid.of (Sum.inl g₂) := fun hof ↦
    hne (Sum.inl.inj (FreeMonoid.of_injective hof))
  have hc := congrArg (fun a : FreeStarAlgebra G ↦ a.coeff (FreeMonoid.of (Sum.inl g₁))) h
  rw [coeff_of_self, coeff_of_of_ne hw] at hc
  exact one_ne_zero hc

/-- Two unital $\ast$-algebra homomorphisms out of `FreeStarAlgebra G` agree if and only if they
agree on `FreeStarAlgebra.of g` for all `g : G`. -/
@[ext]
theorem starAlgHom_ext {G : Type u} {B : Type v} [Semiring B] [StarRing B] [Algebra ℂ B]
    ⦃φ ψ : FreeStarAlgebra G →⋆ₐ[ℂ] B⦄ (h : ∀ g : G, φ (of g) = ψ (of g)) : φ = ψ :=
  TauCeti.StarPolynomial.hom_ext h

/-- Universal property of `FreeStarAlgebra G`: maps `f : G → B` into a unital complex
$\ast$-algebra `B` correspond bijectively to unital $\ast$-algebra homomorphisms
`FreeStarAlgebra G →⋆ₐ[ℂ] B`. -/
@[expose] def lift {G : Type u} {B : Type v} [Ring B] [StarRing B] [Algebra ℂ B]
    [StarModule ℂ B] : (G → B) ≃ (FreeStarAlgebra G →⋆ₐ[ℂ] B) :=
  TauCeti.StarPolynomial.lift

/-- Evaluating `FreeStarAlgebra.lift f` on a generator `FreeStarAlgebra.of g` returns `f g`. -/
@[simp, grind =]
theorem lift_of {G : Type u} {B : Type v} [Ring B] [StarRing B] [Algebra ℂ B] [StarModule ℂ B]
    (f : G → B) (g : G) : lift f (of g) = f g :=
  TauCeti.StarPolynomial.lift_X f g

/-- Evaluating `(FreeStarAlgebra.lift).symm φ` on `g` returns `φ (FreeStarAlgebra.of g)`. -/
@[simp, grind =]
theorem lift_symm_apply {G : Type u} {B : Type v} [Ring B] [StarRing B] [Algebra ℂ B]
    [StarModule ℂ B] (φ : FreeStarAlgebra G →⋆ₐ[ℂ] B) (g : G) :
    lift.symm φ g = φ (of g) :=
  TauCeti.StarPolynomial.lift_symm_apply φ g

end GeneratorsAndLift

section NormBound

private def wordBound {G : Type u} (bound : G → ℝ) (w : FreeMonoid (G ⊕ G)) : ℝ :=
  (w.toList.map (Sum.elim (fun g ↦ max (bound g) 0) (fun g ↦ max (bound g) 0))).prod

private lemma wordBound_nonneg {G : Type u} (bound : G → ℝ) (w : FreeMonoid (G ⊕ G)) :
    0 ≤ wordBound bound w := by
  refine List.prod_nonneg ?_
  intro r hr
  rcases List.mem_map.mp hr with ⟨x, _, rfl⟩
  cases x <;> exact le_max_right _ 0

private lemma norm_one_le_of_cstar {B : Type v} [CStarAlgebra B] : ‖(1 : B)‖ ≤ 1 := by
  have h1 : ‖(1 : B)‖ * ‖(1 : B)‖ = ‖(1 : B)‖ := by
    simpa using (CStarRing.norm_star_mul_self (x := (1 : B))).symm
  exact le_of_not_gt fun h ↦
    (ne_of_gt (lt_mul_of_one_lt_left (zero_lt_one.trans h) h)) h1

private lemma norm_map_single_one_le {G : Type u} {B : Type v} [CStarAlgebra B]
    (bound : G → ℝ) (π : FreeStarAlgebra G →⋆ₐ[ℂ] B)
    (hbound : ∀ g : G, ‖π (of g)‖ ≤ bound g) (w : FreeMonoid (G ⊕ G)) :
    ‖π (single w 1)‖ ≤ wordBound bound w := by
  induction w using FreeMonoid.inductionOn with
  | one =>
    rw [← one_def, map_one]
    simpa [wordBound] using norm_one_le_of_cstar (B := B)
  | of x =>
    have hword : wordBound bound (FreeMonoid.of x) =
        Sum.elim (fun g ↦ max (bound g) 0) (fun g ↦ max (bound g) 0) x := by
      simp [wordBound]
    rw [hword]
    cases x with
    | inl g =>
      rw [← of_def]
      exact (hbound g).trans (le_max_left _ 0)
    | inr g =>
      rw [← star_of, map_star, norm_star]
      exact (hbound g).trans (le_max_left _ 0)
  | mul u v hu hv =>
    rw [← mul_one (1 : ℂ), ← single_mul_single, map_mul]
    have hword : wordBound bound (u * v) = wordBound bound u * wordBound bound v := by
      simp [wordBound]
    rw [hword]
    exact (norm_mul_le _ _).trans (mul_le_mul hu hv (norm_nonneg _) (wordBound_nonneg bound u))

/-- Explicit $\ell^1$-weighted norm bound on `FreeStarAlgebra G` induced by generator bounds
`bound : G → ℝ`. -/
def normBound {G : Type u} (bound : G → ℝ) (a : FreeStarAlgebra G) : ℝ :=
  ∑ w ∈ a.support, ‖a.coeff w‖ * wordBound bound w

/-- Definitional formula for `FreeStarAlgebra.normBound`. -/
theorem normBound_def {G : Type u} (bound : G → ℝ) (a : FreeStarAlgebra G) :
    normBound bound a =
      ∑ w ∈ a.support, ‖a.coeff w‖ *
        (w.toList.map (Sum.elim (fun g ↦ max (bound g) 0) (fun g ↦ max (bound g) 0))).prod := by
  rfl

/-- `FreeStarAlgebra.normBound bound` vanishes at `0`. -/
@[simp]
theorem normBound_zero {G : Type u} (bound : G → ℝ) :
    normBound bound (0 : FreeStarAlgebra G) = 0 := by
  simp [normBound]

/-- `FreeStarAlgebra.normBound bound a` is always nonnegative. -/
theorem normBound_nonneg {G : Type u} (bound : G → ℝ) (a : FreeStarAlgebra G) :
    0 ≤ normBound bound a :=
  Finset.sum_nonneg fun w _ ↦ mul_nonneg (norm_nonneg _) (wordBound_nonneg bound w)

/-- Every unital $\ast$-algebra homomorphism `π : FreeStarAlgebra G →⋆ₐ[ℂ] B` into a unital
$C^*$-algebra satisfying `∀ g, ‖π (of g)‖ ≤ bound g` satisfies `‖π a‖ ≤ normBound bound a`. -/
theorem norm_map_le_normBound {G : Type u} {B : Type v} [CStarAlgebra B]
    (bound : G → ℝ) (π : FreeStarAlgebra G →⋆ₐ[ℂ] B)
    (hbound : ∀ g : G, ‖π (of g)‖ ≤ bound g) (a : FreeStarAlgebra G) :
    ‖π a‖ ≤ normBound bound a := by
  conv_lhs => rw [eq_sum_support_smul_single_one a]
  rw [map_sum]
  refine (norm_sum_le _ _).trans (Finset.sum_le_sum fun w _ ↦ ?_)
  rw [map_smul, norm_smul]
  exact mul_le_mul_of_nonneg_left (norm_map_single_one_le bound π hbound w) (norm_nonneg _)

end NormBound

end FreeStarAlgebra

end CStarAlgebra
