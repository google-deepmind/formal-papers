module

public import Mathlib.RingTheory.MvPowerSeries.Rename

/-!
# Module-Valued Multivariate Power Series, Convolution Action, and Pair Substitution

This module develops coefficientwise operator liftings, scalar power-series convolution actions,
series-linear operator extensions, and two-variable coordinate substitution on multivariate formal
power series `MvPowerSeries σ M := (σ →₀ ℕ) → M`:

1. **Module-valued coefficients and single monomials**: for any semiring `R` and `R`-module `M`,
   `MvPowerSeries.moduleCoeff R e : MvPowerSeries σ M →ₗ[R] M` extracts the `e`-th coefficient,
   and `MvPowerSeries.moduleSingle R e : M →ₗ[R] MvPowerSeries σ M` embeds `M` at exponent `e`
   (agreeing with `MvPowerSeries.coeff` and `MvPowerSeries.monomial` when `M = R`).
2. **Coefficientwise lifting of linear and bilinear maps**: for `f : M →ₗ[R] N`,
   `MvPowerSeries.liftLinear f : MvPowerSeries σ M →ₗ[R] MvPowerSeries σ N` applies `f` at every
   multi-index `e : σ →₀ ℕ` (upgrading to `MvPowerSeries.liftLinearEquiv` for `M ≃ₗ[R] N`, and
   agreeing with `MvPowerSeries.map` on `R`-algebra homomorphisms). Over a commutative semiring `R`,
   any `R`-bilinear pairing `B : M →ₗ[R] N →ₗ[R] P` lifts via antidiagonal convolution to
   `MvPowerSeries.liftBilinear B`, specializing to multiplication `F * G` at `LinearMap.mul R A` and
   obeying heterogeneous and homogeneous associativity.
3. **Scalar power series convolution action (`seriesSMul`)**: defining
   `MvPowerSeries.seriesSMul := liftBilinear (LinearMap.lsmul R M)` equips `MvPowerSeries σ M` with
   an explicit bilinear action of `MvPowerSeries σ R` (without registering a global `Module`
   instance, avoiding any typeclass diamond when `M = R` or `M = A`), commuting with `liftLinear`
   and agreeing with `MvPowerSeries.map (algebraMap R A) a * F` on `R`-algebras `A`. The
   constant-term embedding `MvPowerSeries.toMvPowerSeriesConst R := moduleSingle R 0` relates
   constants to shifts.
4. **Series-linear operator extensions (`liftSeriesLinear`)**: any `R`-linear map
   `T : M →ₗ[R] MvPowerSeries σ N` extends uniquely to a `seriesSMul`-linear operator
   `MvPowerSeries.liftSeriesLinear T : MvPowerSeries σ M →ₗ[R] MvPowerSeries σ N` satisfying
   `liftSeriesLinear T (moduleSingle R 0 m) = T m`,
   `liftSeriesLinear T (seriesSMul a F) = seriesSMul a (liftSeriesLinear T F)`, and the
   Kleisli-style composition law
   `(liftSeriesLinear U).comp (liftSeriesLinear T) =`
   `liftSeriesLinear ((liftSeriesLinear U).comp T)`.
5. **Two-variable coordinate substitution (`substPair`)**: over a commutative ring `K`,
   `MvPowerSeries.hasSubst_X_pair` and `MvPowerSeries.substPair f i j` specialize two-variable
   power series `f : MvPowerSeries (Fin 2) K` at `(X i, X j)`, identifying `substPair` with
   `MvPowerSeries.rename ![i, j]` and computing its exact coefficients when `i ≠ j`
   (`MvPowerSeries.coeff_substPair_of_ne`), with concrete infinite-series and diagonal sharpness
   witnesses over `ℚ` and `ℤ`.

## Main declarations

* `MvPowerSeries.moduleCoeff`, `MvPowerSeries.moduleSingle`,
  `MvPowerSeries.ext_moduleCoeff`, `MvPowerSeries.moduleCoeff_eq_coeff`,
  `MvPowerSeries.moduleSingle_eq_monomial`.
* `MvPowerSeries.liftLinear`, `MvPowerSeries.liftLinearEquiv`,
  `MvPowerSeries.liftLinear_algHom_toLinearMap`, `MvPowerSeries.liftBilinear`,
  `MvPowerSeries.liftBilinear_assoc_of_assoc`, `MvPowerSeries.liftBilinear_mul`.
* `MvPowerSeries.seriesSMul`, `MvPowerSeries.seriesSMul_mul`,
  `MvPowerSeries.seriesSMul_eq_mul`, `MvPowerSeries.seriesSMul_eq_mul_self`,
  `MvPowerSeries.liftLinear_seriesSMul`, `MvPowerSeries.toMvPowerSeriesConst`.
* `MvPowerSeries.liftSeriesLinear`, `MvPowerSeries.liftSeriesLinear_moduleSingle`,
  `MvPowerSeries.liftSeriesLinear_seriesSMul`, `MvPowerSeries.liftSeriesLinear_comp`,
  `MvPowerSeries.liftSeriesLinear_eq_liftLinear`.
* `MvPowerSeries.hasSubst_X_pair`, `MvPowerSeries.substPair`,
  `MvPowerSeries.substPair_eq_rename`, `MvPowerSeries.coeff_substPair_of_ne`.
* `MvPowerSeries.exists_infinite_series_liftSeriesLinear_seriesSMul_witness`,
  `MvPowerSeries.substPair_eval_witness`, `MvPowerSeries.substPair_diag_sharpness_witness`.

## References

* Florian Schreier-Aigner, *Growth diagram proofs for the Littlewood identities*,
  arXiv:2404.04014 (2024) (source licensed under CC BY 4.0).
-/

@[expose] public section

namespace MvPowerSeries

/-! ### Module-valued coefficients and single monomials -/

section ModuleCoeff

variable (R : Type*) [Semiring R] {σ M : Type*} [AddCommMonoid M] [Module R M]

/-- The `e`-th coefficient of a multivariate formal power series with values in an `R`-module
`M`, bundled as an `R`-linear map `MvPowerSeries σ M →ₗ[R] M`. When `M` is a semiring, this
coincides definitionally with `MvPowerSeries.coeff e`. -/
def moduleCoeff (e : σ →₀ ℕ) : MvPowerSeries σ M →ₗ[R] M :=
  LinearMap.proj e

/-- Definitional formula for `MvPowerSeries.moduleCoeff` as a coordinate projection. -/
theorem moduleCoeff_def (e : σ →₀ ℕ) :
    moduleCoeff R (σ := σ) (M := M) e = LinearMap.proj e := rfl

/-- Evaluation formula for `MvPowerSeries.moduleCoeff`. -/
theorem moduleCoeff_apply (e : σ →₀ ℕ) (F : MvPowerSeries σ M) :
    moduleCoeff R e F = F e := rfl

/-- Two module-valued multivariate power series are equal if all their `moduleCoeff`
coefficients agree. -/
theorem ext_moduleCoeff {F G : MvPowerSeries σ M}
    (h : ∀ e : σ →₀ ℕ, moduleCoeff R e F = moduleCoeff R e G) : F = G :=
  funext h

/-- Characterization of equality in `MvPowerSeries σ M` via `moduleCoeff`. -/
theorem ext_moduleCoeff_iff {F G : MvPowerSeries σ M} :
    F = G ↔ ∀ e : σ →₀ ℕ, moduleCoeff R e F = moduleCoeff R e G :=
  ⟨fun h _ ↦ h ▸ rfl, ext_moduleCoeff R⟩

/-- When the coefficient carrier is a semiring, `MvPowerSeries.moduleCoeff` agrees with
`MvPowerSeries.coeff`. -/
theorem moduleCoeff_eq_coeff {A : Type*} [Semiring A] [Module R A] (e : σ →₀ ℕ)
    (F : MvPowerSeries σ A) :
    moduleCoeff R e F = coeff e F := rfl

/-- The single-monomial embedding of an `R`-module `M` at multi-index `e : σ →₀ ℕ` into
`MvPowerSeries σ M`. -/
noncomputable def moduleSingle (e : σ →₀ ℕ) : M →ₗ[R] MvPowerSeries σ M where
  toFun m e' := @ite M (e' = e) (Classical.propDecidable _) m 0
  map_add' m₁ m₂ := funext fun e' ↦ by
    change (@ite M (e' = e) (Classical.propDecidable _) (m₁ + m₂) 0) =
      (@ite M (e' = e) (Classical.propDecidable _) m₁ 0) +
        (@ite M (e' = e) (Classical.propDecidable _) m₂ 0)
    split_ifs <;> simp
  map_smul' r m := funext fun e' ↦ by
    change (@ite M (e' = e) (Classical.propDecidable _) (r • m) 0) =
      r • (@ite M (e' = e) (Classical.propDecidable _) m 0)
    split_ifs <;> simp

/-- Extracting the `e'`-th coefficient of `moduleSingle R e m` yields `m` when `e' = e` and `0`
otherwise. -/
theorem moduleCoeff_moduleSingle [DecidableEq σ] (e' e : σ →₀ ℕ) (m : M) :
    moduleCoeff R e' (moduleSingle R e m) = if e' = e then m else 0 :=
  congrArg (fun d ↦ @ite M (e' = e) d m 0)
    (Subsingleton.elim (Classical.propDecidable (e' = e)) _)

/-- Definitional formula for `MvPowerSeries.moduleSingle` given decidable equality on `σ`. -/
theorem moduleSingle_def [DecidableEq σ] (e : σ →₀ ℕ) :
    moduleSingle R (σ := σ) (M := M) e = LinearMap.single R (fun _ ↦ M) e := by
  refine LinearMap.ext fun m ↦ funext fun e' ↦ ?_
  have h1 : moduleSingle R e m e' = if e' = e then m else 0 :=
    moduleCoeff_moduleSingle R e' e m
  have h2 : (LinearMap.single R (fun _ ↦ M) e : M →ₗ[R] (σ →₀ ℕ) → M) m e' =
      if e' = e then m else 0 := by
    rw [LinearMap.single_apply, Pi.single_apply]
  exact h1.trans h2.symm

/-- Extracting the `e`-th coefficient of `moduleSingle R e m` recovers `m`. -/
@[simp, grind =]
theorem moduleCoeff_moduleSingle_same (e : σ →₀ ℕ) (m : M) :
    moduleCoeff R e (moduleSingle R e m) = m := by
  classical
  simp [moduleCoeff_moduleSingle]

/-- Extracting the `e'`-th coefficient of `moduleSingle R e m` vanishes whenever `e' ≠ e`. -/
theorem moduleCoeff_moduleSingle_of_ne {e' e : σ →₀ ℕ} (h : e' ≠ e) (m : M) :
    moduleCoeff R e' (moduleSingle R e m) = 0 := by
  classical
  simp [moduleCoeff_moduleSingle, h]

/-- If the `e'`-th coefficient of `moduleSingle R e m` is nonzero, then `e' = e`. -/
theorem eq_of_moduleCoeff_moduleSingle_ne_zero {e' e : σ →₀ ℕ} {m : M}
    (h : moduleCoeff R e' (moduleSingle R e m) ≠ 0) : e' = e :=
  by_contra fun hne ↦ h (moduleCoeff_moduleSingle_of_ne R hne m)

@[simp]
theorem moduleCoeff_comp_moduleSingle (e : σ →₀ ℕ) :
    (moduleCoeff R (σ := σ) (M := M) e).comp (moduleSingle R e) = LinearMap.id :=
  LinearMap.ext <| moduleCoeff_moduleSingle_same R e

/-- When `M = R`, `MvPowerSeries.moduleSingle` agrees with `MvPowerSeries.monomial`. -/
theorem moduleSingle_eq_monomial (e : σ →₀ ℕ) (r : R) :
    moduleSingle R e r = monomial e r := by
  classical
  refine ext_moduleCoeff R fun e' ↦ ?_
  rw [moduleCoeff_moduleSingle, moduleCoeff_eq_coeff, coeff_monomial]

end ModuleCoeff

/-! ### Coefficientwise lifting of linear maps -/

section LiftLinear

variable {R M N P : Type*} [Semiring R]
  [AddCommMonoid M] [Module R M] [AddCommMonoid N] [Module R N] [AddCommMonoid P] [Module R P]
  {σ : Type*}

/-- Coefficientwise lifting of an `R`-linear map `f : M →ₗ[R] N` to an `R`-linear map
`MvPowerSeries σ M →ₗ[R] MvPowerSeries σ N`. -/
def liftLinear (f : M →ₗ[R] N) : MvPowerSeries σ M →ₗ[R] MvPowerSeries σ N where
  toFun F e := f (F e)
  map_add' F G := funext fun e ↦ map_add f (F e) (G e)
  map_smul' r F := funext fun e ↦ map_smul f r (F e)

/-- Definitional coefficientwise formula for `MvPowerSeries.liftLinear`. -/
theorem liftLinear_def (f : M →ₗ[R] N) (F : MvPowerSeries σ M) :
    liftLinear f F = fun e ↦ f (moduleCoeff R e F) := rfl

/-- Coefficient extraction formula for `MvPowerSeries.liftLinear`. -/
@[simp, grind =]
theorem moduleCoeff_liftLinear (f : M →ₗ[R] N) (e : σ →₀ ℕ) (F : MvPowerSeries σ M) :
    moduleCoeff R e (liftLinear f F) = f (moduleCoeff R e F) := rfl

/-- Lifting the identity linear map yields the identity on `MvPowerSeries σ M`. -/
@[simp]
theorem liftLinear_id : liftLinear (σ := σ) (LinearMap.id (R := R) (M := M)) = LinearMap.id :=
  LinearMap.ext fun _ ↦ ext_moduleCoeff R fun _ ↦ rfl

/-- `MvPowerSeries.liftLinear` preserves composition of linear maps. -/
theorem liftLinear_comp (g : N →ₗ[R] P) (f : M →ₗ[R] N) :
    liftLinear (σ := σ) (g.comp f) = (liftLinear g).comp (liftLinear f) :=
  LinearMap.ext fun _ ↦ ext_moduleCoeff R fun _ ↦ rfl

/-- Applied composition law for `MvPowerSeries.liftLinear`. -/
theorem liftLinear_comp_apply (g : N →ₗ[R] P) (f : M →ₗ[R] N) (F : MvPowerSeries σ M) :
    liftLinear (g.comp f) F = liftLinear g (liftLinear f F) := rfl

/-- Lifting the zero linear map yields the zero linear map. -/
@[simp]
theorem liftLinear_zero : liftLinear (σ := σ) (0 : M →ₗ[R] N) = 0 :=
  LinearMap.ext fun _ ↦ ext_moduleCoeff R fun _ ↦ rfl

/-- `MvPowerSeries.liftLinear` is additive in the linear map. -/
theorem liftLinear_add (f g : M →ₗ[R] N) :
    liftLinear (σ := σ) (f + g) = liftLinear f + liftLinear g :=
  LinearMap.ext fun _ ↦ ext_moduleCoeff R fun _ ↦ rfl

/-- `MvPowerSeries.liftLinear f` commutes with scalar multiplication by `r : R`. -/
theorem liftLinear_map_smul (f : M →ₗ[R] N) (r : R) (F : MvPowerSeries σ M) :
    liftLinear f (r • F) = r • liftLinear f F :=
  map_smul (liftLinear f) r F

/-- If `f` is injective, then `MvPowerSeries.liftLinear f` is injective. -/
theorem liftLinear_injective {f : M →ₗ[R] N} (hf : Function.Injective f) :
    Function.Injective (liftLinear (σ := σ) f) := fun _ _ h ↦
  ext_moduleCoeff R fun e ↦ hf <| congrArg (moduleCoeff R e) h

/-- If `f` is surjective, then `MvPowerSeries.liftLinear f` is surjective. -/
theorem liftLinear_surjective {f : M →ₗ[R] N} (hf : Function.Surjective f) :
    Function.Surjective (liftLinear (σ := σ) f) := fun G ↦ by
  choose g hg using fun e ↦ hf (moduleCoeff R e G)
  exact ⟨g, ext_moduleCoeff R fun e ↦ hg e⟩

/-- Lifting an `R`-linear map sends a single monomial `moduleSingle R e m` to
`moduleSingle R e (f m)`. -/
@[simp]
theorem liftLinear_moduleSingle (f : M →ₗ[R] N) (e : σ →₀ ℕ) (m : M) :
    liftLinear f (moduleSingle R e m) = moduleSingle R e (f m) := by
  classical
  refine ext_moduleCoeff R fun e' ↦ ?_
  rw [moduleCoeff_liftLinear, moduleCoeff_moduleSingle, moduleCoeff_moduleSingle, apply_ite f,
    map_zero]

/-- Coefficientwise lifting of an `R`-linear equivalence `e : M ≃ₗ[R] N` to an `R`-linear
equivalence `MvPowerSeries σ M ≃ₗ[R] MvPowerSeries σ N`. -/
def liftLinearEquiv (e : M ≃ₗ[R] N) : MvPowerSeries σ M ≃ₗ[R] MvPowerSeries σ N where
  toLinearMap := liftLinear e.toLinearMap
  invFun := liftLinear e.symm.toLinearMap
  left_inv _ := ext_moduleCoeff R fun _ ↦ by simp
  right_inv _ := ext_moduleCoeff R fun _ ↦ by simp

@[simp]
theorem liftLinearEquiv_toLinearMap (e : M ≃ₗ[R] N) :
    (liftLinearEquiv (σ := σ) e).toLinearMap = liftLinear e.toLinearMap := rfl

@[simp]
theorem liftLinearEquiv_apply (e : M ≃ₗ[R] N) (F : MvPowerSeries σ M) :
    liftLinearEquiv e F = liftLinear e.toLinearMap F := rfl

@[simp]
theorem liftLinearEquiv_symm (e : M ≃ₗ[R] N) :
    (liftLinearEquiv (σ := σ) e).symm = liftLinearEquiv e.symm := rfl

@[simp]
theorem liftLinearEquiv_refl :
    liftLinearEquiv (LinearEquiv.refl R M) = LinearEquiv.refl R (MvPowerSeries σ M) :=
  LinearEquiv.ext fun _ ↦ ext_moduleCoeff R fun _ ↦ rfl

/-- `MvPowerSeries.liftLinearEquiv` respects composition of linear equivalences. -/
theorem liftLinearEquiv_trans (e₁ : M ≃ₗ[R] N) (e₂ : N ≃ₗ[R] P) :
    liftLinearEquiv (σ := σ) (e₁.trans e₂) =
      (liftLinearEquiv e₁).trans (liftLinearEquiv e₂) :=
  LinearEquiv.ext fun _ ↦ ext_moduleCoeff R fun _ ↦ rfl

end LiftLinear

section LiftLinearSemiring

variable {R A B : Type*} [Semiring R] [Semiring A] [Module R A] [Semiring B] [Module R B]
  {σ : Type*}

/-- Extracting `coeff` after `MvPowerSeries.liftLinear` applies `f` coefficientwise. -/
@[simp, grind =]
theorem coeff_liftLinear (f : A →ₗ[R] B) (e : σ →₀ ℕ) (F : MvPowerSeries σ A) :
    coeff e (liftLinear f F) = f (coeff e F) := rfl

@[simp]
theorem constantCoeff_liftLinear (f : A →ₗ[R] B) (F : MvPowerSeries σ A) :
    constantCoeff (liftLinear f F) = f (constantCoeff F) := by
  rw [← coeff_zero_eq_constantCoeff_apply, ← coeff_zero_eq_constantCoeff_apply]
  exact coeff_liftLinear f 0 F

@[simp]
theorem liftLinear_monomial (f : A →ₗ[R] B) (e : σ →₀ ℕ) (a : A) :
    liftLinear f (monomial e a) = monomial e (f a) := by
  classical
  ext e'
  simp only [coeff_liftLinear, coeff_monomial]
  split_ifs <;> simp

@[simp]
theorem liftLinear_C (f : A →ₗ[R] B) (a : A) :
    liftLinear f (C a : MvPowerSeries σ A) = C (f a) := by
  rw [← monomial_zero_eq_C_apply, ← monomial_zero_eq_C_apply, liftLinear_monomial]

end LiftLinearSemiring

section LiftLinearComm

variable {R M N A B : Type*} [CommSemiring R]
  [AddCommMonoid M] [Module R M] [AddCommMonoid N] [Module R N]
  [Semiring A] [Algebra R A] [Semiring B] [Algebra R B] {σ : Type*}

/-- `MvPowerSeries.liftLinear` is `R`-homogeneous in the linear map over a commutative
semiring. -/
theorem liftLinear_smul (r : R) (f : M →ₗ[R] N) :
    liftLinear (σ := σ) (r • f) = r • liftLinear f :=
  LinearMap.ext fun _ ↦ ext_moduleCoeff R fun _ ↦ rfl

/-- For an `R`-algebra homomorphism `φ : A →ₐ[R] B`, lifting its underlying linear map agrees
with `MvPowerSeries.map φ.toRingHom`. -/
theorem liftLinear_algHom_toLinearMap (φ : A →ₐ[R] B) (F : MvPowerSeries σ A) :
    liftLinear φ.toLinearMap F = MvPowerSeries.map φ.toRingHom F := by
  ext e
  simp

end LiftLinearComm

/-! ### Antidiagonal convolution lifting of bilinear maps -/

section LiftBilinear

private lemma sum_antidiagonal_assoc {σ α : Type*} [DecidableEq σ] [AddCommMonoid α]
    (e : σ →₀ ℕ) (f : (σ →₀ ℕ) → (σ →₀ ℕ) → (σ →₀ ℕ) → α) :
    (∑ p ∈ Finset.antidiagonal e, ∑ q ∈ Finset.antidiagonal p.1, f q.1 q.2 p.2) =
      ∑ r ∈ Finset.antidiagonal e, ∑ s ∈ Finset.antidiagonal r.2, f r.1 s.1 s.2 := by
  rw [Finset.sum_sigma', Finset.sum_sigma']
  refine Finset.sum_nbij'
    (fun x ↦ ⟨(x.2.1, x.2.2 + x.1.2), (x.2.2, x.1.2)⟩)
    (fun y ↦ ⟨(y.1.1 + y.2.1, y.2.2), (y.1.1, y.2.1)⟩)
    ?_ ?_ ?_ ?_ (fun _ _ ↦ rfl)
  · rintro ⟨⟨ij, k⟩, ⟨i, j⟩⟩ hx
    simp only [Finset.mem_sigma, Finset.mem_antidiagonal] at hx ⊢
    exact ⟨by rw [← add_assoc, hx.2, hx.1], trivial⟩
  · rintro ⟨⟨i, jk⟩, ⟨j, k⟩⟩ hy
    simp only [Finset.mem_sigma, Finset.mem_antidiagonal] at hy ⊢
    exact ⟨by rw [add_assoc, hy.2, hy.1], trivial⟩
  · rintro ⟨⟨ij, k⟩, ⟨i, j⟩⟩ hx
    simp only [Finset.mem_sigma, Finset.mem_antidiagonal] at hx
    exact Sigma.ext (Prod.ext hx.2 rfl) (heq_of_eq rfl)
  · rintro ⟨⟨i, jk⟩, ⟨j, k⟩⟩ hy
    simp only [Finset.mem_sigma, Finset.mem_antidiagonal] at hy
    exact Sigma.ext (Prod.ext rfl hy.2) (heq_of_eq rfl)

variable {R M N P Q S T : Type*} [CommSemiring R]
  [AddCommMonoid M] [Module R M] [AddCommMonoid N] [Module R N]
  [AddCommMonoid P] [Module R P] [AddCommMonoid Q] [Module R Q]
  [AddCommMonoid S] [Module R S] [AddCommMonoid T] [Module R T] {σ : Type*}

/-- Antidiagonal convolution lifting of an `R`-bilinear map `B : M →ₗ[R] N →ₗ[R] P` to
`MvPowerSeries σ M →ₗ[R] MvPowerSeries σ N →ₗ[R] MvPowerSeries σ P`, given at multi-index `e` by
`∑ p ∈ Finset.antidiagonal e, B (moduleCoeff R p.1 F) (moduleCoeff R p.2 G)`. -/
noncomputable def liftBilinear (B : M →ₗ[R] N →ₗ[R] P) :
    MvPowerSeries σ M →ₗ[R] MvPowerSeries σ N →ₗ[R] MvPowerSeries σ P := by
  classical
  exact LinearMap.mk₂ R
    (fun F G e ↦
      ∑ p ∈ Finset.antidiagonal e, B (moduleCoeff R p.1 F) (moduleCoeff R p.2 G))
    (fun F₁ F₂ G ↦ funext fun e ↦ by
      change ∑ p ∈ Finset.antidiagonal e, B (moduleCoeff R p.1 (F₁ + F₂)) (moduleCoeff R p.2 G) =
        (∑ p ∈ Finset.antidiagonal e, B (moduleCoeff R p.1 F₁) (moduleCoeff R p.2 G)) +
          ∑ p ∈ Finset.antidiagonal e, B (moduleCoeff R p.1 F₂) (moduleCoeff R p.2 G)
      simp only [map_add, LinearMap.add_apply, Finset.sum_add_distrib])
    (fun r F G ↦ funext fun e ↦ by
      change ∑ p ∈ Finset.antidiagonal e, B (moduleCoeff R p.1 (r • F)) (moduleCoeff R p.2 G) =
        r • ∑ p ∈ Finset.antidiagonal e, B (moduleCoeff R p.1 F) (moduleCoeff R p.2 G)
      simp only [map_smul, LinearMap.smul_apply, Finset.smul_sum])
    (fun F G₁ G₂ ↦ funext fun e ↦ by
      change ∑ p ∈ Finset.antidiagonal e, B (moduleCoeff R p.1 F) (moduleCoeff R p.2 (G₁ + G₂)) =
        (∑ p ∈ Finset.antidiagonal e, B (moduleCoeff R p.1 F) (moduleCoeff R p.2 G₁)) +
          ∑ p ∈ Finset.antidiagonal e, B (moduleCoeff R p.1 F) (moduleCoeff R p.2 G₂)
      simp only [map_add, Finset.sum_add_distrib])
    (fun r F G ↦ funext fun e ↦ by
      change ∑ p ∈ Finset.antidiagonal e, B (moduleCoeff R p.1 F) (moduleCoeff R p.2 (r • G)) =
        r • ∑ p ∈ Finset.antidiagonal e, B (moduleCoeff R p.1 F) (moduleCoeff R p.2 G)
      simp only [map_smul, Finset.smul_sum])

/-- Definitional antidiagonal convolution formula for `MvPowerSeries.liftBilinear`. -/
theorem liftBilinear_def [DecidableEq σ] (B : M →ₗ[R] N →ₗ[R] P)
    (F : MvPowerSeries σ M) (G : MvPowerSeries σ N) :
    liftBilinear B F G = ((fun e ↦
      ∑ p ∈ Finset.antidiagonal e, B (moduleCoeff R p.1 F) (moduleCoeff R p.2 G)) :
        MvPowerSeries σ P) :=
  ext_moduleCoeff R fun e ↦
    Finset.sum_congr (Finset.ext fun p ↦ by simp [Finset.mem_antidiagonal]) fun _ _ ↦ rfl

/-- Coefficient extraction formula for `MvPowerSeries.liftBilinear`. -/
@[simp, grind =]
theorem moduleCoeff_liftBilinear [DecidableEq σ] (B : M →ₗ[R] N →ₗ[R] P) (e : σ →₀ ℕ)
    (F : MvPowerSeries σ M) (G : MvPowerSeries σ N) :
    moduleCoeff R e (liftBilinear B F G) =
      ∑ p ∈ Finset.antidiagonal e, B (moduleCoeff R p.1 F) (moduleCoeff R p.2 G) := by
  rw [moduleCoeff_apply, liftBilinear_def]

/-- Flipping the arguments of a bilinear map swaps the inputs of `MvPowerSeries.liftBilinear`. -/
theorem liftBilinear_flip (B : M →ₗ[R] N →ₗ[R] P) (F : MvPowerSeries σ M)
    (G : MvPowerSeries σ N) :
    liftBilinear B.flip G F = liftBilinear B F G := by
  classical
  refine ext_moduleCoeff R fun e ↦ ?_
  simp only [moduleCoeff_liftBilinear, LinearMap.flip_apply]
  exact Finset.sum_equiv (Equiv.prodComm (σ →₀ ℕ) (σ →₀ ℕ))
    (fun p ↦ by simp [Finset.mem_antidiagonal, add_comm]) (fun _ _ ↦ rfl)

/-- Naturality of `MvPowerSeries.liftBilinear` under precomposition on the left. -/
theorem liftBilinear_comp_left (B : M →ₗ[R] N →ₗ[R] P) (f : Q →ₗ[R] M)
    (F : MvPowerSeries σ Q) (G : MvPowerSeries σ N) :
    liftBilinear (B.comp f) F G = liftBilinear B (liftLinear f F) G := by
  classical
  exact ext_moduleCoeff R fun _ ↦ by
    simp only [moduleCoeff_liftBilinear, LinearMap.comp_apply, moduleCoeff_liftLinear]

/-- Naturality of `MvPowerSeries.liftBilinear` under precomposition on the right. -/
theorem liftBilinear_comp_right (B : M →ₗ[R] N →ₗ[R] P) (g : Q →ₗ[R] N)
    (F : MvPowerSeries σ M) (G : MvPowerSeries σ Q) :
    liftBilinear (B.compl₂ g) F G = liftBilinear B F (liftLinear g G) := by
  classical
  exact ext_moduleCoeff R fun _ ↦ by
    simp only [moduleCoeff_liftBilinear, LinearMap.compl₂_apply, moduleCoeff_liftLinear]

/-- Naturality of `MvPowerSeries.liftBilinear` under postcomposition by a linear map. -/
theorem liftLinear_liftBilinear (h : P →ₗ[R] Q) (B : M →ₗ[R] N →ₗ[R] P)
    (F : MvPowerSeries σ M) (G : MvPowerSeries σ N) :
    liftLinear h (liftBilinear B F G) = liftBilinear (B.compr₂ h) F G := by
  classical
  exact ext_moduleCoeff R fun _ ↦ by
    simp only [moduleCoeff_liftLinear, moduleCoeff_liftBilinear, map_sum, LinearMap.compr₂_apply]

/-- Heterogeneous associativity of `MvPowerSeries.liftBilinear`: any pointwise associative
identity `B₂ (B₁ m n) q = B₄ m (B₃ n q)` lifts to the antidiagonal convolutions on multivariate
formal power series. -/
theorem liftBilinear_assoc_of_assoc
    (B₁ : M →ₗ[R] N →ₗ[R] P) (B₂ : P →ₗ[R] Q →ₗ[R] T)
    (B₃ : N →ₗ[R] Q →ₗ[R] S) (B₄ : M →ₗ[R] S →ₗ[R] T)
    (hassoc : ∀ m n q, B₂ (B₁ m n) q = B₄ m (B₃ n q))
    (F : MvPowerSeries σ M) (G : MvPowerSeries σ N) (H : MvPowerSeries σ Q) :
    liftBilinear B₂ (liftBilinear B₁ F G) H = liftBilinear B₄ F (liftBilinear B₃ G H) := by
  classical
  refine ext_moduleCoeff R fun e ↦ ?_
  simp only [moduleCoeff_liftBilinear, map_sum, LinearMap.sum_apply]
  trans ∑ p ∈ Finset.antidiagonal e, ∑ q ∈ Finset.antidiagonal p.1,
      B₄ (moduleCoeff R q.1 F) (B₃ (moduleCoeff R q.2 G) (moduleCoeff R p.2 H))
  · exact Finset.sum_congr rfl fun p _ ↦ Finset.sum_congr rfl fun q _ ↦ hassoc _ _ _
  · exact sum_antidiagonal_assoc e fun a b c ↦
      B₄ (moduleCoeff R a F) (B₃ (moduleCoeff R b G) (moduleCoeff R c H))

/-- If an `R`-bilinear multiplication `B : M →ₗ[R] M →ₗ[R] M` is associative, then so is its
convolution lift `MvPowerSeries.liftBilinear B`. -/
theorem liftBilinear_assoc (B : M →ₗ[R] M →ₗ[R] M)
    (hassoc : ∀ x y z, B (B x y) z = B x (B y z)) (F G H : MvPowerSeries σ M) :
    liftBilinear B (liftBilinear B F G) H = liftBilinear B F (liftBilinear B G H) :=
  liftBilinear_assoc_of_assoc B B B B hassoc F G H

/-- Pairing a single-monomial series `moduleSingle R e m` on the left with
`MvPowerSeries.liftBilinear` shifts the coefficients of `G` by `e`. -/
theorem liftBilinear_moduleSingle_left (B : M →ₗ[R] N →ₗ[R] P) (e : σ →₀ ℕ) (m : M)
    (G : MvPowerSeries σ N) :
    liftBilinear B (moduleSingle R e m) G =
      ((fun d ↦ if e ≤ d then B m (moduleCoeff R (d - e) G) else 0) : MvPowerSeries σ P) := by
  classical
  refine ext_moduleCoeff R fun d ↦ ?_
  have hne : ∀ p ∈ Finset.antidiagonal d,
      B (moduleCoeff R p.1 (moduleSingle R e m)) (moduleCoeff R p.2 G) ≠ 0 → p.1 = e := by
    intro p _ hp
    by_contra hpe
    exact hp (by rw [moduleCoeff_moduleSingle_of_ne R hpe, map_zero, LinearMap.zero_apply])
  rw [moduleCoeff_liftBilinear, ← Finset.sum_filter_of_ne hne,
    Finset.HasAntidiagonal.filter_fst_eq_antidiagonal _ e, Finset.sum_ite_index]
  simp only [Finset.sum_singleton, moduleCoeff_moduleSingle_same, Finset.sum_empty]
  rfl

/-- Coefficient extraction for `MvPowerSeries.liftBilinear_moduleSingle_left`. -/
theorem moduleCoeff_liftBilinear_moduleSingle_left (B : M →ₗ[R] N →ₗ[R] P) (e d : σ →₀ ℕ)
    (m : M) (G : MvPowerSeries σ N) :
    moduleCoeff R d (liftBilinear B (moduleSingle R e m) G) =
      if e ≤ d then B m (moduleCoeff R (d - e) G) else 0 :=
  congrArg (moduleCoeff R d) (liftBilinear_moduleSingle_left B e m G)

/-- Pairing two single-monomial series under `MvPowerSeries.liftBilinear` yields the single
monomial at the sum of exponents. -/
@[simp]
theorem liftBilinear_moduleSingle_moduleSingle (B : M →ₗ[R] N →ₗ[R] P) (e₁ e₂ : σ →₀ ℕ)
    (m : M) (n : N) :
    liftBilinear B (moduleSingle R e₁ m) (moduleSingle R e₂ n) =
      moduleSingle R (e₁ + e₂) (B m n) := by
  classical
  refine ext_moduleCoeff R fun d ↦ ?_
  rw [moduleCoeff_liftBilinear_moduleSingle_left]
  by_cases h1 : e₁ ≤ d <;> by_cases h2 : d = e₁ + e₂
  · subst h2
    simp
  · have hne : d - e₁ ≠ e₂ := fun heq ↦ h2 (by rw [← heq, add_tsub_cancel_of_le h1])
    rw [ite_eq_left h1, moduleCoeff_moduleSingle_of_ne R hne, map_zero,
      moduleCoeff_moduleSingle_of_ne R h2]
  · exact absurd (h2 ▸ le_self_add) h1
  · rw [ite_eq_right h1, moduleCoeff_moduleSingle_of_ne R h2]

end LiftBilinear

section LiftBilinearSemiring

variable {R A B C' M N P : Type*} [CommSemiring R]
  [Semiring A] [Module R A] [Semiring B] [Module R B] [Semiring C'] [Module R C']
  [AddCommMonoid M] [Module R M] [AddCommMonoid N] [Module R N] [AddCommMonoid P] [Module R P]
  {σ : Type*}

/-- Pairing a constant power series on the left with `MvPowerSeries.liftBilinear` reduces to
coefficientwise application via `MvPowerSeries.liftLinear`. -/
@[simp]
theorem liftBilinear_C_left (f : A →ₗ[R] N →ₗ[R] P) (a : A) (G : MvPowerSeries σ N) :
    liftBilinear f (C a) G = liftLinear (f a) G := by
  classical
  refine ext_moduleCoeff R fun e ↦ ?_
  rw [moduleCoeff_liftBilinear, moduleCoeff_liftLinear, Finset.sum_eq_single (0, e)]
  · simp [moduleCoeff_eq_coeff]
  · rintro ⟨u, v⟩ huv hne
    rw [Finset.mem_antidiagonal] at huv
    have hu : u ≠ 0 := fun h0 ↦ hne (Prod.ext h0 (by simpa [h0] using huv))
    simp [moduleCoeff_eq_coeff, coeff_C_of_ne_zero hu]
  · simp [Finset.mem_antidiagonal]

/-- Pairing a constant power series on the right with `MvPowerSeries.liftBilinear` reduces to
coefficientwise application of the flipped linear map. -/
@[simp]
theorem liftBilinear_C_right (f : M →ₗ[R] A →ₗ[R] P) (F : MvPowerSeries σ M) (a : A) :
    liftBilinear f F (C a) = liftLinear (f.flip a) F := by
  rw [← liftBilinear_flip, liftBilinear_C_left]

@[simp, grind =]
theorem coeff_liftBilinear [DecidableEq σ] (f : A →ₗ[R] B →ₗ[R] C') (e : σ →₀ ℕ)
    (F : MvPowerSeries σ A) (G : MvPowerSeries σ B) :
    coeff e (liftBilinear f F G) =
      ∑ p ∈ Finset.antidiagonal e, f (coeff p.1 F) (coeff p.2 G) :=
  moduleCoeff_liftBilinear f e F G

@[simp]
theorem constantCoeff_liftBilinear (f : A →ₗ[R] B →ₗ[R] C')
    (F : MvPowerSeries σ A) (G : MvPowerSeries σ B) :
    constantCoeff (liftBilinear f F G) = f (constantCoeff F) (constantCoeff G) := by
  classical
  rw [← coeff_zero_eq_constantCoeff_apply, coeff_liftBilinear]
  simp

theorem liftBilinear_C_C (f : A →ₗ[R] B →ₗ[R] C') (a : A) (b : B) :
    liftBilinear f (C a : MvPowerSeries σ A) (C b : MvPowerSeries σ B) = C (f a b) := by
  rw [liftBilinear_C_left, liftLinear_C]

/-- For an `R`-algebra `D`, lifting the algebra multiplication `LinearMap.mul R D` reproduces
power series multiplication on `MvPowerSeries σ D`. -/
@[simp]
theorem liftBilinear_mul {D : Type*} [Semiring D] [Algebra R D]
    (F G : MvPowerSeries σ D) :
    liftBilinear (LinearMap.mul R D) F G = F * G := by
  classical
  ext e
  rw [← moduleCoeff_eq_coeff (R := R), moduleCoeff_liftBilinear, coeff_mul]
  rfl

end LiftBilinearSemiring

/-! ### Scalar power series convolution action -/

section SeriesSMul

variable {R M N : Type*} [CommSemiring R]
  [AddCommMonoid M] [Module R M] [AddCommMonoid N] [Module R N] {σ : Type*}

/-- Convolution action of scalar multivariate power series `MvPowerSeries σ R` on module-valued
series `MvPowerSeries σ M`, defined as `liftBilinear (LinearMap.lsmul R M)` without registering a
global `Module` instance (avoiding any typeclass diamond when `M = R`). -/
noncomputable def seriesSMul :
    MvPowerSeries σ R →ₗ[R] MvPowerSeries σ M →ₗ[R] MvPowerSeries σ M :=
  liftBilinear (LinearMap.lsmul R M)

/-- Definitional formula for `MvPowerSeries.seriesSMul`. -/
theorem seriesSMul_def :
    seriesSMul (R := R) (σ := σ) (M := M) = liftBilinear (LinearMap.lsmul R M) := rfl

/-- Coefficientwise convolution formula for `MvPowerSeries.seriesSMul`. -/
@[simp, grind =]
theorem moduleCoeff_seriesSMul [DecidableEq σ] (a : MvPowerSeries σ R)
    (F : MvPowerSeries σ M) (e : σ →₀ ℕ) :
    moduleCoeff R e (seriesSMul a F) =
      ∑ p ∈ Finset.antidiagonal e, coeff p.1 a • moduleCoeff R p.2 F := by
  rw [seriesSMul_def]
  exact moduleCoeff_liftBilinear (LinearMap.lsmul R M) e a F

/-- A constant scalar series `C r` acts on `MvPowerSeries σ M` by scalar multiplication `r • F`. -/
@[simp]
theorem seriesSMul_C (r : R) (F : MvPowerSeries σ M) :
    seriesSMul (C r) F = r • F := by
  rw [seriesSMul_def, liftBilinear_C_left]
  exact ext_moduleCoeff R fun _ ↦ rfl

/-- The unit scalar series `1` acts as the identity via `MvPowerSeries.seriesSMul`. -/
@[simp]
theorem seriesSMul_one (F : MvPowerSeries σ M) :
    seriesSMul (1 : MvPowerSeries σ R) F = F := by
  rw [← map_one C, seriesSMul_C, one_smul]

/-- `MvPowerSeries.seriesSMul` annihilates `0` on the left. -/
theorem seriesSMul_zero_left (F : MvPowerSeries σ M) :
    seriesSMul (0 : MvPowerSeries σ R) F = 0 := by
  simp

/-- `MvPowerSeries.seriesSMul` annihilates `0` on the right. -/
theorem seriesSMul_zero_right (a : MvPowerSeries σ R) :
    seriesSMul a (0 : MvPowerSeries σ M) = 0 :=
  map_zero _

/-- Associativity of `MvPowerSeries.seriesSMul` with multiplication in `MvPowerSeries σ R`. -/
theorem seriesSMul_mul (a b : MvPowerSeries σ R) (F : MvPowerSeries σ M) :
    seriesSMul (a * b) F = seriesSMul a (seriesSMul b F) := by
  rw [seriesSMul_def, ← liftBilinear_mul (R := R)]
  exact liftBilinear_assoc_of_assoc
    (LinearMap.mul R R) (LinearMap.lsmul R M) (LinearMap.lsmul R M) (LinearMap.lsmul R M)
    (fun r s m ↦ mul_smul r s m) a b F

/-- Over an `R`-algebra `A`, `MvPowerSeries.seriesSMul` agrees with multiplication by the image
of `a` under `MvPowerSeries.map (algebraMap R A)`. -/
theorem seriesSMul_eq_mul {A : Type*} [Semiring A] [Algebra R A]
    (a : MvPowerSeries σ R) (F : MvPowerSeries σ A) :
    seriesSMul a F = MvPowerSeries.map (algebraMap R A) a * F := by
  classical
  ext e
  rw [← moduleCoeff_eq_coeff (R := R), moduleCoeff_seriesSMul, coeff_mul]
  refine Finset.sum_congr rfl fun p _ ↦ ?_
  rw [coeff_map, Algebra.smul_def, moduleCoeff_eq_coeff]

/-- When `M = R`, `MvPowerSeries.seriesSMul a F` is ordinary multiplication `a * F`. -/
theorem seriesSMul_eq_mul_self (a F : MvPowerSeries σ R) :
    seriesSMul a F = a * F := by
  rw [seriesSMul_eq_mul, Algebra.algebraMap_self, map_id, RingHom.id_apply]

/-- Every coefficientwise lifted `R`-linear map commutes with `MvPowerSeries.seriesSMul`. -/
theorem liftLinear_seriesSMul (f : M →ₗ[R] N) (a : MvPowerSeries σ R)
    (F : MvPowerSeries σ M) :
    liftLinear f (seriesSMul a F) = seriesSMul a (liftLinear f F) := by
  classical
  exact ext_moduleCoeff R fun _ ↦ by
    simp only [moduleCoeff_liftLinear, moduleCoeff_seriesSMul, map_sum, map_smul]

/-- Acting by a monomial `monomial e r` via `MvPowerSeries.seriesSMul` shifts and scales the
coefficients of `F`. -/
theorem seriesSMul_monomial (e : σ →₀ ℕ) (r : R) (F : MvPowerSeries σ M) :
    seriesSMul (monomial e r) F =
      ((fun d ↦ if e ≤ d then r • moduleCoeff R (d - e) F else 0) : MvPowerSeries σ M) := by
  rw [seriesSMul_def, ← moduleSingle_eq_monomial]
  exact liftBilinear_moduleSingle_left (LinearMap.lsmul R M) e r F

/-- Action of `a : MvPowerSeries σ R` on a single monomial `moduleSingle R e m`. -/
theorem seriesSMul_moduleSingle (a : MvPowerSeries σ R) (e : σ →₀ ℕ) (m : M) :
    seriesSMul a (moduleSingle R e m) =
      ((fun d ↦ if e ≤ d then coeff (d - e) a • m else 0) : MvPowerSeries σ M) := by
  classical
  refine ext_moduleCoeff R fun d ↦ ?_
  rw [seriesSMul_def, ← liftBilinear_flip, liftBilinear_moduleSingle_left]
  simp [moduleCoeff_eq_coeff]

@[simp]
theorem seriesSMul_monomial_moduleSingle (e₁ e₂ : σ →₀ ℕ) (r : R) (m : M) :
    seriesSMul (monomial e₁ r) (moduleSingle R e₂ m) = moduleSingle R (e₁ + e₂) (r • m) := by
  rw [seriesSMul_def, ← moduleSingle_eq_monomial]
  exact liftBilinear_moduleSingle_moduleSingle (LinearMap.lsmul R M) e₁ e₂ r m

end SeriesSMul

section ConstEmbed

variable (R : Type*) [Semiring R] {σ M : Type*} [AddCommMonoid M] [Module R M]

/-- The constant-series embedding `M →ₗ[R] MvPowerSeries σ M`, placing elements of `M` in degree
`0`. -/
noncomputable def toMvPowerSeriesConst : M →ₗ[R] MvPowerSeries σ M :=
  moduleSingle R 0

/-- Definitional formula for `MvPowerSeries.toMvPowerSeriesConst`. -/
theorem toMvPowerSeriesConst_def :
    toMvPowerSeriesConst R (σ := σ) (M := M) = moduleSingle R 0 := rfl

/-- Coefficient formula for `MvPowerSeries.toMvPowerSeriesConst` given decidable equality on
`σ`. -/
@[simp]
theorem moduleCoeff_toMvPowerSeriesConst [DecidableEq σ] (e : σ →₀ ℕ) (m : M) :
    moduleCoeff R e (toMvPowerSeriesConst R m) = if e = 0 then m else 0 :=
  moduleCoeff_moduleSingle R e 0 m

@[simp]
theorem moduleCoeff_zero_toMvPowerSeriesConst (m : M) :
    moduleCoeff R (0 : σ →₀ ℕ) (toMvPowerSeriesConst R m) = m :=
  moduleCoeff_moduleSingle_same R 0 m

theorem seriesSMul_monomial_toMvPowerSeriesConst {R' : Type*} [CommSemiring R']
    {M' : Type*} [AddCommMonoid M'] [Module R' M'] (e : σ →₀ ℕ) (r : R') (m : M') :
    seriesSMul (monomial e r) (toMvPowerSeriesConst R' m) = moduleSingle R' e (r • m) := by
  rw [toMvPowerSeriesConst_def, seriesSMul_monomial_moduleSingle, add_zero]

end ConstEmbed

/-! ### Series-linear extensions of linear maps into module power series -/

section LiftSeriesLinear

variable {R M N P : Type*} [CommSemiring R]
  [AddCommMonoid M] [Module R M] [AddCommMonoid N] [Module R N] [AddCommMonoid P] [Module R P]
  {σ : Type*}

/-- Canonical extension of an `R`-linear map `T : M →ₗ[R] MvPowerSeries σ N` to a
`seriesSMul`-linear operator `MvPowerSeries σ M →ₗ[R] MvPowerSeries σ N`, given at multi-index
`e` by `∑ p ∈ Finset.antidiagonal e, moduleCoeff R p.2 (T (moduleCoeff R p.1 F))`. -/
noncomputable def liftSeriesLinear (T : M →ₗ[R] MvPowerSeries σ N) :
    MvPowerSeries σ M →ₗ[R] MvPowerSeries σ N where
  toFun F e := by
    classical
    exact ∑ p ∈ Finset.antidiagonal e, moduleCoeff R p.2 (T (moduleCoeff R p.1 F))
  map_add' F G := funext fun e ↦ by
    classical
    change ∑ p ∈ Finset.antidiagonal e, moduleCoeff R p.2 (T (moduleCoeff R p.1 (F + G))) =
      (∑ p ∈ Finset.antidiagonal e, moduleCoeff R p.2 (T (moduleCoeff R p.1 F))) +
        ∑ p ∈ Finset.antidiagonal e, moduleCoeff R p.2 (T (moduleCoeff R p.1 G))
    simp only [map_add, Finset.sum_add_distrib]
  map_smul' r F := funext fun e ↦ by
    classical
    change ∑ p ∈ Finset.antidiagonal e, moduleCoeff R p.2 (T (moduleCoeff R p.1 (r • F))) =
      r • ∑ p ∈ Finset.antidiagonal e, moduleCoeff R p.2 (T (moduleCoeff R p.1 F))
    simp only [map_smul, Finset.smul_sum]

/-- Definitional antidiagonal sum formula for `MvPowerSeries.liftSeriesLinear`. -/
theorem liftSeriesLinear_def [DecidableEq σ] (T : M →ₗ[R] MvPowerSeries σ N)
    (F : MvPowerSeries σ M) :
    liftSeriesLinear T F = ((fun e ↦
      ∑ p ∈ Finset.antidiagonal e, moduleCoeff R p.2 (T (moduleCoeff R p.1 F))) :
        MvPowerSeries σ N) :=
  ext_moduleCoeff R fun e ↦
    Finset.sum_congr (Finset.ext fun p ↦ by simp [Finset.mem_antidiagonal]) fun _ _ ↦ rfl

/-- Coefficient extraction formula for `MvPowerSeries.liftSeriesLinear`. -/
@[simp, grind =]
theorem moduleCoeff_liftSeriesLinear [DecidableEq σ] (T : M →ₗ[R] MvPowerSeries σ N)
    (e : σ →₀ ℕ) (F : MvPowerSeries σ M) :
    moduleCoeff R e (liftSeriesLinear T F) =
      ∑ p ∈ Finset.antidiagonal e, moduleCoeff R p.2 (T (moduleCoeff R p.1 F)) := by
  rw [moduleCoeff_apply, liftSeriesLinear_def]

/-- Evaluating `MvPowerSeries.liftSeriesLinear T` on a single monomial `moduleSingle R e m`
shifts `T m` by `monomial e 1` via `MvPowerSeries.seriesSMul`. -/
theorem liftSeriesLinear_moduleSingle (T : M →ₗ[R] MvPowerSeries σ N) (e : σ →₀ ℕ) (m : M) :
    liftSeriesLinear T (moduleSingle R e m) = seriesSMul (monomial e (1 : R)) (T m) := by
  classical
  refine ext_moduleCoeff R fun d ↦ ?_
  have hne : ∀ p ∈ Finset.antidiagonal d,
      moduleCoeff R p.2 (T (moduleCoeff R p.1 (moduleSingle R e m))) ≠ 0 → p.1 = e := by
    intro p _ hp
    by_contra hpe
    exact hp (by rw [moduleCoeff_moduleSingle_of_ne R hpe, map_zero, map_zero])
  rw [moduleCoeff_liftSeriesLinear, ← Finset.sum_filter_of_ne hne,
    Finset.HasAntidiagonal.filter_fst_eq_antidiagonal _ e, Finset.sum_ite_index]
  simp only [Finset.sum_singleton, moduleCoeff_moduleSingle_same, Finset.sum_empty]
  rw [seriesSMul_monomial]
  change (if e ≤ d then moduleCoeff R (d - e) (T m) else 0) =
    if e ≤ d then (1 : R) • moduleCoeff R (d - e) (T m) else 0
  simp only [one_smul]

/-- Evaluating `MvPowerSeries.liftSeriesLinear T` on the degree-`0` constant monomial
`moduleSingle R 0 m` recovers `T m`. -/
@[simp]
theorem liftSeriesLinear_moduleSingle_zero (T : M →ₗ[R] MvPowerSeries σ N) (m : M) :
    liftSeriesLinear T (moduleSingle R 0 m) = T m := by
  rw [liftSeriesLinear_moduleSingle, monomial_zero_one, seriesSMul_one]

@[simp]
theorem liftSeriesLinear_toMvPowerSeriesConst (T : M →ₗ[R] MvPowerSeries σ N) (m : M) :
    liftSeriesLinear T (toMvPowerSeriesConst R m) = T m :=
  liftSeriesLinear_moduleSingle_zero T m

/-- `MvPowerSeries.liftSeriesLinear T` is `seriesSMul`-linear. -/
theorem liftSeriesLinear_seriesSMul (T : M →ₗ[R] MvPowerSeries σ N)
    (a : MvPowerSeries σ R) (F : MvPowerSeries σ M) :
    liftSeriesLinear T (seriesSMul a F) = seriesSMul a (liftSeriesLinear T F) := by
  classical
  refine ext_moduleCoeff R fun e ↦ ?_
  simp only [moduleCoeff_liftSeriesLinear, moduleCoeff_seriesSMul, map_sum, map_smul,
    Finset.smul_sum]
  exact sum_antidiagonal_assoc e fun p q r ↦
    coeff p a • moduleCoeff R r (T (moduleCoeff R q F))

/-- Precomposing `MvPowerSeries.liftSeriesLinear T` with `MvPowerSeries.liftLinear f` equals
lifting `T.comp f`. -/
theorem liftSeriesLinear_comp_liftLinear (T : N →ₗ[R] MvPowerSeries σ P) (f : M →ₗ[R] N) :
    (liftSeriesLinear T).comp (liftLinear f) = liftSeriesLinear (T.comp f) := by
  classical
  refine LinearMap.ext fun F ↦ ext_moduleCoeff R fun e ↦ ?_
  simp only [LinearMap.comp_apply, moduleCoeff_liftSeriesLinear, moduleCoeff_liftLinear]

/-- Postcomposing `MvPowerSeries.liftSeriesLinear T` with `MvPowerSeries.liftLinear g` equals
lifting `(liftLinear g).comp T`. -/
theorem liftLinear_comp_liftSeriesLinear (g : N →ₗ[R] P) (T : M →ₗ[R] MvPowerSeries σ N) :
    (liftLinear g).comp (liftSeriesLinear T) = liftSeriesLinear ((liftLinear g).comp T) := by
  classical
  refine LinearMap.ext fun F ↦ ext_moduleCoeff R fun e ↦ ?_
  simp only [LinearMap.comp_apply, moduleCoeff_liftLinear, moduleCoeff_liftSeriesLinear, map_sum]

/-- Composition law for `MvPowerSeries.liftSeriesLinear`. -/
theorem liftSeriesLinear_comp (U : N →ₗ[R] MvPowerSeries σ P)
    (T : M →ₗ[R] MvPowerSeries σ N) :
    (liftSeriesLinear U).comp (liftSeriesLinear T) =
      liftSeriesLinear ((liftSeriesLinear U).comp T) := by
  classical
  refine LinearMap.ext fun F ↦ ext_moduleCoeff R fun e ↦ ?_
  simp only [LinearMap.comp_apply, moduleCoeff_liftSeriesLinear, map_sum]
  exact sum_antidiagonal_assoc e fun p q r ↦
    moduleCoeff R r (U (moduleCoeff R q (T (moduleCoeff R p F))))

/-- Lifting the constant-monomial embedding `moduleSingle R 0` yields the identity operator on
`MvPowerSeries σ M`. -/
@[simp]
theorem liftSeriesLinear_moduleSingle_zero_eq_id :
    liftSeriesLinear (moduleSingle R (σ := σ) (M := M) 0) = LinearMap.id := by
  classical
  refine LinearMap.ext fun F ↦ ext_moduleCoeff R fun e ↦ ?_
  rw [moduleCoeff_liftSeriesLinear, LinearMap.id_apply, Finset.sum_eq_single (e, 0)]
  · simp
  · rintro ⟨u, v⟩ huv hne
    rw [Finset.mem_antidiagonal] at huv
    have hv : v ≠ 0 := fun h0 ↦ hne (Prod.ext (by simpa [h0] using huv) h0)
    exact moduleCoeff_moduleSingle_of_ne R hv _
  · simp [Finset.mem_antidiagonal]

/-- Recovering `MvPowerSeries.liftLinear f` as `liftSeriesLinear` applied to
`(toMvPowerSeriesConst R).comp f`. -/
theorem liftSeriesLinear_eq_liftLinear (f : M →ₗ[R] N) :
    liftSeriesLinear ((toMvPowerSeriesConst R (σ := σ)).comp f) = liftLinear f := by
  rw [toMvPowerSeriesConst_def, ← liftSeriesLinear_comp_liftLinear,
    liftSeriesLinear_moduleSingle_zero_eq_id, LinearMap.id_comp]

/-- `MvPowerSeries.liftSeriesLinear` is injective on linear maps `M →ₗ[R] MvPowerSeries σ N`. -/
theorem liftSeriesLinear_inj {T₁ T₂ : M →ₗ[R] MvPowerSeries σ N} :
    liftSeriesLinear T₁ = liftSeriesLinear T₂ ↔ T₁ = T₂ := by
  refine ⟨fun h ↦ LinearMap.ext fun m ↦ ?_, fun h ↦ h ▸ rfl⟩
  have hm := LinearMap.congr_fun h (moduleSingle R 0 m)
  simpa using hm

end LiftSeriesLinear

/-! ### Two-variable coordinate substitution -/

section SubstPair

variable {K σ : Type*} [CommRing K]

/-- Substituting any pair of coordinate indeterminates `![X i, X j]` into a two-variable formal
power series satisfies `MvPowerSeries.HasSubst`. -/
theorem hasSubst_X_pair (i j : σ) :
    HasSubst (S := K) ![X i, X j] :=
  HasSubst.X_X

/-- Two-variable coordinate substitution sending a bivariate series `f : MvPowerSeries (Fin 2) K`
to `f(X i, X j) : MvPowerSeries σ K`. -/
noncomputable def substPair (f : MvPowerSeries (Fin 2) K) (i j : σ) : MvPowerSeries σ K :=
  MvPowerSeries.subst ![X i, X j] f

/-- Definitional formula for `MvPowerSeries.substPair`. -/
theorem substPair_def (f : MvPowerSeries (Fin 2) K) (i j : σ) :
    substPair f i j = MvPowerSeries.subst ![X i, X j] f := rfl

/-- `MvPowerSeries.substPair` preserves `0`. -/
@[simp]
theorem substPair_zero (i j : σ) :
    substPair (0 : MvPowerSeries (Fin 2) K) i j = 0 := by
  rw [substPair_def, ← substAlgHom_apply (R := K) (hasSubst_X_pair i j), map_zero]

/-- `MvPowerSeries.substPair` preserves `1`. -/
@[simp]
theorem substPair_one (i j : σ) :
    substPair (1 : MvPowerSeries (Fin 2) K) i j = 1 := by
  rw [substPair_def, ← substAlgHom_apply (R := K) (hasSubst_X_pair i j), map_one]

/-- `MvPowerSeries.substPair` is additive. -/
theorem substPair_add (f g : MvPowerSeries (Fin 2) K) (i j : σ) :
    substPair (f + g) i j = substPair f i j + substPair g i j :=
  subst_add (hasSubst_X_pair i j) f g

/-- `MvPowerSeries.substPair` preserves subtraction. -/
theorem substPair_sub (f g : MvPowerSeries (Fin 2) K) (i j : σ) :
    substPair (f - g) i j = substPair f i j - substPair g i j :=
  subst_sub (hasSubst_X_pair i j) f g

/-- `MvPowerSeries.substPair` is multiplicative. -/
theorem substPair_mul (f g : MvPowerSeries (Fin 2) K) (i j : σ) :
    substPair (f * g) i j = substPair f i j * substPair g i j :=
  subst_mul (hasSubst_X_pair i j) f g

/-- `MvPowerSeries.substPair` is `K`-linear. -/
theorem substPair_smul (r : K) (f : MvPowerSeries (Fin 2) K) (i j : σ) :
    substPair (r • f) i j = r • substPair f i j :=
  subst_smul (hasSubst_X_pair i j) r f

/-- `MvPowerSeries.substPair` fixes constant series `C r`. -/
@[simp]
theorem substPair_C (r : K) (i j : σ) :
    substPair (C r) i j = C r :=
  subst_C r

/-- `MvPowerSeries.substPair` sends `X 0` to `X i`. -/
@[simp]
theorem substPair_X_zero (i j : σ) :
    substPair (X 0 : MvPowerSeries (Fin 2) K) i j = X i := by
  rw [substPair_def, subst_X (R := K) (hasSubst_X_pair i j)]
  rfl

/-- `MvPowerSeries.substPair` sends `X 1` to `X j`. -/
@[simp]
theorem substPair_X_one (i j : σ) :
    substPair (X 1 : MvPowerSeries (Fin 2) K) i j = X j := by
  rw [substPair_def, subst_X (R := K) (hasSubst_X_pair i j)]
  rfl

/-- `MvPowerSeries.substPair` agrees unconditionally with variable renaming
`MvPowerSeries.rename ![i, j]`. -/
theorem substPair_eq_rename (f : MvPowerSeries (Fin 2) K) (i j : σ) :
    substPair f i j = MvPowerSeries.rename ![i, j] f := by
  have hX : ![(X i : MvPowerSeries σ K), X j] = X ∘ ![i, j] := by
    funext s
    fin_cases s <;> rfl
  rw [substPair_def, rename_eq_subst, hX]

/-- Exact coefficient formula for `MvPowerSeries.substPair f i j` when `i ≠ j`: the `d`-th
coefficient vanishes unless `d` is supported on `{i, j}`, in which case it equals the
`(d i, d j)`-th coefficient of `f`. -/
theorem coeff_substPair_of_ne [DecidableEq σ] {i j : σ} (hij : i ≠ j)
    (f : MvPowerSeries (Fin 2) K) (d : σ →₀ ℕ) :
    coeff d (substPair f i j) =
      if d = d i • Finsupp.single i 1 + d j • Finsupp.single j 1
      then coeff (d i • Finsupp.single 0 1 + d j • Finsupp.single 1 1) f
      else 0 := by
  rw [substPair_def, coeff_subst (hasSubst_X_pair i j) f d]
  have hprod : ∀ e : Fin 2 →₀ ℕ,
      (e.prod fun s n ↦ (![(X i : MvPowerSeries σ K), X j] s) ^ n) =
        monomial (e 0 • Finsupp.single i 1 + e 1 • Finsupp.single j 1) (1 : K) := by
    intro e
    rw [Finsupp.prod_fintype _ _ (fun _ ↦ by simp), Fin.prod_univ_two]
    simp only [Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_fin_one, X_pow_eq,
      monomial_mul_monomial, mul_one, Finsupp.smul_single, smul_eq_mul]
  have huniq : ∀ e : Fin 2 →₀ ℕ,
      d = e 0 • Finsupp.single i 1 + e 1 • Finsupp.single j 1 →
        e = d i • Finsupp.single 0 1 + d j • Finsupp.single 1 1 := by
    intro e he
    have hi : d i = e 0 := by
      simpa [add_apply, Finsupp.smul_single, hij.symm] using congrArg (fun u ↦ u i) he
    have hj : d j = e 1 := by
      simpa [add_apply, Finsupp.smul_single, hij] using congrArg (fun u ↦ u j) he
    ext s
    fin_cases s <;> simp [hi, hj]
  split_ifs with hd
  · rw [finsum_eq_single _ (d i • Finsupp.single 0 1 + d j • Finsupp.single 1 1)]
    · have he0 : ((d i • Finsupp.single (0 : Fin 2) 1 +
          d j • Finsupp.single 1 1 : Fin 2 →₀ ℕ) 0) = d i := by simp
      have he1 : ((d i • Finsupp.single (0 : Fin 2) 1 +
          d j • Finsupp.single 1 1 : Fin 2 →₀ ℕ) 1) = d j := by simp
      rw [hprod, he0, he1, smul_eq_mul, ← hd, coeff_monomial_same, mul_one]
    · intro e he
      rw [hprod, coeff_monomial, ite_eq_right, smul_eq_mul, mul_zero]
      exact fun heq ↦ he (huniq e heq)
  · refine finsum_eq_zero_of_forall_eq_zero fun e ↦ ?_
    rw [hprod, coeff_monomial, ite_eq_right, smul_eq_mul, mul_zero]
    intro heq
    exact hd (by simpa [huniq e heq] using heq)

end SubstPair

/-! ### Non-vacuity and sharpness witnesses -/

section Witnesses

private noncomputable def geomZeroRat : MvPowerSeries (Fin 2) ℚ :=
  fun e ↦ if e 1 = 0 then 1 else 0

private noncomputable def geomOneRat : MvPowerSeries (Fin 2) ℚ :=
  fun e ↦ if e 0 = 0 then 1 else 0

private lemma one_sub_X_zero_mul_geomZeroRat :
    (1 - X 0) * geomZeroRat = 1 := by
  ext e
  rw [sub_mul, one_mul, map_sub, X_def, coeff_monomial_mul, coeff_one]
  by_cases h0 : e = 0
  · subst h0
    have hnot : ¬ Finsupp.single (0 : Fin 2) 1 ≤ 0 := fun h ↦ by simpa using h 0
    simp [geomZeroRat, coeff_apply, hnot]
  · rw [ite_eq_right fun he0 ↦ absurd he0 h0]
    by_cases h1 : e 1 = 0
    · have he0 : e 0 ≠ 0 := fun hz ↦ h0 (by ext s; fin_cases s <;> simp [hz, h1])
      have hle : Finsupp.single (0 : Fin 2) 1 ≤ e := by
        intro s
        fin_cases s
        · simp; omega
        · simp
      simp [geomZeroRat, coeff_apply, h1, hle]
    · simp [geomZeroRat, coeff_apply, h1]

private lemma one_sub_X_one_mul_geomOneRat :
    (1 - X 1) * geomOneRat = 1 := by
  ext e
  rw [sub_mul, one_mul, map_sub, X_def, coeff_monomial_mul, coeff_one]
  by_cases h0 : e = 0
  · subst h0
    have hnot : ¬ Finsupp.single (1 : Fin 2) 1 ≤ 0 := fun h ↦ by simpa using h 1
    simp [geomOneRat, coeff_apply, hnot]
  · rw [ite_eq_right fun he0 ↦ absurd he0 h0]
    by_cases h1 : e 0 = 0
    · have he1 : e 1 ≠ 0 := fun hz ↦ h0 (by ext s; fin_cases s <;> simp [hz, h1])
      have hle : Finsupp.single (1 : Fin 2) 1 ≤ e := by
        intro s
        fin_cases s
        · simp
        · simp; omega
      simp [geomOneRat, coeff_apply, h1, hle]
    · simp [geomOneRat, coeff_apply, h1]

private lemma not_mem_range_coe_of_forall_coeff_single_ne_zero {K : Type*} [CommRing K]
    (f : MvPowerSeries (Fin 2) K) (i : Fin 2)
    (hf : ∀ n : ℕ, coeff (Finsupp.single i n) f ≠ 0) :
    ∀ p : MvPolynomial (Fin 2) K, (p : MvPowerSeries (Fin 2) K) ≠ f := by
  intro p hp
  let s : Finset (Fin 2 →₀ ℕ) := (Finset.range (p.support.card + 1)).image (Finsupp.single i)
  have hsub : s ⊆ p.support := by
    intro d hd
    rw [Finset.mem_image] at hd
    rcases hd with ⟨n, _, rfl⟩
    rw [MvPolynomial.mem_support_iff, ← MvPolynomial.coeff_coe, hp]
    exact hf n
  have hcard : s.card ≤ p.support.card := Finset.card_le_card hsub
  rw [Finset.card_image_of_injective _ (Finsupp.single_injective i), Finset.card_range] at hcard
  omega

/-- Concrete non-vacuity witness in `MvPowerSeries (Fin 2) ℚ`: on the non-polynomial geometric
series `F = ∑ n, X 0 ^ n`, lifting `T : ℚ →ₗ[ℚ] MvPowerSeries (Fin 2) ℚ` (`1 ↦ 1 - X 1`) gives
an injective operator satisfying `seriesSMul (1 - X 0) (liftSeriesLinear T F) = 1 - X 1` and
producing a non-polynomial infinite image series. -/
theorem exists_infinite_series_liftSeriesLinear_seriesSMul_witness :
    ∃ (F : MvPowerSeries (Fin 2) ℚ) (T : ℚ →ₗ[ℚ] MvPowerSeries (Fin 2) ℚ),
      (∀ p : MvPolynomial (Fin 2) ℚ, (p : MvPowerSeries (Fin 2) ℚ) ≠ F) ∧
      (∀ n : ℕ, coeff (Finsupp.single 0 n) F = 1) ∧
      seriesSMul (1 - X 0 : MvPowerSeries (Fin 2) ℚ) F = 1 ∧
      Function.Injective (liftSeriesLinear T) ∧
      liftSeriesLinear T (seriesSMul (1 - X 0 : MvPowerSeries (Fin 2) ℚ) F) = 1 - X 1 ∧
      seriesSMul (1 - X 0 : MvPowerSeries (Fin 2) ℚ) (liftSeriesLinear T F) = 1 - X 1 ∧
      (∀ p : MvPolynomial (Fin 2) ℚ, (p : MvPowerSeries (Fin 2) ℚ) ≠ liftSeriesLinear T F) := by
  let T : ℚ →ₗ[ℚ] MvPowerSeries (Fin 2) ℚ :=
    LinearMap.toSpanSingleton ℚ (MvPowerSeries (Fin 2) ℚ) (1 - X 1)
  let U : ℚ →ₗ[ℚ] MvPowerSeries (Fin 2) ℚ :=
    LinearMap.toSpanSingleton ℚ (MvPowerSeries (Fin 2) ℚ) geomOneRat
  have hF_coeff : ∀ n : ℕ, coeff (Finsupp.single 0 n) geomZeroRat = 1 := fun n ↦ by
    simp [geomZeroRat, coeff_apply]
  have hF_nonpoly : ∀ p : MvPolynomial (Fin 2) ℚ,
      (p : MvPowerSeries (Fin 2) ℚ) ≠ geomZeroRat :=
    not_mem_range_coe_of_forall_coeff_single_ne_zero geomZeroRat 0 fun n ↦ by
      rw [hF_coeff n]; exact one_ne_zero
  have hSMul_F : seriesSMul (1 - X 0 : MvPowerSeries (Fin 2) ℚ) geomZeroRat = 1 := by
    rw [seriesSMul_eq_mul_self, one_sub_X_zero_mul_geomZeroRat]
  have h1 : (1 : MvPowerSeries (Fin 2) ℚ) = moduleSingle ℚ 0 1 := by
    rw [moduleSingle_eq_monomial, monomial_zero_one]
  have hUT : (liftSeriesLinear U).comp T = moduleSingle ℚ 0 := by
    refine LinearMap.ext_ring ?_
    rw [LinearMap.comp_apply]
    have hT1 : T 1 = 1 - X 1 := by simp [T]
    rw [hT1, show (1 - X 1 : MvPowerSeries (Fin 2) ℚ) =
      moduleSingle ℚ 0 1 - moduleSingle ℚ (Finsupp.single 1 1) 1 by
      rw [moduleSingle_eq_monomial, moduleSingle_eq_monomial, monomial_zero_one, X_def]]
    rw [map_sub, liftSeriesLinear_moduleSingle_zero, liftSeriesLinear_moduleSingle]
    simp only [U, LinearMap.toSpanSingleton_apply, one_smul]
    rw [seriesSMul_eq_mul_self, ← X_def,
      show geomOneRat - X 1 * geomOneRat = (1 - X 1) * geomOneRat by rw [sub_mul, one_mul],
      one_sub_X_one_mul_geomOneRat, h1]
  have hcomp_id : (liftSeriesLinear U).comp (liftSeriesLinear T) = LinearMap.id := by
    rw [liftSeriesLinear_comp, hUT, liftSeriesLinear_moduleSingle_zero_eq_id]
  have hT_inj : Function.Injective (liftSeriesLinear T) := by
    intro x y hxy
    have h := congrArg (liftSeriesLinear U) hxy
    simpa only [← LinearMap.comp_apply, hcomp_id, LinearMap.id_apply] using h
  have hTF_coeff : ∀ n : ℕ, coeff (Finsupp.single 0 n) (liftSeriesLinear T geomZeroRat) = 1 := by
    intro n
    rw [← moduleCoeff_eq_coeff (R := ℚ), moduleCoeff_liftSeriesLinear,
      Finset.sum_eq_single (Finsupp.single 0 n, 0)]
    · simp [T, moduleCoeff_eq_coeff, hF_coeff n]
    · rintro ⟨u, v⟩ huv hne
      rw [Finset.mem_antidiagonal] at huv
      have hvne : v ≠ 0 := fun hv0 ↦ hne (Prod.ext (by simpa [hv0] using huv) hv0)
      have hv1 : v ≠ Finsupp.single 1 1 := fun h1 ↦ by
        have h := congrArg (fun d : Fin 2 →₀ ℕ ↦ d 1) huv
        simp [h1] at h
      simp [T, moduleCoeff_eq_coeff, coeff_one, coeff_X, hvne, hv1]
    · simp [Finset.mem_antidiagonal]
  refine ⟨geomZeroRat, T, hF_nonpoly, hF_coeff, hSMul_F, hT_inj, ?_, ?_, ?_⟩
  · rw [hSMul_F]
    conv_lhs => rw [h1]
    rw [liftSeriesLinear_moduleSingle_zero]
    simp [T]
  · rw [← liftSeriesLinear_seriesSMul, hSMul_F]
    conv_lhs => rw [h1]
    rw [liftSeriesLinear_moduleSingle_zero]
    simp [T]
  · exact not_mem_range_coe_of_forall_coeff_single_ne_zero (liftSeriesLinear T geomZeroRat) 0
      fun n ↦ by rw [hTF_coeff n]; exact one_ne_zero

/-- Positive evaluation and coefficient-extraction witness for `MvPowerSeries.substPair` and
`MvPowerSeries.coeff_substPair_of_ne` in `MvPowerSeries (Fin 3) ℤ` on both linear polynomials and
the non-polynomial geometric series `∑ n, X 0 ^ n`. -/
theorem substPair_eval_witness :
    let geom : MvPowerSeries (Fin 2) ℤ := fun e ↦ if e 1 = 0 then 1 else 0
    substPair (X 0 + C 2 * X 1 : MvPowerSeries (Fin 2) ℤ) (0 : Fin 3) 2 = X 0 + C 2 * X 2 ∧
    coeff (3 • Finsupp.single (0 : Fin 3) 1) (substPair geom 0 2) = 1 ∧
    coeff (Finsupp.single (1 : Fin 3) 1) (substPair geom 0 2) = 0 := by
  intro geom
  refine ⟨?_, ?_, ?_⟩
  · rw [substPair_add, substPair_mul, substPair_C, substPair_X_zero, substPair_X_one]
  · rw [coeff_substPair_of_ne (by decide : (0 : Fin 3) ≠ 2)]
    have h0 : (3 • Finsupp.single (0 : Fin 3) 1) 0 = 3 := by simp
    have h2 : (3 • Finsupp.single (0 : Fin 3) 1) 2 = 0 := by simp
    rw [h0, h2, zero_smul, add_zero, ite_eq_left rfl]
    change (if (3 • Finsupp.single (0 : Fin 2) 1 + 0 • Finsupp.single 1 1 : Fin 2 →₀ ℕ) 1 = 0
      then (1 : ℤ) else 0) = 1
    simp
  · rw [coeff_substPair_of_ne (by decide : (0 : Fin 3) ≠ 2)]
    have h0 : (Finsupp.single (1 : Fin 3) 1) 0 = 0 := by simp
    have h2 : (Finsupp.single (1 : Fin 3) 1) 2 = 0 := by simp
    rw [h0, h2, zero_smul, zero_smul, add_zero, ite_eq_right]
    intro heq
    have h1 := congrArg (fun d : Fin 3 →₀ ℕ ↦ d 1) heq
    simp at h1

/-- Sharpness witness for the distinctness hypothesis `i ≠ j` in
`MvPowerSeries.coeff_substPair_of_ne`: at `i = j = 0` in `MvPowerSeries (Fin 2) ℤ` and
`f = X 0 + X 1`, `substPair f 0 0 = 2 * X 0` has `(single 0 1)`-coefficient `2`, whereas the
distinct-coordinate formula evaluates to `0`. -/
theorem substPair_diag_sharpness_witness :
    substPair (X 0 + X 1 : MvPowerSeries (Fin 2) ℤ) (0 : Fin 2) 0 = 2 * X 0 ∧
    substPair (X 0 + X 1 : MvPowerSeries (Fin 2) ℤ) (0 : Fin 2) 0 ≠ 0 ∧
    coeff (Finsupp.single (0 : Fin 2) 1)
      (substPair (X 0 + X 1 : MvPowerSeries (Fin 2) ℤ) (0 : Fin 2) 0) = 2 ∧
    (if (Finsupp.single (0 : Fin 2) 1) =
        (Finsupp.single (0 : Fin 2) 1) 0 • Finsupp.single 0 1 +
          (Finsupp.single (0 : Fin 2) 1) 0 • Finsupp.single 0 1
      then coeff ((Finsupp.single (0 : Fin 2) 1) 0 • Finsupp.single 0 1 +
        (Finsupp.single (0 : Fin 2) 1) 0 • Finsupp.single 1 1)
        (X 0 + X 1 : MvPowerSeries (Fin 2) ℤ) else 0) = 0 ∧
    coeff ((Finsupp.single (0 : Fin 2) 1) 0 • Finsupp.single 0 1 +
      (Finsupp.single (0 : Fin 2) 1) 0 • Finsupp.single 1 1)
      (X 0 + X 1 : MvPowerSeries (Fin 2) ℤ) = 0 := by
  have hsub : substPair (X 0 + X 1 : MvPowerSeries (Fin 2) ℤ) (0 : Fin 2) 0 = 2 * X 0 := by
    rw [substPair_add, substPair_X_zero, substPair_X_one, ← two_mul]
  have hcoeff : coeff (Finsupp.single (0 : Fin 2) 1)
      (substPair (X 0 + X 1 : MvPowerSeries (Fin 2) ℤ) (0 : Fin 2) 0) = 2 := by
    rw [hsub, two_mul, map_add]
    simp [coeff_X]
  refine ⟨hsub, ?_, hcoeff, ?_, ?_⟩
  · intro hz
    rw [hz, map_zero] at hcoeff
    omega
  · rw [ite_eq_right]
    intro heq
    have h0 := congrArg (fun u : Fin 2 →₀ ℕ ↦ u 0) heq
    simp at h0
  · simp [coeff_X, Finsupp.ext_iff]

end Witnesses

end MvPowerSeries
