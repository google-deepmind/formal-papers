module

public import Mathlib.Algebra.MvPolynomial.Derivation
public import Mathlib.Algebra.Polynomial.Derivation
public import Mathlib.RingTheory.Localization.Away.Basic
public import TauCeti.RingTheory.Kaehler.MapSemilinear

import Mathlib.Algebra.DualNumber
import Mathlib.RingTheory.Kaehler.Polynomial

/-!
# Universal Derivations, Semilinear Isomorphism Transport, and Logarithmic Differentials

For a commutative ring $R$ and a commutative $R$-algebra $S$, every $R$-derivation
$d : S \to \Omega$ into an $S$-module $\Omega$ equipped with its scalar-tower $R$-module structure
factors uniquely through the universal Kähler differential $d_{S / R} : S \to \Omega_{S / R}$ via an
$S$-linear map $\Phi_d : \Omega_{S / R} \to \Omega$. Building on `KaehlerDifferential` and
`TauCeti.RingTheory.Kaehler.MapSemilinear`, this module develops:

1. **Universal derivations (`Derivation.IsKaehlerDifferential`)**: characterizes $(\Omega, d)$ with
   $\Phi_d$ bijective, constructs $\Omega_{S / R} \simeq_S \Omega$ and corepresentability
   $\mathrm{Hom}_S(\Omega, M) \simeq_S \mathrm{Der}_R(S, M)$, proves retraction-injectivity and
   same-universe Yoneda criteria, module-isomorphism invariance, essential uniqueness up to a unique
   $S$-linear isomorphism, and universality of polynomial coordinate derivations.
2. **Semilinear transport along algebra isomorphisms (`KaehlerDifferential.mapSemilinearEquiv`)**:
   upgrades `KaehlerDifferential.mapSemilinear` along $e : A \simeq_R B$ to an $e$-semilinear
   equivalence $\Omega_{A / R} \simeq_{e} \Omega_{B / R}$ (and $R$-linear
   `KaehlerDifferential.algEquivLinearEquiv`), preserving generators, inverses, identities, and
   compositions.
3. **Universal logarithmic Kähler differentials (`KaehlerDifferential.dlog`)**: defines
   $\mathrm{dlog}_{S / R}(u) = u^{-1} \cdot d_{S / R}(u) \in \Omega_{S / R}$ on $S^\times$ without
   field or characteristic hypotheses, proves its homomorphism laws (`KaehlerDifferential.dlogHom`)
   and functoriality along `mapSemilinear` and `map`, together with concrete examples over
   $\mathbb{Z}[X]$ and $\mathbb{Z}[X][X^{-1}]$.

## Main declarations

* `Derivation.IsKaehlerDifferential`, `KaehlerDifferential.D_isKaehlerDifferential`: universal
  $R$-derivation predicate and universality of `KaehlerDifferential.D R S`.
* `Derivation.IsKaehlerDifferential.kaehlerEquiv`,
  `Derivation.IsKaehlerDifferential.linearMapEquivDerivation`,
  `Derivation.IsKaehlerDifferential.lift`: canonical $S$-linear equivalence `Ω[S⁄R] ≃ₗ[S] Ω`,
  corepresentability `(Ω →ₗ[S] M) ≃ₗ[S] Derivation R S M`, and universal lift.
* `Derivation.isKaehlerDifferential_iff_exists_compDer_eq_D`,
  `Derivation.isKaehlerDifferential_iff_forall_bijective`: retraction-injectivity and universe-
  aligned corepresentability characterizations.
* `Derivation.isKaehlerDifferential_compDer_equiv_iff`,
  `Derivation.IsKaehlerDifferential.equivOfIsKaehlerDifferential`,
  `Derivation.IsKaehlerDifferential.existsUnique_linearMap_of_isKaehlerDifferential`: invariance
  under $S$-linear equivalences and essential uniqueness up to unique $S$-linear isomorphism.
* `Polynomial.derivative_isKaehlerDifferential`,
  `MvPolynomial.mkDerivation_single_isKaehlerDifferential`: universality of univariate and
  multivariate polynomial differentiation.
* `KaehlerDifferential.algEquivLinearEquiv`, `KaehlerDifferential.mapSemilinearEquiv_symm`,
  `KaehlerDifferential.mapSemilinearEquiv_refl`, `KaehlerDifferential.mapSemilinearEquiv_trans`:
  functoriality lemmas for upstream `KaehlerDifferential.mapSemilinearEquiv` and the induced
  $R$-linear equivalence on Kähler differentials.
* `KaehlerDifferential.dlog`, `KaehlerDifferential.dlogHom`,
  `KaehlerDifferential.mapSemilinear_dlog`, `KaehlerDifferential.map_dlog`: universal logarithmic
  Kähler differential on $S^\times$, additive homomorphism on `Additive Sˣ`, and functoriality.
* `Derivation.intPolynomial_derivative_isKaehlerDifferential`,
  `Derivation.two_smul_intPolynomial_derivative_ne_zero_and_not_isKaehlerDifferential`,
  `KaehlerDifferential.awayXUnit`, `KaehlerDifferential.dlog_awayXUnit_ne_zero`,
  `KaehlerDifferential.intPolynomial_neg_one_ne_one_and_dlog_eq_zero`: concrete examples.
-/

public section

open Polynomial

/-! ### 1. Universal derivations (`Derivation.IsKaehlerDifferential`) -/

namespace Derivation

section Universal

variable {R S : Type*} [CommRing R] [CommRing S] [Algebra R S]
variable {Ω : Type*} [AddCommGroup Ω] [Module R Ω] [Module S Ω] [IsScalarTower R S Ω]

/-- An $R$-derivation $d : S \to \Omega$ into an $S$-module $\Omega$ is a universal $R$-derivation
(realizing $(\Omega, d)$ as a module of Kähler differentials of $S$ over $R$) if its canonical
$S$-linear lift `d.liftKaehlerDifferential : Ω[S⁄R] →ₗ[S] Ω` is bijective. -/
@[expose]
def IsKaehlerDifferential (d : Derivation R S Ω) : Prop :=
  Function.Bijective d.liftKaehlerDifferential

/-- Equational unfolding of `Derivation.IsKaehlerDifferential`. -/
theorem isKaehlerDifferential_def (d : Derivation R S Ω) :
    d.IsKaehlerDifferential = Function.Bijective d.liftKaehlerDifferential := rfl

/-- Characterization of `Derivation.IsKaehlerDifferential` as bijectivity of
`d.liftKaehlerDifferential`. -/
@[grind =]
theorem isKaehlerDifferential_iff (d : Derivation R S Ω) :
    d.IsKaehlerDifferential ↔ Function.Bijective d.liftKaehlerDifferential := Iff.rfl

section GivenUniversal

variable {d : Derivation R S Ω} (hd : d.IsKaehlerDifferential)

/-- Canonical $S$-linear isomorphism $\Omega_{S / R} \simeq_S \Omega$ induced by a universal
$R$-derivation $d : S \to \Omega$, sending $d_{S / R}(s)$ to $d(s)$. -/
@[expose]
noncomputable def IsKaehlerDifferential.kaehlerEquiv : Ω[S⁄R] ≃ₗ[S] Ω :=
  LinearEquiv.ofBijective d.liftKaehlerDifferential hd

/-- Definitional unfolding of `Derivation.IsKaehlerDifferential.kaehlerEquiv`. -/
theorem IsKaehlerDifferential.kaehlerEquiv_def :
    hd.kaehlerEquiv = LinearEquiv.ofBijective d.liftKaehlerDifferential hd := rfl

/-- Pointwise evaluation of `hd.kaehlerEquiv` agrees with `d.liftKaehlerDifferential`. -/
@[simp, grind =]
theorem IsKaehlerDifferential.kaehlerEquiv_apply (ω : Ω[S⁄R]) :
    hd.kaehlerEquiv ω = d.liftKaehlerDifferential ω := rfl

/-- `hd.kaehlerEquiv` sends the universal Kähler generator `KaehlerDifferential.D R S s` to
`d s`. -/
@[grind =]
theorem IsKaehlerDifferential.kaehlerEquiv_D (s : S) :
    hd.kaehlerEquiv (KaehlerDifferential.D R S s) = d s :=
  d.liftKaehlerDifferential_comp_D s

/-- The inverse of `hd.kaehlerEquiv` sends `d s` back to `KaehlerDifferential.D R S s`. -/
@[simp, grind =]
theorem IsKaehlerDifferential.kaehlerEquiv_symm_apply_d (s : S) :
    hd.kaehlerEquiv.symm (d s) = KaehlerDifferential.D R S s :=
  hd.kaehlerEquiv.injective (by rw [LinearEquiv.apply_symm_apply, hd.kaehlerEquiv_D])

include hd in
/-- If $d : S \to \Omega$ is a universal $R$-derivation, then the image $d(S)$ spans $\Omega$ over
$S$. -/
theorem IsKaehlerDifferential.span_range : Submodule.span S (Set.range d) = ⊤ := by
  have hrange :
      Set.range d = hd.kaehlerEquiv.toLinearMap '' Set.range (KaehlerDifferential.D R S) := by
    ext x
    simp only [Set.mem_range, Set.mem_image, exists_exists_eq_and, LinearEquiv.coe_toLinearMap,
      hd.kaehlerEquiv_D]
  rw [hrange, ← Submodule.map_span, KaehlerDifferential.span_range_derivation,
    Submodule.map_top, LinearMap.range_eq_top]
  exact hd.kaehlerEquiv.surjective

section Corepresentability

variable {M : Type*} [AddCommGroup M] [Module R M] [Module S M] [IsScalarTower R S M]

/-- Corepresentability $S$-linear isomorphism $\mathrm{Hom}_S(\Omega, M) \simeq_S
\mathrm{Der}_R(S, M)$ induced by precomposition $f \mapsto f \circ d$ with a universal
$R$-derivation $d : S \to \Omega$. -/
@[expose]
noncomputable def IsKaehlerDifferential.linearMapEquivDerivation :
    (Ω →ₗ[S] M) ≃ₗ[S] Derivation R S M :=
  (hd.kaehlerEquiv.arrowCongr (LinearEquiv.refl S M)).symm.trans
    (KaehlerDifferential.linearMapEquivDerivation R S)

/-- Definitional unfolding of `Derivation.IsKaehlerDifferential.linearMapEquivDerivation`. -/
theorem IsKaehlerDifferential.linearMapEquivDerivation_def :
    (hd.linearMapEquivDerivation : (Ω →ₗ[S] M) ≃ₗ[S] Derivation R S M) =
      (hd.kaehlerEquiv.arrowCongr (LinearEquiv.refl S M)).symm.trans
        (KaehlerDifferential.linearMapEquivDerivation R S) := rfl

/-- Applying `hd.linearMapEquivDerivation` to an `S`-linear map `f` yields `f.compDer d`. -/
@[simp, grind =]
theorem IsKaehlerDifferential.linearMapEquivDerivation_apply (f : Ω →ₗ[S] M) :
    hd.linearMapEquivDerivation f = f.compDer d := by
  ext s
  simp [IsKaehlerDifferential.linearMapEquivDerivation]

/-- The unique $S$-linear lift $\Omega \to M$ of an $R$-derivation $D' : S \to M$ across a
universal $R$-derivation $d : S \to \Omega$. -/
@[expose]
noncomputable def IsKaehlerDifferential.lift (D' : Derivation R S M) : Ω →ₗ[S] M :=
  hd.linearMapEquivDerivation.symm D'

/-- Definitional unfolding of `Derivation.IsKaehlerDifferential.lift`. -/
theorem IsKaehlerDifferential.lift_def (D' : Derivation R S M) :
    hd.lift D' = hd.linearMapEquivDerivation.symm D' := rfl

/-- The inverse of `hd.linearMapEquivDerivation` evaluates to `hd.lift`. -/
@[simp, grind =]
theorem IsKaehlerDifferential.linearMapEquivDerivation_symm_apply (D' : Derivation R S M) :
    hd.linearMapEquivDerivation.symm D' = hd.lift D' := rfl

/-- Postcomposing `d` with the universal lift `hd.lift D'` recovers `D'`. -/
@[simp, grind =]
theorem IsKaehlerDifferential.lift_compDer (D' : Derivation R S M) :
    (hd.lift D').compDer d = D' := by
  simpa using hd.linearMapEquivDerivation.apply_symm_apply D'

/-- Evaluating the universal lift `hd.lift D'` at `d s` recovers `D' s`. -/
@[simp, grind =]
theorem IsKaehlerDifferential.lift_apply_d (D' : Derivation R S M) (s : S) :
    hd.lift D' (d s) = D' s :=
  congr($(hd.lift_compDer D') s)

include hd in
/-- Two $S$-linear maps out of $\Omega$ are equal whenever their precompositions with a universal
$R$-derivation $d : S \to \Omega$ coincide. -/
theorem IsKaehlerDifferential.hom_ext {f g : Ω →ₗ[S] M} (h : f.compDer d = g.compDer d) :
    f = g :=
  hd.linearMapEquivDerivation.injective (by simpa using h)

include hd in
/-- Every $R$-derivation $D' : S \to M$ factors as $f \circ d$ for a unique $S$-linear map
$f : \Omega \to M$ when $d : S \to \Omega$ is universal. -/
theorem IsKaehlerDifferential.existsUnique_linearMap (D' : Derivation R S M) :
    ∃! f : Ω →ₗ[S] M, f.compDer d = D' :=
  ⟨hd.lift D', hd.lift_compDer D', fun _ hf ↦ hd.hom_ext (hf.trans (hd.lift_compDer D').symm)⟩

end Corepresentability

end GivenUniversal

/-- An $R$-derivation $d : S \to \Omega$ is universal if and only if $d_{S / R}$ factors
$S$-linearly through $d$ and precomposition with $d$ is injective on $S$-linear endomorphisms of
$\Omega$. -/
theorem isKaehlerDifferential_iff_exists_compDer_eq_D (d : Derivation R S Ω) :
    d.IsKaehlerDifferential ↔
      (∃ g : Ω →ₗ[S] Ω[S⁄R], g.compDer d = KaehlerDifferential.D R S) ∧
        Function.Injective (fun h : Ω →ₗ[S] Ω ↦ h.compDer d) := by
  refine ⟨fun hd ↦ ⟨⟨hd.lift (KaehlerDifferential.D R S), hd.lift_compDer _⟩,
      fun h₁ h₂ hh ↦ hd.hom_ext hh⟩, ?_⟩
  rintro ⟨⟨g, hg⟩, hinj⟩
  rw [isKaehlerDifferential_iff]
  have hleft : g.comp d.liftKaehlerDifferential = LinearMap.id := by
    apply liftKaehlerDifferential_unique
    ext s
    have hgs := congr($hg s)
    simpa using hgs
  have hright : d.liftKaehlerDifferential.comp g = LinearMap.id := by
    apply hinj
    ext s
    have hgs := congr($hg s)
    simp only [coe_comp, LinearMap.coe_comp, LinearMap.coe_restrictScalars, Function.comp_apply,
      coeFn_coe, LinearMap.id_apply] at hgs ⊢
    rw [hgs, liftKaehlerDifferential_comp_D]
  exact Function.bijective_iff_has_inverse.mpr
    ⟨g, DFunLike.congr_fun hleft, DFunLike.congr_fun hright⟩

end Universal

section SameUniverse

universe u

variable {R : Type*} {S Ω : Type u} [CommRing R] [CommRing S] [Algebra R S]
  [AddCommGroup Ω] [Module R Ω] [Module S Ω] [IsScalarTower R S Ω]

/-- When $S$ and $\Omega$ inhabit a common universe $u$, an $R$-derivation $d : S \to \Omega$ is
universal if and only if precomposition $f \mapsto f \circ d$ from $\mathrm{Hom}_S(\Omega, M)$ to
$\mathrm{Der}_R(S, M)$ is bijective for every $S$-module $M$ in universe $u$. -/
theorem isKaehlerDifferential_iff_forall_bijective (d : Derivation R S Ω) :
    d.IsKaehlerDifferential ↔
      ∀ (M : Type u) [AddCommGroup M] [Module R M] [Module S M] [IsScalarTower R S M],
        Function.Bijective (fun f : Ω →ₗ[S] M ↦ f.compDer d) := by
  refine ⟨fun hd M _ _ _ _ ↦ ?_, fun h ↦ ?_⟩
  · have heq : (fun f : Ω →ₗ[S] M ↦ f.compDer d) = ⇑(hd.linearMapEquivDerivation (M := M)) := by
      ext f s
      simp
    rw [heq]
    exact hd.linearMapEquivDerivation.bijective
  · rw [isKaehlerDifferential_iff_exists_compDer_eq_D]
    exact ⟨(h Ω[S⁄R]).2 (KaehlerDifferential.D R S), (h Ω).1⟩

end SameUniverse

section EquivAndUniqueness

variable {R S Ω₁ Ω₂ : Type*} [CommRing R] [CommRing S] [Algebra R S]
  [AddCommGroup Ω₁] [Module R Ω₁] [Module S Ω₁] [IsScalarTower R S Ω₁]
  [AddCommGroup Ω₂] [Module R Ω₂] [Module S Ω₂] [IsScalarTower R S Ω₂]

/-- Pushing an $R$-derivation forward along an $S$-linear map commutes with
`Derivation.liftKaehlerDifferential`. -/
@[simp, grind =]
theorem compDer_liftKaehlerDifferential {M N : Type*} [AddCommGroup M] [Module R M] [Module S M]
    [IsScalarTower R S M] [AddCommGroup N] [Module R N] [Module S N] [IsScalarTower R S N]
    (f : M →ₗ[S] N) (d : Derivation R S M) :
    (f.compDer d).liftKaehlerDifferential = f.comp d.liftKaehlerDifferential := by
  apply liftKaehlerDifferential_unique
  ext s
  simp

/-- For any $S$-linear isomorphism $e : \Omega_1 \simeq_S \Omega_2$ and any $R$-derivation
$d : S \to \Omega_1$, the composite derivation $e \circ d : S \to \Omega_2$ is universal if and
only if $d$ is universal. -/
theorem isKaehlerDifferential_compDer_equiv_iff (e : Ω₁ ≃ₗ[S] Ω₂) (d : Derivation R S Ω₁) :
    (e.toLinearMap.compDer d).IsKaehlerDifferential ↔ d.IsKaehlerDifferential := by
  rw [isKaehlerDifferential_iff, isKaehlerDifferential_iff, compDer_liftKaehlerDifferential,
    LinearMap.coe_comp]
  exact Function.Bijective.of_comp_iff' e.bijective d.liftKaehlerDifferential

/-- Transporting a universal $R$-derivation along an $S$-linear equivalence yields a universal
$R$-derivation. -/
theorem IsKaehlerDifferential.compDer_equiv {d : Derivation R S Ω₁}
    (hd : d.IsKaehlerDifferential) (e : Ω₁ ≃ₗ[S] Ω₂) :
    (e.toLinearMap.compDer d).IsKaehlerDifferential :=
  (isKaehlerDifferential_compDer_equiv_iff e d).mpr hd

/-- Essential uniqueness of modules of Kähler differentials: any two universal $R$-derivations
$d_1 : S \to \Omega_1$ and $d_2 : S \to \Omega_2$ are intertwined by a canonical $S$-linear
isomorphism $\Omega_1 \simeq_S \Omega_2$ sending $d_1(s)$ to $d_2(s)$. -/
@[expose]
noncomputable def IsKaehlerDifferential.equivOfIsKaehlerDifferential
    {d₁ : Derivation R S Ω₁} {d₂ : Derivation R S Ω₂}
    (hd₁ : d₁.IsKaehlerDifferential) (hd₂ : d₂.IsKaehlerDifferential) : Ω₁ ≃ₗ[S] Ω₂ :=
  hd₁.kaehlerEquiv.symm.trans hd₂.kaehlerEquiv

/-- Definitional unfolding of `Derivation.IsKaehlerDifferential.equivOfIsKaehlerDifferential`. -/
theorem IsKaehlerDifferential.equivOfIsKaehlerDifferential_def
    {d₁ : Derivation R S Ω₁} {d₂ : Derivation R S Ω₂}
    (hd₁ : d₁.IsKaehlerDifferential) (hd₂ : d₂.IsKaehlerDifferential) :
    hd₁.equivOfIsKaehlerDifferential hd₂ = hd₁.kaehlerEquiv.symm.trans hd₂.kaehlerEquiv := rfl

/-- `hd₁.equivOfIsKaehlerDifferential hd₂` sends `d₁ s` to `d₂ s`. -/
@[simp, grind =]
theorem IsKaehlerDifferential.equivOfIsKaehlerDifferential_apply_d
    {d₁ : Derivation R S Ω₁} {d₂ : Derivation R S Ω₂}
    (hd₁ : d₁.IsKaehlerDifferential) (hd₂ : d₂.IsKaehlerDifferential) (s : S) :
    hd₁.equivOfIsKaehlerDifferential hd₂ (d₁ s) = d₂ s := by
  simp [IsKaehlerDifferential.equivOfIsKaehlerDifferential]

/-- Postcomposing `d₁` with `hd₁.equivOfIsKaehlerDifferential hd₂` recovers `d₂`. -/
@[simp, grind =]
theorem IsKaehlerDifferential.equivOfIsKaehlerDifferential_compDer
    {d₁ : Derivation R S Ω₁} {d₂ : Derivation R S Ω₂}
    (hd₁ : d₁.IsKaehlerDifferential) (hd₂ : d₂.IsKaehlerDifferential) :
    (hd₁.equivOfIsKaehlerDifferential hd₂).toLinearMap.compDer d₁ = d₂ := by
  ext s
  exact hd₁.equivOfIsKaehlerDifferential_apply_d hd₂ s

/-- The inverse of `hd₁.equivOfIsKaehlerDifferential hd₂` is
`hd₂.equivOfIsKaehlerDifferential hd₁`. -/
@[simp, grind =]
theorem IsKaehlerDifferential.equivOfIsKaehlerDifferential_symm
    {d₁ : Derivation R S Ω₁} {d₂ : Derivation R S Ω₂}
    (hd₁ : d₁.IsKaehlerDifferential) (hd₂ : d₂.IsKaehlerDifferential) :
    (hd₁.equivOfIsKaehlerDifferential hd₂).symm = hd₂.equivOfIsKaehlerDifferential hd₁ := rfl

/-- The underlying $S$-linear map of `equivOfIsKaehlerDifferential` coincides with the universal
lift `hd₁.lift d₂`. -/
theorem IsKaehlerDifferential.toLinearMap_equivOfIsKaehlerDifferential_eq_lift
    {d₁ : Derivation R S Ω₁} {d₂ : Derivation R S Ω₂}
    (hd₁ : d₁.IsKaehlerDifferential) (hd₂ : d₂.IsKaehlerDifferential) :
    (hd₁.equivOfIsKaehlerDifferential hd₂).toLinearMap = hd₁.lift d₂ :=
  hd₁.hom_ext (by simp)

/-- Between any two universal $R$-derivations $d_1 : S \to \Omega_1$ and $d_2 : S \to \Omega_2$,
there exists a unique $S$-linear homomorphism $f : \Omega_1 \to \Omega_2$ satisfying
$f \circ d_1 = d_2$, namely the underlying map of `hd₁.equivOfIsKaehlerDifferential hd₂`. -/
theorem IsKaehlerDifferential.existsUnique_linearMap_of_isKaehlerDifferential
    {d₁ : Derivation R S Ω₁} {d₂ : Derivation R S Ω₂}
    (hd₁ : d₁.IsKaehlerDifferential) (hd₂ : d₂.IsKaehlerDifferential) :
    ∃! f : Ω₁ →ₗ[S] Ω₂, f.compDer d₁ = d₂ :=
  ⟨(hd₁.equivOfIsKaehlerDifferential hd₂).toLinearMap,
    hd₁.equivOfIsKaehlerDifferential_compDer hd₂,
    fun _ hf ↦ hd₁.hom_ext (hf.trans (hd₁.equivOfIsKaehlerDifferential_compDer hd₂).symm)⟩

end EquivAndUniqueness

end Derivation

section CanonicalAndPolynomialUniversal

/-- The canonical Kähler derivation $d_{S / R} : S \to \Omega_{S / R}$ is a universal
$R$-derivation. -/
theorem KaehlerDifferential.D_isKaehlerDifferential (R S : Type*) [CommRing R] [CommRing S]
    [Algebra R S] : (KaehlerDifferential.D R S).IsKaehlerDifferential := by
  rw [Derivation.isKaehlerDifferential_iff, Derivation.liftKaehlerDifferential_D]
  exact (LinearEquiv.refl S Ω[S⁄R]).bijective

/-- Formal differentiation $\partial_X : R[X] \to R[X]$ is a universal $R$-derivation on the
univariate polynomial algebra $R[X]$. -/
theorem Polynomial.derivative_isKaehlerDifferential (R : Type*) [CommRing R] :
    (Polynomial.derivative' : Derivation R R[X] R[X]).IsKaehlerDifferential :=
  (KaehlerDifferential.polynomialEquiv R).bijective

/-- The multivariate coordinate derivation $P \mapsto \sum_{i \in \sigma} (\partial_i P)\, e_i$ into
the free module $\sigma \to_0 \mathrm{MvPolynomial}\,\sigma\,R$ is a universal $R$-derivation on
$\mathrm{MvPolynomial}\,\sigma\,R$. -/
theorem MvPolynomial.mkDerivation_single_isKaehlerDifferential (R : Type*) [CommRing R]
    (σ : Type*) :
    (MvPolynomial.mkDerivation R
      fun i : σ ↦ Finsupp.single i (1 : MvPolynomial σ R)).IsKaehlerDifferential :=
  (KaehlerDifferential.mvPolynomialEquiv R σ).bijective

end CanonicalAndPolynomialUniversal

/-! ### 2. Semilinear transport of Kähler differentials along algebra isomorphisms -/

namespace AlgEquiv

section CompTypeclasses

variable {R A B C : Type*} [CommSemiring R] [Semiring A] [Semiring B] [Semiring C]
  [Algebra R A] [Algebra R B] [Algebra R C]

/-- Forward `RingHomInvPair` instance for an $R$-algebra equivalence coerced to a ring
homomorphism. -/
instance instRingHomInvPairCoe (e : A ≃ₐ[R] B) :
    RingHomInvPair (e : A →+* B) (e.symm : B →+* A) :=
  RingHomInvPair.of_ringEquiv e.toRingEquiv

/-- Inverse `RingHomInvPair` instance for `e.symm` and `e` coerced to ring homomorphisms. -/
instance instRingHomInvPairSymmCoe (e : A ≃ₐ[R] B) :
    RingHomInvPair (e.symm : B →+* A) (e : A →+* B) :=
  RingHomInvPair.of_ringEquiv_symm e.toRingEquiv

/-- `RingHomCompTriple` instance for the composition `e₁.trans e₂` of $R$-algebra equivalences
coerced to ring homomorphisms. -/
instance instRingHomCompTripleCoe (e₁ : A ≃ₐ[R] B) (e₂ : B ≃ₐ[R] C) :
    RingHomCompTriple (e₁ : A →+* B) (e₂ : B →+* C) (e₁.trans e₂ : A →+* C) :=
  ⟨rfl⟩

/-- Forward `RingHomInvPair` instance for `e.toAlgHom.toRingHom` and `e.symm.toAlgHom.toRingHom`. -/
instance instRingHomInvPairToAlgHom (e : A ≃ₐ[R] B) :
    RingHomInvPair e.toAlgHom.toRingHom e.symm.toAlgHom.toRingHom :=
  RingHomInvPair.of_ringEquiv e.toRingEquiv

/-- Inverse `RingHomInvPair` instance for `e.symm.toAlgHom.toRingHom` and `e.toAlgHom.toRingHom`. -/
instance instRingHomInvPairSymmToAlgHom (e : A ≃ₐ[R] B) :
    RingHomInvPair e.symm.toAlgHom.toRingHom e.toAlgHom.toRingHom :=
  RingHomInvPair.of_ringEquiv_symm e.toRingEquiv

/-- `RingHomCompTriple` instance for `e₁.toAlgHom.toRingHom` and `e₂.toAlgHom.toRingHom`. -/
instance instRingHomCompTripleToAlgHom (e₁ : A ≃ₐ[R] B) (e₂ : B ≃ₐ[R] C) :
    RingHomCompTriple e₁.toAlgHom.toRingHom e₂.toAlgHom.toRingHom
      (e₁.trans e₂).toAlgHom.toRingHom :=
  ⟨rfl⟩

/-- `RingHomCompTriple` instance for `e₁.toRingEquiv` and `e₂.toRingEquiv`. -/
instance instRingHomCompTripleToRingEquiv (e₁ : A ≃ₐ[R] B) (e₂ : B ≃ₐ[R] C) :
    RingHomCompTriple (e₁.toRingEquiv : A →+* B) (e₂.toRingEquiv : B →+* C)
      ((e₁.trans e₂).toRingEquiv : A →+* C) :=
  ⟨rfl⟩

/-- `RingHomCompTriple` instance for `e₂.toRingEquiv.symm` and `e₁.toRingEquiv.symm`. -/
instance instRingHomCompTripleToRingEquivSymm (e₁ : A ≃ₐ[R] B) (e₂ : B ≃ₐ[R] C) :
    RingHomCompTriple (e₂.toRingEquiv.symm : C →+* B) (e₁.toRingEquiv.symm : B →+* A)
      ((e₁.trans e₂).toRingEquiv.symm : C →+* A) :=
  ⟨rfl⟩

end CompTypeclasses

end AlgEquiv

namespace KaehlerDifferential

section SemilinearEquiv

attribute [local instance] RingHomInvPair.of_ringEquiv

variable {R A B C : Type*} [CommRing R] [CommRing A] [CommRing B] [CommRing C]
  [Algebra R A] [Algebra R B] [Algebra R C]

/-- The underlying semilinear map of `mapSemilinearEquiv e` is `mapSemilinear e.toAlgHom`. -/
theorem mapSemilinearEquiv_def (e : A ≃ₐ[R] B) :
    (mapSemilinearEquiv e).toLinearMap = mapSemilinear e.toAlgHom := by
  ext ω
  exact mapSemilinearEquiv_apply e ω

/-- `mapSemilinearEquiv e` sends `D R A x` to `D R B (e x)`. -/
@[grind =]
theorem mapSemilinearEquiv_D (e : A ≃ₐ[R] B) (x : A) :
    mapSemilinearEquiv e (D R A x) = D R B (e x) := by
  rw [mapSemilinearEquiv_apply, mapSemilinear_D, AlgEquiv.toAlgHom_apply]

/-- `mapSemilinearEquiv e` is `e`-semilinear with respect to scalar multiplication. -/
@[grind =]
theorem mapSemilinearEquiv_smul (e : A ≃ₐ[R] B) (a : A) (ω : Ω[A⁄R]) :
    mapSemilinearEquiv e (a • ω) = e a • mapSemilinearEquiv e ω := by
  rw [mapSemilinearEquiv_apply, mapSemilinearEquiv_apply, mapSemilinear_smul,
    AlgEquiv.toAlgHom_apply]

/-- The inverse of `mapSemilinearEquiv e` is `mapSemilinearEquiv e.symm`. -/
@[simp, grind =]
theorem mapSemilinearEquiv_symm (e : A ≃ₐ[R] B) :
    (mapSemilinearEquiv e).symm = mapSemilinearEquiv e.symm :=
  LinearEquiv.ext fun ω ↦
    (mapSemilinearEquiv_symm_apply e ω).trans (mapSemilinearEquiv_apply e.symm ω).symm

/-- The identity `R`-algebra equivalence induces the identity equivalence on `Ω[A⁄R]`. -/
@[simp, grind =]
theorem mapSemilinearEquiv_refl :
    mapSemilinearEquiv (AlgEquiv.refl : A ≃ₐ[R] A) = LinearEquiv.refl A Ω[A⁄R] := by
  ext ω
  rw [mapSemilinearEquiv_apply]
  exact mapSemilinear_id_apply ω

/-- Functoriality of `mapSemilinearEquiv` with respect to composition `e₁.trans e₂` of $R$-algebra
isomorphisms. -/
theorem mapSemilinearEquiv_trans (e₁ : A ≃ₐ[R] B) (e₂ : B ≃ₐ[R] C) :
    mapSemilinearEquiv (e₁.trans e₂) =
      (mapSemilinearEquiv e₁).trans (mapSemilinearEquiv e₂) := by
  ext ω
  change mapSemilinearEquiv (e₁.trans e₂) ω = mapSemilinearEquiv e₂ (mapSemilinearEquiv e₁ ω)
  rw [mapSemilinearEquiv_apply, mapSemilinearEquiv_apply, mapSemilinearEquiv_apply]
  exact mapSemilinear_comp_apply e₂.toAlgHom e₁.toAlgHom ω

/-- Pointwise functoriality of `mapSemilinearEquiv` along `e₁.trans e₂`. -/
@[simp, grind =]
theorem mapSemilinearEquiv_trans_apply (e₁ : A ≃ₐ[R] B) (e₂ : B ≃ₐ[R] C) (ω : Ω[A⁄R]) :
    mapSemilinearEquiv (e₁.trans e₂) ω = mapSemilinearEquiv e₂ (mapSemilinearEquiv e₁ ω) :=
  DFunLike.congr_fun (mapSemilinearEquiv_trans e₁ e₂) ω

/-- Underlying $R$-linear isomorphism $\Omega_{A / R} \simeq_R \Omega_{B / R}$ induced by an
$R$-algebra isomorphism $e : A \simeq_R B$. -/
@[expose]
noncomputable def algEquivLinearEquiv (e : A ≃ₐ[R] B) : Ω[A⁄R] ≃ₗ[R] Ω[B⁄R] where
  toAddEquiv := (mapSemilinearEquiv e).toAddEquiv
  map_smul' r ω := by
    change mapSemilinearEquiv e (r • ω) = r • mapSemilinearEquiv e ω
    rw [mapSemilinearEquiv_apply, mapSemilinearEquiv_apply, ← IsScalarTower.algebraMap_smul A r ω,
      mapSemilinear_smul, AlgHom.commutes, IsScalarTower.algebraMap_smul]

/-- The underlying additive equivalence of `algEquivLinearEquiv e` agrees with
`(mapSemilinearEquiv e).toAddEquiv`. -/
theorem algEquivLinearEquiv_def (e : A ≃ₐ[R] B) :
    (algEquivLinearEquiv e).toAddEquiv = (mapSemilinearEquiv e).toAddEquiv := rfl

/-- Pointwise evaluation of `algEquivLinearEquiv e` agrees with `mapSemilinear e.toAlgHom`. -/
@[simp, grind =]
theorem algEquivLinearEquiv_apply (e : A ≃ₐ[R] B) (ω : Ω[A⁄R]) :
    algEquivLinearEquiv e ω = mapSemilinear e.toAlgHom ω :=
  mapSemilinearEquiv_apply e ω

/-- `algEquivLinearEquiv e` sends `D R A x` to `D R B (e x)`. -/
@[grind =]
theorem algEquivLinearEquiv_D (e : A ≃ₐ[R] B) (x : A) :
    algEquivLinearEquiv e (D R A x) = D R B (e x) := by
  rw [algEquivLinearEquiv_apply, mapSemilinear_D, AlgEquiv.toAlgHom_apply]

/-- The inverse of `algEquivLinearEquiv e` is `algEquivLinearEquiv e.symm`. -/
@[simp, grind =]
theorem algEquivLinearEquiv_symm (e : A ≃ₐ[R] B) :
    (algEquivLinearEquiv e).symm = algEquivLinearEquiv e.symm :=
  LinearEquiv.ext fun ω ↦
    (mapSemilinearEquiv_symm_apply e ω).trans (algEquivLinearEquiv_apply e.symm ω).symm

/-- The identity `R`-algebra equivalence induces the identity `R`-linear equivalence on `Ω[A⁄R]`. -/
@[simp, grind =]
theorem algEquivLinearEquiv_refl :
    algEquivLinearEquiv (AlgEquiv.refl : A ≃ₐ[R] A) = LinearEquiv.refl R Ω[A⁄R] := by
  ext ω
  rw [algEquivLinearEquiv_apply]
  exact mapSemilinear_id_apply ω

/-- Composition of $R$-algebra equivalences induces composition of $R$-linear differential
equivalences. -/
theorem algEquivLinearEquiv_trans (e₁ : A ≃ₐ[R] B) (e₂ : B ≃ₐ[R] C) :
    algEquivLinearEquiv (e₁.trans e₂) =
      (algEquivLinearEquiv e₁).trans (algEquivLinearEquiv e₂) := by
  ext ω
  rw [LinearEquiv.trans_apply, algEquivLinearEquiv_apply, algEquivLinearEquiv_apply,
    algEquivLinearEquiv_apply]
  exact mapSemilinear_comp_apply e₂.toAlgHom e₁.toAlgHom ω

end SemilinearEquiv

/-! ### 3. Universal logarithmic Kähler differentials on units -/

section Dlog

variable (R : Type*) {S : Type*} [CommRing R] [CommRing S] [Algebra R S]

/-- Universal logarithmic Kähler differential $\mathrm{dlog}_{S / R}(u) := u^{-1} \cdot d_{S / R}(u)
\in \Omega_{S / R}$ attached to a unit $u \in S^\times$. -/
@[expose]
noncomputable def dlog (u : Sˣ) : Ω[S⁄R] :=
  (↑u⁻¹ : S) • D R S (u : S)

/-- Definitional unfolding of `KaehlerDifferential.dlog`. -/
theorem dlog_def (u : Sˣ) : dlog R u = (↑u⁻¹ : S) • D R S (u : S) := rfl

variable {R}

/-- Multiplying `dlog R u` by the unit `u : Sˣ` recovers `D R S u`. -/
@[simp, grind =]
theorem units_smul_dlog (u : Sˣ) : u • dlog R u = D R S (u : S) := by
  rw [Units.smul_def, dlog_def, smul_smul, Units.mul_inv, one_smul]

/-- Scaling `dlog R u` by `(u : S)` recovers `D R S (u : S)`. -/
@[simp, grind =]
theorem coe_smul_dlog (u : Sˣ) : (u : S) • dlog R u = D R S (u : S) :=
  units_smul_dlog u

/-- The logarithmic Kähler differential of `1 : Sˣ` is `0`. -/
@[simp, grind =]
theorem dlog_one : dlog R (1 : Sˣ) = 0 := by
  rw [dlog_def, inv_one, Units.val_one, Derivation.map_one_eq_zero, smul_zero]

/-- Multiplicative-to-additive law for `dlog`: `dlog R (u * v) = dlog R u + dlog R v`. -/
@[simp, grind =]
theorem dlog_mul (u v : Sˣ) : dlog R (u * v) = dlog R u + dlog R v := by
  rw [dlog_def, dlog_def, dlog_def, mul_inv_rev, Units.val_mul, Units.val_mul,
    Derivation.leibniz, smul_add, smul_smul, smul_smul]
  have hv : (↑v⁻¹ : S) * (↑u⁻¹ : S) * (u : S) = (↑v⁻¹ : S) := by
    rw [mul_assoc, Units.inv_mul, mul_one]
  have hu : (↑v⁻¹ : S) * (↑u⁻¹ : S) * (v : S) = (↑u⁻¹ : S) := by
    calc (↑v⁻¹ : S) * (↑u⁻¹ : S) * (v : S)
        = (↑u⁻¹ : S) * ((↑v⁻¹ : S) * (v : S)) := by ring
      _ = (↑u⁻¹ : S) := by rw [Units.inv_mul, mul_one]
  rw [hv, hu, add_comm]

variable (R S) in
/-- Bundled additive group homomorphism $\mathrm{Additive}\, S^\times \to \Omega_{S / R}$ sending
$\mathrm{ofMul}(u)$ to $\mathrm{dlog}_{S / R}(u)$. -/
@[expose]
noncomputable def dlogHom : Additive Sˣ →+ Ω[S⁄R] where
  toFun a := dlog R (Additive.toMul a)
  map_zero' := dlog_one
  map_add' a b := dlog_mul (Additive.toMul a) (Additive.toMul b)

/-- Definitional evaluation of `KaehlerDifferential.dlogHom`. -/
theorem dlogHom_def (a : Additive Sˣ) : dlogHom R S a = dlog R (Additive.toMul a) := rfl

/-- Evaluating `dlogHom R S` on `Additive.ofMul u` yields `dlog R u`. -/
@[simp, grind =]
theorem dlogHom_ofMul (u : Sˣ) : dlogHom R S (Additive.ofMul u) = dlog R u := rfl

/-- Inverse law for `dlog`: `dlog R u⁻¹ = -dlog R u`. -/
@[simp, grind =]
theorem dlog_inv (u : Sˣ) : dlog R u⁻¹ = -dlog R u :=
  (dlogHom R S).map_neg (Additive.ofMul u)

/-- Natural-power law for `dlog`: `dlog R (u ^ n) = n • dlog R u`. -/
@[simp, grind =]
theorem dlog_pow (u : Sˣ) (n : ℕ) : dlog R (u ^ n) = n • dlog R u :=
  map_nsmul (dlogHom R S) n (Additive.ofMul u)

/-- Integer-power law for `dlog`: `dlog R (u ^ n) = n • dlog R u`. -/
@[simp, grind =]
theorem dlog_zpow (u : Sˣ) (n : ℤ) : dlog R (u ^ n) = n • dlog R u :=
  map_zsmul (dlogHom R S) n (Additive.ofMul u)

/-- Universal logarithmic differentials vanish on units coming from the base ring $R^\times$. -/
@[simp, grind =]
theorem dlog_units_map_algebraMap (r : Rˣ) :
    dlog R (Units.map (algebraMap R S : R →* S) r) = 0 := by
  rw [dlog_def, Units.coe_map, MonoidHom.coe_ofClass, Derivation.map_algebraMap, smul_zero]

/-- The logarithmic Kähler differential of $-1 \in S^\times$ vanishes in every characteristic. -/
@[simp, grind =]
theorem dlog_neg_one : dlog R (-1 : Sˣ) = 0 := by
  have hneg : (-1 : Sˣ) = Units.map (algebraMap R S : R →* S) (-1 : Rˣ) := by ext; simp
  rw [hneg, dlog_units_map_algebraMap]

end Dlog

section DlogFunctoriality

/-- Semilinear differential transport commutes with universal logarithmic Kähler differentials:
$\Omega(f)(\mathrm{dlog}_{A / R}(u)) = \mathrm{dlog}_{B / R}(f(u))$. -/
@[simp, grind =]
theorem mapSemilinear_dlog {R A B : Type*} [CommRing R] [CommRing A] [CommRing B]
    [Algebra R A] [Algebra R B] (f : A →ₐ[R] B) (u : Aˣ) :
    mapSemilinear f (dlog R u) = dlog R (Units.map f.toMonoidHom u) := by
  rw [dlog_def, dlog_def, mapSemilinear_smul, mapSemilinear_D, ← map_inv]
  rfl

/-- Tower functoriality `KaehlerDifferential.map` commutes with universal logarithmic Kähler
differentials. -/
@[simp, grind =]
theorem map_dlog (R R' A B : Type*) [CommRing R] [CommRing R'] [CommRing A] [CommRing B]
    [Algebra R R'] [Algebra R A] [Algebra R B] [Algebra R' B] [Algebra A B]
    [IsScalarTower R A B] [IsScalarTower R R' B] (u : Aˣ) :
    KaehlerDifferential.map R R' A B (dlog R u) =
      dlog R' (Units.map (algebraMap A B : A →* B) u) := by
  rw [dlog_def, dlog_def, LinearMap.map_smul, KaehlerDifferential.map_D,
    ← IsScalarTower.algebraMap_smul B (↑u⁻¹ : A), ← map_inv]
  rfl

end DlogFunctoriality

end KaehlerDifferential

/-! ### 4. Nontrivial examples -/

section SeparationWitnesses

/-- Formal differentiation $\partial_X : \mathbb{Z}[X] \to \mathbb{Z}[X]$ is a universal
$\mathbb{Z}$-derivation. -/
theorem Derivation.intPolynomial_derivative_isKaehlerDifferential :
    (Polynomial.derivative' : Derivation ℤ ℤ[X] ℤ[X]).IsKaehlerDifferential :=
  Polynomial.derivative_isKaehlerDifferential ℤ

/-- The $\mathbb{Z}$-derivation $2 \partial_X : \mathbb{Z}[X] \to \mathbb{Z}[X]$ is nonzero
yet fails to be universal. -/
theorem Derivation.two_smul_intPolynomial_derivative_ne_zero_and_not_isKaehlerDifferential :
    (2 • Polynomial.derivative' : Derivation ℤ ℤ[X] ℤ[X]) ≠ 0 ∧
      ¬ (2 • Polynomial.derivative' : Derivation ℤ ℤ[X] ℤ[X]).IsKaehlerDifferential := by
  refine ⟨fun h ↦ by have hX := Derivation.congr_fun h Polynomial.X; simp at hX, fun hbij ↦ ?_⟩
  obtain ⟨ω, hω⟩ := hbij.2 1
  have heq : (2 • Polynomial.derivative' : Derivation ℤ ℤ[X] ℤ[X]).liftKaehlerDifferential =
      (2 : ℤ) • (Polynomial.derivative' : Derivation ℤ ℤ[X] ℤ[X]).liftKaehlerDifferential := by
    apply Derivation.liftKaehlerDifferential_unique; ext P; simp
  rw [heq, LinearMap.smul_apply] at hω
  have hc := congrArg (fun p : ℤ[X] ↦ p.coeff 0) hω
  simp only [AddMonoidAlgebra.coeff_smul_apply, (AddMonoidAlgebra.coeff_one_zero (M :=
    ℕ)), smul_eq_mul] at hc
  omega

/-- The invertible image of $X \in \mathbb{Z}[X]$ in the principal localization
$\mathbb{Z}[X][X^{-1}] = \mathrm{Localization.Away}\, X$. -/
@[expose]
noncomputable def KaehlerDifferential.awayXUnit :
    (Localization.Away (Polynomial.X : ℤ[X]))ˣ :=
  (IsLocalization.Away.algebraMap_isUnit (S := Localization.Away (Polynomial.X : ℤ[X]))
    (Polynomial.X : ℤ[X])).unit

/-- Definitional unfolding of `KaehlerDifferential.awayXUnit`. -/
theorem KaehlerDifferential.awayXUnit_def :
    awayXUnit =
      (IsLocalization.Away.algebraMap_isUnit (S := Localization.Away (Polynomial.X : ℤ[X]))
        (Polynomial.X : ℤ[X])).unit := rfl

/-- The underlying element of `KaehlerDifferential.awayXUnit` is the image of `Polynomial.X` in
`Localization.Away Polynomial.X`. -/
@[simp, grind =]
theorem KaehlerDifferential.coe_awayXUnit :
    (awayXUnit : Localization.Away (Polynomial.X : ℤ[X])) =
      algebraMap ℤ[X] (Localization.Away (Polynomial.X : ℤ[X])) Polynomial.X :=
  IsUnit.unit_spec _

/-- In $L = \mathbb{Z}[X][X^{-1}]$, the unit $X \in L^\times$ has nonzero logarithmic
differential $\mathrm{dlog}_{L / \mathbb{Z}}(X) \neq 0$. -/
theorem KaehlerDifferential.dlog_awayXUnit_ne_zero :
    KaehlerDifferential.dlog ℤ KaehlerDifferential.awayXUnit ≠ 0 := by
  intro hdlog
  have hD : KaehlerDifferential.D ℤ (Localization.Away (Polynomial.X : ℤ[X]))
      (KaehlerDifferential.awayXUnit : Localization.Away (Polynomial.X : ℤ[X])) = 0 := by
    rw [← KaehlerDifferential.units_smul_dlog KaehlerDifferential.awayXUnit, hdlog, smul_zero]
  let e : DualNumber ℤ := TrivSqZeroExt.inr 1
  let ψ₀ : ℤ[X] →ₐ[ℤ] DualNumber ℤ := Polynomial.aeval (e + 1)
  have heps_unit : IsUnit (e + 1) :=
    ⟨⟨e + 1, 1 - e, by ext <;> simp [e, add_mul, mul_sub],
      by ext <;> simp [e, sub_mul, mul_add]⟩, rfl⟩
  have hu : ∀ y : Submonoid.powers (Polynomial.X : ℤ[X]), IsUnit (ψ₀ y) := by
    rintro ⟨_, n, rfl⟩; simpa [ψ₀] using heps_unit.pow n
  let ψ : Localization.Away (Polynomial.X : ℤ[X]) →ₐ[ℤ] DualNumber ℤ :=
    IsLocalization.liftAlgHom (M := Submonoid.powers (Polynomial.X : ℤ[X])) (f := ψ₀) hu
  have hX : ψ (KaehlerDifferential.awayXUnit : Localization.Away (Polynomial.X : ℤ[X])) =
      e + 1 := by
    rw [KaehlerDifferential.coe_awayXUnit]
    change IsLocalization.lift hu (algebraMap ℤ[X] _ Polynomial.X) = _
    rw [IsLocalization.lift_eq]; simp [ψ₀]
  let dDual : Derivation ℤ (DualNumber ℤ) (DualNumber ℤ) :=
    { toLinearMap := (TrivSqZeroExt.inrHom ℤ ℤ).comp (TrivSqZeroExt.sndHom ℤ ℤ)
      map_one_eq_zero' := by ext <;> simp
      leibniz' a b := by ext <;> simp [mul_comm, add_comm] }
  have hdDual : TrivSqZeroExt.snd (dDual (e + 1)) = 1 := by
    change TrivSqZeroExt.snd
      (TrivSqZeroExt.inr (TrivSqZeroExt.snd (TrivSqZeroExt.inr (1 : ℤ) + 1))) = 1
    rw [TrivSqZeroExt.snd_add, TrivSqZeroExt.snd_inr, TrivSqZeroExt.snd_one, add_zero,
      TrivSqZeroExt.snd_inr]
  have hmap := congrArg (TrivSqZeroExt.snd ∘ dDual.liftKaehlerDifferential ∘
    KaehlerDifferential.mapSemilinear ψ) hD
  simp only [Function.comp_apply, map_zero, KaehlerDifferential.mapSemilinear_D, hX,
    Derivation.liftKaehlerDifferential_comp_D, TrivSqZeroExt.snd_zero, hdDual] at hmap
  exact one_ne_zero hmap

/-- The nontrivial unit $-1 \in \mathbb{Z}[X]^\times$ satisfies $-1 \neq 1$ while
$\mathrm{dlog}_{\mathbb{Z}[X] / \mathbb{Z}}(-1) = 0$. -/
theorem KaehlerDifferential.intPolynomial_neg_one_ne_one_and_dlog_eq_zero :
    (-1 : ℤ[X]ˣ) ≠ 1 ∧ KaehlerDifferential.dlog ℤ (-1 : ℤ[X]ˣ) = 0 := by
  refine ⟨fun h ↦ ?_, KaehlerDifferential.dlog_neg_one⟩
  have hc := congrArg (fun p : ℤ[X] ↦ p.coeff 0) (congrArg Units.val h)
  simp at hc

end SeparationWitnesses
