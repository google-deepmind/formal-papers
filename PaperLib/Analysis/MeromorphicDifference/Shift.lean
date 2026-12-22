module

public import TauCeti.Analysis.Complex.RiemannSurface.FunctionField.Comap
public import TauCeti.Analysis.Complex.RiemannSurface.FunctionField.Order
public import TauCeti.Analysis.Complex.RiemannSurface.RationalFunction
public import PaperLib.RingTheory.DifferenceRing.Operator
import Mathlib.Geometry.Manifold.Algebra.LieGroup

/-!
# Difference Fields of Meromorphic Functions, Periodic Subfields, and Casorati Determinants

Difference-algebraic and divisor-orbit structure of `TauCeti.RiemannSurface.MeromorphicFunction ℂ`
under complex translations $z \mapsto z + c$ ($c \in \mathbb{C}$), building on
`TauCeti.RiemannSurface.MeromorphicFunction`, `RingHom.casorati`, and `AlgHom.diffLinearMap`:
translation biholomorphisms (`Diffeomorph.translate`), shift automorphisms (`shiftAlgEquiv`),
forward differences (`fwdDiffMap`), shift ratios (`shiftRatio`), logarithmic differences
(`logDiff`), periodic subfields (`periodicSubfield`, `periodicExp`), rational shift equivariance
and rigidity (`ofPlaneRatFunc`, `RatFunc.shiftAlgEquiv`,
`range_ofPlaneRatFunc_inter_periodicSubfield`), and the meromorphic Casorati criterion and linear
difference kernel dimension bounds (`casorati_ne_zero_iff_linearIndependent`,
`finrank_linearDiffKer_le`, `finrank_linearDiffKer_eq_iff`).

## Main declarations

- `Diffeomorph.translate`, `TauCeti.RiemannSurface.MeromorphicFunction.planeCoordinate`,
  `shiftAlgEquiv`, `fwdDiffMap`, `shiftRatio`, `logDiff`, `periodicSubfield`, `periodicExp`.
- `RatFunc.shiftAlgHom`, `RatFunc.shiftAlgEquiv`,
  `TauCeti.RiemannSurface.MeromorphicFunction.ofPlaneRatFunc`,
  `range_ofPlaneRatFunc_inter_periodicSubfield`.
- `TauCeti.RiemannSurface.MeromorphicFunction.casorati_ne_zero_iff_linearIndependent`,
  `rank_linearDiffKer_le`, `rank_linearDiffKer_eq_iff`, `finrank_linearDiffKer_le`,
  `finrank_linearDiffKer_eq_iff`.

## References

* Rod Halburd, Risto Korhonen, Yan Liu, Techheang Meng, *On the extension of analytic solutions
  of first-order difference equations*, arXiv:2502.03955 (2026) (source licensed under CC BY
  4.0).
-/

public noncomputable section

open Filter Function OnePoint Polynomial Set Topology
open scoped ContDiff Manifold nonZeroDivisors

namespace Diffeomorph

/-- The complex translation biholomorphism $\tau_c : \mathbb{C} \xrightarrow{\sim} \mathbb{C}$ given
by $\tau_c(z) = z + c$ with inverse $\tau_{-c}(z) = z - c$. -/
def translate (c : ℂ) : Diffeomorph 𝓘(ℂ) 𝓘(ℂ) ℂ ℂ (⊤ : ℕ∞) where
  toEquiv := Equiv.addRight c
  contMDiff_toFun := contMDiff_id.add contMDiff_const
  contMDiff_invFun := contMDiff_id.sub contMDiff_const

/-- Underlying equivalence characterization of `Diffeomorph.translate`. -/
theorem translate_def (c : ℂ) : (translate c).toEquiv = Equiv.addRight c := by rw [translate]

/-- `Diffeomorph.translate c` translates $z \in \mathbb{C}$ to $z + c$. -/
@[simp, grind =]
theorem translate_apply (c z : ℂ) : translate c z = z + c := by
  rw [← coe_toEquiv, translate_def, Equiv.coe_addRight]

/-- The inverse of `Diffeomorph.translate c` translates $z \in \mathbb{C}$ to $z - c$. -/
@[grind =]
theorem translate_symm_apply (c z : ℂ) : (translate c).symm z = z - c :=
  EquivLike.injective (translate c) (by rw [apply_symm_apply, translate_apply, sub_add_cancel])

/-- Translation by $0 \in \mathbb{C}$ is the identity diffeomorphism on $\mathbb{C}$. -/
@[simp]
theorem translate_zero : translate 0 = Diffeomorph.refl 𝓘(ℂ) ℂ (⊤ : ℕ∞) := by ext z; simp

/-- Composing translation by $c_1$ with translation by $c_2$ yields translation by $c_1 + c_2$. -/
theorem translate_add (c₁ c₂ : ℂ) :
    (translate c₁).trans (translate c₂) = translate (c₁ + c₂) := by ext z; simp [add_assoc]

/-- The inverse of translation by $c$ is translation by $-c$. -/
@[simp]
theorem translate_symm (c : ℂ) : (translate c).symm = translate (-c) := by
  ext z; rw [translate_symm_apply, translate_apply, sub_eq_add_neg]

end Diffeomorph

namespace RatFunc

section Shift

variable {K : Type*} [CommRing K] [IsDomain K]

/-- The algebraic shift $K$-algebra endomorphism on `RatFunc K` induced by $X \mapsto X + c$. -/
def shiftAlgHom (c : K) : RatFunc K →ₐ[K] RatFunc K :=
  RatFunc.mapAlgHom (Polynomial.aeval (Polynomial.X + Polynomial.C c))
    (nonZeroDivisors_le_comap_nonZeroDivisors_of_injective _
      (Polynomial.algEquivAevalXAddC c).injective)

/-- Fraction-level characterization of `RatFunc.shiftAlgHom` on polynomial quotients $P / Q$. -/
theorem shiftAlgHom_def (c : K) (P Q : K[X]) :
    shiftAlgHom c (algebraMap K[X] (RatFunc K) P / algebraMap K[X] (RatFunc K) Q) =
      algebraMap K[X] (RatFunc K) (Polynomial.aeval (Polynomial.X + Polynomial.C c) P) /
        algebraMap K[X] (RatFunc K) (Polynomial.aeval (Polynomial.X + Polynomial.C c) Q) := by
  simpa only [shiftAlgHom, RatFunc.coe_mapAlgHom_eq_coe_map] using RatFunc.map_apply_div
    (Polynomial.aeval (Polynomial.X + Polynomial.C c : K[X]) : K[X] →ₐ[K] K[X])
    (nonZeroDivisors_le_comap_nonZeroDivisors_of_injective _
      (Polynomial.algEquivAevalXAddC c).injective) P Q

/-- On polynomials embedded in `RatFunc K`, `RatFunc.shiftAlgHom c` substitutes $X + c$ for $X$. -/
@[simp, grind =]
theorem shiftAlgHom_algebraMap (c : K) (P : K[X]) :
    shiftAlgHom c (algebraMap K[X] (RatFunc K) P) =
      algebraMap K[X] (RatFunc K) (Polynomial.aeval (Polynomial.X + Polynomial.C c) P) := by
  simpa using shiftAlgHom_def c P 1

/-- `RatFunc.shiftAlgHom c` maps $X$ to $X + c$. -/
@[simp, grind =]
theorem shiftAlgHom_X (c : K) :
    shiftAlgHom c (RatFunc.X : RatFunc K) = RatFunc.X + RatFunc.C c := by
  rw [← RatFunc.algebraMap_X, shiftAlgHom_algebraMap]; simp [map_add]

/-- `RatFunc.shiftAlgHom c` fixes constants $C(a)$. -/
@[simp, grind =]
theorem shiftAlgHom_C (c a : K) : shiftAlgHom c (RatFunc.C a) = RatFunc.C a :=
  (shiftAlgHom c).commutes a

/-- Composition of algebraic shift endomorphisms on `RatFunc K` adds their shift steps. -/
theorem shiftAlgHom_comp (c₁ c₂ : K) :
    (shiftAlgHom c₁).comp (shiftAlgHom c₂) = shiftAlgHom (c₂ + c₁) := by
  ext R
  induction R using RatFunc.induction_on with | f p q hq =>
  simp only [AlgHom.comp_apply, map_div₀, shiftAlgHom_algebraMap]
  have hcomp : (Polynomial.aeval (Polynomial.X + Polynomial.C c₁ : K[X])).comp
      (Polynomial.aeval (Polynomial.X + Polynomial.C c₂ : K[X])) =
      Polynomial.aeval (Polynomial.X + Polynomial.C (c₂ + c₁) : K[X]) := by
    apply Polynomial.algHom_ext; simp [add_assoc, add_comm (Polynomial.C c₁)]
  rw [← AlgHom.comp_apply, ← AlgHom.comp_apply, hcomp]

private theorem shiftAlgHom_zero : shiftAlgHom (0 : K) = AlgHom.id K (RatFunc K) := by
  ext R; induction R using RatFunc.induction_on with | f p q hq =>
  have hid : Polynomial.aeval (Polynomial.X + Polynomial.C (0 : K) : K[X]) = AlgHom.id K K[X] :=
    Polynomial.algHom_ext (by simp)
  simp only [AlgHom.id_apply, map_div₀, shiftAlgHom_algebraMap, hid]

/-- The algebraic shift $K$-algebra automorphism $\sigma_c : K(X) \xrightarrow{\sim} K(X)$ sending
$X$ to $X + c$ with inverse $\sigma_{-c}$ sending $X$ to $X - c$. -/
def shiftAlgEquiv (c : K) : RatFunc K ≃ₐ[K] RatFunc K :=
  AlgEquiv.ofAlgHom (shiftAlgHom c) (shiftAlgHom (-c))
    (by rw [shiftAlgHom_comp, neg_add_cancel, shiftAlgHom_zero])
    (by rw [shiftAlgHom_comp, add_neg_cancel, shiftAlgHom_zero])

/-- Underlying $K$-algebra homomorphism of `RatFunc.shiftAlgEquiv`. -/
theorem shiftAlgEquiv_def (c : K) :
    (shiftAlgEquiv c : RatFunc K →ₐ[K] RatFunc K) = shiftAlgHom c := by rw [shiftAlgEquiv]; rfl

/-- Evaluation of `RatFunc.shiftAlgEquiv c` agrees with `RatFunc.shiftAlgHom c`. -/
theorem shiftAlgEquiv_apply (c : K) (R : RatFunc K) : shiftAlgEquiv c R = shiftAlgHom c R := by
  rw [← AlgEquiv.coe_toAlgHom, shiftAlgEquiv_def]

/-- The inverse of `RatFunc.shiftAlgEquiv c` is `RatFunc.shiftAlgEquiv (-c)`. -/
@[simp]
theorem shiftAlgEquiv_symm (c : K) : (shiftAlgEquiv c).symm = shiftAlgEquiv (-c) := by
  ext R; rw [shiftAlgEquiv, shiftAlgEquiv]; rfl

/-- On polynomials embedded in `RatFunc K`, `RatFunc.shiftAlgEquiv c` substitutes $X + c$ for
$X$. -/
@[simp]
theorem shiftAlgEquiv_algebraMap (c : K) (P : K[X]) :
    shiftAlgEquiv c (algebraMap K[X] (RatFunc K) P) =
      algebraMap K[X] (RatFunc K) (Polynomial.aeval (Polynomial.X + Polynomial.C c) P) := by
  rw [shiftAlgEquiv_apply, shiftAlgHom_algebraMap]

/-- `RatFunc.shiftAlgEquiv c` sends the indeterminate $X$ to $X + c$. -/
@[simp]
theorem shiftAlgEquiv_X (c : K) :
    shiftAlgEquiv c (RatFunc.X : RatFunc K) = RatFunc.X + RatFunc.C c := by
  rw [shiftAlgEquiv_apply, shiftAlgHom_X]

/-- `RatFunc.shiftAlgEquiv c` fixes constants $C(a)$. -/
@[simp]
theorem shiftAlgEquiv_C (c a : K) : shiftAlgEquiv c (RatFunc.C a) = RatFunc.C a := by
  rw [shiftAlgEquiv_apply, shiftAlgHom_C]

/-- Shifting `RatFunc K` by $0$ is the identity $K$-algebra equivalence. -/
@[simp]
theorem shiftAlgEquiv_zero : shiftAlgEquiv (0 : K) = AlgEquiv.refl := by
  ext R; rw [shiftAlgEquiv_apply, shiftAlgHom_zero]; rfl

/-- Composing `RatFunc.shiftAlgEquiv c₁` followed by `RatFunc.shiftAlgEquiv c₂` shifts by
$c_1 + c_2$. -/
theorem shiftAlgEquiv_trans (c₁ c₂ : K) :
    (shiftAlgEquiv c₁).trans (shiftAlgEquiv c₂) = shiftAlgEquiv (c₁ + c₂) := by
  ext R
  rw [AlgEquiv.trans_apply, shiftAlgEquiv_apply, shiftAlgEquiv_apply, ← AlgHom.comp_apply,
    shiftAlgHom_comp, shiftAlgEquiv_apply]

/-- Shifting `RatFunc K` by $c_1 + c_2$ applies `shiftAlgEquiv c₁` then `shiftAlgEquiv c₂`. -/
theorem shiftAlgEquiv_add (c₁ c₂ : K) :
    shiftAlgEquiv (c₁ + c₂) = (shiftAlgEquiv c₁).trans (shiftAlgEquiv c₂) :=
  (shiftAlgEquiv_trans c₁ c₂).symm

end Shift

end RatFunc

namespace TauCeti.RiemannSurface.MeromorphicFunction

/-! ### Affine coordinate, translation automorphisms, forward differences, and periodic subfields -/

/-- The affine coordinate function $z_{\mathcal{M}} : z \mapsto z$ on the complex plane $\mathbb{C}$
viewed as a meromorphic function $\mathbb{C} \to \widehat{\mathbb{C}}$. -/
def planeCoordinate : MeromorphicFunction ℂ where
  toFun z := (z : OnePoint ℂ)
  mdifferentiable' := OnePoint.contMDiff_coe.mdifferentiable (by simp)
  ne_infty' h := OnePoint.coe_ne_infty (0 : ℂ) (congrFun h 0)

/-- Underlying function characterization of `planeCoordinate`. -/
theorem planeCoordinate_def : ⇑planeCoordinate = ((↑) : ℂ → OnePoint ℂ) := by
  rw [planeCoordinate, coe_mk]

/-- `planeCoordinate` evaluates at $z \in \mathbb{C}$ to $(z : \widehat{\mathbb{C}})$. -/
@[simp, grind =]
theorem planeCoordinate_apply (z : ℂ) : planeCoordinate z = (z : OnePoint ℂ) :=
  congrFun planeCoordinate_def z

/-- The finite part of `planeCoordinate` is the identity map on $\mathbb{C}$. -/
@[simp]
theorem finitePart_planeCoordinate (z : ℂ) : planeCoordinate.finitePart z = z :=
  finitePart_of_eq_coe (planeCoordinate_apply z)

/-- The affine plane coordinate is a nonzero meromorphic function on $\mathbb{C}$. -/
@[simp]
theorem planeCoordinate_ne_zero : planeCoordinate ≠ 0 := by
  intro h; have h1 := congrArg (fun f : MeromorphicFunction ℂ ↦ f 1) h; simp at h1

/-- For every $w \in \mathbb{C}$, the shifted linear factor $z_{\mathcal{M}} - w$ is nonzero in
$\mathcal{M}(\mathbb{C})$. -/
theorem planeCoordinate_sub_algebraMap_ne_zero (w : ℂ) :
    planeCoordinate - algebraMap ℂ (MeromorphicFunction ℂ) w ≠ 0 := by
  intro h
  have hval : (planeCoordinate - algebraMap ℂ (MeromorphicFunction ℂ) w) (w + 1) =
      ((w + 1 - w : ℂ) : OnePoint ℂ) :=
    sub_apply_of_eq_coe (planeCoordinate_apply (w + 1)) (congrFun (coe_algebraMap w) (w + 1))
  rw [h, coe_zero] at hval
  have h1 : w + 1 - w = 0 := (OnePoint.coe_injective hval).symm
  ring_nf at h1
  exact one_ne_zero h1

/-- The order valuation of the linear factor $z_{\mathcal{M}} - w$ at $z \in \mathbb{C}$ equals $1$
at $z = w$ and $0$ for $z \neq w$. -/
theorem order_planeCoordinate_sub_algebraMap (z w : ℂ) :
    order z (planeCoordinate - algebraMap ℂ (MeromorphicFunction ℂ) w) =
      if z = w then 1 else 0 := by
  rw [order_apply]
  have hev : (planeCoordinate - algebraMap ℂ (MeromorphicFunction ℂ) w).finitePart =ᶠ[𝓝[≠] z]
      fun u : ℂ ↦ u - w := Filter.Eventually.of_forall fun u ↦
    finitePart_of_eq_coe (sub_apply_of_eq_coe (planeCoordinate_apply u)
      (congrFun (coe_algebraMap w) u))
  rw [TauCeti.RiemannSurface.meromorphicOrderAt_congr hev,
    TauCeti.RiemannSurface.meromorphicOrderAt_def]
  simp only [chartAt_self_eq, OpenPartialHomeomorph.refl_symm, OpenPartialHomeomorph.refl_apply,
    Function.comp_id]
  by_cases hzw : z = w
  · subst hzw; simp
  · rw [ite_eq_right hzw]
    exact (tendsto_ne_zero_iff_meromorphicOrderAt_eq_zero
      (analyticAt_id.sub analyticAt_const).meromorphicAt).mp
      ⟨z - w, sub_ne_zero.mpr hzw,
        ((continuous_id.sub continuous_const).continuousAt.tendsto).mono_left nhdsWithin_le_nhds⟩

/-- The shift $\mathbb{C}$-algebra automorphism $T_c : \mathcal{M}(\mathbb{C}) \simeq_{\mathbb{C}}
\mathcal{M}(\mathbb{C})$ defined by pulling meromorphic functions back along $\tau_c(z) = z + c$. -/
@[expose] def shiftAlgEquiv (c : ℂ) : MeromorphicFunction ℂ ≃ₐ[ℂ] MeromorphicFunction ℂ :=
  comapAlgEquiv (Diffeomorph.translate c)

/-- Definitional presentation of `shiftAlgEquiv` via `comapAlgEquiv` and `Diffeomorph.translate`. -/
theorem shiftAlgEquiv_def (c : ℂ) : shiftAlgEquiv c = comapAlgEquiv (Diffeomorph.translate c) := rfl

/-- Pointwise evaluation of `shiftAlgEquiv c f` at $z \in \mathbb{C}$ equals $f(z + c)$. -/
@[simp, grind =]
theorem shiftAlgEquiv_apply_apply (c : ℂ) (f : MeromorphicFunction ℂ) (z : ℂ) :
    shiftAlgEquiv c f z = f (z + c) := by
  rw [shiftAlgEquiv_def, comapAlgEquiv_apply, Diffeomorph.translate_apply]

/-- The finite part of `shiftAlgEquiv c f` at $z \in \mathbb{C}$ equals `f.finitePart (z + c)`. -/
@[simp]
theorem finitePart_shiftAlgEquiv (c : ℂ) (f : MeromorphicFunction ℂ) (z : ℂ) :
    (shiftAlgEquiv c f).finitePart z = f.finitePart (z + c) := by
  rw [shiftAlgEquiv_def, finitePart_comapAlgEquiv, Function.comp_apply,
    Diffeomorph.translate_apply]

/-- The forward difference operator $\Delta_c = T_c - \mathrm{id}_{\mathcal{M}(\mathbb{C})}$ of step
$c \in \mathbb{C}$, realized via `AlgHom.diffLinearMap`. -/
@[expose] def fwdDiffMap (c : ℂ) : MeromorphicFunction ℂ →ₗ[ℂ] MeromorphicFunction ℂ :=
  (shiftAlgEquiv c : MeromorphicFunction ℂ →ₐ[ℂ] MeromorphicFunction ℂ).diffLinearMap

/-- Definitional presentation of `fwdDiffMap` via `AlgHom.diffLinearMap`. -/
theorem fwdDiffMap_def (c : ℂ) : fwdDiffMap c =
    (shiftAlgEquiv c : MeromorphicFunction ℂ →ₐ[ℂ] MeromorphicFunction ℂ).diffLinearMap := rfl

/-- Evaluation of `fwdDiffMap c` at $f$ equals $T_c f - f$. -/
@[simp, grind =]
theorem fwdDiffMap_apply (c : ℂ) (f : MeromorphicFunction ℂ) :
    fwdDiffMap c f = shiftAlgEquiv c f - f := rfl

/-- Discrete telescoping identity for iterated shifts:
$T_c^n f - f = \sum_{k=0}^{n-1} T_c^k(\Delta_c f)$. -/
theorem shiftAlgEquiv_iterate_sub_self (c : ℂ) (n : ℕ) (f : MeromorphicFunction ℂ) :
    ((shiftAlgEquiv c)^[n]) f - f =
      ∑ k ∈ Finset.range n, ((shiftAlgEquiv c)^[k]) (fwdDiffMap c f) := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [Finset.sum_range_succ, ← ih, Function.iterate_succ_apply, fwdDiffMap_apply, iterate_map_sub]
    abel

/-- The multiplicative shift ratio $Q_c(f) = (T_c f)/f$ of step $c \in \mathbb{C}$ on
$\mathcal{M}(\mathbb{C})$ (with the field convention $a / 0 = 0$ at $f = 0$). -/
@[expose] def shiftRatio (c : ℂ) (f : MeromorphicFunction ℂ) : MeromorphicFunction ℂ :=
  shiftAlgEquiv c f / f

/-- Simp unfolding of `shiftRatio c f` as `shiftAlgEquiv c f / f`. -/
@[simp, grind =]
theorem shiftRatio_apply (c : ℂ) (f : MeromorphicFunction ℂ) :
    shiftRatio c f = shiftAlgEquiv c f / f := rfl

/-- The logarithmic difference $L_c(f) = (\Delta_c f)/f$ of step $c \in \mathbb{C}$ on
$\mathcal{M}(\mathbb{C})$ (with the field convention $a / 0 = 0$ at $f = 0$). -/
@[expose] def logDiff (c : ℂ) (f : MeromorphicFunction ℂ) : MeromorphicFunction ℂ :=
  fwdDiffMap c f / f

/-- Definitional equality for `logDiff`. -/
theorem logDiff_def (c : ℂ) (f : MeromorphicFunction ℂ) :
    logDiff c f = fwdDiffMap c f / f := rfl

/-- Simp unfolding of `logDiff c f` as `(shiftAlgEquiv c f - f) / f`. -/
@[simp, grind =]
theorem logDiff_apply (c : ℂ) (f : MeromorphicFunction ℂ) :
    logDiff c f = (shiftAlgEquiv c f - f) / f := rfl

/-- The periodic constant subfield $\mathcal{P}_c$ of step $c \in \mathbb{C}$, defined as the fixed
subfield $\{f \in \mathcal{M}(\mathbb{C}) \mid T_c f = f\}$ of `shiftAlgEquiv c`. -/
@[expose] def periodicSubfield (c : ℂ) : Subfield (MeromorphicFunction ℂ) :=
  (shiftAlgEquiv c : MeromorphicFunction ℂ →+* MeromorphicFunction ℂ).eqLocusField (RingHom.id _)

/-- Definitional presentation of `periodicSubfield` via `RingHom.eqLocusField`. -/
theorem periodicSubfield_def (c : ℂ) :
    periodicSubfield c =
      (shiftAlgEquiv c : MeromorphicFunction ℂ →+* MeromorphicFunction ℂ).eqLocusField
        (RingHom.id _) := rfl

/-- Membership in `periodicSubfield c` holds if and only if `shiftAlgEquiv c f = f`. -/
@[simp, grind =]
theorem mem_periodicSubfield_iff {c : ℂ} {f : MeromorphicFunction ℂ} :
    f ∈ periodicSubfield c ↔ shiftAlgEquiv c f = f := Iff.rfl

/-- The canonical rational $\mathbb{C}$-algebra embedding
$\iota : \mathbb{C}(X) \hookrightarrow \mathcal{M}(\mathbb{C})$, obtained by pulling back
`ratFuncEquiv` along $\mathbb{C} \hookrightarrow \widehat{\mathbb{C}}$. -/
@[expose] def ofPlaneRatFunc : RatFunc ℂ →ₐ[ℂ] MeromorphicFunction ℂ :=
  (comap ((↑) : ℂ → OnePoint ℂ) (OnePoint.contMDiff_coe.mdifferentiable (by simp))
    ⟨0, 1, OnePoint.coe_injective.ne zero_ne_one⟩).comp (ratFuncEquiv : RatFunc ℂ →ₐ[ℂ] _)

/-- Definitional presentation of `ofPlaneRatFunc`. -/
theorem ofPlaneRatFunc_def :
    ofPlaneRatFunc =
      (comap ((↑) : ℂ → OnePoint ℂ) (OnePoint.contMDiff_coe.mdifferentiable (by simp))
        ⟨0, 1, OnePoint.coe_injective.ne zero_ne_one⟩).comp
          (ratFuncEquiv : RatFunc ℂ →ₐ[ℂ] _) := rfl

/-- Evaluation of `ofPlaneRatFunc R` at $z \in \mathbb{C}$ agrees with `ratFuncEquiv R`. -/
@[simp, grind =]
theorem ofPlaneRatFunc_apply (R : RatFunc ℂ) (z : ℂ) :
    ofPlaneRatFunc R z = ratFuncEquiv R (z : OnePoint ℂ) := by
  rw [ofPlaneRatFunc_def, AlgHom.comp_apply, AlgEquiv.coe_toAlgHom, comap_apply]

/-- The rational embedding `ofPlaneRatFunc` is injective. -/
theorem ofPlaneRatFunc_injective : Function.Injective ofPlaneRatFunc :=
  ofPlaneRatFunc.toRingHom.injective

/-! ### Additive group law, inversiveness, valuation covariance, and difference calculus -/

/-- Shifting by $0 \in \mathbb{C}$ is the identity $\mathbb{C}$-algebra automorphism of
$\mathcal{M}(\mathbb{C})$. -/
@[simp]
theorem shiftAlgEquiv_zero : shiftAlgEquiv 0 = AlgEquiv.refl := by ext f z; simp

/-- Composing `shiftAlgEquiv c₁` with `shiftAlgEquiv c₂` yields `shiftAlgEquiv (c₁ + c₂)`. -/
theorem shiftAlgEquiv_trans (c₁ c₂ : ℂ) :
    (shiftAlgEquiv c₁).trans (shiftAlgEquiv c₂) = shiftAlgEquiv (c₁ + c₂) := by
  ext f z; simp [add_assoc, add_comm c₁ c₂]

/-- Shift automorphisms commute: `(shiftAlgEquiv c₂).trans (shiftAlgEquiv c₁)` equals
`shiftAlgEquiv (c₁ + c₂)`. -/
theorem shiftAlgEquiv_trans_comm (c₁ c₂ : ℂ) :
    (shiftAlgEquiv c₂).trans (shiftAlgEquiv c₁) = shiftAlgEquiv (c₁ + c₂) := by
  rw [shiftAlgEquiv_trans, add_comm]

/-- Additive group law for `shiftAlgEquiv`: shifting by $c_1 + c_2$ is the composition of shifting
by $c_1$ and shifting by $c_2$. -/
theorem shiftAlgEquiv_add (c₁ c₂ : ℂ) :
    shiftAlgEquiv (c₁ + c₂) = (shiftAlgEquiv c₁).trans (shiftAlgEquiv c₂) :=
  (shiftAlgEquiv_trans c₁ c₂).symm

/-- Pointwise composition law for `shiftAlgEquiv`: $T_{c_1}(T_{c_2} f) = T_{c_1 + c_2} f$. -/
theorem shiftAlgEquiv_add_apply (c₁ c₂ : ℂ) (f : MeromorphicFunction ℂ) :
    shiftAlgEquiv c₁ (shiftAlgEquiv c₂ f) = shiftAlgEquiv (c₁ + c₂) f := by
  ext z; simp [add_assoc, add_comm c₁ c₂]

/-- The inverse of `shiftAlgEquiv c` is `shiftAlgEquiv (-c)`. -/
@[simp]
theorem shiftAlgEquiv_symm (c : ℂ) : (shiftAlgEquiv c).symm = shiftAlgEquiv (-c) := by
  rw [shiftAlgEquiv_def, comapAlgEquiv_symm, Diffeomorph.translate_symm, ← shiftAlgEquiv_def]

/-- Pointwise evaluation of `(shiftAlgEquiv c).symm f` at $z \in \mathbb{C}$ equals $f(z - c)$. -/
@[grind =]
theorem shiftAlgEquiv_symm_apply_apply (c : ℂ) (f : MeromorphicFunction ℂ) (z : ℂ) :
    (shiftAlgEquiv c).symm f z = f (z - c) := by
  rw [shiftAlgEquiv_symm, shiftAlgEquiv_apply_apply, sub_eq_add_neg]

/-- Iterating `shiftAlgEquiv c` $n$ times equals shifting by $n c$. -/
theorem shiftAlgEquiv_iterate (c : ℂ) (n : ℕ) :
    ((shiftAlgEquiv c)^[n] : MeromorphicFunction ℂ → MeromorphicFunction ℂ) =
      shiftAlgEquiv (n * c) := by
  induction n with
  | zero => funext f; simp
  | succ n ih =>
    funext f; rw [Function.iterate_succ_apply', ih, shiftAlgEquiv_add_apply]
    push_cast; rw [add_mul, one_mul, add_comm c]

/-- Evaluating the $n$-th iterate of `shiftAlgEquiv c` on $f$ yields `shiftAlgEquiv (n * c) f`. -/
@[simp]
theorem shiftAlgEquiv_iterate_apply (c : ℂ) (n : ℕ) (f : MeromorphicFunction ℂ) :
    ((shiftAlgEquiv c)^[n]) f = shiftAlgEquiv (n * c) f :=
  congrFun (shiftAlgEquiv_iterate c n) f

/-- Every shift endomorphism $T_c$ on $\mathcal{M}(\mathbb{C})$ is inversive (bijective). -/
theorem isInversive_shiftAlgEquiv (c : ℂ) :
    (shiftAlgEquiv c : MeromorphicFunction ℂ →+* MeromorphicFunction ℂ).IsInversive :=
  (shiftAlgEquiv c).toRingEquiv.isInversive

/-- Shifting $z_{\mathcal{M}}$ by $c$ adds the constant $c$:
$T_c(z_{\mathcal{M}}) = z_{\mathcal{M}} + c$. -/
@[simp]
theorem shiftAlgEquiv_planeCoordinate (c : ℂ) :
    shiftAlgEquiv c planeCoordinate = planeCoordinate + algebraMap ℂ (MeromorphicFunction ℂ) c := by
  ext z
  rw [shiftAlgEquiv_apply_apply, planeCoordinate_apply,
    add_apply_of_eq_coe (planeCoordinate_apply z) (congrFun (coe_algebraMap c) z)]

/-- The forward difference of $z_{\mathcal{M}}$ is the constant $c$:
$\Delta_c(z_{\mathcal{M}}) = c$. -/
theorem fwdDiffMap_planeCoordinate (c : ℂ) :
    fwdDiffMap c planeCoordinate = algebraMap ℂ (MeromorphicFunction ℂ) c := by
  rw [fwdDiffMap_apply, shiftAlgEquiv_planeCoordinate, add_sub_cancel_left]

/-- Valuation covariance under shift automorphisms: for every $f \in \mathcal{M}(\mathbb{C})$ and
$z \in \mathbb{C}$, $\mathrm{ord}_z(T_c f) = \mathrm{ord}_{z + c}(f)$. -/
@[simp]
theorem order_shiftAlgEquiv (c : ℂ) (f : MeromorphicFunction ℂ) (z : ℂ) :
    order z (shiftAlgEquiv c f) = order (z + c) f := by
  rw [order_apply, order_apply]
  have hne : ∃ x₁ x₂ : ℂ, Diffeomorph.translate c x₁ ≠ Diffeomorph.translate c x₂ := ⟨0, 1, by simp⟩
  have hcomap : shiftAlgEquiv c f =
      comap (Diffeomorph.translate c)
        ((Diffeomorph.translate c).mdifferentiable (by simp)) hne f := by
    rw [shiftAlgEquiv_def, ← AlgEquiv.coe_toAlgHom,
      toAlgHom_comapAlgEquiv (Diffeomorph.translate c) hne]
  rw [hcomap, meromorphicOrderAt_finitePart_comap]
  have hmult : localMultiplicity (Diffeomorph.translate c) z = 1 := by
    rw [localMultiplicity_eq_analyticOrderNatAt_sub]
    have hsub : (fun w : ℂ ↦ Diffeomorph.translate c w - Diffeomorph.translate c z) =
        fun w : ℂ ↦ w - z := by funext w; simp [add_sub_add_right_eq_sub]
    rw [hsub, analyticOrderNatAt, analyticOrderAt_id_sub_const_self, ENat.toNat_one]
  rw [hmult]; simp

/-- Valuation covariance for iterated shifts:
$\mathrm{ord}_z(T_c^n f) = \mathrm{ord}_{z + n c}(f)$. -/
theorem order_shiftAlgEquiv_iterate (c : ℂ) (n : ℕ) (f : MeromorphicFunction ℂ) (z : ℂ) :
    order z (((shiftAlgEquiv c)^[n]) f) = order (z + n * c) f := by
  rw [shiftAlgEquiv_iterate_apply, order_shiftAlgEquiv]

/-- Left-twisted discrete Leibniz rule for $\Delta_c$:
$\Delta_c(f g) = (T_c f)(\Delta_c g) + (\Delta_c f) g$. -/
theorem fwdDiffMap_mul (c : ℂ) (f g : MeromorphicFunction ℂ) :
    fwdDiffMap c (f * g) = shiftAlgEquiv c f * fwdDiffMap c g + fwdDiffMap c f * g :=
  (shiftAlgEquiv c : MeromorphicFunction ℂ →ₐ[ℂ] MeromorphicFunction ℂ).diffSigmaDerivation_mul f g

/-- Right-twisted symmetric discrete Leibniz rule for $\Delta_c$:
$\Delta_c(f g) = f(\Delta_c g) + (\Delta_c f)(T_c g)$. -/
theorem fwdDiffMap_mul' (c : ℂ) (f g : MeromorphicFunction ℂ) :
    fwdDiffMap c (f * g) = f * fwdDiffMap c g + fwdDiffMap c f * shiftAlgEquiv c g :=
  (shiftAlgEquiv c : MeromorphicFunction ℂ →ₐ[ℂ] MeromorphicFunction ℂ).diffSigmaDerivation_mul' f g

/-- An element $f \in \mathcal{M}(\mathbb{C})$ lies in $\ker(\Delta_c)$ if and only if
$f \in \mathcal{P}_c$. -/
theorem mem_ker_fwdDiffMap_iff (c : ℂ) {f : MeromorphicFunction ℂ} :
    f ∈ LinearMap.ker (fwdDiffMap c) ↔ f ∈ periodicSubfield c :=
  (shiftAlgEquiv c :
    MeromorphicFunction ℂ →ₐ[ℂ] MeromorphicFunction ℂ).mem_ker_diffLinearMap_iff

/-- The underlying set of $\ker(\Delta_c)$ equals the periodic constant subfield $\mathcal{P}_c$. -/
theorem coe_ker_fwdDiffMap (c : ℂ) :
    (LinearMap.ker (fwdDiffMap c) : Set (MeromorphicFunction ℂ)) = periodicSubfield c := by
  ext f; exact mem_ker_fwdDiffMap_iff c

/-- Newton forward-difference expansion on $\mathcal{M}(\mathbb{C})$:
$T_c^n f = \sum_{j=0}^n \binom{n}{j} \Delta_c^j f$. -/
theorem shiftAlgEquiv_iterate_eq_sum_fwdDiffMap (c : ℂ) (n : ℕ) (f : MeromorphicFunction ℂ) :
    ((shiftAlgEquiv c)^[n]) f =
      ∑ j ∈ Finset.range (n + 1), (n.choose j : ℂ) • ((fwdDiffMap c ^ j) f) := by
  have h := (shiftAlgEquiv c :
    MeromorphicFunction ℂ →ₐ[ℂ] MeromorphicFunction ℂ).iterate_apply_eq_sum_diffLinearMap n f
  refine h.trans (Finset.sum_congr rfl fun j _ ↦ ?_)
  exact (Nat.cast_smul_eq_nsmul ℂ (n.choose j) ((fwdDiffMap c ^ j) f)).symm

/-- Alternating binomial inversion for iterated forward differences on $\mathcal{M}(\mathbb{C})$:
$\Delta_c^n f = \sum_{j=0}^n (-1)^{n - j} \binom{n}{j} T_c^j f$. -/
theorem fwdDiffMap_pow_apply_eq_sum (c : ℂ) (n : ℕ) (f : MeromorphicFunction ℂ) :
    (fwdDiffMap c ^ n) f =
      ∑ j ∈ Finset.range (n + 1),
        ((-1 : ℤ) ^ (n - j) * (n.choose j : ℤ)) • ((shiftAlgEquiv c)^[j]) f := by
  have h := (shiftAlgEquiv c :
    MeromorphicFunction ℂ →ₐ[ℂ] MeromorphicFunction ℂ).diffLinearMap_pow_apply_eq_sum n f
  refine h.trans (Finset.sum_congr rfl fun j _ ↦ ?_)
  rw [mul_smul, natCast_zsmul]; rfl

/-- For every nonzero $f \in \mathcal{M}(\mathbb{C})$, the multiplicative shift ratio $Q_c(f)$ is
nonzero. -/
theorem shiftRatio_ne_zero (c : ℂ) {f : MeromorphicFunction ℂ} (hf : f ≠ 0) :
    shiftRatio c f ≠ 0 :=
  div_ne_zero ((shiftAlgEquiv c).map_ne_zero_iff.mpr hf) hf

/-- For every nonzero $f \in \mathcal{M}(\mathbb{C})$, $L_c(f) = Q_c(f) - 1$. -/
theorem logDiff_eq_shiftRatio_sub_one (c : ℂ) {f : MeromorphicFunction ℂ} (hf : f ≠ 0) :
    logDiff c f = shiftRatio c f - 1 := by
  rw [logDiff_apply, shiftRatio_apply, sub_div, div_self hf]

/-- Multiplicativity of the shift ratio: $Q_c(f g) = Q_c(f) Q_c(g)$. -/
theorem shiftRatio_mul (c : ℂ) (f g : MeromorphicFunction ℂ) :
    shiftRatio c (f * g) = shiftRatio c f * shiftRatio c g := by
  rw [shiftRatio_apply, shiftRatio_apply, shiftRatio_apply, map_mul, mul_div_mul_comm]

/-- Inversion law for the shift ratio: $Q_c(f^{-1}) = Q_c(f)^{-1}$. -/
theorem shiftRatio_inv (c : ℂ) (f : MeromorphicFunction ℂ) :
    shiftRatio c f⁻¹ = (shiftRatio c f)⁻¹ := by
  rw [shiftRatio_apply, shiftRatio_apply, map_inv₀, inv_div_inv, inv_div]

/-- Twisted logarithmic-difference product law for nonzero $f, g \in \mathcal{M}(\mathbb{C})$:
$L_c(f g) = L_c(f) + L_c(g) + L_c(f) L_c(g)$. -/
theorem logDiff_mul (c : ℂ) {f g : MeromorphicFunction ℂ} (hf : f ≠ 0) (hg : g ≠ 0) :
    logDiff c (f * g) = logDiff c f + logDiff c g + logDiff c f * logDiff c g := by
  rw [logDiff_eq_shiftRatio_sub_one c (mul_ne_zero hf hg), logDiff_eq_shiftRatio_sub_one c hf,
    logDiff_eq_shiftRatio_sub_one c hg, shiftRatio_mul]; ring

/-- For nonzero $f \in \mathcal{M}(\mathbb{C})$, $L_c(f) = 0$ if and only if $Q_c(f) = 1$. -/
theorem logDiff_eq_zero_iff_shiftRatio_eq_one (c : ℂ) {f : MeromorphicFunction ℂ} (hf : f ≠ 0) :
    logDiff c f = 0 ↔ shiftRatio c f = 1 := by
  rw [logDiff_eq_shiftRatio_sub_one c hf, sub_eq_zero]

/-- For nonzero $f \in \mathcal{M}(\mathbb{C})$, $Q_c(f) = 1$ if and only if
$f \in \mathcal{P}_c$. -/
theorem shiftRatio_eq_one_iff_mem_periodicSubfield (c : ℂ) {f : MeromorphicFunction ℂ}
    (hf : f ≠ 0) :
    shiftRatio c f = 1 ↔ f ∈ periodicSubfield c := by
  rw [shiftRatio_apply, div_eq_one_iff_eq hf, mem_periodicSubfield_iff]

/-- For nonzero $f \in \mathcal{M}(\mathbb{C})$, $L_c(f) = 0$ if and only if
$f \in \mathcal{P}_c$. -/
theorem logDiff_eq_zero_iff_mem_periodicSubfield (c : ℂ) {f : MeromorphicFunction ℂ} (hf : f ≠ 0) :
    logDiff c f = 0 ↔ f ∈ periodicSubfield c :=
  (logDiff_eq_zero_iff_shiftRatio_eq_one c hf).trans
    (shiftRatio_eq_one_iff_mem_periodicSubfield c hf)

/-! ### Periodic subfield structure, divisor-orbit infinitude, and rational rigidity -/

/-- Pointwise characterization of $\mathcal{P}_c$: $f \in \mathcal{P}_c$ if and only if
$f(z + c) = f(z)$ in $\widehat{\mathbb{C}}$ for all $z \in \mathbb{C}$. -/
theorem mem_periodicSubfield_iff_forall (c : ℂ) {f : MeromorphicFunction ℂ} :
    f ∈ periodicSubfield c ↔ ∀ z : ℂ, f (z + c) = f z := by
  simp [mem_periodicSubfield_iff, MeromorphicFunction.ext_iff]

/-- Every constant meromorphic function $w \in \mathbb{C}$ belongs to $\mathcal{P}_c$. -/
theorem algebraMap_mem_periodicSubfield (c w : ℂ) :
    algebraMap ℂ (MeromorphicFunction ℂ) w ∈ periodicSubfield c :=
  (shiftAlgEquiv c).commutes w

private lemma meromorphicAt_periodicExpAux (c z : ℂ) :
    TauCeti.RiemannSurface.MeromorphicAt
      (fun u : ℂ ↦ Complex.exp (2 * Real.pi * Complex.I * u / c)) z := by
  rw [TauCeti.RiemannSurface.meromorphicAt_def]
  simp only [chartAt_self_eq, OpenPartialHomeomorph.refl_symm, OpenPartialHomeomorph.refl_apply,
    Function.comp_id]
  exact (((analyticAt_const.mul analyticAt_id).div_const).cexp).meromorphicAt

/-- The entire exponential meromorphic function $e_c(z) = \exp(2\pi i z / c)$ on $\mathbb{C}$
(taking the constant value $1$ when $c = 0$ by the field convention $a / 0 = 0$). -/
def periodicExp (c : ℂ) : MeromorphicFunction ℂ :=
  ofMeromorphic (meromorphicAt_periodicExpAux c)

/-- Definitional presentation of `periodicExp` via `sphereMap` along its entire representative. -/
theorem periodicExp_def (c : ℂ) : ⇑(periodicExp c) = TauCeti.RiemannSurface.sphereMap
    (fun z : ℂ ↦ Complex.exp (2 * Real.pi * Complex.I * z / c)) := by
  rw [periodicExp, coe_ofMeromorphic]

/-- Pointwise value of `periodicExp c` at $z \in \mathbb{C}$. -/
@[simp, grind =]
theorem periodicExp_apply (c z : ℂ) :
    periodicExp c z = (Complex.exp (2 * Real.pi * Complex.I * z / c) : OnePoint ℂ) := by
  rw [periodicExp]
  refine ofMeromorphic_apply_of_continuousAt (meromorphicAt_periodicExpAux c) ?_
  fun_prop

/-- Finite part of `periodicExp c` at $z \in \mathbb{C}$. -/
@[simp]
theorem finitePart_periodicExp (c z : ℂ) :
    (periodicExp c).finitePart z = Complex.exp (2 * Real.pi * Complex.I * z / c) :=
  finitePart_of_eq_coe (periodicExp_apply c z)

/-- The exponential meromorphic function `periodicExp c` is nonzero for every $c \in \mathbb{C}$. -/
@[simp]
theorem periodicExp_ne_zero (c : ℂ) : periodicExp c ≠ 0 := by
  intro h; have h0 := congrArg (fun f : MeromorphicFunction ℂ ↦ f 0) h; simp at h0

/-- For every nonzero step $c \neq 0$, `periodicExp c` belongs to $\mathcal{P}_c$. -/
theorem periodicExp_mem_periodicSubfield {c : ℂ} (hc : c ≠ 0) :
    periodicExp c ∈ periodicSubfield c := by
  rw [mem_periodicSubfield_iff_forall]; intro z; rw [periodicExp_apply, periodicExp_apply]; congr 1
  have hcalc : 2 * ↑Real.pi * Complex.I * (z + c) / c =
      2 * ↑Real.pi * Complex.I * z / c + 2 * ↑Real.pi * Complex.I := by field_simp
  rw [hcalc, Complex.exp_add, Complex.exp_two_pi_mul_I, mul_one]

/-- For every nonzero step $c \neq 0$, `periodicExp c` is a nonconstant periodic meromorphic
function: $e_c \in \mathcal{P}_c \setminus \mathbb{C}$. -/
theorem periodicExp_notMem_range_algebraMap {c : ℂ} (hc : c ≠ 0) :
    periodicExp c ∉ Set.range (algebraMap ℂ (MeromorphicFunction ℂ)) := by
  rintro ⟨w, hw⟩
  have h0 : periodicExp c 0 = (1 : ℂ) := by simp
  have hc2 : periodicExp c (c / 2) = ((-1 : ℂ) : OnePoint ℂ) := by
    rw [periodicExp_apply]; congr 1
    have hcalc : 2 * ↑Real.pi * Complex.I * (c / 2) / c = ↑Real.pi * Complex.I := by field_simp
    rw [hcalc, Complex.exp_pi_mul_I]
  rw [← hw, coe_algebraMap] at h0 hc2
  have hw1 : w = 1 := OnePoint.coe_injective h0
  have hwm1 : w = -1 := OnePoint.coe_injective hc2
  norm_num [hw1] at hwm1

/-- Any $c$-periodic meromorphic function $f \in \mathcal{P}_c$ is invariant under all integer
multiples $k c$ ($k \in \mathbb{Z}$): $T_{k c} f = f$. -/
theorem shiftAlgEquiv_zsmul_eq_self {c : ℂ} {f : MeromorphicFunction ℂ}
    (hf : f ∈ periodicSubfield c) (k : ℤ) :
    shiftAlgEquiv (k * c) f = f := by
  rw [mem_periodicSubfield_iff] at hf
  have hnat : ∀ n : ℕ, shiftAlgEquiv ((n : ℂ) * c) f = f := fun n ↦ by
    induction n with
    | zero => ext z; simp
    | succ n ih => push_cast; rw [add_mul, one_mul, ← shiftAlgEquiv_add_apply, hf, ih]
  have hneg : shiftAlgEquiv (-c) f = f := by
    ext z
    have h := congrArg (fun g : MeromorphicFunction ℂ ↦ g (z + -c)) hf
    simpa [add_assoc] using h.symm
  have hnat_neg : ∀ n : ℕ, shiftAlgEquiv (-(n : ℂ) * c) f = f := fun n ↦ by
    induction n with
    | zero => ext z; simp
    | succ n ih =>
      push_cast; rw [neg_add, add_mul, neg_one_mul, ← shiftAlgEquiv_add_apply, hneg, ih]
  obtain ⟨n, rfl | rfl⟩ := Int.eq_nat_or_neg k
  · simpa using hnat n
  · simpa using hnat_neg n

/-- Order invariance along arithmetic progressions: for $f \in \mathcal{P}_c$, $z_0 \in \mathbb{C}$,
and $k \in \mathbb{Z}$, $\mathrm{ord}_{z_0 + k c}(f) = \mathrm{ord}_{z_0}(f)$. -/
theorem order_add_intCast_mul_eq {c : ℂ} {f : MeromorphicFunction ℂ}
    (hf : f ∈ periodicSubfield c) (z₀ : ℂ) (k : ℤ) :
    order (z₀ + k * c) f = order z₀ f := by
  rw [← order_shiftAlgEquiv, shiftAlgEquiv_zsmul_eq_self hf]

/-- For $c \neq 0$ and $f \in \mathcal{P}_c$, the level set
$\{z \in \mathbb{C} \mid \mathrm{ord}_z(f) = \mathrm{ord}_{z_0}(f)\}$ of the order valuation is
infinite for every $z_0 \in \mathbb{C}$. -/
theorem infinite_setOf_order_eq {c : ℂ} (hc : c ≠ 0) {f : MeromorphicFunction ℂ}
    (hf : f ∈ periodicSubfield c) (z₀ : ℂ) :
    {z : ℂ | order z f = order z₀ f}.Infinite := by
  refine Set.infinite_of_injective_forall_mem (f := fun k : ℤ ↦ z₀ + k * c) (fun k₁ k₂ h ↦ ?_)
    fun k ↦ order_add_intCast_mul_eq hf z₀ k
  exact Int.cast_injective (mul_right_cancel₀ hc (add_left_cancel h))

/-- Divisor-orbit infinitude corollary: if $c \neq 0$ and $f \in \mathcal{P}_c$ has finite divisor
support $\{z \in \mathbb{C} \mid \mathrm{ord}_z(f) \neq 0\}$, then $\mathrm{ord}_z(f) = 0$ for all
$z \in \mathbb{C}$. -/
theorem order_eq_zero_of_finite_setOf_order_ne_zero {c : ℂ} (hc : c ≠ 0)
    {f : MeromorphicFunction ℂ} (hf : f ∈ periodicSubfield c)
    (hfin : {z : ℂ | order z f ≠ 0}.Finite) (z : ℂ) :
    order z f = 0 := by
  by_contra hne
  exact (infinite_setOf_order_eq hc hf z) (hfin.subset fun w hw ↦ by
    rw [Set.mem_ofPred_eq] at hw ⊢; rwa [hw])

/-- The rational embedding $\iota : \mathbb{C}(X) \hookrightarrow \mathcal{M}(\mathbb{C})$ sends the
indeterminate $X$ to the affine coordinate $z_{\mathcal{M}}$. -/
@[simp]
theorem ofPlaneRatFunc_X : ofPlaneRatFunc RatFunc.X = planeCoordinate := by
  ext z; simp [ofPlaneRatFunc_apply]

/-- On polynomials $P \in \mathbb{C}[X]$, `ofPlaneRatFunc` agrees with `Polynomial.aeval` at
`planeCoordinate`. -/
@[simp]
theorem ofPlaneRatFunc_algebraMap (P : ℂ[X]) :
    ofPlaneRatFunc (algebraMap ℂ[X] (RatFunc ℂ) P) = aeval planeCoordinate P := by
  induction P using Polynomial.induction_on' with
  | add P₁ P₂ ih₁ ih₂ => simp [map_add, ih₁, ih₂]
  | monomial n a =>
    simp [← Polynomial.C_mul_X_pow_eq_monomial, ← RatFunc.algebraMap_eq_C, ofPlaneRatFunc.commutes]

/-- Every polynomial $P \in \mathbb{C}[X]$ is mapped by `ofPlaneRatFunc` to the polynomial
evaluation function $z \mapsto P(z)$. -/
theorem ofPlaneRatFunc_algebraMap_apply (P : ℂ[X]) (z : ℂ) :
    ofPlaneRatFunc (algebraMap ℂ[X] (RatFunc ℂ) P) z = ((P.eval z : ℂ) : OnePoint ℂ) := by
  rw [ofPlaneRatFunc_apply, ratFuncEquiv_algebraMap, aeval_coordinate_apply_coe]

/-- Shift equivariance of the rational embedding: `ofPlaneRatFunc` intertwines the algebraic shift
automorphism `RatFunc.shiftAlgEquiv c` on $\mathbb{C}(X)$ with `shiftAlgEquiv c` on
$\mathcal{M}(\mathbb{C})$. -/
theorem shiftAlgEquiv_ofPlaneRatFunc (c : ℂ) (R : RatFunc ℂ) :
    shiftAlgEquiv c (ofPlaneRatFunc R) = ofPlaneRatFunc (RatFunc.shiftAlgEquiv c R) := by
  induction R using RatFunc.induction_on with | f p q hq =>
  simp only [map_div₀]
  have hp : ∀ P : ℂ[X],
      shiftAlgEquiv c (ofPlaneRatFunc (algebraMap ℂ[X] (RatFunc ℂ) P)) =
        ofPlaneRatFunc (RatFunc.shiftAlgEquiv c (algebraMap ℂ[X] (RatFunc ℂ) P)) := fun P ↦ by
    ext z
    rw [shiftAlgEquiv_apply_apply, RatFunc.shiftAlgEquiv_algebraMap,
      ofPlaneRatFunc_algebraMap_apply, ofPlaneRatFunc_algebraMap_apply, ← Polynomial.comp_eq_aeval,
      Polynomial.eval_comp]
    simp
  rw [hp p, hp q]

/-- Pulling back `ratFuncEquiv R` from $\widehat{\mathbb{C}}$ to $\mathbb{C}$ preserves the local
meromorphic order at every finite point $z \in \mathbb{C}$. -/
@[simp]
theorem order_ofPlaneRatFunc (R : RatFunc ℂ) (z : ℂ) :
    order z (ofPlaneRatFunc R) = order (z : OnePoint ℂ) (ratFuncEquiv R) := by
  rw [order_apply, order_apply]
  have hcomap : ofPlaneRatFunc R =
      comap ((↑) : ℂ → OnePoint ℂ) (OnePoint.contMDiff_coe.mdifferentiable (by simp))
        ⟨0, 1, OnePoint.coe_injective.ne zero_ne_one⟩ (ratFuncEquiv R) := by
    rw [ofPlaneRatFunc_def, AlgHom.comp_apply, AlgEquiv.coe_toAlgHom]
  rw [hcomap, meromorphicOrderAt_finitePart_comap]
  have hmult : localMultiplicity ((↑) : ℂ → OnePoint ℂ) z = 1 := by
    rw [localMultiplicity_def]
    simp only [chartAt_self_eq, OnePoint.chartAt_coe, OpenPartialHomeomorph.refl_symm,
      OpenPartialHomeomorph.refl_apply, OnePoint.affineChart_coe, id_eq]
    rw [analyticOrderNatAt, analyticOrderAt_id_sub_const_self, ENat.toNat_one]
  rw [hmult]; simp

/-- Every nonzero rational meromorphic function $f \in \mathrm{im}(\iota) \setminus \{0\}$ has
finite divisor support $\{z \in \mathbb{C} \mid \mathrm{ord}_z(f) \neq 0\}$ on $\mathbb{C}$. -/
theorem finite_setOf_order_ne_zero_of_mem_range_ofPlaneRatFunc {f : MeromorphicFunction ℂ}
    (hf : f ∈ Set.range ofPlaneRatFunc) (hf0 : f ≠ 0) :
    {z : ℂ | order z f ≠ 0}.Finite := by
  rcases hf with ⟨R, rfl⟩
  have hR0 : ratFuncEquiv R ≠ 0 := fun h ↦ hf0 (by simp [ofPlaneRatFunc_def, h])
  have hfin : {x : OnePoint ℂ | order x (ratFuncEquiv R) ≠ 0}.Finite := by
    refine ((finite_setOf_eq_zero hR0).union (ratFuncEquiv R).finite_setOf_eq_infty).subset ?_
    intro x hx
    rw [Set.mem_ofPred_eq, ne_eq, order_eq_zero_iff, not_and_or, not_not, not_not] at hx
    exact hx
  refine (hfin.preimage OnePoint.coe_injective.injOn).subset fun z hz ↦ ?_
  simpa [order_ofPlaneRatFunc] using hz

/-- Every rational meromorphic function $f \in \mathrm{im}(\iota)$ has finitely many poles
$\{z \in \mathbb{C} \mid \mathrm{ord}_z(f) < 0\}$ on $\mathbb{C}$. -/
theorem finite_setOf_order_lt_zero_of_mem_range_ofPlaneRatFunc {f : MeromorphicFunction ℂ}
    (hf : f ∈ Set.range ofPlaneRatFunc) :
    {z : ℂ | order z f < 0}.Finite := by
  rcases hf with ⟨R, rfl⟩
  have hfin : {x : OnePoint ℂ | (ratFuncEquiv R) x = (OnePoint.infty : OnePoint ℂ)}.Finite :=
    (ratFuncEquiv R).finite_setOf_eq_infty
  refine (hfin.preimage OnePoint.coe_injective.injOn).subset fun z hz ↦ ?_
  simpa [order_ofPlaneRatFunc, order_neg_iff] using hz

/-- Periodic rigidity of rational functions: for every nonzero step $c \neq 0$, the image of the
rational function field $\mathbb{C}(X)$ inside $\mathcal{M}(\mathbb{C})$ intersects the periodic
subfield $\mathcal{P}_c$ solely in the constant field $\mathbb{C}$. -/
theorem range_ofPlaneRatFunc_inter_periodicSubfield {c : ℂ} (hc : c ≠ 0) :
    (Set.range ofPlaneRatFunc : Set (MeromorphicFunction ℂ)) ∩
      (periodicSubfield c : Set (MeromorphicFunction ℂ)) =
        Set.range (algebraMap ℂ (MeromorphicFunction ℂ)) := by
  ext f
  simp only [Set.mem_inter_iff, Set.mem_range, SetLike.mem_coe]
  refine ⟨fun ⟨⟨R, hR⟩, hper⟩ ↦ ?_, fun ⟨w, hw⟩ ↦ ?_⟩
  · rcases eq_or_ne f 0 with rfl | hf0
    · exact ⟨0, map_zero _⟩
    · have hord0 : order (0 : ℂ) f = 0 :=
        order_eq_zero_of_finite_setOf_order_ne_zero hc hper
          (finite_setOf_order_ne_zero_of_mem_range_ofPlaneRatFunc ⟨R, hR⟩ hf0) 0
      obtain ⟨w₀, hw₀⟩ := OnePoint.ne_infty_iff_exists.mp (order_eq_zero_iff.mp hord0).2
      set g := f - algebraMap ℂ (MeromorphicFunction ℂ) w₀
      have hg_rat : g ∈ Set.range ofPlaneRatFunc :=
        ⟨R - algebraMap ℂ (RatFunc ℂ) w₀, by rw [map_sub, hR, AlgHom.commutes]⟩
      have hg_per : g ∈ periodicSubfield c :=
        (periodicSubfield c).sub_mem hper (algebraMap_mem_periodicSubfield c w₀)
      have hg0 : g = 0 := by
        by_contra hg_ne
        have hg_ord0 : order (0 : ℂ) g = 0 :=
          order_eq_zero_of_finite_setOf_order_ne_zero hc hg_per
            (finite_setOf_order_ne_zero_of_mem_range_ofPlaneRatFunc hg_rat hg_ne) 0
        have hg_pos : 0 < order (0 : ℂ) g := by
          rw [order_pos_iff]
          simpa [g] using sub_apply_of_eq_coe hw₀.symm (congrFun (coe_algebraMap w₀) 0)
        exact hg_pos.ne' hg_ord0
      exact ⟨w₀, (sub_eq_zero.mp hg0).symm⟩
  · exact ⟨⟨algebraMap ℂ (RatFunc ℂ) w, by rw [← hw, ofPlaneRatFunc.commutes]⟩,
      hw ▸ algebraMap_mem_periodicSubfield c w⟩

/-! ### Meromorphic Casorati criterion and homogeneous linear difference equations -/

/-- Meromorphic Casorati linear independence criterion: a finite tuple
$f_0, \dots, f_{n-1} \in \mathcal{M}(\mathbb{C})$ has nonzero Casorati determinant under $T_c$ if
and only if it is linearly independent over the periodic subfield $\mathcal{P}_c$. -/
theorem casorati_ne_zero_iff_linearIndependent (c : ℂ) {n : ℕ} (f : Fin n → MeromorphicFunction ℂ) :
    (shiftAlgEquiv c : MeromorphicFunction ℂ →+* MeromorphicFunction ℂ).casorati f ≠ 0 ↔
      LinearIndependent (periodicSubfield c) f :=
  (shiftAlgEquiv c :
    MeromorphicFunction ℂ →+* MeromorphicFunction ℂ).casorati_ne_zero_iff_eqLocusField f

/-- Canonical module structure over `periodicSubfield c` on the homogeneous linear difference
solution space `(shiftAlgEquiv c).linearDiffKer a`. -/
instance instModulePeriodicSubfieldLinearDiffKer (c : ℂ) {m : ℕ}
    (a : Fin m → MeromorphicFunction ℂ) :
    Module (periodicSubfield c)
      ((shiftAlgEquiv c : MeromorphicFunction ℂ →+* MeromorphicFunction ℂ).linearDiffKer a) :=
  ((shiftAlgEquiv c : MeromorphicFunction ℂ →+* MeromorphicFunction ℂ).linearDiffKer a).module

/-- The solution space of a monic order-$m$ homogeneous linear difference equation in
$\mathcal{M}(\mathbb{C})$ is finite-dimensional over the periodic subfield $\mathcal{P}_c$. -/
instance instModuleFinitePeriodicSubfieldLinearDiffKer (c : ℂ) {m : ℕ}
    (a : Fin m → MeromorphicFunction ℂ) :
    Module.Finite (periodicSubfield c)
      ((shiftAlgEquiv c : MeromorphicFunction ℂ →+* MeromorphicFunction ℂ).linearDiffKer a) :=
  (shiftAlgEquiv c : MeromorphicFunction ℂ →+* MeromorphicFunction ℂ).instFiniteLinearDiffKer a

/-- The cardinal dimension over $\mathcal{P}_c$ of the solution space of an order-$m$ homogeneous
linear difference equation in $\mathcal{M}(\mathbb{C})$ is at most $m$. -/
theorem rank_linearDiffKer_le (c : ℂ) {m : ℕ} (a : Fin m → MeromorphicFunction ℂ) :
    Module.rank (periodicSubfield c)
      ((shiftAlgEquiv c : MeromorphicFunction ℂ →+* MeromorphicFunction ℂ).linearDiffKer a) ≤ m :=
  (shiftAlgEquiv c : MeromorphicFunction ℂ →+* MeromorphicFunction ℂ).rank_linearDiffKer_le a

/-- Cardinal dimension characterization: the solution space of an order-$m$ homogeneous linear
difference equation in $\mathcal{M}(\mathbb{C})$ has $\mathcal{P}_c$-rank equal to $m$ if and only
if it contains $m$ solutions with nonzero Casorati determinant. -/
theorem rank_linearDiffKer_eq_iff (c : ℂ) {m : ℕ} (a : Fin m → MeromorphicFunction ℂ) :
    Module.rank (periodicSubfield c)
      ((shiftAlgEquiv c : MeromorphicFunction ℂ →+* MeromorphicFunction ℂ).linearDiffKer a) = m ↔
      ∃ y : Fin m → MeromorphicFunction ℂ,
        (∀ j, y j ∈
          (shiftAlgEquiv c : MeromorphicFunction ℂ →+* MeromorphicFunction ℂ).linearDiffKer a) ∧
          (shiftAlgEquiv c : MeromorphicFunction ℂ →+* MeromorphicFunction ℂ).casorati y ≠ 0 :=
  (shiftAlgEquiv c : MeromorphicFunction ℂ →+* MeromorphicFunction ℂ).rank_linearDiffKer_eq_iff a

/-- The `Module.finrank` over $\mathcal{P}_c$ of the solution space of an order-$m$ homogeneous
linear difference equation in $\mathcal{M}(\mathbb{C})$ is at most $m$. -/
theorem finrank_linearDiffKer_le (c : ℂ) {m : ℕ} (a : Fin m → MeromorphicFunction ℂ) :
    Module.finrank (periodicSubfield c)
      ((shiftAlgEquiv c : MeromorphicFunction ℂ →+* MeromorphicFunction ℂ).linearDiffKer a) ≤ m :=
  Module.finrank_le_of_rank_le (rank_linearDiffKer_le c a)

/-- Finite dimension characterization: the solution space of an order-$m$ homogeneous linear
difference equation in $\mathcal{M}(\mathbb{C})$ has $\mathcal{P}_c$-dimension (`Module.finrank`)
equal to $m$ if and only if there exist $m$ solutions in $\mathcal{M}(\mathbb{C})$ with nonzero
Casorati determinant. -/
theorem finrank_linearDiffKer_eq_iff (c : ℂ) {m : ℕ} (a : Fin m → MeromorphicFunction ℂ) :
    Module.finrank (periodicSubfield c)
      ((shiftAlgEquiv c : MeromorphicFunction ℂ →+* MeromorphicFunction ℂ).linearDiffKer a) = m ↔
      ∃ y : Fin m → MeromorphicFunction ℂ,
        (∀ j, y j ∈
          (shiftAlgEquiv c : MeromorphicFunction ℂ →+* MeromorphicFunction ℂ).linearDiffKer a) ∧
          (shiftAlgEquiv c : MeromorphicFunction ℂ →+* MeromorphicFunction ℂ).casorati y ≠ 0 := by
  rw [← rank_linearDiffKer_eq_iff c a, ← Module.finrank_eq_rank, Nat.cast_inj]

/-- Non-vacuity witness: for $c \neq 0$, the pair $(1, z_{\mathcal{M}})$ has nonzero Casorati
determinant equal to $c$. -/
theorem casorati_one_planeCoordinate_ne_zero {c : ℂ} (hc : c ≠ 0) :
    (shiftAlgEquiv c : MeromorphicFunction ℂ →+* MeromorphicFunction ℂ).casorati
      ![1, planeCoordinate] ≠ 0 := by
  rw [(shiftAlgEquiv c : MeromorphicFunction ℂ →+* MeromorphicFunction ℂ).casorati_pair]
  simp only [Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_fin_one,
    RingHom.coe_coe, map_one, one_mul, shiftAlgEquiv_planeCoordinate, add_sub_cancel_left]
  exact (algebraMap ℂ (MeromorphicFunction ℂ)).injective.ne hc

/-- For $c \neq 0$, the pair $(1, z_{\mathcal{M}})$ is linearly independent over $\mathcal{P}_c$. -/
theorem linearIndependent_one_planeCoordinate {c : ℂ} (hc : c ≠ 0) :
    LinearIndependent (periodicSubfield c) ![1, planeCoordinate] :=
  (casorati_ne_zero_iff_linearIndependent c ![1, planeCoordinate]).mp
    (casorati_one_planeCoordinate_ne_zero hc)

/-- For any $f \in \mathcal{P}_c$, the pair $(1, f)$ has zero Casorati determinant under $T_c$. -/
theorem casorati_one_periodic_eq_zero (c : ℂ) {f : MeromorphicFunction ℂ}
    (hf : f ∈ periodicSubfield c) :
    (shiftAlgEquiv c : MeromorphicFunction ℂ →+* MeromorphicFunction ℂ).casorati ![1, f] = 0 := by
  rw [mem_periodicSubfield_iff] at hf
  rw [(shiftAlgEquiv c : MeromorphicFunction ℂ →+* MeromorphicFunction ℂ).casorati_pair]
  simp [hf]

/-- Negative witness: for $c \neq 0$, the pair $(1, e_c)$ of $\mathbb{C}$-linearly independent
functions has zero Casorati determinant under $T_c$ because $e_c \in \mathcal{P}_c$. -/
theorem casorati_one_periodicExp_eq_zero {c : ℂ} (hc : c ≠ 0) :
    (shiftAlgEquiv c : MeromorphicFunction ℂ →+* MeromorphicFunction ℂ).casorati
      ![1, periodicExp c] = 0 :=
  casorati_one_periodic_eq_zero c (periodicExp_mem_periodicSubfield hc)

/-- For $c \neq 0$, the pair $(1, e_c)$ is linearly dependent over $\mathcal{P}_c$. -/
theorem not_linearIndependent_one_periodicExp {c : ℂ} (hc : c ≠ 0) :
    ¬ LinearIndependent (periodicSubfield c) ![1, periodicExp c] := by
  rw [← casorati_ne_zero_iff_linearIndependent, not_not]
  exact casorati_one_periodicExp_eq_zero hc

end TauCeti.RiemannSurface.MeromorphicFunction
