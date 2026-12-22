module

public import PaperLib.AlgebraicGeometry.ProjectiveBundle.NeronSeveri
public import Mathlib.LinearAlgebra.Projectivization.Basic

/-!
# Ruled Surface Intersection Lattices, Integral Parity Classification, and Ruling Fibres

This module develops the intersection lattice theory of rank-two ruled surfaces, its complete
integral parity classification, and set-theoretic projective-line ruling fibres on top of
`PaperLib.AlgebraicGeometry.ProjectiveBundle.NeronSeveri`:

1. **Ruled surface intersection lattice $I_e$ (`def:neron-severi-lattice`,
   `thm:neron-severi-lattice-parity`)**: on $R \times R$ over any commutative ring $R$, we define
   the minimal section class $C_0 = (1, 0)$, the fibre class $F = (0, 1)$, the positive section
   class $C_{+, e} = (1, e)$, and the bundled $R$-bilinear ruled intersection form
   `AlgebraicGeometry.ProjectiveBundle.ruledIntersectBilinForm`
   ($I_e(p, q) = -e p_1 q_1 + p_1 q_2 + p_2 q_1$), prove unconditional nondegeneracy and trivial
   left radical over every commutative ring $R$, identify $I_e$ isometrically with its descended
   self-numerical form on `TauCeti.LeftNumericalQuotient`, and construct the explicit shift
   automorphism `AlgebraicGeometry.ProjectiveBundle.ruledShiftLinearEquiv` and isometry
   `AlgebraicGeometry.ProjectiveBundle.ruledShiftIsometryEquiv` whenever $m - n = 2c$.
2. **Complete integral parity classification (`thm:neron-severi-lattice-parity`)**: over
   $\mathbb{Z}$, we construct the Hirzebruch isometry
   `AlgebraicGeometry.ProjectiveBundle.hirzebruchZeroTwoIsometryEquiv`
   ($I_0 \simeq_{\mathbb{Z}} I_2$), prove the complete equivalence criterion
   `AlgebraicGeometry.ProjectiveBundle.ruledIntersectBilinForm_equivalent_iff_even` and
   `AlgebraicGeometry.ProjectiveBundle.ruledIntersectBilinForm_equivalent_iff_two_dvd`
   ($I_n \simeq_{\mathbb{Z}} I_m \iff 2 \mid (n - m)$), and deduce
   $I_0 \not\simeq_{\mathbb{Z}} I_1$.
3. **Projective-line ruling fibres and section–fibre witnesses (`def:neron-severi-lattice`,
   `thm:neron-severi-lattice-parity`, `rem:neron-severi-lattice-witnesses`)**: over any field $k$,
   we formalize vertical ruling fibres and horizontal sections on
   $\mathbb{P}^1(k) \times \mathbb{P}^1(k)$ with fibre bijections, pairwise disjointness, and
   singleton section–fibre intersections, together with positive and negative witnesses for
   `AlgebraicGeometry.ProjectiveBundle.IsHyperbolicSectionFibrePair` on
   $\mathbb{Z} \times \mathbb{Z}$.

## Main declarations

- `AlgebraicGeometry.ProjectiveBundle.ruledSectionClass`,
  `AlgebraicGeometry.ProjectiveBundle.ruledFibreClass`,
  `AlgebraicGeometry.ProjectiveBundle.ruledPosSectionClass`,
  `AlgebraicGeometry.ProjectiveBundle.ruledIntersectBilinForm`,
  `AlgebraicGeometry.ProjectiveBundle.ruledLeftNumericalIsometryEquiv`,
  `AlgebraicGeometry.ProjectiveBundle.ruledShiftLinearEquiv`,
  `AlgebraicGeometry.ProjectiveBundle.ruledShiftIsometryEquiv`: ruled surface intersection lattice
  $I_e$, numerical quotient identification, and shift isometries over commutative rings.
- `AlgebraicGeometry.ProjectiveBundle.hirzebruchZeroTwoIsometryEquiv`,
  `AlgebraicGeometry.ProjectiveBundle.ruledIntersectBilinForm_equivalent_iff_even`,
  `AlgebraicGeometry.ProjectiveBundle.ruledIntersectBilinForm_equivalent_iff_two_dvd`: Hirzebruch
  $\mathbb{F}_0 / \mathbb{F}_2$ lattice isometry and complete integral parity classification.
- `AlgebraicGeometry.ProjectiveBundle.productRulingFibre`,
  `AlgebraicGeometry.ProjectiveBundle.productRulingFibreEquiv`,
  `AlgebraicGeometry.ProjectiveBundle.productHorizontalSection`: projective-line ruling fibres,
  fibre disjointness, and singleton section–fibre intersections on
  $\mathbb{P}^1(k) \times \mathbb{P}^1(k)$.
-/

@[expose] public section

namespace AlgebraicGeometry.ProjectiveBundle

section RuledIntersectionLattice

variable {R : Type*} [CommRing R]

/-- Minimal section generator $C_0 = (1, 0)$ in the rank-two ruled numerical module $R \times R$. -/
def ruledSectionClass : R × R := (1, 0)

/-- Definitional unfolding of `ruledSectionClass` as `(1, 0)`. -/
theorem ruledSectionClass_def : (ruledSectionClass : R × R) = (1, 0) := rfl

/-- First coordinate of `ruledSectionClass` is `1`. -/
@[simp, grind =] theorem ruledSectionClass_fst : (ruledSectionClass : R × R).1 = 1 := rfl

/-- Second coordinate of `ruledSectionClass` is `0`. -/
@[simp, grind =] theorem ruledSectionClass_snd : (ruledSectionClass : R × R).2 = 0 := rfl

/-- Ruling fibre generator $F = (0, 1)$ in the rank-two ruled numerical module $R \times R$. -/
def ruledFibreClass : R × R := (0, 1)

/-- Definitional unfolding of `ruledFibreClass` as `(0, 1)`. -/
theorem ruledFibreClass_def : (ruledFibreClass : R × R) = (0, 1) := rfl

/-- First coordinate of `ruledFibreClass` is `0`. -/
@[simp, grind =] theorem ruledFibreClass_fst : (ruledFibreClass : R × R).1 = 0 := rfl

/-- Second coordinate of `ruledFibreClass` is `1`. -/
@[simp, grind =] theorem ruledFibreClass_snd : (ruledFibreClass : R × R).2 = 1 := rfl

/-- Positive section class $C_+ = C_0 + e F = (1, e)$ of self-intersection $e$ in $R \times R$. -/
def ruledPosSectionClass (e : R) : R × R := (1, e)

/-- Definitional unfolding of `ruledPosSectionClass e` as `(1, e)`. -/
theorem ruledPosSectionClass_def (e : R) : ruledPosSectionClass e = (1, e) := rfl

/-- First coordinate of `ruledPosSectionClass e` is `1`. -/
@[simp, grind =] theorem ruledPosSectionClass_fst (e : R) : (ruledPosSectionClass e).1 = 1 := rfl

/-- Second coordinate of `ruledPosSectionClass e` is `e`. -/
@[simp, grind =] theorem ruledPosSectionClass_snd (e : R) : (ruledPosSectionClass e).2 = e := rfl

/-- Decomposition $C_+ = C_0 + e F$ in $R \times R$. -/
theorem ruledPosSectionClass_eq_add_smul (e : R) :
    ruledPosSectionClass e = ruledSectionClass + e • ruledFibreClass := by ext <;> simp

/-- Identity $C_0 = C_+ - e F$ bridging minimal and positive section classes in $R \times R$. -/
theorem ruledSectionClass_eq_ruledPosSectionClass_sub_smul (e : R) :
    (ruledSectionClass : R × R) = ruledPosSectionClass e - e • ruledFibreClass := by
  rw [ruledPosSectionClass_eq_add_smul, add_sub_cancel_right]

/-- Basis expansion $p = p_1 C_0 + p_2 F$ of every class $p \in R \times R$. -/
theorem ruledClass_eq_smul_add_smul (p : R × R) :
    p = p.1 • ruledSectionClass + p.2 • ruledFibreClass := by ext <;> simp

/-- Bundled $R$-bilinear ruled surface intersection form
$I_e((a_1, b_1), (a_2, b_2)) = -e a_1 a_2 + a_1 b_2 + b_1 a_2$ on $R \times R$. -/
def ruledIntersectBilinForm (e : R) : LinearMap.BilinForm R (R × R) :=
  LinearMap.mk₂ R (fun p q ↦ -e * p.1 * q.1 + p.1 * q.2 + p.2 * q.1)
    (fun p₁ p₂ q ↦ by simp only [Prod.fst_add, Prod.snd_add]; ring)
    (fun r p q ↦ by simp only [Prod.smul_fst, Prod.smul_snd, smul_eq_mul]; ring)
    (fun p q₁ q₂ ↦ by simp only [Prod.fst_add, Prod.snd_add]; ring)
    (fun r p q ↦ by simp only [Prod.smul_fst, Prod.smul_snd, smul_eq_mul]; ring)

/-- Definitional unfolding of `ruledIntersectBilinForm e` via `LinearMap.mk₂`. -/
theorem ruledIntersectBilinForm_def (e : R) :
    ruledIntersectBilinForm e =
      LinearMap.mk₂ R (fun p q ↦ -e * p.1 * q.1 + p.1 * q.2 + p.2 * q.1)
        (fun p₁ p₂ q ↦ by simp only [Prod.fst_add, Prod.snd_add]; ring)
        (fun r p q ↦ by simp only [Prod.smul_fst, Prod.smul_snd, smul_eq_mul]; ring)
        (fun p q₁ q₂ ↦ by simp only [Prod.fst_add, Prod.snd_add]; ring)
        (fun r p q ↦ by simp only [Prod.smul_fst, Prod.smul_snd, smul_eq_mul]; ring) := rfl

/-- Pointwise evaluation of `AlgebraicGeometry.ProjectiveBundle.ruledIntersectBilinForm`. -/
@[simp, grind =] theorem ruledIntersectBilinForm_apply (e : R) (p q : R × R) :
    ruledIntersectBilinForm e p q = -e * p.1 * q.1 + p.1 * q.2 + p.2 * q.1 := rfl

/-- Symmetry of the ruled intersection bilinear form $I_e$ over any commutative ring $R$. -/
theorem isSymm_ruledIntersectBilinForm (e : R) : (ruledIntersectBilinForm e).IsSymm :=
  ⟨fun p q ↦ by simp only [ruledIntersectBilinForm_apply]; ring⟩

/-- On $R \times R$, $(C_0, F)$ is a relative hyperplane–fibre pair of degree $-e$ for $I_e$. -/
theorem isHyperbolicSectionFibrePair_ruledSectionClass (e : R) :
    IsHyperbolicSectionFibrePair (ruledIntersectBilinForm e) (-e)
      ruledSectionClass ruledFibreClass := by
  simp

/-- On $R \times R$, $(C_0 + e F, F)$ is a relative hyperplane–fibre pair of degree $e$ for $I_e$.
-/
theorem isHyperbolicSectionFibrePair_ruledPosSectionClass (e : R) :
    IsHyperbolicSectionFibrePair (ruledIntersectBilinForm e) e
      (ruledPosSectionClass e) ruledFibreClass := by
  simp

/-- Over every commutative ring $R$, the ruled intersection form $I_e$ on $R \times R$ is
unconditionally nondegenerate because $(C_0, F)$ has Gram determinant $-1 \in R^\times$. -/
theorem nondegenerate_ruledIntersectBilinForm (e : R) :
    (ruledIntersectBilinForm e).Nondegenerate := by
  let b : Module.Basis (Fin 2) R (R × R) :=
    Module.Basis.ofEquivFun (LinearEquiv.finTwoArrow R R).symm
  have hmat : LinearMap.BilinForm.toMatrix b (ruledIntersectBilinForm e) =
      LinearMap.BilinForm.toMatrixAux ![ruledSectionClass, ruledFibreClass]
        (ruledIntersectBilinForm e) := by
    ext i j; fin_cases i <;> fin_cases j <;> simp [b, Module.Basis.coe_ofEquivFun]
  refine nondegenerate_of_isUnit_det_toMatrix b (hmat ▸ ?_)
  exact (isHyperbolicSectionFibrePair_ruledSectionClass e).isUnit_gram_det
    (isSymm_ruledIntersectBilinForm e)

/-- Over every commutative ring $R$, the left radical of `ruledIntersectBilinForm e` is trivial. -/
@[simp] theorem leftRadical_ruledIntersectBilinForm (e : R) :
    TauCeti.leftRadical (ruledIntersectBilinForm e) = ⊥ :=
  (TauCeti.separatingLeft_iff_leftRadical_eq_bot (ruledIntersectBilinForm e)).mp
    (nondegenerate_ruledIntersectBilinForm e).1

/-- Canonical $R$-bilinear isometry identifying the descended self-pairing form on
`TauCeti.LeftNumericalQuotient (ruledIntersectBilinForm e)` with `ruledIntersectBilinForm e`. -/
noncomputable def ruledLeftNumericalIsometryEquiv (e : R) :
    (descendLeftNumericalBilin (ruledIntersectBilinForm e) (ruledIntersectBilinForm e)
      (isNumericallyInvariantBilin_self (isSymm_ruledIntersectBilinForm e))).IsometryEquiv
      (ruledIntersectBilinForm e) :=
  descendLeftNumericalSelfIsometryEquiv (isSymm_ruledIntersectBilinForm e)
    (nondegenerate_ruledIntersectBilinForm e)

/-- Definitional unfolding of `ruledLeftNumericalIsometryEquiv e` via
`descendLeftNumericalSelfIsometryEquiv`. -/
theorem ruledLeftNumericalIsometryEquiv_def (e : R) :
    ruledLeftNumericalIsometryEquiv e =
      descendLeftNumericalSelfIsometryEquiv (isSymm_ruledIntersectBilinForm e)
        (nondegenerate_ruledIntersectBilinForm e) := rfl

/-- The inverse of `ruledLeftNumericalIsometryEquiv e` is the numerical quotient map
`TauCeti.leftNumericalQuotientMk (ruledIntersectBilinForm e)`. -/
@[simp, grind =] theorem ruledLeftNumericalIsometryEquiv_symm_apply (e : R) (p : R × R) :
    (ruledLeftNumericalIsometryEquiv e).symm p =
      TauCeti.leftNumericalQuotientMk (ruledIntersectBilinForm e) p := rfl

/-- Evaluating `ruledLeftNumericalIsometryEquiv e` on the quotient class of `p` recovers `p`.
-/
@[simp, grind =] theorem ruledLeftNumericalIsometryEquiv_mk (e : R) (p : R × R) :
    ruledLeftNumericalIsometryEquiv e
      (TauCeti.leftNumericalQuotientMk (ruledIntersectBilinForm e) p) = p :=
  (ruledLeftNumericalIsometryEquiv e).apply_symm_apply p

/-- Explicit $R$-linear fibre-shift equivalence $(a, b) \mapsto (a, b + c a)$ on $R \times R$ with
inverse $(a, b) \mapsto (a, b - c a)$. -/
def ruledShiftLinearEquiv (c : R) : (R × R) ≃ₗ[R] (R × R) where
  toFun p := (p.1, p.2 + c * p.1)
  invFun p := (p.1, p.2 - c * p.1)
  map_add' p q := Prod.ext rfl (by simp only [Prod.fst_add, Prod.snd_add]; ring)
  map_smul' r p := Prod.ext rfl (by
    simp only [Prod.smul_fst, Prod.smul_snd, smul_eq_mul, RingHom.id_apply]; ring)
  left_inv p := Prod.ext rfl (add_sub_cancel_right p.2 (c * p.1))
  right_inv p := Prod.ext rfl (sub_add_cancel p.2 (c * p.1))

/-- Definitional unfolding of `ruledShiftLinearEquiv c` as an explicit `LinearEquiv`. -/
theorem ruledShiftLinearEquiv_def (c : R) :
    ruledShiftLinearEquiv c =
      { toFun := fun p ↦ (p.1, p.2 + c * p.1)
        invFun := fun p ↦ (p.1, p.2 - c * p.1)
        map_add' := fun p q ↦ Prod.ext rfl (by simp only [Prod.fst_add, Prod.snd_add]; ring)
        map_smul' := fun r p ↦ Prod.ext rfl (by
          simp only [Prod.smul_fst, Prod.smul_snd, smul_eq_mul, RingHom.id_apply]; ring)
        left_inv := fun p ↦ Prod.ext rfl (add_sub_cancel_right p.2 (c * p.1))
        right_inv := fun p ↦ Prod.ext rfl (sub_add_cancel p.2 (c * p.1)) } := rfl

/-- Forward formula for `ruledShiftLinearEquiv c`: `(a, b) ↦ (a, b + c * a)`. -/
@[simp, grind =] theorem ruledShiftLinearEquiv_apply (c : R) (p : R × R) :
    ruledShiftLinearEquiv c p = (p.1, p.2 + c * p.1) := rfl

/-- Inverse formula for `ruledShiftLinearEquiv c`: `(a, b) ↦ (a, b - c * a)`. -/
@[simp, grind =] theorem ruledShiftLinearEquiv_symm_apply (c : R) (p : R × R) :
    (ruledShiftLinearEquiv c).symm p = (p.1, p.2 - c * p.1) := rfl

/-- Zero shift `ruledShiftLinearEquiv 0` is the identity equivalence `LinearEquiv.refl`. -/
@[simp] theorem ruledShiftLinearEquiv_zero :
    ruledShiftLinearEquiv (0 : R) = LinearEquiv.refl R (R × R) := by
  ext p : 1; exact Prod.ext rfl (by simp)

/-- Composing `AlgebraicGeometry.ProjectiveBundle.ruledShiftLinearEquiv` adds the shift scalars. -/
theorem ruledShiftLinearEquiv_trans (c₁ c₂ : R) :
    (ruledShiftLinearEquiv c₁).trans (ruledShiftLinearEquiv c₂) =
      ruledShiftLinearEquiv (c₁ + c₂) := by
  ext p : 1; refine Prod.ext rfl ?_
  simp only [LinearEquiv.trans_apply, ruledShiftLinearEquiv_apply]; ring

/-- Explicit $R$-bilinear isometry $I_n \simeq_R I_m$ whenever $m - n = 2c$ in $R$, upgrading
`AlgebraicGeometry.ProjectiveBundle.ruledShiftLinearEquiv`. -/
def ruledShiftIsometryEquiv {n m c : R} (hc : m - n = 2 * c) :
    (ruledIntersectBilinForm n).IsometryEquiv (ruledIntersectBilinForm m) :=
  { ruledShiftLinearEquiv c with
    map_app' := fun p q ↦ by
      have hm : m = n + 2 * c := eq_add_of_sub_eq' hc
      simp only [LinearEquiv.toFun_eq_coe, ruledShiftLinearEquiv_apply,
        ruledIntersectBilinForm_apply, hm]; ring }

/-- Underlying linear equivalence of `ruledShiftIsometryEquiv hc` is `ruledShiftLinearEquiv c`. -/
theorem ruledShiftIsometryEquiv_def {n m c : R} (hc : m - n = 2 * c) :
    (ruledShiftIsometryEquiv hc).toLinearEquiv = ruledShiftLinearEquiv c := rfl

/-- Forward formula for `ruledShiftIsometryEquiv hc`: `(a, b) ↦ (a, b + c * a)`. -/
@[simp, grind =] theorem ruledShiftIsometryEquiv_apply {n m c : R} (hc : m - n = 2 * c)
    (p : R × R) : ruledShiftIsometryEquiv hc p = (p.1, p.2 + c * p.1) := rfl

/-- Inverse formula for `ruledShiftIsometryEquiv hc`: `(a, b) ↦ (a, b - c * a)`. -/
@[simp, grind =] theorem ruledShiftIsometryEquiv_symm_apply {n m c : R} (hc : m - n = 2 * c)
    (p : R × R) : (ruledShiftIsometryEquiv hc).symm p = (p.1, p.2 - c * p.1) := rfl

/-- Over any commutative ring $R$, every self-intersection $I_e(p, p)$ is even in $R$ if and only
if $e$ is even in $R$. -/
theorem forall_even_ruledIntersectBilinForm_self_iff_even (e : R) :
    (∀ p : R × R, Even (ruledIntersectBilinForm e p p)) ↔ Even e := by
  refine ⟨fun h ↦ by simpa using h ruledSectionClass, fun ⟨k, hk⟩ p ↦ ?_⟩
  refine ⟨-k * p.1 * p.1 + p.1 * p.2, ?_⟩
  simp only [ruledIntersectBilinForm_apply, hk]; ring

/-- Over any commutative ring $R$, isometric equivalence between $I_n$ and $I_m$ implies that $n$ is
even in $R$ if and only if $m$ is even in $R$. -/
theorem even_iff_even_of_ruledIntersectBilinForm_equivalent {n m : R}
    (h : (ruledIntersectBilinForm n).Equivalent (ruledIntersectBilinForm m)) :
    Even n ↔ Even m := by
  rcases h with ⟨f⟩
  rw [← forall_even_ruledIntersectBilinForm_self_iff_even n,
    ← forall_even_ruledIntersectBilinForm_self_iff_even m]
  exact ⟨fun hn q ↦ f.symm.map_app q q ▸ hn (f.symm q),
    fun hm p ↦ f.map_app p p ▸ hm (f p)⟩

end RuledIntersectionLattice

section IntegralParityClassification

/-- Explicit $\mathbb{Z}$-bilinear isometry $I_0 \simeq_{\mathbb{Z}} I_2$ between the integral
intersection lattices of the Hirzebruch surfaces $\mathbb{F}_0$ and $\mathbb{F}_2$. -/
def hirzebruchZeroTwoIsometryEquiv :
    (ruledIntersectBilinForm (0 : ℤ)).IsometryEquiv (ruledIntersectBilinForm (2 : ℤ)) :=
  ruledShiftIsometryEquiv (c := 1) (by ring)

/-- Definitional unfolding of `hirzebruchZeroTwoIsometryEquiv` as a unit-shift isometry. -/
theorem hirzebruchZeroTwoIsometryEquiv_def :
    hirzebruchZeroTwoIsometryEquiv = ruledShiftIsometryEquiv (c := 1) (by ring) := rfl

/-- Forward formula for `hirzebruchZeroTwoIsometryEquiv`: `(a, b) ↦ (a, b + a)`. -/
@[simp, grind =] theorem hirzebruchZeroTwoIsometryEquiv_apply (p : ℤ × ℤ) :
    hirzebruchZeroTwoIsometryEquiv p = (p.1, p.2 + p.1) := by
  simp [hirzebruchZeroTwoIsometryEquiv_def]

/-- Inverse formula for `hirzebruchZeroTwoIsometryEquiv`: `(a, b) ↦ (a, b - a)`. -/
@[simp, grind =] theorem hirzebruchZeroTwoIsometryEquiv_symm_apply (p : ℤ × ℤ) :
    hirzebruchZeroTwoIsometryEquiv.symm p = (p.1, p.2 - p.1) := by
  simp [hirzebruchZeroTwoIsometryEquiv_def]

/-- **Complete integral parity classification of ruled surface intersection lattices**: two integral
ruled intersection forms $I_n$ and $I_m$ ($n, m \in \mathbb{Z}$) are isometric if and only if
$n - m$ is even. -/
theorem ruledIntersectBilinForm_equivalent_iff_even (n m : ℤ) :
    (ruledIntersectBilinForm n).Equivalent (ruledIntersectBilinForm m) ↔ Even (n - m) := by
  refine ⟨fun h ↦ Int.even_sub.mpr (even_iff_even_of_ruledIntersectBilinForm_equivalent h),
    fun ⟨k, hk⟩ ↦ ⟨ruledShiftIsometryEquiv (c := -k) ?_⟩⟩
  calc
    m - n = -(n - m) := by ring
    _ = -(k + k) := by rw [hk]
    _ = 2 * (-k) := by ring

/-- Divisibility-by-$2$ form of the integral parity classification: two integral ruled intersection
forms $I_n$ and $I_m$ ($n, m \in \mathbb{Z}$) are isometric if and only if $2 \mid (n - m)$. -/
theorem ruledIntersectBilinForm_equivalent_iff_two_dvd (n m : ℤ) :
    (ruledIntersectBilinForm n).Equivalent (ruledIntersectBilinForm m) ↔ 2 ∣ (n - m) :=
  (ruledIntersectBilinForm_equivalent_iff_even n m).trans even_iff_two_dvd

/-- The integral intersection lattices $I_0$ and $I_2$ of $\mathbb{F}_0$ and $\mathbb{F}_2$ are
isometric. -/
theorem ruledIntersectBilinForm_zero_equivalent_two :
    (ruledIntersectBilinForm (0 : ℤ)).Equivalent (ruledIntersectBilinForm (2 : ℤ)) :=
  ⟨hirzebruchZeroTwoIsometryEquiv⟩

/-- The integral intersection lattices $I_0$ and $I_1$ of $\mathbb{F}_0$ and $\mathbb{F}_1$ are not
isometric. -/
theorem not_ruledIntersectBilinForm_zero_equivalent_one :
    ¬ (ruledIntersectBilinForm (0 : ℤ)).Equivalent (ruledIntersectBilinForm (1 : ℤ)) := by
  rw [ruledIntersectBilinForm_equivalent_iff_even]; decide

end IntegralParityClassification

section ProductRulingFibres

/-- Set-theoretic vertical ruling fibre $\pi_1^{-1}(\{q\}) = \{p \mid p_1 = q\}$ over
$q \in \mathbb{P}^1(k)$ inside $\mathbb{P}^1(k) \times \mathbb{P}^1(k)$. -/
def productRulingFibre (k : Type*) [Field k] (q : Projectivization k (k × k)) :
    Set (Projectivization k (k × k) × Projectivization k (k × k)) :=
  Prod.fst ⁻¹' {q}

/-- Definitional unfolding of `productRulingFibre k q` as `Prod.fst ⁻¹' {q}`. -/
theorem productRulingFibre_def (k : Type*) [Field k] (q : Projectivization k (k × k)) :
    productRulingFibre k q = Prod.fst ⁻¹' {q} := rfl

/-- Membership in `productRulingFibre k q` means the first coordinate equals `q`. -/
@[simp, grind =] theorem mem_productRulingFibre_iff {k : Type*} [Field k]
    {q : Projectivization k (k × k)}
    {p : Projectivization k (k × k) × Projectivization k (k × k)} :
    p ∈ productRulingFibre k q ↔ p.1 = q := Iff.rfl

/-- Canonical bijection between the vertical ruling fibre `productRulingFibre k q` and the
projective line `Projectivization k (k × k)`, projecting to the second factor with inverse
$r \mapsto (q, r)$. -/
def productRulingFibreEquiv (k : Type*) [Field k] (q : Projectivization k (k × k)) :
    productRulingFibre k q ≃ Projectivization k (k × k) where
  toFun x := x.val.2
  invFun r := ⟨(q, r), rfl⟩
  left_inv := fun ⟨⟨_, _⟩, hq⟩ ↦ Subtype.ext (Prod.ext hq.symm rfl)
  right_inv _ := rfl

/-- Definitional unfolding of `productRulingFibreEquiv k q` as an explicit equivalence. -/
theorem productRulingFibreEquiv_def (k : Type*) [Field k] (q : Projectivization k (k × k)) :
    productRulingFibreEquiv k q =
      { toFun := fun x ↦ x.val.2
        invFun := fun r ↦ ⟨(q, r), rfl⟩
        left_inv := fun ⟨⟨_, _⟩, hq⟩ ↦ Subtype.ext (Prod.ext hq.symm rfl)
        right_inv := fun _ ↦ rfl } := rfl

/-- Forward formula for `productRulingFibreEquiv k q`, projecting to the second coordinate. -/
@[simp, grind =] theorem productRulingFibreEquiv_apply (k : Type*) [Field k]
    (q : Projectivization k (k × k)) (x : productRulingFibre k q) :
    productRulingFibreEquiv k q x = x.val.2 := rfl

/-- Inverse formula for `productRulingFibreEquiv k q`, sending `r` to `⟨(q, r), rfl⟩`. -/
@[simp, grind =] theorem productRulingFibreEquiv_symm_apply (k : Type*) [Field k]
    (q r : Projectivization k (k × k)) :
    (productRulingFibreEquiv k q).symm r = ⟨(q, r), rfl⟩ := rfl

/-- Underlying pair of `(productRulingFibreEquiv k q).symm r` is `(q, r)`. -/
@[simp, grind =] theorem productRulingFibreEquiv_symm_apply_coe (k : Type*) [Field k]
    (q r : Projectivization k (k × k)) :
    ((productRulingFibreEquiv k q).symm r :
      Projectivization k (k × k) × Projectivization k (k × k)) = (q, r) := rfl

/-- Vertical ruling fibres over distinct base points $q_1 \ne q_2$ in $\mathbb{P}^1(k)$ are
disjoint. -/
theorem disjoint_productRulingFibre {k : Type*} [Field k] {q₁ q₂ : Projectivization k (k × k)}
    (hne : q₁ ≠ q₂) :
    Disjoint (productRulingFibre k q₁) (productRulingFibre k q₂) :=
  Set.disjoint_left.mpr fun _ h₁ h₂ ↦ hne (h₁.symm.trans h₂)

/-- Set-theoretic horizontal section $\{(q', q_0) \mid q' \in \mathbb{P}^1(k)\}$ at height
$q_0 \in \mathbb{P}^1(k)$ inside $\mathbb{P}^1(k) \times \mathbb{P}^1(k)$. -/
def productHorizontalSection (k : Type*) [Field k] (q₀ : Projectivization k (k × k)) :
    Set (Projectivization k (k × k) × Projectivization k (k × k)) :=
  {(q', q₀) | q' : Projectivization k (k × k)}

/-- Definitional unfolding of `productHorizontalSection k q₀` as the constant-$q_0$ slice. -/
theorem productHorizontalSection_def (k : Type*) [Field k] (q₀ : Projectivization k (k × k)) :
    productHorizontalSection k q₀ = {(q', q₀) | q' : Projectivization k (k × k)} := rfl

/-- Membership in `productHorizontalSection k q₀` means the second coordinate equals `q₀`. -/
@[simp, grind =] theorem mem_productHorizontalSection_iff {k : Type*} [Field k]
    {q₀ : Projectivization k (k × k)}
    {p : Projectivization k (k × k) × Projectivization k (k × k)} :
    p ∈ productHorizontalSection k q₀ ↔ p.2 = q₀ :=
  ⟨fun ⟨_, h⟩ ↦ congrArg Prod.snd h.symm, fun h ↦ ⟨p.1, Prod.ext rfl h.symm⟩⟩

/-- Every horizontal section `productHorizontalSection k q₀` meets every vertical ruling fibre
`productRulingFibre k q` in the unique singleton `{(q, q₀)}`. -/
@[simp, grind =] theorem productHorizontalSection_inter_productRulingFibre (k : Type*) [Field k]
    (q₀ q : Projectivization k (k × k)) :
    productHorizontalSection k q₀ ∩ productRulingFibre k q = {(q, q₀)} := by
  ext ⟨p₁, p₂⟩
  simp only [Set.mem_inter_iff, mem_productHorizontalSection_iff, mem_productRulingFibre_iff,
    Set.mem_singleton_iff, Prod.mk.injEq, and_comm]

/-- Unique intersection point characterization for horizontal sections and vertical ruling fibres on
$\mathbb{P}^1(k) \times \mathbb{P}^1(k)$. -/
theorem existsUnique_mem_productHorizontalSection_and_productRulingFibre (k : Type*) [Field k]
    (q₀ q : Projectivization k (k × k)) :
    ∃! p : Projectivization k (k × k) × Projectivization k (k × k),
      p ∈ productHorizontalSection k q₀ ∧ p ∈ productRulingFibre k q := by
  refine ⟨(q, q₀), ⟨⟨q, rfl⟩, rfl⟩, ?_⟩
  rintro ⟨p₁, p₂⟩ ⟨hp₂, hp₁⟩
  rw [mem_productHorizontalSection_iff] at hp₂
  exact Prod.ext hp₁ hp₂

/-- Over every field $k$, the projective line `Projectivization k (k × k)` has at least two
distinct points ($[1 : 0] \ne [0 : 1]$). -/
theorem nontrivial_projectivization_prod (k : Type*) [Field k] :
    Nontrivial (Projectivization k (k × k)) := by
  have hv₁ : ((1 : k), (0 : k)) ≠ 0 := fun h ↦ one_ne_zero (congrArg Prod.fst h)
  have hv₂ : ((0 : k), (1 : k)) ≠ 0 := fun h ↦ one_ne_zero (congrArg Prod.snd h)
  refine ⟨⟨Projectivization.mk k (1, 0) hv₁, Projectivization.mk k (0, 1) hv₂, fun heq ↦ ?_⟩⟩
  rcases (Projectivization.mk_eq_mk_iff' k (1, 0) (0, 1) hv₁ hv₂).mp heq with ⟨a, ha⟩
  have h01 : (0 : k) = 1 := by simpa using congrArg Prod.fst ha
  exact zero_ne_one h01

end ProductRulingFibres

section RuledWitnesses

/-- Negative non-tautology witness for
`AlgebraicGeometry.ProjectiveBundle.IsHyperbolicSectionFibrePair` on $\mathbb{Z} \times \mathbb{Z}$:
$(F, F)$ is not a relative hyperplane–fibre pair of degree $-e$ for $I_e$. -/
theorem not_isHyperbolicSectionFibrePair_ruledFibreClass (e : ℤ) :
    ¬ IsHyperbolicSectionFibrePair (ruledIntersectBilinForm e) (-e)
      ruledFibreClass ruledFibreClass := by
  simp

/-- Existential positive witness for
`AlgebraicGeometry.ProjectiveBundle.IsHyperbolicSectionFibrePair` on $\mathbb{Z} \times \mathbb{Z}$.
-/
theorem exists_isHyperbolicSectionFibrePair_intProd (e : ℤ) :
    ∃ ξ F : ℤ × ℤ, IsHyperbolicSectionFibrePair (ruledIntersectBilinForm e) (-e) ξ F :=
  ⟨ruledSectionClass, ruledFibreClass, isHyperbolicSectionFibrePair_ruledSectionClass e⟩

/-- Existential negative witness for
`AlgebraicGeometry.ProjectiveBundle.IsHyperbolicSectionFibrePair` on $\mathbb{Z} \times \mathbb{Z}$.
-/
theorem exists_not_isHyperbolicSectionFibrePair_intProd (e : ℤ) :
    ∃ ξ F : ℤ × ℤ, ¬ IsHyperbolicSectionFibrePair (ruledIntersectBilinForm e) (-e) ξ F :=
  ⟨ruledFibreClass, ruledFibreClass, not_isHyperbolicSectionFibrePair_ruledFibreClass e⟩

end RuledWitnesses

end AlgebraicGeometry.ProjectiveBundle
