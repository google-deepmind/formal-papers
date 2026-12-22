module

public import PaperLib.Algebra.QuantizationMomentumMap.PoissonAlgebra
public import TauCeti.RingTheory.Derivation.Localization

import PaperLib.RingTheory.Derivation.Ideal
import PaperLib.RingTheory.Poisson.Basic.Cohomology
import PaperLib.RingTheory.Poisson.Basic.Subalgebra

/-!
# Localization of Poisson Algebras and Zariski-Local Criteria

Building on `PaperLib.Algebra.QuantizationMomentumMap.PoissonAlgebra` and
`TauCeti.RingTheory.Derivation.Localization`, this module develops the localization theory of
commutative `R`-algebras `(P, B)` equipped with an algebraic Poisson bracket `B : P →ₗ[R] P →ₗ[R] P`
over an arbitrary commutative ring `R`: unique quotient-rule localization
`LinearMap.IsPoissonBracket.localization` on any localization `T` of `P` at `S : Submonoid P`,
explicit fraction formulas on `IsLocalization.mk'` and unit inverses, the universal Poisson
localization property along `IsLocalization.liftAlgHom`, extension and contraction of Poisson
ideals, the order isomorphism `LinearMap.IsPoissonBracket.localizationPrimePoissonOrderIso` on prime
Poisson ideals, Zariski local-global criteria at maximal and prime ideals, and `[Nontrivial R]`
Heisenberg `Localization.Away` witnesses.

## Main declarations

- `LinearMap.IsPoissonBracket.localizationBaseDerivation`,
  `LinearMap.IsPoissonBracket.localization`, `LinearMap.IsPoissonBracket.localization_algebraMap`,
  `LinearMap.IsPoissonBracket.localization_mk'`, `LinearMap.IsPoissonBracket.localization_mul_inv`,
  `LinearMap.IsPoissonBracket.isPoissonBracket_localization`,
  `LinearMap.IsPoissonBracket.isPoissonAlgHom_toAlgHom`,
  `LinearMap.IsPoissonBracket.eq_localization_of_isPoissonAlgHom`,
  `LinearMap.IsPoissonBracket.existsUnique_localization_isPoissonBracket`.
- `LinearMap.IsPoissonBracket.isPoissonAlgHom_localization_iff_comp_toAlgHom`,
  `LinearMap.IsPoissonBracket.isPoissonAlgHom_liftAlgHom_iff`,
  `LinearMap.IsPoissonBracket.existsUnique_algHom_localization_of_isPoissonAlgHom`.
- `LinearMap.IsPoissonIdeal.map_localization`,
  `LinearMap.IsPoissonBracket.isPoissonIdeal_comap_localization`,
  `LinearMap.IsPoissonBracket.localizationPrimePoissonOrderIso`,
  `LinearMap.IsPoissonBracket.isPoissonIdeal_iff_forall_isMaximal_localization`,
  `LinearMap.IsPoissonBracket.isPoissonIdeal_iff_forall_isPrime_localization`.
- `LinearMap.localization_away_heisenberg_invSelf_ιY`,
  `LinearMap.localization_away_heisenberg_invSelf_ιY_ne_zero`,
  `LinearMap.isPoissonIdeal_span_heisenbergZ_away_and_ne_bot_ne_top`,
  `LinearMap.not_isPoissonIdeal_span_heisenbergY_away`,
  `LinearMap.exists_isPoissonAlgHom_and_not_isPoissonAlgHom_liftAlgHom`.
-/

public section

namespace LinearMap

/-! ### Unique quotient-rule localization of Poisson brackets -/

private lemma derivation_apply_mk' {R P T : Type*} [CommRing R] [CommRing P] [CommRing T]
    [Algebra R T] [Algebra P T] (S : Submonoid P) [IsLocalization S T]
    (D : Derivation R T T) (f : P) (s : S) :
    D (IsLocalization.mk' T f s) =
      (algebraMap P T s.val * D (algebraMap P T f) - algebraMap P T f * D (algebraMap P T s.val)) *
        IsLocalization.mk' T 1 (s ^ 2) := by
  have h1 : IsLocalization.mk' T 1 s * algebraMap P T s.val = 1 := by
    rw [IsLocalization.mk'_spec, map_one]
  have hsq : IsLocalization.mk' T 1 s ^ 2 = IsLocalization.mk' T 1 (s ^ 2) := by
    rw [← IsLocalization.mk'_pow, one_pow]
  have hs : IsLocalization.mk' T 1 s = algebraMap P T s.val * IsLocalization.mk' T 1 (s ^ 2) := by
    rw [← hsq, sq, ← mul_assoc, mul_comm (algebraMap P T s.val), h1, one_mul]
  rw [IsLocalization.mk'_eq_mul_mk'_one, D.leibniz, D.leibniz_of_mul_eq_one h1, hsq, hs]
  simp only [smul_eq_mul]; ring

section QuotientRuleLocalization

variable {R P : Type*} [CommRing R] [CommRing P] [Algebra R P]

section FixedLocalization

variable {B : P →ₗ[R] P →ₗ[R] P} (hB : B.IsPoissonBracket) (S : Submonoid P) (T : Type*)
  [CommRing T] [Algebra R T] [Algebra P T] [IsScalarTower R P T] [IsLocalization S T]

private noncomputable def extendHamiltonianLinear : P →ₗ[R] Derivation R T T where
  toFun f := (hB.hamiltonianDerivation f).localization S T
  map_add' _ _ := by rw [map_add, Derivation.localization_add]
  map_smul' _ _ := by rw [map_smul, Derivation.localization_smul_of_tower, RingHom.id_apply]

/-- The `R`-derivation `P → Derivation R T T` sending each `f : P` to the unique localization
extension of its Hamiltonian derivation `g ↦ algebraMap P T (B f g)` on `T`. -/
noncomputable def IsPoissonBracket.localizationBaseDerivation :
    Derivation R P (Derivation R T T) :=
  Derivation.mk' (extendHamiltonianLinear hB S T) fun f₁ f₂ ↦ by
    have hmul : hB.hamiltonianDerivation (f₁ * f₂) =
        f₁ • hB.hamiltonianDerivation f₂ + f₂ • hB.hamiltonianDerivation f₁ :=
      Derivation.ext fun g ↦ by simp [hB.leibniz_left, mul_comm]
    change (hB.hamiltonianDerivation (f₁ * f₂)).localization S T =
      f₁ • (hB.hamiltonianDerivation f₂).localization S T +
        f₂ • (hB.hamiltonianDerivation f₁).localization S T
    rw [hmul, Derivation.localization_add, Derivation.localization_smul,
      Derivation.localization_smul, algebraMap_smul, algebraMap_smul]

/-- Definitional characterization of `IsPoissonBracket.localizationBaseDerivation`. -/
theorem IsPoissonBracket.localizationBaseDerivation_def (f : P) :
    hB.localizationBaseDerivation S T f =
      ((Algebra.linearMap P T).compDer (hB.hamiltonianDerivation f)).extendOfIsLocalization S := by
  rfl

/-- Evaluation of `hB.localizationBaseDerivation S T f` on `algebraMap P T g`. -/
@[simp, grind =]
theorem IsPoissonBracket.localizationBaseDerivation_algebraMap (f g : P) :
    hB.localizationBaseDerivation S T f (algebraMap P T g) = algebraMap P T (B f g) := by
  rw [localizationBaseDerivation_def, ← Derivation.localization_def,
    Derivation.localization_algebraMap, hamiltonianDerivation_apply]

/-- Quotient-rule formula for `hB.localizationBaseDerivation S T f` on `IsLocalization.mk' T g s`.
-/
@[simp, grind =]
theorem IsPoissonBracket.localizationBaseDerivation_mk' (f g : P) (s : S) :
    hB.localizationBaseDerivation S T f (IsLocalization.mk' T g s) =
      IsLocalization.mk' T (s.val * B f g - g * B f s.val) (s ^ 2) := by
  rw [localizationBaseDerivation_def, ← Derivation.localization_def,
    Derivation.localization_mk', hamiltonianDerivation_apply, hamiltonianDerivation_apply]

/-- The localized `R`-bilinear Poisson bracket on any localization `T` of `P` at `S : Submonoid P`,
obtained by extending `hB.localizationBaseDerivation S T` via `Derivation.extendOfIsLocalization`.
-/
noncomputable def IsPoissonBracket.localization : T →ₗ[R] T →ₗ[R] T where
  toFun u := ((hB.localizationBaseDerivation S T).extendOfIsLocalization S u).toLinearMap
  map_add' _ _ := by ext; simp
  map_smul' _ _ := by ext; simp

/-- Definitional characterization of `IsPoissonBracket.localization` via
`Derivation.extendOfIsLocalization`. -/
theorem IsPoissonBracket.localization_def (u v : T) :
    hB.localization S T u v =
      (hB.localizationBaseDerivation S T).extendOfIsLocalization S u v := by rfl

/-- Evaluation of `hB.localization S T` on canonical images `algebraMap P T f₁, algebraMap P T f₂`.
-/
@[simp, grind =]
theorem IsPoissonBracket.localization_algebraMap (f₁ f₂ : P) :
    hB.localization S T (algebraMap P T f₁) (algebraMap P T f₂) = algebraMap P T (B f₁ f₂) := by
  rw [localization_def, Derivation.extendOfIsLocalization_algebraMap,
    localizationBaseDerivation_algebraMap]

/-- Single-slot right quotient rule for `IsPoissonBracket.localization`. -/
@[simp, grind =]
theorem IsPoissonBracket.localization_algebraMap_mk' (f₁ f₂ : P) (s₂ : S) :
    hB.localization S T (algebraMap P T f₁) (IsLocalization.mk' T f₂ s₂) =
      IsLocalization.mk' T (s₂.val * B f₁ f₂ - f₂ * B f₁ s₂.val) (s₂ ^ 2) := by
  rw [localization_def, Derivation.extendOfIsLocalization_algebraMap,
    localizationBaseDerivation_mk']

private lemma localization_mk'_left_aux (f₁ : P) (s₁ : S) (v : T) :
    hB.localization S T (IsLocalization.mk' T f₁ s₁) v =
      (algebraMap P T s₁.val * hB.localization S T (algebraMap P T f₁) v -
          algebraMap P T f₁ * hB.localization S T (algebraMap P T s₁.val) v) *
        IsLocalization.mk' T 1 (s₁ ^ 2) := by
  simpa only [Derivation.coe_comp, LinearMap.comp_apply, LinearMap.restrictScalars_apply,
    Derivation.coeFn_coe, Derivation.evalLinear_apply, ← hB.localization_def] using
    derivation_apply_mk' S ((Derivation.evalLinear v).compDer
      ((hB.localizationBaseDerivation S T).extendOfIsLocalization S)) f₁ s₁

/-- Single-slot left quotient rule for `IsPoissonBracket.localization`. -/
@[simp, grind =]
theorem IsPoissonBracket.localization_mk'_algebraMap (f₁ : P) (s₁ : S) (f₂ : P) :
    hB.localization S T (IsLocalization.mk' T f₁ s₁) (algebraMap P T f₂) =
      IsLocalization.mk' T (s₁.val * B f₁ f₂ - f₁ * B s₁.val f₂) (s₁ ^ 2) := by
  rw [localization_mk'_left_aux, localization_algebraMap, localization_algebraMap,
    ← map_mul, ← map_mul, ← map_sub, ← IsLocalization.mk'_eq_mul_mk'_one]

/-- Explicit four-term quotient rule for `IsPoissonBracket.localization` on fractions
`IsLocalization.mk' T f₁ s₁` and `IsLocalization.mk' T f₂ s₂`. -/
@[simp, grind =]
theorem IsPoissonBracket.localization_mk' (f₁ f₂ : P) (s₁ s₂ : S) :
    hB.localization S T (IsLocalization.mk' T f₁ s₁) (IsLocalization.mk' T f₂ s₂) =
      IsLocalization.mk' T (s₁.val * s₂.val * B f₁ f₂ - s₁.val * f₂ * B f₁ s₂.val -
        f₁ * s₂.val * B s₁.val f₂ + f₁ * f₂ * B s₁.val s₂.val) ((s₁ * s₂) ^ 2) := by
  have hs : s₂ ^ 2 * s₁ ^ 2 = (s₁ * s₂) ^ 2 :=
    Subtype.ext (by simp only [Submonoid.coe_mul, SubmonoidClass.coe_pow]; ring)
  have hmul_mk : IsLocalization.mk' T 1 (s₂ ^ 2) * IsLocalization.mk' T 1 (s₁ ^ 2) =
      IsLocalization.mk' T 1 ((s₁ * s₂) ^ 2) := by
    rw [← IsLocalization.mk'_mul, mul_one, hs]
  have hmap : algebraMap P T s₁.val * algebraMap P T (s₂.val * B f₁ f₂ - f₂ * B f₁ s₂.val) -
        algebraMap P T f₁ * algebraMap P T (s₂.val * B s₁.val f₂ - f₂ * B s₁.val s₂.val) =
      algebraMap P T (s₁.val * s₂.val * B f₁ f₂ - s₁.val * f₂ * B f₁ s₂.val -
        f₁ * s₂.val * B s₁.val f₂ + f₁ * f₂ * B s₁.val s₂.val) := by
    rw [← map_mul, ← map_mul, ← map_sub]; congr 1; ring
  rw [localization_mk'_left_aux, localization_algebraMap_mk', localization_algebraMap_mk',
    IsLocalization.mk'_eq_mul_mk'_one (S := T) (s₂.val * B f₁ f₂ - _) (s₂ ^ 2),
    IsLocalization.mk'_eq_mul_mk'_one (S := T) (s₂.val * B s₁.val f₂ - _) (s₂ ^ 2),
    IsLocalization.mk'_eq_mul_mk'_one (S := T) _ ((s₁ * s₂) ^ 2), ← hmul_mk, ← hmap]
  ring

/-- Explicit four-term quotient rule for `IsPoissonBracket.localization` written in terms of
inverses of `IsLocalization.map_units`. -/
theorem IsPoissonBracket.localization_mul_inv (f₁ f₂ : P) (s₁ s₂ : S) :
    hB.localization S T (algebraMap P T f₁ * ↑(IsLocalization.map_units T s₁).unit⁻¹)
        (algebraMap P T f₂ * ↑(IsLocalization.map_units T s₂).unit⁻¹) =
      algebraMap P T (s₁.val * s₂.val * B f₁ f₂ - s₁.val * f₂ * B f₁ s₂.val -
        f₁ * s₂.val * B s₁.val f₂ + f₁ * f₂ * B s₁.val s₂.val) *
        (↑(IsLocalization.map_units T (s₁ * s₂)).unit⁻¹ : T) ^ 2 := by
  have hmk : ∀ (f : P) (s : S),
      algebraMap P T f * ↑(IsLocalization.map_units T s).unit⁻¹ = IsLocalization.mk' T f s :=
    fun f s ↦ IsLocalization.eq_mk'_iff_mul_eq.mpr <| by
      rw [mul_assoc, (IsLocalization.map_units T s).val_inv_mul, mul_one]
  have hinv : (↑(IsLocalization.map_units T (s₁ * s₂)).unit⁻¹ : T) =
      IsLocalization.mk' T 1 (s₁ * s₂) := by simpa only [map_one, one_mul] using hmk 1 (s₁ * s₂)
  rw [hmk f₁ s₁, hmk f₂ s₂, localization_mk', IsLocalization.mk'_eq_mul_mk'_one, hinv,
    ← IsLocalization.mk'_pow, one_pow]

private lemma localization_leibniz_right (u v₁ v₂ : T) :
    hB.localization S T u (v₁ * v₂) =
      hB.localization S T u v₁ * v₂ + v₁ * hB.localization S T u v₂ := by
  have h := ((hB.localizationBaseDerivation S T).extendOfIsLocalization S u).leibniz v₁ v₂
  change hB.localization S T u (v₁ * v₂) =
    v₁ • hB.localization S T u v₂ + v₂ • hB.localization S T u v₁ at h
  rw [h, smul_eq_mul, smul_eq_mul]; ring

private lemma localization_leibniz_left (u₁ u₂ v : T) :
    hB.localization S T (u₁ * u₂) v =
      u₁ * hB.localization S T u₂ v + hB.localization S T u₁ v * u₂ := by
  have h := Derivation.congr_fun
    (((hB.localizationBaseDerivation S T).extendOfIsLocalization S).leibniz u₁ u₂) v
  change hB.localization S T (u₁ * u₂) v =
    u₁ * hB.localization S T u₂ v + u₂ * hB.localization S T u₁ v at h
  rw [h]; ring

private lemma localization_apply_self (u : T) : hB.localization S T u u = 0 := by
  obtain ⟨f, s, rfl⟩ := IsLocalization.exists_mk'_eq S u
  rw [hB.localization_mk' S T f f s s, hB.apply_self f, hB.apply_self s.val, hB.skew s.val f]
  have hnum : s.val * s.val * 0 - s.val * f * B f s.val - f * s.val * -B f s.val + f * f * 0 =
      0 := by ring
  rw [hnum, IsLocalization.mk'_zero]

private lemma localization_skew_aux (u v : T) :
    hB.localization S T u v = -hB.localization S T v u := by
  have h := localization_apply_self hB S T (u + v)
  simp only [map_add, LinearMap.add_apply, localization_apply_self hB S T, zero_add, add_zero] at h
  exact eq_neg_of_add_eq_zero_right h

private lemma jacobiator_localization_leibniz (u v w₁ w₂ : T) :
    let BT := hB.localization S T
    BT u (BT v (w₁ * w₂)) + BT v (BT (w₁ * w₂) u) + BT (w₁ * w₂) (BT u v) =
      w₁ • (BT u (BT v w₂) + BT v (BT w₂ u) + BT w₂ (BT u v)) +
        w₂ • (BT u (BT v w₁) + BT v (BT w₁ u) + BT w₁ (BT u v)) := by
  intro BT
  simp only [BT, smul_eq_mul, localization_leibniz_right hB S T, localization_leibniz_left hB S T,
    map_add]
  rw [localization_skew_aux hB S T w₁ u, localization_skew_aux hB S T w₂ u]
  simp only [map_neg]; ring

/-- The localized bracket `hB.localization S T` is an algebraic Poisson bracket on `T`. -/
theorem IsPoissonBracket.isPoissonBracket_localization :
    (hB.localization S T).IsPoissonBracket := by
  let BT := hB.localization S T
  let J : T → T → T → T := fun u v w ↦ BT u (BT v w) + BT v (BT w u) + BT w (BT u v)
  have hJ_cyc : ∀ a b c : T, J a b c = J b c a := fun _ _ _ ↦ by dsimp [J]; abel
  have hJ0 : ∀ x y : T, (0 : T) = x • (0 : T) + y • (0 : T) := fun _ _ ↦ by simp
  have hJ3 : ∀ (f g : P) (w : T), J (algebraMap P T f) (algebraMap P T g) w = 0 := fun f g ↦
    congr_fun <| IsLocalization.eq_of_leibniz S
      (δ₁ := J (algebraMap P T f) (algebraMap P T g)) (δ₂ := fun _ ↦ 0)
      (jacobiator_localization_leibniz hB S T _ _) hJ0 fun k ↦ by
        dsimp [J, BT]; simp only [localization_algebraMap, ← map_add, hB.jacobi, map_zero]
  have hJ2 : ∀ (f : P) (v w : T), J (algebraMap P T f) v w = 0 := fun f v w ↦ by
    have hv : J w (algebraMap P T f) v = 0 := congr_fun (IsLocalization.eq_of_leibniz S
      (δ₁ := J w (algebraMap P T f)) (δ₂ := fun _ ↦ 0)
      (jacobiator_localization_leibniz hB S T _ _) hJ0 fun g ↦ by rw [hJ_cyc]; exact hJ3 f g w) v
    rwa [hJ_cyc] at hv
  have hJ1 : ∀ u v w : T, J u v w = 0 := fun u v w ↦ by
    have hu : J v w u = 0 := congr_fun (IsLocalization.eq_of_leibniz S
      (δ₁ := J v w) (δ₂ := fun _ ↦ 0) (jacobiator_localization_leibniz hB S T _ _) hJ0 fun f ↦ by
        rw [hJ_cyc, hJ_cyc]; exact hJ2 f v w) u
    rwa [hJ_cyc, hJ_cyc] at hu
  exact (isPoissonBracket_iff _).mpr
    ⟨localization_apply_self hB S T, hJ1, localization_leibniz_right hB S T⟩

/-- The canonical localization `R`-algebra map `IsScalarTower.toAlgHom R P T` is a Poisson algebra
morphism into `(T, hB.localization S T)`. -/
theorem IsPoissonBracket.isPoissonAlgHom_toAlgHom :
    IsPoissonAlgHom B (hB.localization S T) (IsScalarTower.toAlgHom R P T) :=
  (isPoissonAlgHom_iff _ _ _).mpr fun f₁ f₂ ↦ (hB.localization_algebraMap S T f₁ f₂).symm

/-- Uniqueness of the localized Poisson bracket: any Poisson bracket `B'` on `T` over `R` for which
`IsScalarTower.toAlgHom R P T` is a Poisson algebra morphism equals `hB.localization S T`. -/
theorem IsPoissonBracket.eq_localization_of_isPoissonAlgHom {B' : T →ₗ[R] T →ₗ[R] T}
    (hB' : B'.IsPoissonBracket) (hφ : IsPoissonAlgHom B B' (IsScalarTower.toAlgHom R P T)) :
    B' = hB.localization S T := by
  have hφ' := (isPoissonAlgHom_iff B B' (IsScalarTower.toAlgHom R P T)).mp hφ
  have hBT := hB.isPoissonBracket_localization S T
  have hright : ∀ (f : P) (v : T),
      B' (algebraMap P T f) v = hB.localization S T (algebraMap P T f) v := fun f ↦
    congr_fun <| IsLocalization.eq_of_leibniz S
      (δ₁ := B' (algebraMap P T f)) (δ₂ := hB.localization S T (algebraMap P T f))
      (fun x y ↦ by simp only [smul_eq_mul, hB'.leibniz_right]; ring)
      (fun x y ↦ by simp only [smul_eq_mul, hBT.leibniz_right]; ring)
      (fun g ↦ (hφ' f g).symm.trans (hB.localization_algebraMap S T f g).symm)
  ext u v
  exact congr_fun (IsLocalization.eq_of_leibniz S
    (δ₁ := fun u ↦ B' u v) (δ₂ := fun u ↦ hB.localization S T u v)
    (fun x y ↦ by simp only [smul_eq_mul, hB'.leibniz_left]; ring)
    (fun x y ↦ by simp only [smul_eq_mul, hBT.leibniz_left]; ring) (fun f ↦ hright f v)) u

/-- For any Poisson bracket `B'` on `T`, `B' = hB.localization S T` if and only if
`IsScalarTower.toAlgHom R P T` is a Poisson algebra morphism from `(P, B)` to `(T, B')`. -/
theorem IsPoissonBracket.eq_localization_iff_isPoissonAlgHom {B' : T →ₗ[R] T →ₗ[R] T}
    (hB' : B'.IsPoissonBracket) :
    B' = hB.localization S T ↔ IsPoissonAlgHom B B' (IsScalarTower.toAlgHom R P T) :=
  ⟨fun h ↦ h ▸ hB.isPoissonAlgHom_toAlgHom S T, hB.eq_localization_of_isPoissonAlgHom S T hB'⟩

/-- Localization of the zero Poisson bracket `0` vanishes identically. -/
@[simp]
theorem IsPoissonBracket.localization_zero :
    (isPoissonBracket_zero (R := R) (P := P)).localization S T = 0 :=
  ((isPoissonBracket_zero (R := R) (P := P)).eq_localization_of_isPoissonAlgHom S T
    isPoissonBracket_zero ((isPoissonAlgHom_iff _ _ _).mpr fun _ _ ↦ by simp)).symm

/-- An `R`-algebra homomorphism `ψ : T →ₐ[R] Q` out of a localized Poisson algebra is a Poisson
algebra morphism if and only if its restriction `ψ.comp (IsScalarTower.toAlgHom R P T)` to `P` is a
Poisson algebra morphism. -/
theorem IsPoissonBracket.isPoissonAlgHom_localization_iff_comp_toAlgHom {Q : Type*} [CommRing Q]
    [Algebra R Q] {BQ : Q →ₗ[R] Q →ₗ[R] Q} (hBQ : BQ.IsPoissonBracket) (ψ : T →ₐ[R] Q) :
    IsPoissonAlgHom (hB.localization S T) BQ ψ ↔
      IsPoissonAlgHom B BQ (ψ.comp (IsScalarTower.toAlgHom R P T)) := by
  refine ⟨fun hψ ↦ hψ.comp (hB.isPoissonAlgHom_toAlgHom S T), fun hφ ↦ ?_⟩
  have hφ' := (isPoissonAlgHom_iff B BQ (ψ.comp (IsScalarTower.toAlgHom R P T))).mp hφ
  have hBT := hB.isPoissonBracket_localization S T
  let act : MulAction T Q := MulAction.compHom Q ψ.toRingHom.toMonoidHom
  have hright : ∀ (f : P) (v : T),
      ψ (hB.localization S T (algebraMap P T f) v) = BQ (ψ (algebraMap P T f)) (ψ v) := fun f ↦
    congr_fun <| @IsLocalization.eq_of_leibniz P T Q _ _ _ _ _ act S _
      (fun v ↦ ψ (hB.localization S T (algebraMap P T f) v))
      (fun v ↦ BQ (ψ (algebraMap P T f)) (ψ v))
      (fun x y ↦ by
        change ψ (hB.localization S T _ (x * y)) = ψ x * ψ _ + ψ y * ψ _
        rw [hBT.leibniz_right, map_add, map_mul, map_mul]; ring)
      (fun x y ↦ by
        change BQ _ (ψ (x * y)) = ψ x * BQ _ (ψ y) + ψ y * BQ _ (ψ x)
        rw [map_mul, hBQ.leibniz_right]; ring)
      (fun g ↦ by rw [hB.localization_algebraMap]; exact hφ' f g)
  rw [isPoissonAlgHom_iff]; intro u v
  exact congr_fun (@IsLocalization.eq_of_leibniz P T Q _ _ _ _ _ act S _
    (fun u ↦ ψ (hB.localization S T u v)) (fun u ↦ BQ (ψ u) (ψ v))
    (fun x y ↦ by
      change ψ (hB.localization S T (x * y) v) = ψ x * ψ _ + ψ y * ψ _
      rw [hBT.leibniz_left, map_add, map_mul, map_mul]; ring)
    (fun x y ↦ by
      change BQ (ψ (x * y)) (ψ v) = ψ x * BQ (ψ y) (ψ v) + ψ y * BQ (ψ x) (ψ v)
      rw [map_mul, hBQ.leibniz_left]; ring)
    (fun f ↦ hright f v)) u

/-- Universal Poisson localization property: for any `φ : P →ₐ[R] Q` inverting `S`, the unique
localization lift `IsLocalization.liftAlgHom (S := T) hS : T →ₐ[R] Q` is a Poisson algebra morphism
if and only if `φ` is a Poisson algebra morphism. -/
theorem IsPoissonBracket.isPoissonAlgHom_liftAlgHom_iff {Q : Type*} [CommRing Q] [Algebra R Q]
    {BQ : Q →ₗ[R] Q →ₗ[R] Q} (hBQ : BQ.IsPoissonBracket) {φ : P →ₐ[R] Q}
    (hS : ∀ s : S, IsUnit (φ s)) :
    IsPoissonAlgHom (hB.localization S T) BQ (IsLocalization.liftAlgHom (S := T) hS) ↔
      IsPoissonAlgHom B BQ φ := by
  have hcomp : (IsLocalization.liftAlgHom (S := T) hS).comp (IsScalarTower.toAlgHom R P T) = φ :=
    AlgHom.ext fun p ↦ IsLocalization.lift_eq hS p
  rw [hB.isPoissonAlgHom_localization_iff_comp_toAlgHom S T hBQ, hcomp]

/-- Unique extension of an `S`-inverting Poisson `R`-algebra morphism `φ : P →ₐ[R] Q` to the
localized Poisson algebra `(T, hB.localization S T)`. -/
theorem IsPoissonBracket.existsUnique_algHom_localization_of_isPoissonAlgHom {Q : Type*}
    [CommRing Q] [Algebra R Q] {BQ : Q →ₗ[R] Q →ₗ[R] Q} (hBQ : BQ.IsPoissonBracket)
    {φ : P →ₐ[R] Q} (hφ : IsPoissonAlgHom B BQ φ) (hS : ∀ s : S, IsUnit (φ s)) :
    ∃! ψ : T →ₐ[R] Q,
      ψ.comp (IsScalarTower.toAlgHom R P T) = φ ∧ IsPoissonAlgHom (hB.localization S T) BQ ψ := by
  refine ⟨IsLocalization.liftAlgHom (S := T) hS,
    ⟨AlgHom.ext fun p ↦ IsLocalization.lift_eq hS p,
      (hB.isPoissonAlgHom_liftAlgHom_iff S T hBQ hS).mpr hφ⟩,
    fun ψ ⟨hψ, _⟩ ↦ IsLocalization.algHom_ext S ?_⟩
  exact hψ.trans (AlgHom.ext fun p ↦ (IsLocalization.lift_eq hS p).symm)

end FixedLocalization

/-- Existence and uniqueness of an `R`-bilinear Poisson bracket on `T` making
`IsScalarTower.toAlgHom R P T` a Poisson algebra morphism. -/
theorem IsPoissonBracket.existsUnique_localization_isPoissonBracket {B : P →ₗ[R] P →ₗ[R] P}
    (hB : B.IsPoissonBracket) (S : Submonoid P) (T : Type*) [CommRing T] [Algebra R T]
    [Algebra P T] [IsScalarTower R P T] [IsLocalization S T] :
    ∃! B_T : T →ₗ[R] T →ₗ[R] T,
      B_T.IsPoissonBracket ∧ IsPoissonAlgHom B B_T (IsScalarTower.toAlgHom R P T) :=
  ⟨hB.localization S T, ⟨hB.isPoissonBracket_localization S T, hB.isPoissonAlgHom_toAlgHom S T⟩,
    fun _ ⟨hB', hφ⟩ ↦ hB.eq_localization_of_isPoissonAlgHom S T hB' hφ⟩

end QuotientRuleLocalization

/-! ### Extension, contraction, prime correspondence, and Zariski local-global criteria -/

section IdealsAndLocalGlobal

variable {R P : Type*} [CommRing R] [CommRing P] [Algebra R P]

section ExtensionContractionAndPrimeIso

variable {B : P →ₗ[R] P →ₗ[R] P} (hB : B.IsPoissonBracket) (S : Submonoid P) (T : Type*)
  [CommRing T] [Algebra R T] [Algebra P T] [IsScalarTower R P T] [IsLocalization S T]

/-- Extension of a Poisson ideal `I : Ideal P` to `I.map (algebraMap P T)` in any localization `T`
of `P` at `S : Submonoid P` is a Poisson ideal for `hB.localization S T`. -/
theorem IsPoissonIdeal.map_localization {I : Ideal P} (hI : B.IsPoissonIdeal I) :
    (hB.localization S T).IsPoissonIdeal (I.map (algebraMap P T)) := by
  have hI' := (isPoissonIdeal_iff B I).mp hI
  rw [isPoissonIdeal_iff]; intro u v hv
  obtain ⟨f, t, rfl⟩ := IsLocalization.exists_mk'_eq S u
  obtain ⟨⟨a, s⟩, hvs⟩ := (IsLocalization.mem_map_algebraMap_iff S T).mp hv
  rw [IsLocalization.eq_mk'_iff_mul_eq.mpr hvs, hB.localization_mk' S T f a.val t s,
    IsLocalization.mk'_mem_iff]
  exact Ideal.mem_map_of_mem (algebraMap P T) <| I.add_mem
    (I.sub_mem (I.sub_mem (I.mul_mem_left _ (hI' f a.val a.property))
      (I.mul_mem_right _ (I.mul_mem_left _ a.property)))
      (I.mul_mem_left _ (hI' t.val a.val a.property)))
    (I.mul_mem_right _ (I.mul_mem_left _ a.property))

/-- Contraction `J.comap (algebraMap P T)` of a Poisson ideal `J : Ideal T` of a localized Poisson
algebra is a Poisson ideal of `(P, B)`. -/
theorem IsPoissonBracket.isPoissonIdeal_comap_localization {J : Ideal T}
    (hJ : (hB.localization S T).IsPoissonIdeal J) :
    B.IsPoissonIdeal (J.comap (algebraMap P T)) :=
  (hB.isPoissonAlgHom_toAlgHom S T).isPoissonIdeal_comap hJ

/-- Order-preserving bijection between prime Poisson ideals of `(P, B)` disjoint from `S` and prime
Poisson ideals of `(T, hB.localization S T)`, given by `Ideal.map (algebraMap P T)` and
`Ideal.comap (algebraMap P T)`. -/
def IsPoissonBracket.localizationPrimePoissonOrderIso :
    {I : Ideal P // I.IsPrime ∧ Disjoint (I : Set P) (S : Set P) ∧ B.IsPoissonIdeal I} ≃o
      {J : Ideal T // J.IsPrime ∧ (hB.localization S T).IsPoissonIdeal J} where
  toFun I := ⟨I.val.map (algebraMap P T),
    IsLocalization.isPrime_of_isPrime_disjoint S T I.val I.property.1 I.property.2.1.symm,
    I.property.2.2.map_localization hB S T⟩
  invFun J := ⟨J.val.comap (algebraMap P T),
    ((IsLocalization.isPrime_iff_isPrime_disjoint S T J.val).mp J.property.1).1,
    ((IsLocalization.isPrime_iff_isPrime_disjoint S T J.val).mp J.property.1).2.symm,
    hB.isPoissonIdeal_comap_localization S T J.property.2⟩
  left_inv I := Subtype.ext
      (IsLocalization.under_map_of_isPrime_disjoint S T I.property.1 I.property.2.1.symm)
  right_inv J := Subtype.ext (IsLocalization.map_under S T J.val)
  map_rel_iff' {I₁ I₂} := ⟨fun h ↦ by
    have hc : (I₁.val.map (algebraMap P T)).under P ≤ (I₂.val.map (algebraMap P T)).under P :=
      Ideal.comap_mono h
    rwa [IsLocalization.under_map_of_isPrime_disjoint S T I₁.property.1 I₁.property.2.1.symm,
      IsLocalization.under_map_of_isPrime_disjoint S T I₂.property.1 I₂.property.2.1.symm] at hc,
    fun h ↦ Ideal.map_mono h⟩

/-- Forward definition of `IsPoissonBracket.localizationPrimePoissonOrderIso`. -/
theorem IsPoissonBracket.localizationPrimePoissonOrderIso_def
    (I : {I : Ideal P // I.IsPrime ∧ Disjoint (I : Set P) (S : Set P) ∧ B.IsPoissonIdeal I}) :
    hB.localizationPrimePoissonOrderIso S T I = ⟨I.val.map (algebraMap P T),
      IsLocalization.isPrime_of_isPrime_disjoint S T I.val I.property.1 I.property.2.1.symm,
      I.property.2.2.map_localization hB S T⟩ := by rfl

/-- Underlying ideal of `hB.localizationPrimePoissonOrderIso S T I` is
`I.1.map (algebraMap P T)`. -/
@[simp, grind =]
theorem IsPoissonBracket.coe_localizationPrimePoissonOrderIso_apply
    (I : {I : Ideal P // I.IsPrime ∧ Disjoint (I : Set P) (S : Set P) ∧ B.IsPoissonIdeal I}) :
    (hB.localizationPrimePoissonOrderIso S T I : Ideal T) = I.val.map (algebraMap P T) := by rfl

/-- Inverse definition of `IsPoissonBracket.localizationPrimePoissonOrderIso`. -/
theorem IsPoissonBracket.localizationPrimePoissonOrderIso_symm_def
    (J : {J : Ideal T // J.IsPrime ∧ (hB.localization S T).IsPoissonIdeal J}) :
    (hB.localizationPrimePoissonOrderIso S T).symm J = ⟨J.val.comap (algebraMap P T),
      ((IsLocalization.isPrime_iff_isPrime_disjoint S T J.val).mp J.property.1).1,
      ((IsLocalization.isPrime_iff_isPrime_disjoint S T J.val).mp J.property.1).2.symm,
      hB.isPoissonIdeal_comap_localization S T J.property.2⟩ := by rfl

/-- Underlying ideal of `(hB.localizationPrimePoissonOrderIso S T).symm J` is
`J.1.comap (algebraMap P T)`. -/
@[simp, grind =]
theorem IsPoissonBracket.coe_localizationPrimePoissonOrderIso_symm_apply
    (J : {J : Ideal T // J.IsPrime ∧ (hB.localization S T).IsPoissonIdeal J}) :
    ((hB.localizationPrimePoissonOrderIso S T).symm J : Ideal P) =
        J.val.comap (algebraMap P T) := by
  rfl

end ExtensionContractionAndPrimeIso

/-- Zariski local-global criterion at maximal ideals: an ideal `I : Ideal P` is a Poisson ideal of
`(P, B)` if and only if its extension `I.map (algebraMap P (Localization.AtPrime m))` is a Poisson
ideal of `(Localization.AtPrime m, hB.localization m.primeCompl (Localization.AtPrime m))` for
every maximal ideal `m` of `P`. -/
theorem IsPoissonBracket.isPoissonIdeal_iff_forall_isMaximal_localization {B : P →ₗ[R] P →ₗ[R] P}
    (hB : B.IsPoissonBracket) (I : Ideal P) :
    B.IsPoissonIdeal I ↔
      ∀ (m : Ideal P) [m.IsMaximal],
        (hB.localization m.primeCompl (Localization.AtPrime m)).IsPoissonIdeal
          (I.map (algebraMap P (Localization.AtPrime m))) := by
  refine ⟨fun hI m _ ↦ hI.map_localization hB m.primeCompl (Localization.AtPrime m), fun hm ↦ ?_⟩
  rw [isPoissonIdeal_iff]; intro f a ha; by_contra hfa
  let C : Ideal P := Submodule.comap (LinearMap.mulRight P (B f a)) I
  obtain ⟨m, hm_max, hCm⟩ := Ideal.exists_le_maximal C
    fun h1 ↦ hfa (by simpa [C] using (Ideal.eq_top_iff_one C).mp h1)
  have hfa_loc : algebraMap P (Localization.AtPrime m) (B f a) ∈
      I.map (algebraMap P (Localization.AtPrime m)) := by
    rw [← hB.localization_algebraMap m.primeCompl (Localization.AtPrime m) f a]
    exact (isPoissonIdeal_iff _ _).mp (@hm m hm_max) _ _ (Ideal.mem_map_of_mem _ ha)
  obtain ⟨s, hs_notMem, hsI⟩ :=
    (IsLocalization.algebraMap_mem_map_algebraMap_iff m.primeCompl
      (Localization.AtPrime m) I (B f a)).mp hfa_loc
  exact hs_notMem (hCm hsI)

/-- Zariski local-global criterion at prime ideals: an ideal `I : Ideal P` is a Poisson ideal of
`(P, B)` if and only if its extension `I.map (algebraMap P (Localization.AtPrime p))` is a Poisson
ideal of `(Localization.AtPrime p, hB.localization p.primeCompl (Localization.AtPrime p))` for
every prime ideal `p` of `P`. -/
theorem IsPoissonBracket.isPoissonIdeal_iff_forall_isPrime_localization {B : P →ₗ[R] P →ₗ[R] P}
    (hB : B.IsPoissonBracket) (I : Ideal P) :
    B.IsPoissonIdeal I ↔
      ∀ (p : Ideal P) [p.IsPrime],
        (hB.localization p.primeCompl (Localization.AtPrime p)).IsPoissonIdeal
          (I.map (algebraMap P (Localization.AtPrime p))) :=
  ⟨fun hI p _ ↦ hI.map_localization hB p.primeCompl (Localization.AtPrime p),
    fun hp ↦ (hB.isPoissonIdeal_iff_forall_isMaximal_localization I).mpr
      fun m hm ↦ @hp m hm.isPrime⟩

end IdealsAndLocalGlobal

/-! ### `[Nontrivial R]` Heisenberg principal-localization witnesses -/

section HeisenbergLocalizationWitnesses

private noncomputable def heisenbergEvalAlgHom (R : Type*) [CommRing R] (a b c : R) :
    SymmetricAlgebra R (TauCeti.heisenberg R) →ₐ[R] R :=
  SymmetricAlgebra.lift <|
    (a • LinearMap.proj (R := R) (φ := fun _ : Fin 3 ↦ R) 0 +
      b • LinearMap.proj (R := R) (φ := fun _ : Fin 3 ↦ R) 1 +
      c • LinearMap.proj (R := R) (φ := fun _ : Fin 3 ↦ R) 2) ∘ₗ
      (TauCeti.heisenbergEquivFun R).toLinearMap

private lemma heisenbergEvalAlgHom_ι_X (R : Type*) [CommRing R] (a b c : R) :
    heisenbergEvalAlgHom R a b c
      (SymmetricAlgebra.ι R (TauCeti.heisenberg R) (TauCeti.heisenbergX R)) = a := by
  simp [heisenbergEvalAlgHom]

private lemma heisenbergEvalAlgHom_ι_Y (R : Type*) [CommRing R] (a b c : R) :
    heisenbergEvalAlgHom R a b c
      (SymmetricAlgebra.ι R (TauCeti.heisenberg R) (TauCeti.heisenbergY R)) = b := by
  simp [heisenbergEvalAlgHom]

private lemma heisenbergEvalAlgHom_ι_Z (R : Type*) [CommRing R] (a b c : R) :
    heisenbergEvalAlgHom R a b c
      (SymmetricAlgebra.ι R (TauCeti.heisenberg R) (TauCeti.heisenbergZ R)) = c := by
  simp [heisenbergEvalAlgHom]

private lemma isUnit_heisenbergEvalAlgHom_powers_X (R : Type*) [CommRing R] (b c : R)
    (s : Submonoid.powers (SymmetricAlgebra.ι R (TauCeti.heisenberg R) (TauCeti.heisenbergX R))) :
    IsUnit (heisenbergEvalAlgHom R 1 b c s) := by
  obtain ⟨n, hn⟩ := (Submonoid.mem_powers_iff s.val _).mp s.property
  rw [← hn, map_pow, heisenbergEvalAlgHom_ι_X, one_pow]; exact isUnit_one

private noncomputable def heisenbergLiftAway (R : Type*) [CommRing R] (b c : R) :
    Localization.Away
      (SymmetricAlgebra.ι R (TauCeti.heisenberg R) (TauCeti.heisenbergX R)) →ₐ[R] R :=
  IsLocalization.liftAlgHom
    (S := Localization.Away (SymmetricAlgebra.ι R (TauCeti.heisenberg R) (TauCeti.heisenbergX R)))
    (isUnit_heisenbergEvalAlgHom_powers_X R b c)

private lemma heisenbergLiftAway_algebraMap (R : Type*) [CommRing R] (b c : R)
    (p : SymmetricAlgebra R (TauCeti.heisenberg R)) :
    heisenbergLiftAway R b c
      (algebraMap (SymmetricAlgebra R (TauCeti.heisenberg R))
        (Localization.Away
          (SymmetricAlgebra.ι R (TauCeti.heisenberg R) (TauCeti.heisenbergX R))) p) =
      heisenbergEvalAlgHom R 1 b c p :=
  IsLocalization.lift_eq (isUnit_heisenbergEvalAlgHom_powers_X R b c) p

private lemma heisenbergLiftAway_invSelf (R : Type*) [CommRing R] (b c : R) :
    heisenbergLiftAway R b c (IsLocalization.Away.invSelf
      (S := Localization.Away (SymmetricAlgebra.ι R (TauCeti.heisenberg R) (TauCeti.heisenbergX R)))
      (SymmetricAlgebra.ι R (TauCeti.heisenberg R) (TauCeti.heisenbergX R))) = 1 := by
  have hmul := congrArg (heisenbergLiftAway R b c) (IsLocalization.Away.mul_invSelf
    (S := Localization.Away (SymmetricAlgebra.ι R (TauCeti.heisenberg R) (TauCeti.heisenbergX R)))
    (SymmetricAlgebra.ι R (TauCeti.heisenberg R) (TauCeti.heisenbergX R)))
  rwa [map_mul, map_one, heisenbergLiftAway_algebraMap, heisenbergEvalAlgHom_ι_X, one_mul] at hmul

private lemma span_away_ne_bot_and_ne_top {R : Type*} [CommRing R] [Nontrivial R]
    {p : SymmetricAlgebra R (TauCeti.heisenberg R)} {b₁ c₁ b₀ c₀ : R}
    (h1 : heisenbergEvalAlgHom R 1 b₁ c₁ p = 1) (h0 : heisenbergEvalAlgHom R 1 b₀ c₀ p = 0) :
    let x := SymmetricAlgebra.ι R (TauCeti.heisenberg R) (TauCeti.heisenbergX R)
    (Ideal.span {algebraMap (SymmetricAlgebra R (TauCeti.heisenberg R)) (Localization.Away x) p} :
        Ideal (Localization.Away x)) ≠ ⊥ ∧
      (Ideal.span {algebraMap (SymmetricAlgebra R (TauCeti.heisenberg R)) (Localization.Away x) p} :
        Ideal (Localization.Away x)) ≠ ⊤ := by
  intro x
  let q : Localization.Away x :=
    algebraMap (SymmetricAlgebra R (TauCeti.heisenberg R)) (Localization.Away x) p
  refine ⟨fun hbot ↦ ?_, fun htop ↦ ?_⟩
  · have hp : q ∈ Ideal.span {q} := Ideal.subset_span rfl
    rw [hbot, Ideal.mem_bot] at hp
    have hval := congrArg (heisenbergLiftAway R b₁ c₁) hp
    rw [heisenbergLiftAway_algebraMap, h1, map_zero] at hval
    exact one_ne_zero hval
  · have hle : Ideal.span {q} ≤ RingHom.ker (heisenbergLiftAway R b₀ c₀).toRingHom := by
      rw [Ideal.span_le]; rintro _ rfl
      change heisenbergLiftAway R b₀ c₀ q = 0
      rw [heisenbergLiftAway_algebraMap, h0]
    have hm : heisenbergLiftAway R b₀ c₀ 1 = 0 := hle (htop ▸ Submodule.mem_top)
    exact one_ne_zero (map_one (heisenbergLiftAway R b₀ c₀) ▸ hm)

/-- In `Localization.Away x` of `SymmetricAlgebra R (TauCeti.heisenberg R)` away from
`x = ι (heisenbergX R)`, the localized Poisson bracket satisfies `{x⁻¹, y} = -(x⁻¹)² * z`. -/
theorem localization_away_heisenberg_invSelf_ιY (R : Type*) [CommRing R] :
    let H := SymmetricAlgebra R (TauCeti.heisenberg R)
    let x : H := SymmetricAlgebra.ι R (TauCeti.heisenberg R) (TauCeti.heisenbergX R)
    let y : H := SymmetricAlgebra.ι R (TauCeti.heisenberg R) (TauCeti.heisenbergY R)
    let z : H := SymmetricAlgebra.ι R (TauCeti.heisenberg R) (TauCeti.heisenbergZ R)
    let hB : (SymmetricAlgebra.liePoissonBracket R (TauCeti.heisenberg R)).IsPoissonBracket :=
      SymmetricAlgebra.isPoissonBracket_liePoissonBracket
    hB.localization (Submonoid.powers x) (Localization.Away x)
        (IsLocalization.Away.invSelf (S := Localization.Away x) x)
        (algebraMap H (Localization.Away x) y) =
      -(IsLocalization.Away.invSelf (S := Localization.Away x) x) ^ 2 *
        algebraMap H (Localization.Away x) z := by
  intro H x y z hB
  change hB.localization (Submonoid.powers x) (Localization.Away x)
      (IsLocalization.mk' (Localization.Away x) 1 ⟨x, Submonoid.mem_powers x⟩)
      (algebraMap H (Localization.Away x) y) =
    -(IsLocalization.mk' (Localization.Away x) 1 ⟨x, Submonoid.mem_powers x⟩) ^ 2 *
      algebraMap H (Localization.Away x) z
  rw [hB.localization_mk'_algebraMap, hB.apply_one_left, mul_zero, one_mul, zero_sub,
    SymmetricAlgebra.liePoissonBracket_ι_ι, TauCeti.lie_heisenbergX_heisenbergY,
    IsLocalization.mk'_eq_mul_mk'_one, ← IsLocalization.mk'_pow, one_pow, map_neg]; ring

variable (R : Type*) [CommRing R] [Nontrivial R]

/-- Over `[Nontrivial R]`, `{x⁻¹, y} = -(x⁻¹)² * z` in `Localization.Away x` of
`SymmetricAlgebra R (TauCeti.heisenberg R)` is nonzero. -/
theorem localization_away_heisenberg_invSelf_ιY_ne_zero :
    let H := SymmetricAlgebra R (TauCeti.heisenberg R)
    let x : H := SymmetricAlgebra.ι R (TauCeti.heisenberg R) (TauCeti.heisenbergX R)
    let y : H := SymmetricAlgebra.ι R (TauCeti.heisenberg R) (TauCeti.heisenbergY R)
    let hB : (SymmetricAlgebra.liePoissonBracket R (TauCeti.heisenberg R)).IsPoissonBracket :=
      SymmetricAlgebra.isPoissonBracket_liePoissonBracket
    hB.localization (Submonoid.powers x) (Localization.Away x)
      (IsLocalization.Away.invSelf (S := Localization.Away x) x)
      (algebraMap H (Localization.Away x) y) ≠ 0 := by
  intro H x y hB hzero; rw [localization_away_heisenberg_invSelf_ιY R] at hzero
  have hval := congrArg (heisenbergLiftAway R 0 1) hzero
  rw [map_mul, map_neg, map_pow, map_zero, heisenbergLiftAway_invSelf,
    heisenbergLiftAway_algebraMap, heisenbergEvalAlgHom_ι_Z, one_pow, neg_one_mul] at hval
  exact neg_ne_zero.mpr one_ne_zero hval

/-- Positive witness in `Localization.Away x`: over `[Nontrivial R]`, the extended ideal generated
by the central element `z = ι (heisenbergZ R)` in `Localization.Away x` is a proper nonzero Poisson
ideal for the localized Heisenberg Lie-Poisson bracket. -/
theorem isPoissonIdeal_span_heisenbergZ_away_and_ne_bot_ne_top :
    let H := SymmetricAlgebra R (TauCeti.heisenberg R)
    let x : H := SymmetricAlgebra.ι R (TauCeti.heisenberg R) (TauCeti.heisenbergX R)
    let z : H := SymmetricAlgebra.ι R (TauCeti.heisenberg R) (TauCeti.heisenbergZ R)
    let hB : (SymmetricAlgebra.liePoissonBracket R (TauCeti.heisenberg R)).IsPoissonBracket :=
      SymmetricAlgebra.isPoissonBracket_liePoissonBracket
    let J : Ideal (Localization.Away x) := Ideal.span {algebraMap H (Localization.Away x) z}
    (hB.localization (Submonoid.powers x) (Localization.Away x)).IsPoissonIdeal J ∧
      J ≠ ⊥ ∧ J ≠ ⊤ := by
  intro H x z hB J
  have hz : z ∈ hB.poissonCenter :=
    hB.mem_poissonCenter_iff_hamiltonianDerivation_eq_zero.mpr <|
      SymmetricAlgebra.derivation_ext fun _ ↦ by
        simp [z, SymmetricAlgebra.liePoissonBracket_ι_ι, TauCeti.heisenbergZ_lie]
  have hIz : (SymmetricAlgebra.liePoissonBracket R (TauCeti.heisenberg R)).IsPoissonIdeal
      (Ideal.span {z}) := hB.isPoissonIdeal_span_singleton_of_mem_poissonCenter hz
  have hJ_eq : J = (Ideal.span {z}).map (algebraMap H (Localization.Away x)) := by
    simp [J, Ideal.map_span]
  exact ⟨hJ_eq ▸ hIz.map_localization hB (Submonoid.powers x) (Localization.Away x),
    span_away_ne_bot_and_ne_top (b₁ := 0) (c₁ := 1) (b₀ := 0) (c₀ := 0)
      (heisenbergEvalAlgHom_ι_Z R 1 0 1) (heisenbergEvalAlgHom_ι_Z R 1 0 0)⟩

/-- Negative witness in `Localization.Away x`: over `[Nontrivial R]`, the proper nonzero ideal
generated by `y = ι (heisenbergY R)` in `Localization.Away x` is not a Poisson ideal for the
localized Heisenberg Lie-Poisson bracket because `{x⁻¹, y} = -(x⁻¹)² * z ∉ (y)`. -/
theorem not_isPoissonIdeal_span_heisenbergY_away :
    let H := SymmetricAlgebra R (TauCeti.heisenberg R)
    let x : H := SymmetricAlgebra.ι R (TauCeti.heisenberg R) (TauCeti.heisenbergX R)
    let y : H := SymmetricAlgebra.ι R (TauCeti.heisenberg R) (TauCeti.heisenbergY R)
    let hB : (SymmetricAlgebra.liePoissonBracket R (TauCeti.heisenberg R)).IsPoissonBracket :=
      SymmetricAlgebra.isPoissonBracket_liePoissonBracket
    let J : Ideal (Localization.Away x) := Ideal.span {algebraMap H (Localization.Away x) y}
    ¬ (hB.localization (Submonoid.powers x) (Localization.Away x)).IsPoissonIdeal J ∧
      J ≠ ⊥ ∧ J ≠ ⊤ := by
  intro H x y hB J
  refine ⟨fun hJ ↦ ?_,
    span_away_ne_bot_and_ne_top (b₁ := 1) (c₁ := 0) (b₀ := 0) (c₀ := 1)
      (heisenbergEvalAlgHom_ι_Y R 1 1 0) (heisenbergEvalAlgHom_ι_Y R 1 0 1)⟩
  have hle : J ≤ RingHom.ker (heisenbergLiftAway R 0 1).toRingHom := by
    rw [Ideal.span_le]; rintro _ rfl
    change heisenbergLiftAway R 0 1 (algebraMap H (Localization.Away x) y) = 0
    rw [heisenbergLiftAway_algebraMap, heisenbergEvalAlgHom_ι_Y]
  have hker : heisenbergLiftAway R 0 1 (hB.localization (Submonoid.powers x) (Localization.Away x)
      (IsLocalization.Away.invSelf (S := Localization.Away x) x)
      (algebraMap H (Localization.Away x) y)) = 0 :=
    hle ((isPoissonIdeal_iff _ _).mp hJ _ _ (Ideal.subset_span rfl))
  rw [localization_away_heisenberg_invSelf_ιY R, map_mul, map_neg, map_pow,
    heisenbergLiftAway_invSelf, heisenbergLiftAway_algebraMap, heisenbergEvalAlgHom_ι_Z,
    one_pow, neg_one_mul] at hker
  exact neg_ne_zero.mpr one_ne_zero hker

/-- Non-vacuity and non-tautology witness for `IsPoissonBracket.isPoissonAlgHom_liftAlgHom_iff`:
over `[Nontrivial R]`, `Localization.Away x` of the Heisenberg Lie-Poisson algebra admits both a
Poisson `R`-algebra localization lift to `(R, 0)` and a non-Poisson `R`-algebra localization lift
to `(R, 0)`. -/
theorem exists_isPoissonAlgHom_and_not_isPoissonAlgHom_liftAlgHom :
    let H := SymmetricAlgebra R (TauCeti.heisenberg R)
    let x : H := SymmetricAlgebra.ι R (TauCeti.heisenberg R) (TauCeti.heisenbergX R)
    let hB : (SymmetricAlgebra.liePoissonBracket R (TauCeti.heisenberg R)).IsPoissonBracket :=
      SymmetricAlgebra.isPoissonBracket_liePoissonBracket
    (∃ (φ : H →ₐ[R] R) (hS : ∀ s : Submonoid.powers x, IsUnit (φ s)),
        IsPoissonAlgHom (hB.localization (Submonoid.powers x) (Localization.Away x)) 0
          (IsLocalization.liftAlgHom (S := Localization.Away x) hS)) ∧
      ∃ (φ : H →ₐ[R] R) (hS : ∀ s : Submonoid.powers x, IsUnit (φ s)),
        ¬ IsPoissonAlgHom (hB.localization (Submonoid.powers x) (Localization.Away x)) 0
          (IsLocalization.liftAlgHom (S := Localization.Away x) hS) := by
  intro H x hB
  refine ⟨⟨heisenbergEvalAlgHom R 1 0 0, isUnit_heisenbergEvalAlgHom_powers_X R 0 0, ?_⟩,
    ⟨heisenbergEvalAlgHom R 1 0 1, isUnit_heisenbergEvalAlgHom_powers_X R 0 1, ?_⟩⟩
  · rw [hB.isPoissonAlgHom_liftAlgHom_iff (Submonoid.powers x) (Localization.Away x)
      isPoissonBracket_zero]
    have hright : ∀ (v : TauCeti.heisenberg R) (g : H),
        heisenbergEvalAlgHom R 1 0 0
          (SymmetricAlgebra.liePoissonBracket R (TauCeti.heisenberg R)
            (SymmetricAlgebra.ι R (TauCeti.heisenberg R) v) g) = 0 := fun v g ↦ by
      induction g using SymmetricAlgebra.induction with
      | algebraMap _ => rw [hB.apply_algebraMap_right, map_zero]
      | ι w => rw [SymmetricAlgebra.liePoissonBracket_ι_ι, TauCeti.lie_eq_smul_heisenbergZ,
          map_smul, map_smul, heisenbergEvalAlgHom_ι_Z, smul_zero]
      | add _ _ ih₁ ih₂ => rw [map_add, map_add, ih₁, ih₂, add_zero]
      | mul _ _ ih₁ ih₂ =>
        rw [hB.leibniz_right, map_add, map_mul, map_mul, ih₁, ih₂, zero_mul, mul_zero, add_zero]
    rw [isPoissonAlgHom_iff]; intro f g; simp only [LinearMap.zero_apply]
    induction f using SymmetricAlgebra.induction with
    | algebraMap _ => rw [hB.apply_algebraMap_left, map_zero]
    | ι v => exact hright v g
    | add _ _ ih₁ ih₂ => rw [map_add, LinearMap.add_apply, map_add, ih₁, ih₂, add_zero]
    | mul _ _ ih₁ ih₂ =>
      rw [hB.leibniz_left, map_add, map_mul, map_mul, ih₁, ih₂, mul_zero, zero_mul, add_zero]
  · rw [hB.isPoissonAlgHom_liftAlgHom_iff (Submonoid.powers x) (Localization.Away x)
      isPoissonBracket_zero, isPoissonAlgHom_iff]
    intro h
    have hxy := h x (SymmetricAlgebra.ι R (TauCeti.heisenberg R) (TauCeti.heisenbergY R))
    simp only [x, SymmetricAlgebra.liePoissonBracket_ι_ι, TauCeti.lie_heisenbergX_heisenbergY,
      heisenbergEvalAlgHom_ι_Z, LinearMap.zero_apply] at hxy
    exact one_ne_zero hxy

end HeisenbergLocalizationWitnesses

end LinearMap
