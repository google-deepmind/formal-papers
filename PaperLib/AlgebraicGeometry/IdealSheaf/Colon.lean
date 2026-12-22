module

public import TauCeti.AlgebraicGeometry.EffectiveCartierDivisor.Subtraction
public import TauCeti.AlgebraicGeometry.IdealSheaf.Colon

public import PaperLib.AlgebraicGeometry.IdealSheaf.FiniteType

import TauCeti.AlgebraicGeometry.IdealSheaf.Comap
import TauCeti.RingTheory.Ideal.Colon

/-!
# Annihilator, Saturation, Schematic Closure, and Effective Cartier Residuals for Ideal Sheaves

Building on the quasi-coherent colon ideal sheaf `I.colon J` from
`TauCeti.AlgebraicGeometry.IdealSheaf.Colon`, this module defines the annihilator ideal sheaf
`I.annihilator` and saturation ideal sheaf `I.saturation J`, and establishes:

1. **Residuated commutative quantale complements**: arbitrary-suprema distributivity of ideal-sheaf
   multiplication (`iSup_mul`, `mul_iSup`, `sSup_mul`, `mul_sSup`), annihilator adjunction and
   lattice laws (`le_annihilator_iff`, `annihilator_mul`, `mul_annihilator`, `annihilator_anti`),
   one-sided monotonicity/antitonicity (`colon_mono_left`, `colon_anti_right`), and right
   commutativity (`colon_comm_right`).
2. **Finite-type affine evaluation and `Spec R` formulas**: sectionwise evaluation on affine opens
   whenever `J.sheaf.IsFiniteType` (`ideal_colon_of_isFiniteType_sheaf`,
   `ideal_annihilator_of_isFiniteType_sheaf`) and global-section formulas on affine schemes and
   `Spec R` (`ofIdealTop_annihilator_of_isAffine`, `ofIdealTop_colon_map_ΓSpecIso_inv`,
   `ofIdealTop_annihilator_map_ΓSpecIso_inv`).
3. **Effective Cartier residual characterization and order reflection**: for any effective Cartier
   divisor ideal sheaf `D`, `I ≤ D ↔ I = D * I.colon D` (`IsEffectiveCartier.le_iff_eq_mul_colon`)
   and order reflection `D * K₁ ≤ D * K₂ ↔ K₁ ≤ K₂` (`IsEffectiveCartier.mul_le_mul_iff_right`,
   `IsEffectiveCartier.mul_le_mul_iff_left`).
4. **Saturation idempotence, schematic closure, and arithmetic witnesses**: under
   `[J.sheaf.IsFiniteType]`, saturation evaluates on affine opens as the ascending union of
   `I(U) : J(U)^n` (`coe_ideal_saturation_of_isFiniteType_sheaf`), stabilizes under further colon
   division and saturation (`saturation_colon_self_of_isFiniteType_sheaf`,
   `saturation_idem_of_isFiniteType_sheaf`), and cuts out the schematic closure of the restriction
   of `V(I)` to `X \ Supp(J)` (`map_comap_compl_ι_eq_saturation`,
   `ker_compl_ι_eq_bot_saturation`). On `Spec (.of ℤ)`, the ideals `(12)` and `(2)` exhibit the
   strict four-step chain `(12) < (12 : 2) = (6) < (12 : 2^∞) = (3) < ⊤`.

## Main declarations

* `AlgebraicGeometry.Scheme.IdealSheafData.annihilator`,
  `AlgebraicGeometry.Scheme.IdealSheafData.saturation`: annihilator and saturation ideal sheaves
  on a scheme.
* `AlgebraicGeometry.Scheme.IdealSheafData.le_annihilator_iff`,
  `AlgebraicGeometry.Scheme.IdealSheafData.iSup_mul`,
  `AlgebraicGeometry.Scheme.IdealSheafData.mul_iSup`,
  `AlgebraicGeometry.Scheme.IdealSheafData.sSup_mul`,
  `AlgebraicGeometry.Scheme.IdealSheafData.mul_sSup`,
  `AlgebraicGeometry.Scheme.IdealSheafData.colon_comm_right`: additional quantale and annihilator
  laws.
* `AlgebraicGeometry.Scheme.IdealSheafData.ideal_colon_of_isFiniteType_sheaf`,
  `AlgebraicGeometry.Scheme.IdealSheafData.ideal_annihilator_of_isFiniteType_sheaf`,
  `AlgebraicGeometry.Scheme.IdealSheafData.ofIdealTop_annihilator_of_isAffine`,
  `AlgebraicGeometry.Scheme.IdealSheafData.ofIdealTop_colon_map_ΓSpecIso_inv`,
  `AlgebraicGeometry.Scheme.IdealSheafData.ofIdealTop_annihilator_map_ΓSpecIso_inv`: finite-type
  affine evaluation and `Spec` formulas.
* `AlgebraicGeometry.Scheme.IdealSheafData.IsEffectiveCartier.le_iff_eq_mul_colon`,
  `AlgebraicGeometry.Scheme.IdealSheafData.IsEffectiveCartier.mul_le_mul_iff_right`,
  `AlgebraicGeometry.Scheme.IdealSheafData.IsEffectiveCartier.mul_le_mul_iff_left`: residual
  containment characterization and order reflection for effective Cartier divisors.
* `AlgebraicGeometry.Scheme.IdealSheafData.ideal_saturation_of_isFiniteType_sheaf`,
  `AlgebraicGeometry.Scheme.IdealSheafData.coe_ideal_saturation_of_isFiniteType_sheaf`,
  `AlgebraicGeometry.Scheme.IdealSheafData.ofIdealTop_saturation_of_isAffine`,
  `AlgebraicGeometry.Scheme.IdealSheafData.ofIdealTop_saturation_map_ΓSpecIso_inv`,
  `AlgebraicGeometry.Scheme.IdealSheafData.bot_saturation_ofIdealTop_map_ΓSpecIso_inv`,
  `AlgebraicGeometry.Scheme.IdealSheafData.saturation_colon_self_of_isFiniteType_sheaf`,
  `AlgebraicGeometry.Scheme.IdealSheafData.saturation_idem_of_isFiniteType_sheaf`,
  `AlgebraicGeometry.Scheme.IdealSheafData.map_comap_compl_ι_eq_saturation`,
  `AlgebraicGeometry.Scheme.IdealSheafData.ker_compl_ι_eq_bot_saturation`,
  `AlgebraicGeometry.Scheme.IdealSheafData.ker_compl_ι_eq_iSup_annihilator_pow`,
  `AlgebraicGeometry.Scheme.IdealSheafData.ker_opens_ι_eq_bot_saturation_of_eq_compl`: saturation
  evaluation, idempotence, and schematic-closure / complement-kernel formulas.
* `AlgebraicGeometry.Scheme.IdealSheafData.instNontrivialIdealSheafDataSpecInt`,
  `AlgebraicGeometry.Scheme.IdealSheafData.colon_ofIdealTop_span_twelve_span_two_int`,
  `AlgebraicGeometry.Scheme.IdealSheafData.saturation_ofIdealTop_span_twelve_span_two_int`,
  `AlgebraicGeometry.Scheme.IdealSheafData.strict_chain_colon_saturation_span_twelve_span_two_int`:
  explicit nontrivial arithmetic witnesses on `Spec (.of ℤ)`.
-/

public section

open CategoryTheory Opposite TopologicalSpace

private lemma map_ringEquiv_colon {A B : Type*} [CommSemiring A] [CommSemiring B]
    (e : A ≃+* B) (I J : Ideal A) :
    (I.colon (J : Set A)).map e.toRingHom =
      (I.map e.toRingHom).colon (J.map e.toRingHom : Set B) := by
  refine le_antisymm ?_ ?_
  · rw [Ideal.le_colon_iff, ← Ideal.map_mul]
    exact Ideal.map_mono (Ideal.le_colon_iff.mp le_rfl)
  · intro b hb
    rw [Ideal.mem_map_iff_of_surjective e.toRingHom e.surjective]
    refine ⟨e.symm b, Submodule.mem_colon.mpr fun a ha ↦ ?_, e.apply_symm_apply b⟩
    have hmem : b * e a ∈ I.map e.toRingHom :=
      Submodule.mem_colon.mp hb (e a) (Ideal.mem_map_of_mem e.toRingHom ha)
    obtain ⟨c, hc, hce⟩ := (Ideal.mem_map_iff_of_surjective e.toRingHom e.surjective).mp hmem
    have hca : c = e.symm b * a :=
      e.injective (by simpa [map_mul, e.apply_symm_apply] using hce)
    change e.symm b * a ∈ I
    exact hca ▸ hc

namespace AlgebraicGeometry.Scheme.IdealSheafData

universe u

section DefsAndQuantale

variable {X : Scheme.{u}}

/-! ### Definitions of annihilator and saturation ideal sheaves -/

/-- The annihilator ideal sheaf `(0 : I)` of a quasi-coherent ideal sheaf `I` on `X`. -/
noncomputable def annihilator (I : X.IdealSheafData) : X.IdealSheafData :=
  (⊥ : X.IdealSheafData).colon I

/-- Definitional characterization of `annihilator` as `(⊥ : X.IdealSheafData).colon I`. -/
theorem annihilator_def (I : X.IdealSheafData) :
    I.annihilator = (⊥ : X.IdealSheafData).colon I := by
  rw [annihilator]

/-- On every affine open `U ⊆ X`, the component ideal of `I.annihilator` is contained in
`(I.ideal U).annihilator`. -/
theorem ideal_annihilator_le (I : X.IdealSheafData) (U : X.affineOpens) :
    I.annihilator.ideal U ≤ (I.ideal U).annihilator :=
  (ideal_colon_le ⊥ I U).trans_eq Submodule.bot_colon

/-- The saturation ideal sheaf `(I : J^∞) = ⨆ n : ℕ, I.colon (J ^ n)` of `I` with respect to `J`
on `X`. -/
noncomputable def saturation (I J : X.IdealSheafData) : X.IdealSheafData :=
  ⨆ n : ℕ, I.colon (J ^ n)

/-- Definitional characterization of `saturation` as `⨆ n : ℕ, I.colon (J ^ n)`. -/
theorem saturation_def (I J : X.IdealSheafData) :
    I.saturation J = ⨆ n : ℕ, I.colon (J ^ n) := by
  rw [saturation]

/-! ### Additional quantale and annihilator laws -/

/-- Commuted counit of colon residuation: `J · (I : J) ≤ I`. -/
theorem mul_colon_le (I J : X.IdealSheafData) : J * I.colon J ≤ I :=
  (mul_comm J (I.colon J)).trans_le (colon_mul_le I J)

/-- An ideal sheaf `K` lies in `I.annihilator` if and only if `K * I = ⊥`. -/
@[simp, grind =]
theorem le_annihilator_iff {I K : X.IdealSheafData} : K ≤ I.annihilator ↔ K * I = ⊥ := by
  rw [annihilator_def, le_colon_iff, le_bot_iff]

/-- Multiplying `I.annihilator` on the right by `I` gives `⊥`. -/
@[simp, grind =]
theorem annihilator_mul (I : X.IdealSheafData) : I.annihilator * I = ⊥ :=
  le_annihilator_iff.mp le_rfl

/-- Multiplying `I` on the right by `I.annihilator` gives `⊥`. -/
@[simp, grind =]
theorem mul_annihilator (I : X.IdealSheafData) : I * I.annihilator = ⊥ :=
  (mul_comm I I.annihilator).trans (annihilator_mul I)

/-- The annihilator of the zero ideal sheaf `⊥` is `⊤`. -/
@[simp, grind =]
theorem annihilator_bot : (⊥ : X.IdealSheafData).annihilator = ⊤ :=
  colon_bot ⊥

/-- The annihilator of the unit ideal sheaf `⊤` is `⊥`. -/
@[simp, grind =]
theorem annihilator_top : (⊤ : X.IdealSheafData).annihilator = ⊥ := by
  rw [annihilator_def, colon_top]

/-- The annihilator of `I` equals `⊤` if and only if `I = ⊥`. -/
@[simp, grind =]
theorem annihilator_eq_top_iff {I : X.IdealSheafData} : I.annihilator = ⊤ ↔ I = ⊥ := by
  rw [annihilator_def, colon_eq_top_iff, le_bot_iff]

/-- Colon formation is monotone in its first argument. -/
theorem colon_mono_left {I₁ I₂ : X.IdealSheafData} (h : I₁ ≤ I₂) (J : X.IdealSheafData) :
    I₁.colon J ≤ I₂.colon J :=
  colon_mono h le_rfl

/-- Colon formation is antitone in its second argument. -/
theorem colon_anti_right (I : X.IdealSheafData) {J₁ J₂ : X.IdealSheafData} (h : J₁ ≤ J₂) :
    I.colon J₂ ≤ I.colon J₁ :=
  colon_mono le_rfl h

/-- Taking the annihilator reverses inclusions of ideal sheaves. -/
theorem annihilator_anti {I₁ I₂ : X.IdealSheafData} (h : I₁ ≤ I₂) :
    I₂.annihilator ≤ I₁.annihilator :=
  colon_anti_right ⊥ h

/-- Ideal-sheaf multiplication distributes on the right over arbitrary indexed suprema. -/
theorem iSup_mul {ι : Sort*} (I : ι → X.IdealSheafData) (J : X.IdealSheafData) :
    (⨆ i, I i) * J = ⨆ i, I i * J :=
  (gc_mul_colon J).l_iSup

/-- Ideal-sheaf multiplication distributes on the left over arbitrary indexed suprema. -/
theorem mul_iSup {ι : Sort*} (I : X.IdealSheafData) (J : ι → X.IdealSheafData) :
    I * (⨆ i, J i) = ⨆ i, I * J i := by
  rw [mul_comm, iSup_mul]
  exact iSup_congr fun i ↦ mul_comm (J i) I

/-- Ideal-sheaf multiplication distributes on the right over arbitrary set suprema. -/
theorem sSup_mul (S : Set X.IdealSheafData) (J : X.IdealSheafData) :
    sSup S * J = ⨆ I ∈ S, I * J :=
  (gc_mul_colon J).l_sSup

/-- Ideal-sheaf multiplication distributes on the left over arbitrary set suprema. -/
theorem mul_sSup (I : X.IdealSheafData) (S : Set X.IdealSheafData) :
    I * sSup S = ⨆ J ∈ S, I * J := by
  rw [mul_comm, sSup_mul]
  exact iSup_congr fun J ↦ iSup_congr fun _ ↦ mul_comm J I

/-- Right arguments of iterated colon division commute. -/
theorem colon_comm_right (I J₁ J₂ : X.IdealSheafData) :
    (I.colon J₁).colon J₂ = (I.colon J₂).colon J₁ := by
  rw [← colon_mul, mul_comm, colon_mul]

end DefsAndQuantale

section AffineAndOpen

variable {X : Scheme.{u}}

/-! ### Finite-type affine evaluation and `Spec` compatibility -/

/-- When `J.sheaf` is of finite type on `X`, the colon ideal sheaf `I.colon J` evaluates
sectionwise on every affine open `U ⊆ X` as `(I.ideal U).colon (J.ideal U)`. -/
@[simp, grind =]
theorem ideal_colon_of_isFiniteType_sheaf (I J : X.IdealSheafData) [J.sheaf.IsFiniteType]
    (U : X.affineOpens) :
    (I.colon J).ideal U = (I.ideal U).colon (J.ideal U) :=
  ideal_colon I J (fg_ideal_of_isFiniteType_sheaf J) U

/-- When `I.sheaf` is of finite type on `X`, the annihilator ideal sheaf `I.annihilator` evaluates
sectionwise on every affine open `U ⊆ X` as `(I.ideal U).annihilator`. -/
@[simp, grind =]
theorem ideal_annihilator_of_isFiniteType_sheaf (I : X.IdealSheafData) [I.sheaf.IsFiniteType]
    (U : X.affineOpens) :
    I.annihilator.ideal U = (I.ideal U).annihilator := by
  rw [annihilator_def, ideal_colon_of_isFiniteType_sheaf, ideal_bot, Pi.bot_apply,
    Submodule.bot_colon]

/-- On an affine scheme `X`, `ofIdealTop` commutes with taking annihilators for any ideal `J` of
global sections. -/
theorem ofIdealTop_annihilator_of_isAffine [IsAffine X] (J : Ideal Γ(X, ⊤)) :
    (ofIdealTop J).annihilator = ofIdealTop J.annihilator := by
  have hbot : (⊥ : X.IdealSheafData) = ofIdealTop ⊥ :=
    ((ofIdealTop_eq_bot_iff ⊥).mpr rfl).symm
  rw [annihilator_def, hbot, ofIdealTop_colon_ofIdealTop, Submodule.bot_colon]

/-- On `Spec R`, colon division of ideal sheaves associated to ideals `I, J : Ideal R` via
`(Scheme.ΓSpecIso R).inv.hom` corresponds to the colon ideal `I.colon (J : Set R)`. -/
theorem ofIdealTop_colon_map_ΓSpecIso_inv {R : CommRingCat.{u}} (I J : Ideal R) :
    (ofIdealTop (I.map (Scheme.ΓSpecIso R).inv.hom)).colon
        (ofIdealTop (J.map (Scheme.ΓSpecIso R).inv.hom)) =
      ofIdealTop ((I.colon (J : Set R)).map (Scheme.ΓSpecIso R).inv.hom) := by
  let e : R ≃+* Γ(Spec R, ⊤) := (Scheme.ΓSpecIso R).symm.commRingCatIsoToRingEquiv
  have he : (Scheme.ΓSpecIso R).inv.hom = e.toRingHom := rfl
  rw [he, ofIdealTop_colon_ofIdealTop, ← map_ringEquiv_colon e I J]

/-- On `Spec R`, the annihilator of the ideal sheaf associated to `J : Ideal R` corresponds to the
ring-level annihilator `J.annihilator`. -/
theorem ofIdealTop_annihilator_map_ΓSpecIso_inv {R : CommRingCat.{u}} (J : Ideal R) :
    (ofIdealTop (J.map (Scheme.ΓSpecIso R).inv.hom)).annihilator =
      ofIdealTop (J.annihilator.map (Scheme.ΓSpecIso R).inv.hom) := by
  have hbot : (⊥ : (Spec R).IdealSheafData) =
      ofIdealTop ((⊥ : Ideal R).map (Scheme.ΓSpecIso R).inv.hom) := by
    rw [Ideal.map_bot, eq_comm, ofIdealTop_eq_bot_iff]
  rw [annihilator_def, hbot, ofIdealTop_colon_map_ΓSpecIso_inv, Submodule.bot_colon]

end AffineAndOpen

section EffectiveCartier

variable {X : Scheme.{u}}

/-! ### Effective Cartier residual characterization and order reflection -/

/-- For an effective Cartier divisor ideal sheaf `D` on `X`, an ideal sheaf `I` satisfies `I ≤ D`
if and only if `I = D * I.colon D`. -/
theorem IsEffectiveCartier.le_iff_eq_mul_colon {D : X.IdealSheafData} (hD : D.IsEffectiveCartier)
    {I : X.IdealSheafData} :
    I ≤ D ↔ I = D * I.colon D := by
  rw [← inf_eq_left, inf_eq_colon_mul I D hD.locallyPrincipal, mul_comm, eq_comm]

/-- Left multiplication by an effective Cartier divisor ideal sheaf `D` reflects the partial order:
`D * K₁ ≤ D * K₂ ↔ K₁ ≤ K₂`. -/
theorem IsEffectiveCartier.mul_le_mul_iff_right {D : X.IdealSheafData} (hD : D.IsEffectiveCartier)
    {K₁ K₂ : X.IdealSheafData} :
    D * K₁ ≤ D * K₂ ↔ K₁ ≤ K₂ := by
  rw [mul_comm D K₁, ← le_colon_iff, hD.mul_colon_cancel_left]

/-- Right multiplication by an effective Cartier divisor ideal sheaf `D` reflects the partial
order: `K₁ * D ≤ K₂ * D ↔ K₁ ≤ K₂`. -/
theorem IsEffectiveCartier.mul_le_mul_iff_left {D : X.IdealSheafData} (hD : D.IsEffectiveCartier)
    {K₁ K₂ : X.IdealSheafData} :
    K₁ * D ≤ K₂ * D ↔ K₁ ≤ K₂ := by
  rw [← le_colon_iff, hD.mul_colon_cancel_right]

end EffectiveCartier

section Saturation

variable {X : Scheme.{u}}

/-! ### Saturation, idempotence, and the geometric schematic-closure identity -/

/-- The ascending sequence `n ↦ I.colon (J ^ n)` of iterated colon ideal sheaves is monotone on
`ℕ`. -/
theorem monotone_colon_pow (I J : X.IdealSheafData) :
    Monotone fun n : ℕ ↦ I.colon (J ^ n) :=
  fun _ _ hmn ↦ colon_anti_right I fun _ ↦ Ideal.pow_le_pow_right hmn

/-- Every stage `I.colon (J ^ n)` is contained in `I.saturation J`. -/
theorem colon_pow_le_saturation (I J : X.IdealSheafData) (n : ℕ) :
    I.colon (J ^ n) ≤ I.saturation J :=
  le_iSup (fun m : ℕ ↦ I.colon (J ^ m)) n

/-- Every ideal sheaf `I` is contained in its saturation `I.saturation J`. -/
theorem le_saturation (I J : X.IdealSheafData) : I ≤ I.saturation J := by
  calc
    I = I.colon (J ^ 0) := by rw [pow_zero, one_eq_top, colon_top]
    _ ≤ I.saturation J := colon_pow_le_saturation I J 0

/-- The single-step colon ideal sheaf `I.colon J` is contained in `I.saturation J`. -/
theorem colon_le_saturation (I J : X.IdealSheafData) : I.colon J ≤ I.saturation J := by
  calc
    I.colon J = I.colon (J ^ 1) := by rw [pow_one]
    _ ≤ I.saturation J := colon_pow_le_saturation I J 1

/-- Saturating an ideal sheaf by `⊤` leaves it unchanged. -/
@[simp, grind =]
theorem saturation_top (I : X.IdealSheafData) : I.saturation ⊤ = I := by
  rw [saturation_def]
  simp_rw [← one_eq_top, one_pow, one_eq_top, colon_top]
  exact iSup_const

/-- Saturating any ideal sheaf by `⊥` yields `⊤`. -/
@[simp, grind =]
theorem saturation_bot (I : X.IdealSheafData) : I.saturation ⊥ = ⊤ :=
  eq_top_iff.mpr ((colon_bot I).symm.trans_le (colon_le_saturation I ⊥))

/-- Saturating `⊤` by any ideal sheaf yields `⊤`. -/
@[simp, grind =]
theorem top_saturation (J : X.IdealSheafData) : (⊤ : X.IdealSheafData).saturation J = ⊤ :=
  eq_top_iff.mpr (le_saturation ⊤ J)

/-- When `J.sheaf` is of finite type on `X`, the saturation ideal sheaf `I.saturation J` evaluates
on each affine open `U ⊆ X` as `⨆ n : ℕ, (I.ideal U).colon (J.ideal U ^ n)`. -/
theorem ideal_saturation_of_isFiniteType_sheaf (I J : X.IdealSheafData) [J.sheaf.IsFiniteType]
    (U : X.affineOpens) :
    (I.saturation J).ideal U =
      ⨆ n : ℕ, (I.ideal U).colon ((J.ideal U ^ n : Ideal Γ(X, U)) : Set Γ(X, U)) := by
  have hFT (n : ℕ) : (J ^ n).sheaf.IsFiniteType := isFiniteType_sheaf_pow J n
  rw [saturation_def, ideal_iSup, iSup_apply]
  exact iSup_congr fun n ↦ by
    rw [ideal_colon_of_isFiniteType_sheaf, ideal_pow, Pi.pow_apply]

/-- When `J.sheaf` is of finite type on `X`, the carrier set of `(I.saturation J).ideal U` on any
affine open `U ⊆ X` equals the ascending set-theoretic union of
`(I.ideal U).colon (J.ideal U ^ n)`. -/
theorem coe_ideal_saturation_of_isFiniteType_sheaf (I J : X.IdealSheafData) [J.sheaf.IsFiniteType]
    (U : X.affineOpens) :
    ((I.saturation J).ideal U : Set Γ(X, U)) =
      ⋃ n : ℕ,
        ((I.ideal U).colon ((J.ideal U ^ n : Ideal Γ(X, U)) : Set Γ(X, U)) : Set Γ(X, U)) := by
  rw [ideal_saturation_of_isFiniteType_sheaf]
  have hmono : Monotone fun n : ℕ ↦
      (I.ideal U).colon ((J.ideal U ^ n : Ideal Γ(X, U)) : Set Γ(X, U)) :=
    fun _ _ hmn ↦ Submodule.colon_mono le_rfl (Ideal.pow_le_pow_right hmn)
  exact Submodule.coe_iSup_of_directed _ hmono.directed_le

/-- On an affine scheme `X`, `ofIdealTop` commutes with saturation for arbitrary ideals
`I, J : Ideal Γ(X, ⊤)` of global sections. -/
theorem ofIdealTop_saturation_of_isAffine [IsAffine X] (I J : Ideal Γ(X, ⊤)) :
    (ofIdealTop I).saturation (ofIdealTop J) =
      ofIdealTop (⨆ n : ℕ, I.colon ((J ^ n : Ideal Γ(X, ⊤)) : Set Γ(X, ⊤))) := by
  rw [saturation_def]
  simp_rw [← ofIdealTop_pow, ofIdealTop_colon_ofIdealTop, ← equivOfIsAffine_symm_apply]
  exact (equivOfIsAffine.symm.toOrderIso.map_iSup _).symm

/-- On `Spec R`, saturation of ideal sheaves associated to ideals `I, J : Ideal R` via
`(Scheme.ΓSpecIso R).inv.hom` corresponds to the ring-level saturation ideal
`⨆ n : ℕ, I.colon (J ^ n)`. -/
theorem ofIdealTop_saturation_map_ΓSpecIso_inv {R : CommRingCat.{u}} (I J : Ideal R) :
    (ofIdealTop (I.map (Scheme.ΓSpecIso R).inv.hom)).saturation
        (ofIdealTop (J.map (Scheme.ΓSpecIso R).inv.hom)) =
      ofIdealTop ((⨆ n : ℕ, I.colon ((J ^ n : Ideal R) : Set R)).map
        (Scheme.ΓSpecIso R).inv.hom) := by
  let e : R ≃+* Γ(Spec R, ⊤) := (Scheme.ΓSpecIso R).symm.commRingCatIsoToRingEquiv
  have he : (Scheme.ΓSpecIso R).inv.hom = e.toRingHom := rfl
  rw [ofIdealTop_saturation_of_isAffine, he, Ideal.map_iSup]
  congr 1
  exact iSup_congr fun n ↦ by
    rw [← Ideal.map_pow, ← map_ringEquiv_colon e I (J ^ n)]

/-- On `Spec R`, saturating `⊥` with respect to the ideal sheaf associated to `J : Ideal R` yields
the ideal sheaf associated to `⨆ n : ℕ, (J ^ n).annihilator`. -/
theorem bot_saturation_ofIdealTop_map_ΓSpecIso_inv {R : CommRingCat.{u}} (J : Ideal R) :
    (⊥ : (Spec R).IdealSheafData).saturation (ofIdealTop (J.map (Scheme.ΓSpecIso R).inv.hom)) =
      ofIdealTop ((⨆ n : ℕ, (J ^ n).annihilator).map (Scheme.ΓSpecIso R).inv.hom) := by
  have hbot : (⊥ : (Spec R).IdealSheafData) =
      ofIdealTop ((⊥ : Ideal R).map (Scheme.ΓSpecIso R).inv.hom) := by
    rw [Ideal.map_bot, eq_comm, ofIdealTop_eq_bot_iff]
  rw [hbot, ofIdealTop_saturation_map_ΓSpecIso_inv]
  simp_rw [Submodule.bot_colon]

/-- When `J.sheaf` is of finite type on `X`, saturating `I` with respect to `J` stabilizes under
further colon division by `J`. -/
@[simp, grind =]
theorem saturation_colon_self_of_isFiniteType_sheaf (I J : X.IdealSheafData)
    [J.sheaf.IsFiniteType] :
    (I.saturation J).colon J = I.saturation J := by
  refine le_antisymm (fun U r hr ↦ ?_) (le_colon (I.saturation J) J)
  classical
  rw [ideal_colon_of_isFiniteType_sheaf] at hr
  obtain ⟨s, hs⟩ := fg_ideal_of_isFiniteType_sheaf J U
  have hgen (g : s) : ∃ n : ℕ,
      r * g.val ∈ (I.ideal U).colon ((J.ideal U ^ n : Ideal Γ(X, U)) : Set Γ(X, U)) := by
    have hmem : r * g.val ∈ ((I.saturation J).ideal U : Set Γ(X, U)) :=
      Submodule.mem_colon.mp hr g.val (hs ▸ Ideal.subset_span g.property)
    rw [coe_ideal_saturation_of_isFiniteType_sheaf, Set.mem_iUnion] at hmem
    exact hmem
  choose n hn using hgen
  let N : ℕ := s.attach.sup n
  have hrN : r ∈ ((I.ideal U).colon ((J.ideal U ^ N : Ideal Γ(X, U)) : Set Γ(X, U))).colon
      (J.ideal U : Set Γ(X, U)) := by
    have hJspan : (J.ideal U : Set Γ(X, U)) = (Ideal.span (s : Set Γ(X, U)) : Set Γ(X, U)) :=
      congrArg SetLike.coe hs.symm
    rw [hJspan, Ideal.colon_span, Submodule.mem_colon]
    intro b hb
    let g : s := ⟨b, hb⟩
    have hle : n g ≤ N := Finset.le_sup (Finset.mem_attach s g)
    exact Submodule.colon_mono le_rfl (Ideal.pow_le_pow_right hle) (hn g)
  have hrN1 : r ∈ (I.ideal U).colon ((J.ideal U ^ (N + 1) : Ideal Γ(X, U)) : Set Γ(X, U)) := by
    have hspan : Ideal.span {r} * J.ideal U * J.ideal U ^ N ≤ I.ideal U :=
      Ideal.le_colon_iff.mp (Ideal.le_colon_iff.mp ((Ideal.span_singleton_le_iff_mem _).mpr hrN))
    rw [mul_assoc, ← pow_succ'] at hspan
    exact (Ideal.span_singleton_le_iff_mem _).mp (Ideal.le_colon_iff.mpr hspan)
  rw [ideal_saturation_of_isFiniteType_sheaf]
  exact le_iSup
    (fun m : ℕ ↦ (I.ideal U).colon ((J.ideal U ^ m : Ideal Γ(X, U)) : Set Γ(X, U))) (N + 1) hrN1

/-- When `J.sheaf` is of finite type on `X`, saturation with respect to `J` is idempotent. -/
@[simp, grind =]
theorem saturation_idem_of_isFiniteType_sheaf (I J : X.IdealSheafData) [J.sheaf.IsFiniteType] :
    (I.saturation J).saturation J = I.saturation J := by
  have hpow (n : ℕ) : (I.saturation J).colon (J ^ n) = I.saturation J := by
    induction n with
    | zero => rw [pow_zero, one_eq_top, colon_top]
    | succ n ih => rw [pow_succ, colon_mul, ih, saturation_colon_self_of_isFiniteType_sheaf]
  rw [saturation_def]
  simp_rw [hpow]
  exact iSup_const

private lemma ideal_le_of_comap_ι_le {K L : X.IdealSheafData} (B : X.affineOpens)
    (h : K.comap B.val.ι ≤ L.comap B.val.ι) :
    K.ideal B ≤ L.ideal B := by
  rw [comap_ι_eq_ofIdealTop, comap_ι_eq_ofIdealTop, ← equivOfIsAffine_symm_apply,
    ← equivOfIsAffine_symm_apply, map_le_map_iff, Ideal.map_le_iff_le_comap,
    Ideal.comap_map_of_bijective _ (ConcreteCategory.bijective_of_isIso B.val.topIso.inv)] at h
  exact h

/-- **Geometric schematic-closure identity for saturation.** When `J.sheaf` is of finite type on
`X`, pushing forward the restriction of any ideal sheaf `I` along the open complement immersion
`Scheme.Opens.ι J.support.compl : X \ Supp(J) ⟶ X` yields the saturation `I.saturation J`. -/
theorem map_comap_compl_ι_eq_saturation (I J : X.IdealSheafData) [J.sheaf.IsFiniteType] :
    (I.comap (Scheme.Opens.ι J.support.compl)).map (Scheme.Opens.ι J.support.compl) =
      I.saturation J := by
  let j := Scheme.Opens.ι J.support.compl
  refine le_antisymm (fun U s hs ↦ ?_) ?_
  · have hrad : J.ideal U ≤ ((I.ideal U).colon {s}).radical := by
      intro f hf
      let B : X.affineOpens := X.affineBasicOpen f
      have hbf : B.val ≤ J.support.compl := by
        intro x hx
        have hx' : x ∈ X.basicOpen f := hx
        have hxU : x ∈ U.val := X.basicOpen_le f hx'
        change x ∉ J.support
        rw [J.mem_support_iff_of_mem hxU, X.mem_zeroLocus_iff]
        exact fun hall ↦ hall f hf hx'
      have hcomap : ((I.comap j).map j).comap B.val.ι ≤ I.comap B.val.ι := by
        calc
          ((I.comap j).map j).comap B.val.ι
              = ((I.comap j).map j).comap (X.homOfLE hbf ≫ j) := by rw [X.homOfLE_ι hbf]
          _ = (((I.comap j).map j).comap j).comap (X.homOfLE hbf) := comap_comp _ _ _
          _ ≤ (I.comap j).comap (X.homOfLE hbf) := comap_mono _ (comap_map_le _ _)
          _ = I.comap (X.homOfLE hbf ≫ j) := (comap_comp _ _ _).symm
          _ = I.comap B.val.ι := by rw [X.homOfLE_ι hbf]
      have hideal : ((I.comap j).map j).ideal B ≤ I.ideal B :=
        ideal_le_of_comap_ι_le B hcomap
      have hsB : algebraMap Γ(X, U) Γ(X, X.basicOpen f) s ∈
          (I.ideal U).map (algebraMap Γ(X, U) Γ(X, X.basicOpen f)) := by
        have halg : (X.presheaf.map (homOfLE (X.basicOpen_le f)).op).hom =
            algebraMap Γ(X, U) Γ(X, X.basicOpen f) := rfl
        rw [← halg, I.map_ideal_basicOpen U f]
        exact hideal ((((I.comap j).map j).map_ideal_basicOpen U f).symm ▸
          Ideal.mem_map_of_mem _ hs)
      have := U.property.isLocalization_basicOpen f
      rw [← IsLocalization.mk'_one (M := .powers f) Γ(X, X.basicOpen f) s,
        IsLocalization.mk'_mem_map_algebraMap_iff (.powers f) Γ(X, X.basicOpen f)] at hsB
      obtain ⟨_, ⟨n, rfl⟩, hmn⟩ := hsB
      exact ⟨n, Submodule.mem_colon_singleton.mpr hmn⟩
    obtain ⟨M, hM⟩ :=
      Ideal.exists_pow_le_of_le_radical_of_fg hrad (fg_ideal_of_isFiniteType_sheaf J U)
    have hsM : s ∈ (I.ideal U).colon ((J.ideal U ^ M : Ideal Γ(X, U)) : Set Γ(X, U)) :=
      Submodule.mem_colon.mpr fun y hy ↦ by
        change s * y ∈ I.ideal U
        rw [mul_comm]
        exact Submodule.mem_colon_singleton.mp (hM hy)
    rw [ideal_saturation_of_isFiniteType_sheaf]
    exact le_iSup
      (fun m : ℕ ↦ (I.ideal U).colon ((J.ideal U ^ m : Ideal Γ(X, U)) : Set Γ(X, U))) M hsM
  · have hJtop : J.comap j = ⊤ :=
      (comap_eq_top_iff J j).mpr (Opens.ext (Set.eq_univ_of_forall fun x ↦ x.property))
    rw [saturation_def]
    refine iSup_le fun n ↦ le_map_iff_comap_le.mpr ?_
    calc
      (I.colon (J ^ n)).comap j
          = (I.colon (J ^ n)).comap j * ⊤ := (mul_top _).symm
      _ = (I.colon (J ^ n)).comap j * (J.comap j) ^ n := by rw [hJtop, ← one_eq_top, one_pow]
      _ = (I.colon (J ^ n)).comap j * (J ^ n).comap j := by rw [comap_pow]
      _ = (I.colon (J ^ n) * J ^ n).comap j := (comap_mul _ _ j).symm
      _ ≤ I.comap j := comap_mono j (colon_mul_le I (J ^ n))

/-- When `J.sheaf` is of finite type on `X`, the kernel ideal sheaf of the open complement
immersion `Scheme.Opens.ι J.support.compl` equals `(⊥ : X.IdealSheafData).saturation J`. -/
theorem ker_compl_ι_eq_bot_saturation (J : X.IdealSheafData) [J.sheaf.IsFiniteType] :
    (Scheme.Opens.ι J.support.compl).ker = (⊥ : X.IdealSheafData).saturation J := by
  rw [← map_bot, ← comap_bot (Scheme.Opens.ι J.support.compl), map_comap_compl_ι_eq_saturation]

/-- When `J.sheaf` is of finite type on `X`, the kernel ideal sheaf of
`Scheme.Opens.ι J.support.compl` equals the ascending supremum `⨆ n : ℕ, (J ^ n).annihilator`. -/
theorem ker_compl_ι_eq_iSup_annihilator_pow (J : X.IdealSheafData) [J.sheaf.IsFiniteType] :
    (Scheme.Opens.ι J.support.compl).ker = ⨆ n : ℕ, (J ^ n).annihilator := by
  rw [ker_compl_ι_eq_bot_saturation, saturation_def]
  rfl

/-- Convenience transport of `ker_compl_ι_eq_bot_saturation` to any open subscheme `W : X.Opens`
equal to `J.support.compl`. -/
theorem ker_opens_ι_eq_bot_saturation_of_eq_compl {W : X.Opens} (J : X.IdealSheafData)
    [J.sheaf.IsFiniteType] (hW : W = J.support.compl) :
    W.ι.ker = (⊥ : X.IdealSheafData).saturation J := by
  subst hW
  exact ker_compl_ι_eq_bot_saturation J

end Saturation

section IntWitnesses

/-! ### Explicit arithmetic witnesses on `Spec (.of ℤ)` -/

private lemma bijective_ΓSpecIso_inv_int :
    Function.Bijective (Scheme.ΓSpecIso (.of ℤ)).inv.hom :=
  ConcreteCategory.bijective_of_isIso (Scheme.ΓSpecIso (.of ℤ)).inv

private lemma ofIdealTop_map_ΓSpecIso_inv_le_iff_int {I J : Ideal ℤ} :
    ofIdealTop (I.map (Scheme.ΓSpecIso (.of ℤ)).inv.hom) ≤
      ofIdealTop (J.map (Scheme.ΓSpecIso (.of ℤ)).inv.hom) ↔ I ≤ J := by
  rw [← equivOfIsAffine_symm_apply, ← equivOfIsAffine_symm_apply, map_le_map_iff,
    Ideal.map_le_iff_le_comap, Ideal.comap_map_of_bijective _ bijective_ΓSpecIso_inv_int]

private lemma colon_span_twelve_span_two_int :
    (Ideal.span {(12 : ℤ)}).colon (Ideal.span {(2 : ℤ)} : Set ℤ) = Ideal.span {(6 : ℤ)} := by
  rw [Ideal.colon_span]
  refine le_antisymm (fun r hr ↦ ?_) ((Ideal.span_singleton_le_iff_mem _).mpr ?_)
  · rw [Submodule.mem_colon_singleton, smul_eq_mul, Ideal.mem_span_singleton] at hr
    obtain ⟨k, hk⟩ := hr
    exact Ideal.mem_span_singleton.mpr ⟨k, by omega⟩
  · rw [Submodule.mem_colon_singleton, smul_eq_mul, Ideal.mem_span_singleton]
    exact ⟨1, by norm_num⟩

private lemma iSup_colon_span_twelve_span_two_pow_int :
    (⨆ n : ℕ, (Ideal.span {(12 : ℤ)}).colon ((Ideal.span {(2 : ℤ)} ^ n : Ideal ℤ) : Set ℤ)) =
      Ideal.span {(3 : ℤ)} := by
  refine le_antisymm (iSup_le fun n r hr ↦ ?_) ?_
  · have hmem : r * (2 : ℤ) ^ n ∈ Ideal.span {(12 : ℤ)} :=
      Submodule.mem_colon.mp hr ((2 : ℤ) ^ n)
        (Ideal.pow_mem_pow (Ideal.mem_span_singleton_self (2 : ℤ)) n)
    obtain ⟨k, hk⟩ := Ideal.mem_span_singleton.mp hmem
    have hdvd : (3 : ℤ) ∣ r * (2 : ℤ) ^ n := ⟨4 * k, by linarith⟩
    have hcop0 : IsCoprime (3 : ℤ) 2 := ⟨1, -1, by norm_num⟩
    have hcop : IsCoprime (3 : ℤ) ((2 : ℤ) ^ n) := hcop0.pow_right
    exact Ideal.mem_span_singleton.mpr (hcop.dvd_of_dvd_mul_right hdvd)
  · refine le_trans ?_
      (le_iSup (fun n : ℕ ↦ (Ideal.span {(12 : ℤ)}).colon
        ((Ideal.span {(2 : ℤ)} ^ n : Ideal ℤ) : Set ℤ)) 2)
    rw [Ideal.span_singleton_pow, Ideal.colon_span, Ideal.span_singleton_le_iff_mem,
      Submodule.mem_colon_singleton, smul_eq_mul, Ideal.mem_span_singleton]
    exact ⟨1, by norm_num⟩

/-- On `Spec (.of ℤ)`, the colon ideal sheaf `((12) : (2))` equals `(6)`. -/
theorem colon_ofIdealTop_span_twelve_span_two_int :
    (ofIdealTop ((Ideal.span {(12 : ℤ)}).map (Scheme.ΓSpecIso (.of ℤ)).inv.hom)).colon
        (ofIdealTop ((Ideal.span {(2 : ℤ)}).map (Scheme.ΓSpecIso (.of ℤ)).inv.hom)) =
      ofIdealTop ((Ideal.span {(6 : ℤ)}).map (Scheme.ΓSpecIso (.of ℤ)).inv.hom) := by
  rw [ofIdealTop_colon_map_ΓSpecIso_inv, colon_span_twelve_span_two_int]

/-- On `Spec (.of ℤ)`, the saturation ideal sheaf `((12) : (2)^∞)` equals `(3)`. -/
theorem saturation_ofIdealTop_span_twelve_span_two_int :
    (ofIdealTop ((Ideal.span {(12 : ℤ)}).map (Scheme.ΓSpecIso (.of ℤ)).inv.hom)).saturation
        (ofIdealTop ((Ideal.span {(2 : ℤ)}).map (Scheme.ΓSpecIso (.of ℤ)).inv.hom)) =
      ofIdealTop ((Ideal.span {(3 : ℤ)}).map (Scheme.ΓSpecIso (.of ℤ)).inv.hom) := by
  rw [ofIdealTop_saturation_map_ΓSpecIso_inv, iSup_colon_span_twelve_span_two_pow_int]

/-- On `Spec (.of ℤ)`, `(12)` is strictly contained in `((12) : (2))`. -/
theorem ofIdealTop_span_twelve_lt_colon_span_two_int :
    ofIdealTop ((Ideal.span {(12 : ℤ)}).map (Scheme.ΓSpecIso (.of ℤ)).inv.hom) <
      (ofIdealTop ((Ideal.span {(12 : ℤ)}).map (Scheme.ΓSpecIso (.of ℤ)).inv.hom)).colon
        (ofIdealTop ((Ideal.span {(2 : ℤ)}).map (Scheme.ΓSpecIso (.of ℤ)).inv.hom)) := by
  rw [colon_ofIdealTop_span_twelve_span_two_int, lt_iff_le_not_ge,
    ofIdealTop_map_ΓSpecIso_inv_le_iff_int, ofIdealTop_map_ΓSpecIso_inv_le_iff_int]
  refine ⟨(Ideal.span_singleton_le_iff_mem _).mpr (Ideal.mem_span_singleton.mpr ⟨2, by norm_num⟩),
    fun h ↦ ?_⟩
  obtain ⟨k, hk⟩ := Ideal.mem_span_singleton.mp ((Ideal.span_singleton_le_iff_mem _).mp h)
  omega

/-- On `Spec (.of ℤ)`, `((12) : (2))` is strictly contained in `((12) : (2)^∞)`. -/
theorem colon_lt_saturation_ofIdealTop_span_twelve_span_two_int :
    (ofIdealTop ((Ideal.span {(12 : ℤ)}).map (Scheme.ΓSpecIso (.of ℤ)).inv.hom)).colon
        (ofIdealTop ((Ideal.span {(2 : ℤ)}).map (Scheme.ΓSpecIso (.of ℤ)).inv.hom)) <
      (ofIdealTop ((Ideal.span {(12 : ℤ)}).map (Scheme.ΓSpecIso (.of ℤ)).inv.hom)).saturation
        (ofIdealTop ((Ideal.span {(2 : ℤ)}).map (Scheme.ΓSpecIso (.of ℤ)).inv.hom)) := by
  rw [colon_ofIdealTop_span_twelve_span_two_int, saturation_ofIdealTop_span_twelve_span_two_int,
    lt_iff_le_not_ge, ofIdealTop_map_ΓSpecIso_inv_le_iff_int,
    ofIdealTop_map_ΓSpecIso_inv_le_iff_int]
  refine ⟨(Ideal.span_singleton_le_iff_mem _).mpr (Ideal.mem_span_singleton.mpr ⟨2, by norm_num⟩),
    fun h ↦ ?_⟩
  obtain ⟨k, hk⟩ := Ideal.mem_span_singleton.mp ((Ideal.span_singleton_le_iff_mem _).mp h)
  omega

/-- On `Spec (.of ℤ)`, the saturation `((12) : (2)^∞)` is strictly contained in `⊤`. -/
theorem saturation_ofIdealTop_span_twelve_span_two_lt_top_int :
    (ofIdealTop ((Ideal.span {(12 : ℤ)}).map (Scheme.ΓSpecIso (.of ℤ)).inv.hom)).saturation
        (ofIdealTop ((Ideal.span {(2 : ℤ)}).map (Scheme.ΓSpecIso (.of ℤ)).inv.hom)) < ⊤ := by
  rw [saturation_ofIdealTop_span_twelve_span_two_int, lt_top_iff_ne_top]
  intro htop
  have hle : ofIdealTop ((Ideal.span {(1 : ℤ)}).map (Scheme.ΓSpecIso (.of ℤ)).inv.hom) ≤
      ofIdealTop ((Ideal.span {(3 : ℤ)}).map (Scheme.ΓSpecIso (.of ℤ)).inv.hom) :=
    htop.symm ▸ le_top
  have h1 : (1 : ℤ) ∈ Ideal.span {(3 : ℤ)} :=
    (Ideal.span_singleton_le_iff_mem _).mp (ofIdealTop_map_ΓSpecIso_inv_le_iff_int.mp hle)
  obtain ⟨k, hk⟩ := Ideal.mem_span_singleton.mp h1
  omega

/-- Complete strict four-step chain `(12) < ((12) : (2)) = (6) < ((12) : (2)^∞) = (3) < ⊤` of
quasi-coherent ideal sheaves on `Spec (.of ℤ)`. -/
theorem strict_chain_colon_saturation_span_twelve_span_two_int :
    let I₁₂ : (Spec (.of ℤ)).IdealSheafData :=
      ofIdealTop ((Ideal.span {(12 : ℤ)}).map (Scheme.ΓSpecIso (.of ℤ)).inv.hom)
    let J₂ : (Spec (.of ℤ)).IdealSheafData :=
      ofIdealTop ((Ideal.span {(2 : ℤ)}).map (Scheme.ΓSpecIso (.of ℤ)).inv.hom)
    let I₆ : (Spec (.of ℤ)).IdealSheafData :=
      ofIdealTop ((Ideal.span {(6 : ℤ)}).map (Scheme.ΓSpecIso (.of ℤ)).inv.hom)
    let I₃ : (Spec (.of ℤ)).IdealSheafData :=
      ofIdealTop ((Ideal.span {(3 : ℤ)}).map (Scheme.ΓSpecIso (.of ℤ)).inv.hom)
    I₁₂ < I₁₂.colon J₂ ∧ I₁₂.colon J₂ = I₆ ∧ I₁₂.colon J₂ < I₁₂.saturation J₂ ∧
      I₁₂.saturation J₂ = I₃ ∧ I₁₂.saturation J₂ < ⊤ :=
  ⟨ofIdealTop_span_twelve_lt_colon_span_two_int,
    colon_ofIdealTop_span_twelve_span_two_int,
    colon_lt_saturation_ofIdealTop_span_twelve_span_two_int,
    saturation_ofIdealTop_span_twelve_span_two_int,
    saturation_ofIdealTop_span_twelve_span_two_lt_top_int⟩

/-- The complete lattice `(Spec (.of ℤ)).IdealSheafData` of quasi-coherent ideal sheaves on
`Spec (.of ℤ)` is nontrivial. -/
instance instNontrivialIdealSheafDataSpecInt : Nontrivial (Spec (.of ℤ)).IdealSheafData :=
  ⟨_, _, ofIdealTop_span_twelve_lt_colon_span_two_int.ne⟩

end IntWitnesses

end AlgebraicGeometry.Scheme.IdealSheafData
