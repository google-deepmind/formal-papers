/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import PaperLib.Geometry.HyperkahlerHarmonicMorphisms.QuaternionicHopf

import TauCeti.Topology.Algebra.Module.Alternating.Wedge.TwoForm

/-!
# The Gibbons–Hawking Ansatz and Reverse Hopf Fibration

Four-dimensional hyperKähler triple criterion (`IsHyperkahlerTriple` / `IsASDHyperkahlerTriple`),
general Gibbons–Hawking ansatz on `ℝ × ℝ³` (`EuclideanSpace ℝ (Fin 4)`), equivalence between
closedness of `ω_i` and the monopole equation `dη = π^* (*_{ℝ³} df)` (`curl A = grad f`),
induced harmonicity `Δ f = 0`, and reverse Gibbons–Hawking reconstruction of flat `ℝ⁴ \ {0}`
over `ℝ³ \ {0}` via the Hopf fibration, reusing `TauCeti.quaternionicHopfOne`.

## Main declarations

* `SpecialHolonomy.coordOneForm`, `SpecialHolonomy.stdVol4`,
  `SpecialHolonomy.fourForm_eq_smul_stdVol4`, `SpecialHolonomy.IsHyperkahlerTriple`,
  `SpecialHolonomy.IsASDHyperkahlerTriple`: coordinate `1`-forms, standard `4`-form
  `dx₀ ∧ dx₁ ∧ dx₂ ∧ dx₃`, top-form scaling uniqueness, and hyperKähler triple criteria.
* `SpecialHolonomy.finrank_euclideanSpace_eq_four_iff`,
  `SpecialHolonomy.finrank_euclideanSpace_ne_four_of_one_lt`,
  `SpecialHolonomy.choose_four_eq_one_iff`,
  `SpecialHolonomy.one_lt_choose_four_of_one_lt`: four-dimensional top-form degree obstruction.
* `SpecialHolonomy.ghProj`, `SpecialHolonomy.ghLift`, `SpecialHolonomy.ghConnForm`,
  `SpecialHolonomy.ghConnOneForm`, `SpecialHolonomy.ghMetric`, `SpecialHolonomy.ghForm`,
  `SpecialHolonomy.ghComplexStruct`: general Gibbons–Hawking ansatz on `ℝ × ℝ³`, ASD triple
  identity, positive definiteness, and compatible quaternionic almost complex structures.
* `SpecialHolonomy.grad3`, `SpecialHolonomy.curl3`, `SpecialHolonomy.hodgeStarGrad3`,
  `SpecialHolonomy.laplacian3`: `ℝ³` vector calculus, monopole equivalence
  `extDeriv_ghForm_eq_zero_iff_monopole`, harmonicity `laplacian3_eq_zero_of_curl3_eq_grad3`,
  and flat cylinder special case `flatCylinder_gh_properties`.
* `SpecialHolonomy.hopfToQuat`, `SpecialHolonomy.hopfCircleAction`,
  `SpecialHolonomy.hopfKillingField`, `SpecialHolonomy.hopfMomentMap`,
  `SpecialHolonomy.hopfConnCLM`, `SpecialHolonomy.hopfConnForm`, `SpecialHolonomy.hopfGamma`,
  `SpecialHolonomy.hopfPotential`, `SpecialHolonomy.hopfDMu`: Hopf fibration and reverse
  Gibbons–Hawking reconstruction on `ℝ⁴ \ {0} → ℝ³ \ {0}`, bridged directly to
  `TauCeti.quaternionicHopfOne`.
* Witnesses: `exists_positive_flatCylinder_witness`, `exists_isASDHyperkahlerTriple_witness`,
  `exists_isHyperkahlerTriple_witness`, `laplacian3_norm_sq`, `extDeriv_ghForm_linear_ne_zero`,
  `not_isHyperkahlerTriple_zero`, `not_isHyperkahlerTriple_flatCylinder_asd`,
  `not_isASDHyperkahlerTriple_hopfGamma`.
-/

public section
noncomputable section

open WithLp
open scoped RealInnerProductSpace Topology Quaternion

namespace SpecialHolonomy

local notation "E3" => EuclideanSpace ℝ (Fin 3)
local notation "E4" => EuclideanSpace ℝ (Fin 4)

/-! ### 1. Coordinate Forms, Standard 4D Volume Form, and HyperKähler Triples -/

section HyperkahlerTriple

/-- Standard `i`-th coordinate `1`-form `dx_i` on `EuclideanSpace ℝ (Fin n)`. -/
@[expose] def coordOneForm {n : ℕ} (i : Fin n) : EuclideanSpace ℝ (Fin n) [⋀^Fin 1]→L[ℝ] ℝ :=
  ContinuousAlternatingMap.ofSubsingleton ℝ (EuclideanSpace ℝ (Fin n)) ℝ (0 : Fin 1)
    (PiLp.proj (𝕜 := ℝ) (p := 2) (fun _ : Fin n ↦ ℝ) i)
theorem coordOneForm_def {n : ℕ} (i : Fin n) : coordOneForm i =
    ContinuousAlternatingMap.ofSubsingleton ℝ (EuclideanSpace ℝ (Fin n)) ℝ (0 : Fin 1)
      (PiLp.proj (𝕜 := ℝ) (p := 2) (fun _ : Fin n ↦ ℝ) i) := rfl
@[simp, grind =] theorem coordOneForm_apply {n : ℕ} (i : Fin n)
    (v : Fin 1 → EuclideanSpace ℝ (Fin n)) : coordOneForm i v = v 0 i := rfl

/-- Standard positively oriented Euclidean `4`-form `dx₀ ∧ dx₁ ∧ dx₂ ∧ dx₃` on `ℝ⁴`. -/
@[expose] def stdVol4 : E4 [⋀^Fin 4]→L[ℝ] ℝ :=
  have : Fact (Module.finrank ℝ E4 = 4) := ⟨finrank_euclideanSpace_fin⟩
  (EuclideanSpace.basisFun (Fin 4) ℝ).toBasis.orientation.volumeFormL
theorem stdVol4_def : stdVol4 = @Orientation.volumeFormL E4 _ _ 4
    ⟨finrank_euclideanSpace_fin⟩ (EuclideanSpace.basisFun (Fin 4) ℝ).toBasis.orientation := rfl
@[simp, grind =] theorem stdVol4_apply_basisFun :
    stdVol4 (EuclideanSpace.basisFun (Fin 4) ℝ) = 1 :=
  have : Fact (Module.finrank ℝ E4 = 4) := ⟨finrank_euclideanSpace_fin⟩
  Orientation.volumeFormL_apply_orthonormal _ (EuclideanSpace.basisFun (Fin 4) ℝ) rfl
/-- `stdVol4` is nonzero. -/
theorem stdVol4_ne_zero : stdVol4 ≠ 0 := fun h ↦ by
  have h1 := stdVol4_apply_basisFun; rw [h] at h1; norm_num at h1

/-- Every alternating `4`-form on `ℝ⁴` is a scalar multiple of `stdVol4`. -/
theorem fourForm_eq_smul_stdVol4 (Ω : E4 [⋀^Fin 4]→L[ℝ] ℝ) :
    Ω = Ω (EuclideanSpace.basisFun (Fin 4) ℝ) • stdVol4 := by
  ext v; let b := EuclideanSpace.basisFun (Fin 4) ℝ
  rw [ContinuousAlternatingMap.apply_eq_det_mul Ω b.toBasis, smul_apply,
    smul_eq_mul, ContinuousAlternatingMap.apply_eq_det_mul stdVol4 b.toBasis,
    show stdVol4 b.toBasis = 1 from stdVol4_apply_basisFun, mul_one, mul_comm]; rfl

/-- Explicit wedge-product representation `stdVol4 = (dx₀ ∧ dx₁) ∧ (dx₂ ∧ dx₃)`. -/
theorem stdVol4_eq_wedge : stdVol4 = ((coordOneForm (n := 4) 0).wedge (coordOneForm 1)).wedge
    ((coordOneForm (n := 4) 2).wedge (coordOneForm 3)) := by
  let b := EuclideanSpace.basisFun (Fin 4) ℝ
  have hb : (b : Fin 4 → E4) = ![b 0, b 1, b 2, b 3] := (FinVec.etaExpand_eq b).symm
  have hΩ : (((coordOneForm (n := 4) 0).wedge (coordOneForm 1)).wedge
      ((coordOneForm (n := 4) 2).wedge (coordOneForm 3))) b = 1 := by
    rw [hb, ContinuousAlternatingMap.wedge_def,
      ContinuousAlternatingMap.pairedWedge_mul_apply_two_two]
    simp [b, EuclideanSpace.basisFun_apply]
  have h := fourForm_eq_smul_stdVol4 (((coordOneForm (n := 4) 0).wedge (coordOneForm 1)).wedge
    ((coordOneForm (n := 4) 2).wedge (coordOneForm 3)))
  rw [hΩ, one_smul] at h; exact h.symm

/-- A triple `ω : Fin 3 → E [⋀^Fin 2]→L[ℝ] ℝ` is a (self-dual) **hyperKähler triple** with
respect to a `4`-form `vol` if `(1 / 2) • (ω i ∧ ω j) = δ_{ij} • vol` for all `i, j`. -/
@[expose] def IsHyperkahlerTriple {E : Type*} [SeminormedAddCommGroup E] [NormedSpace ℝ E]
    (ω : Fin 3 → E [⋀^Fin 2]→L[ℝ] ℝ) (vol : E [⋀^Fin 4]→L[ℝ] ℝ) : Prop :=
  ∀ i j : Fin 3, (1 / 2 : ℝ) • (ω i).wedge (ω j) = (if i = j then (1 : ℝ) else 0) • vol
theorem isHyperkahlerTriple_iff {E : Type*} [SeminormedAddCommGroup E] [NormedSpace ℝ E]
    (ω : Fin 3 → E [⋀^Fin 2]→L[ℝ] ℝ) (vol : E [⋀^Fin 4]→L[ℝ] ℝ) : IsHyperkahlerTriple ω vol ↔
      ∀ i j : Fin 3, (1 / 2 : ℝ) • (ω i).wedge (ω j) = (if i = j then (1 : ℝ) else 0) • vol :=
  Iff.rfl

/-- A triple `ω : Fin 3 → E [⋀^Fin 2]→L[ℝ] ℝ` is an **anti-self-dual (ASD) hyperKähler triple**
with respect to a `4`-form `vol` if `(1 / 2) • (ω i ∧ ω j) = -(δ_{ij} • vol)` for all `i, j`. -/
@[expose] def IsASDHyperkahlerTriple {E : Type*} [SeminormedAddCommGroup E] [NormedSpace ℝ E]
    (ω : Fin 3 → E [⋀^Fin 2]→L[ℝ] ℝ) (vol : E [⋀^Fin 4]→L[ℝ] ℝ) : Prop :=
  ∀ i j : Fin 3, (1 / 2 : ℝ) • (ω i).wedge (ω j) = -((if i = j then (1 : ℝ) else 0) • vol)
theorem isASDHyperkahlerTriple_iff {E : Type*} [SeminormedAddCommGroup E] [NormedSpace ℝ E]
    (ω : Fin 3 → E [⋀^Fin 2]→L[ℝ] ℝ) (vol : E [⋀^Fin 4]→L[ℝ] ℝ) : IsASDHyperkahlerTriple ω vol ↔
      ∀ i j : Fin 3, (1 / 2 : ℝ) • (ω i).wedge (ω j) = -((if i = j then (1 : ℝ) else 0) • vol) :=
  Iff.rfl
/-- An ASD hyperKähler triple w.r.t. `vol` is a self-dual hyperKähler triple w.r.t. `-vol`. -/
theorem isASDHyperkahlerTriple_iff_neg {E : Type*} [SeminormedAddCommGroup E] [NormedSpace ℝ E]
    (ω : Fin 3 → E [⋀^Fin 2]→L[ℝ] ℝ) (vol : E [⋀^Fin 4]→L[ℝ] ℝ) :
    IsASDHyperkahlerTriple ω vol ↔ IsHyperkahlerTriple ω (-vol) := by
  simp only [isASDHyperkahlerTriple_iff, isHyperkahlerTriple_iff, smul_neg]

/-- Four-dimensional degree obstruction: on `ℝ^{4n}`, the wedge `ω_i ∧ ω_j` has degree `2 + 2 = 4`,
matching the top-form degree `4 * n` if and only if `n = 1`. -/
theorem finrank_euclideanSpace_eq_four_iff (n : ℕ) :
    Module.finrank ℝ (EuclideanSpace ℝ (Fin (4 * n))) = 2 + 2 ↔ n = 1 := by
  rw [finrank_euclideanSpace_fin]; omega
/-- For every `n > 1`, `4 ≠ 4 * n`, so `(1 / 2) • ω_i ∧ ω_j` cannot match a top volume form. -/
theorem finrank_euclideanSpace_ne_four_of_one_lt {n : ℕ} (hn : 1 < n) :
    Module.finrank ℝ (EuclideanSpace ℝ (Fin (4 * n))) ≠ 2 + 2 :=
  mt (finrank_euclideanSpace_eq_four_iff n).mp (by omega)
/-- The space of alternating `4`-forms on `ℝ^{4n}` has dimension `C(4n, 4) = 1` iff `n = 1`. -/
theorem choose_four_eq_one_iff (n : ℕ) :
    (Module.finrank ℝ (EuclideanSpace ℝ (Fin (4 * n)))).choose (2 + 2) = 1 ↔ n = 1 := by
  rw [finrank_euclideanSpace_fin, show (2 + 2 : ℕ) = 4 from rfl]
  constructor
  · intro h
    match n with
    | 0 => norm_num at h
    | 1 => rfl
    | k + 2 =>
      have h70 : Nat.choose 8 4 ≤ Nat.choose (4 * (k + 2)) 4 := Nat.choose_le_choose 4 (by omega)
      have hval : Nat.choose 8 4 = 70 := by decide
      omega
  · rintro rfl; decide
/-- For `n > 1`, `C(4n, 4) ≥ 70 > 1`, so `4`-forms are not top forms. -/
theorem one_lt_choose_four_of_one_lt {n : ℕ} (hn : 1 < n) :
    1 < (Module.finrank ℝ (EuclideanSpace ℝ (Fin (4 * n)))).choose (2 + 2) := by
  rw [finrank_euclideanSpace_fin, show (2 + 2 : ℕ) = 4 from rfl]
  have h70 : Nat.choose 8 4 ≤ Nat.choose (4 * n) 4 := Nat.choose_le_choose 4 (by omega)
  have hval : Nat.choose 8 4 = 70 := by decide
  omega

end HyperkahlerTriple

/-! ### 2. General Gibbons–Hawking Ansatz on `ℝ × ℝ³` -/

section GibbonsHawkingAnsatz

/-- Projection `π : ℝ⁴ → ℝ³` discarding the circle-fiber coordinate `x₀`. -/
@[expose] def ghProj : E4 →L[ℝ] E3 := LinearMap.toContinuousLinearMap
  { toFun := fun u ↦ toLp 2 ![u 1, u 2, u 3]
    map_add' := fun u v ↦ PiLp.ext fun i ↦ by fin_cases i <;> rfl
    map_smul' := fun c u ↦ PiLp.ext fun i ↦ by fin_cases i <;> rfl }
theorem ghProj_def (u : E4) : ghProj u = toLp 2 ![u 1, u 2, u 3] := rfl
@[simp, grind =] theorem ghProj_apply (u : E4) (i : Fin 3) : ghProj u i = u i.succ := by
  fin_cases i <;> rfl

/-- Standard section `ι : ℝ³ → ℝ⁴`, `(y₀, y₁, y₂) ↦ (0, y₀, y₁, y₂)`. -/
@[expose] def ghLift : E3 →L[ℝ] E4 := LinearMap.toContinuousLinearMap
  { toFun := fun y ↦ toLp 2 ![0, y 0, y 1, y 2]
    map_add' := fun u v ↦ PiLp.ext fun i ↦ by fin_cases i <;> simp
    map_smul' := fun c u ↦ PiLp.ext fun i ↦ by fin_cases i <;> simp }
theorem ghLift_def (y : E3) : ghLift y = toLp 2 ![0, y 0, y 1, y 2] := rfl
@[simp, grind =] theorem ghLift_apply_zero (y : E3) : ghLift y 0 = 0 := rfl
@[simp, grind =] theorem ghLift_apply_succ (y : E3) (i : Fin 3) : ghLift y i.succ = y i := by
  fin_cases i <;> rfl
@[simp, grind =] theorem ghProj_ghLift (y : E3) : ghProj (ghLift y) = y :=
  PiLp.ext fun i ↦ by fin_cases i <;> rfl

/-- Connection `1`-form `η = dx₀ + π^* A` as a continuous linear functional on `ℝ⁴`. -/
@[expose] def ghConnForm (A : E3 → E3 →L[ℝ] ℝ) (x : E4) : E4 →L[ℝ] ℝ :=
  PiLp.proj (𝕜 := ℝ) (p := 2) (fun _ : Fin 4 ↦ ℝ) 0 + (A (ghProj x)).comp ghProj
theorem ghConnForm_def (A : E3 → E3 →L[ℝ] ℝ) (x : E4) : ghConnForm A x =
    PiLp.proj (𝕜 := ℝ) (p := 2) (fun _ : Fin 4 ↦ ℝ) 0 + (A (ghProj x)).comp ghProj := rfl
@[simp, grind =] theorem ghConnForm_apply (A : E3 → E3 →L[ℝ] ℝ) (x u : E4) :
    ghConnForm A x u = u 0 + A (ghProj x) (ghProj u) := rfl
@[grind =] theorem ghConnForm_single_zero (A : E3 → E3 →L[ℝ] ℝ) (x : E4) :
    ghConnForm A x (EuclideanSpace.single 0 1) = 1 := by
  have h0 : ghProj (EuclideanSpace.single 0 (1 : ℝ)) = 0 :=
    PiLp.ext fun i ↦ by fin_cases i <;> simp
  simp [ghConnForm_apply, h0]

/-- Connection `1`-form `η = dx₀ + π^* A` bundled as a continuous alternating `1`-form. -/
@[expose] def ghConnOneForm (A : E3 → E3 →L[ℝ] ℝ) (x : E4) : E4 [⋀^Fin 1]→L[ℝ] ℝ :=
  ContinuousAlternatingMap.ofSubsingleton ℝ E4 ℝ (0 : Fin 1) (ghConnForm A x)
theorem ghConnOneForm_def (A : E3 → E3 →L[ℝ] ℝ) (x : E4) : ghConnOneForm A x =
    ContinuousAlternatingMap.ofSubsingleton ℝ E4 ℝ (0 : Fin 1) (ghConnForm A x) := rfl
@[simp, grind =] theorem ghConnOneForm_apply (A : E3 → E3 →L[ℝ] ℝ) (x : E4) (v : Fin 1 → E4) :
    ghConnOneForm A x v = ghConnForm A x (v 0) := rfl

/-- The Gibbons–Hawking metric bilinear form
`g(u, v) = f(π x) ⟪π u, π v⟫ + f(π x)⁻¹ η(u) η(v)` on `ℝ × ℝ³`. -/
@[expose] def ghMetric (f : E3 → ℝ) (A : E3 → E3 →L[ℝ] ℝ) (x u v : E4) : ℝ :=
  f (ghProj x) * ⟪ghProj u, ghProj v⟫ + (f (ghProj x))⁻¹ * ghConnForm A x u * ghConnForm A x v
theorem ghMetric_def (f : E3 → ℝ) (A : E3 → E3 →L[ℝ] ℝ) (x u v : E4) : ghMetric f A x u v =
    f (ghProj x) * ⟪ghProj u, ghProj v⟫ +
      (f (ghProj x))⁻¹ * ghConnForm A x u * ghConnForm A x v := rfl
/-- Symmetry of the Gibbons–Hawking metric bilinear form. -/
theorem ghMetric_symm (f : E3 → ℝ) (A : E3 → E3 →L[ℝ] ℝ) (x u v : E4) :
    ghMetric f A x u v = ghMetric f A x v u := by
  simp only [ghMetric_def, real_inner_comm (ghProj u) (ghProj v)]; ring
theorem ghMetric_add_left (f : E3 → ℝ) (A : E3 → E3 →L[ℝ] ℝ) (x u₁ u₂ v : E4) :
    ghMetric f A x (u₁ + u₂) v = ghMetric f A x u₁ v + ghMetric f A x u₂ v := by
  simp only [ghMetric_def, map_add, inner_add_left]; ring
theorem ghMetric_smul_left (f : E3 → ℝ) (A : E3 → E3 →L[ℝ] ℝ) (x : E4) (c : ℝ) (u v : E4) :
    ghMetric f A x (c • u) v = c * ghMetric f A x u v := by
  simp only [ghMetric_def, map_smul, real_inner_smul_left, smul_eq_mul]; ring
theorem ghMetric_add_right (f : E3 → ℝ) (A : E3 → E3 →L[ℝ] ℝ) (x u v₁ v₂ : E4) :
    ghMetric f A x u (v₁ + v₂) = ghMetric f A x u v₁ + ghMetric f A x u v₂ := by
  rw [ghMetric_symm, ghMetric_add_left, ghMetric_symm f A x v₁, ghMetric_symm f A x v₂]
theorem ghMetric_smul_right (f : E3 → ℝ) (A : E3 → E3 →L[ℝ] ℝ) (x : E4) (c : ℝ) (u v : E4) :
    ghMetric f A x u (c • v) = c * ghMetric f A x u v := by
  rw [ghMetric_symm, ghMetric_smul_left, ghMetric_symm]

/-- Nonnegativity of `ghMetric f A x u u` whenever `0 < f (ghProj x)`. -/
theorem ghMetric_nonneg {f : E3 → ℝ} {A : E3 → E3 →L[ℝ] ℝ} {x : E4} (hf : 0 < f (ghProj x))
    (u : E4) : 0 ≤ ghMetric f A x u u := by
  rw [ghMetric_def, real_inner_self_eq_norm_sq, mul_assoc, ← sq]; positivity

/-- Positive definiteness of the Gibbons–Hawking metric whenever `0 < f (ghProj x)`. -/
theorem ghMetric_pos_of_ne_zero {f : E3 → ℝ} {A : E3 → E3 →L[ℝ] ℝ} {x u : E4}
    (hf : 0 < f (ghProj x)) (hu : u ≠ 0) : 0 < ghMetric f A x u u := by
  rw [ghMetric_def, real_inner_self_eq_norm_sq, mul_assoc, ← sq]
  by_cases hp : ghProj u = 0
  · have hu0 : u 0 ≠ 0 := fun h0 ↦ hu <| PiLp.ext fun i ↦ by
      fin_cases i
      · exact h0
      · exact congrFun (congrArg ofLp hp) 0
      · exact congrFun (congrArg ofLp hp) 1
      · exact congrFun (congrArg ofLp hp) 2
    have hη : ghConnForm A x u = u 0 := by simp [ghConnForm_apply, hp]
    rw [hη, hp, norm_zero, zero_pow two_ne_zero, mul_zero, zero_add]
    exact mul_pos (inv_pos.mpr hf) (sq_pos_of_ne_zero hu0)
  · have h1 : 0 < f (ghProj x) * ‖ghProj u‖ ^ 2 :=
      mul_pos hf (sq_pos_of_ne_zero (norm_ne_zero_iff.mpr hp))
    have h2 : 0 ≤ (f (ghProj x))⁻¹ * ghConnForm A x u ^ 2 := by positivity
    linarith

/-- The triple of Gibbons–Hawking ASD `2`-forms on `ℝ × ℝ³`:
`ω₁ = η ∧ dx₁ - f dx₂ ∧ dx₃`, `ω₂ = η ∧ dx₂ - f dx₃ ∧ dx₁`, `ω₃ = η ∧ dx₃ - f dx₁ ∧ dx₂`. -/
@[expose] def ghForm (f : E3 → ℝ) (A : E3 → E3 →L[ℝ] ℝ) (i : Fin 3) (x : E4) :
    E4 [⋀^Fin 2]→L[ℝ] ℝ :=
  match i with
  | 0 => (ghConnOneForm A x).wedge (coordOneForm 1) -
      f (ghProj x) • (coordOneForm 2).wedge (coordOneForm 3)
  | 1 => (ghConnOneForm A x).wedge (coordOneForm 2) -
      f (ghProj x) • (coordOneForm 3).wedge (coordOneForm 1)
  | 2 => (ghConnOneForm A x).wedge (coordOneForm 3) -
      f (ghProj x) • (coordOneForm 1).wedge (coordOneForm 2)
theorem ghForm_zero_def (f : E3 → ℝ) (A : E3 → E3 →L[ℝ] ℝ) (x : E4) : ghForm f A 0 x =
    (ghConnOneForm A x).wedge (coordOneForm 1) -
      f (ghProj x) • (coordOneForm 2).wedge (coordOneForm 3) := rfl
theorem ghForm_one_def (f : E3 → ℝ) (A : E3 → E3 →L[ℝ] ℝ) (x : E4) : ghForm f A 1 x =
    (ghConnOneForm A x).wedge (coordOneForm 2) -
      f (ghProj x) • (coordOneForm 3).wedge (coordOneForm 1) := rfl
theorem ghForm_two_def (f : E3 → ℝ) (A : E3 → E3 →L[ℝ] ℝ) (x : E4) : ghForm f A 2 x =
    (ghConnOneForm A x).wedge (coordOneForm 3) -
      f (ghProj x) • (coordOneForm 1).wedge (coordOneForm 2) := rfl
@[simp, grind =] theorem ghForm_zero_apply (f : E3 → ℝ) (A : E3 → E3 →L[ℝ] ℝ) (x u v : E4) :
    ghForm f A 0 x ![u, v] = (ghConnForm A x u * v 1 - ghConnForm A x v * u 1) -
      f (ghProj x) * (u 2 * v 3 - v 2 * u 3) := by
  simp [ghForm_zero_def, ContinuousAlternatingMap.wedge_apply_one_one]
@[simp, grind =] theorem ghForm_one_apply (f : E3 → ℝ) (A : E3 → E3 →L[ℝ] ℝ) (x u v : E4) :
    ghForm f A 1 x ![u, v] = (ghConnForm A x u * v 2 - ghConnForm A x v * u 2) -
      f (ghProj x) * (u 3 * v 1 - v 3 * u 1) := by
  simp [ghForm_one_def, ContinuousAlternatingMap.wedge_apply_one_one]
@[simp, grind =] theorem ghForm_two_apply (f : E3 → ℝ) (A : E3 → E3 →L[ℝ] ℝ) (x u v : E4) :
    ghForm f A 2 x ![u, v] = (ghConnForm A x u * v 3 - ghConnForm A x v * u 3) -
      f (ghProj x) * (u 1 * v 2 - v 1 * u 2) := by
  simp [ghForm_two_def, ContinuousAlternatingMap.wedge_apply_one_one]

/-- Wedge identity: `(1 / 2) • (ω_i ∧ ω_j) = -(δ_{ij} • (f(π x) • stdVol4))`. -/
theorem ghForm_wedge_ghForm (f : E3 → ℝ) (A : E3 → E3 →L[ℝ] ℝ) (x : E4) (i j : Fin 3) :
    (1 / 2 : ℝ) • (ghForm f A i x).wedge (ghForm f A j x) =
      -((if i = j then (1 : ℝ) else 0) • (f (ghProj x) • stdVol4)) := by
  rw [fourForm_eq_smul_stdVol4 ((1 / 2 : ℝ) • (ghForm f A i x).wedge (ghForm f A j x))]
  let b := EuclideanSpace.basisFun (Fin 4) ℝ
  have hb : (b : Fin 4 → E4) = ![b 0, b 1, b 2, b 3] := (FinVec.etaExpand_eq b).symm
  have h0 : ghProj (EuclideanSpace.single 0 (1 : ℝ)) = 0 :=
    PiLp.ext fun k ↦ by fin_cases k <;> simp
  have hval : ((1 / 2 : ℝ) • (ghForm f A i x).wedge (ghForm f A j x)) b =
      -(if i = j then (1 : ℝ) else 0) * f (ghProj x) := by
    rw [smul_apply, smul_eq_mul, hb, ContinuousAlternatingMap.wedge_def,
      ContinuousAlternatingMap.pairedWedge_mul_apply_two_two]
    fin_cases i <;> fin_cases j <;>
      simp [b, EuclideanSpace.basisFun_apply, h0] <;> ring
  rw [hval, smul_smul, ← neg_smul]; simp [neg_mul]

/-- The Gibbons–Hawking triple is an ASD hyperKähler triple w.r.t. `f(π x) • stdVol4`. -/
theorem isASDHyperkahlerTriple_ghForm (f : E3 → ℝ) (A : E3 → E3 →L[ℝ] ℝ) (x : E4) :
    IsASDHyperkahlerTriple (fun i ↦ ghForm f A i x) (f (ghProj x) • stdVol4) :=
  fun i j ↦ ghForm_wedge_ghForm f A x i j

/-- Reversing the orientation makes `(ω₁, ω₂, ω₃)` a self-dual hyperKähler triple. -/
theorem isHyperkahlerTriple_ghForm_neg (f : E3 → ℝ) (A : E3 → E3 →L[ℝ] ℝ) (x : E4) :
    IsHyperkahlerTriple (fun i ↦ ghForm f A i x) (-(f (ghProj x) • stdVol4)) :=
  (isASDHyperkahlerTriple_iff_neg _ _).mp (isASDHyperkahlerTriple_ghForm f A x)

private lemma ghVec_ext_eta_proj (A : E3 → E3 →L[ℝ] ℝ) (x u v : E4)
    (hη : ghConnForm A x u = ghConnForm A x v) (hπ : ghProj u = ghProj v) : u = v := by
  refine PiLp.ext fun i ↦ ?_
  fin_cases i
  · change u 0 = v 0; simp only [ghConnForm_apply, hπ] at hη; linarith
  · exact congrFun (congrArg ofLp hπ) 0
  · exact congrFun (congrArg ofLp hπ) 1
  · exact congrFun (congrArg ofLp hπ) 2

private def mkGhLinear (A : E3 → E3 →L[ℝ] ℝ) (x : E4)
    (ηMap : E4 →ₗ[ℝ] ℝ) (πMap : E4 →ₗ[ℝ] E3) : E4 →ₗ[ℝ] E4 where
  toFun u := toLp 2 ![ηMap u - A (ghProj x) (πMap u), πMap u 0, πMap u 1, πMap u 2]
  map_add' u v := PiLp.ext fun k ↦ by
    fin_cases k <;> simp only [Fin.zero_eta, Fin.mk_one, Fin.reduceFinMk, PiLp.add_apply,
      Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two, Matrix.tail_cons,
      Matrix.head_cons, Matrix.cons_val, map_add]
    ring
  map_smul' c u := PiLp.ext fun k ↦ by
    fin_cases k <;> simp only [Fin.zero_eta, Fin.mk_one, Fin.reduceFinMk, PiLp.smul_apply,
      smul_eq_mul, RingHom.id_apply, Matrix.cons_val_zero, Matrix.cons_val_one,
      Matrix.cons_val_two, Matrix.tail_cons, Matrix.head_cons, Matrix.cons_val, map_smul]
    ring

private def mkGhCoord (c : ℝ) (j : Fin 4) : E4 →ₗ[ℝ] ℝ where
  toFun u := c * u j
  map_add' u v := by simp [mul_add]
  map_smul' r u := by simp; ring

/-- Compatible almost complex structures `J₁, J₂, J₃ : ℝ⁴ →ₗ[ℝ] ℝ⁴` for the Gibbons–Hawking
metric satisfying `g(J_i u, v) = ω_i(u, v)`. -/
def ghComplexStruct (f : E3 → ℝ) (A : E3 → E3 →L[ℝ] ℝ) (i : Fin 3) (x : E4) : E4 →ₗ[ℝ] E4 :=
  match i with
  | 0 => mkGhLinear A x (mkGhCoord (-f (ghProj x)) 1)
      { toFun := fun u ↦ toLp 2 ![(f (ghProj x))⁻¹ * ghConnForm A x u, u 3, -u 2]
        map_add' := fun u v ↦ PiLp.ext fun k ↦ by fin_cases k <;> simp [map_add, mul_add]; ring
        map_smul' := fun c u ↦ PiLp.ext fun k ↦ by
          fin_cases k <;> simp [map_smul]; ring }
  | 1 => mkGhLinear A x (mkGhCoord (-f (ghProj x)) 2)
      { toFun := fun u ↦ toLp 2 ![-u 3, (f (ghProj x))⁻¹ * ghConnForm A x u, u 1]
        map_add' := fun u v ↦ PiLp.ext fun k ↦ by fin_cases k <;> simp [map_add, mul_add]; ring
        map_smul' := fun c u ↦ PiLp.ext fun k ↦ by
          fin_cases k <;> simp [map_smul]; ring }
  | 2 => mkGhLinear A x (mkGhCoord (-f (ghProj x)) 3)
      { toFun := fun u ↦ toLp 2 ![u 2, -u 1, (f (ghProj x))⁻¹ * ghConnForm A x u]
        map_add' := fun u v ↦ PiLp.ext fun k ↦ by fin_cases k <;> simp [map_add, mul_add]; ring
        map_smul' := fun c u ↦ PiLp.ext fun k ↦ by
          fin_cases k <;> simp [map_smul]; ring }

@[simp, grind =] theorem ghProj_ghComplexStruct_zero (f : E3 → ℝ) (A : E3 → E3 →L[ℝ] ℝ)
    (x u : E4) : ghProj (ghComplexStruct f A 0 x u) =
      toLp 2 ![(f (ghProj x))⁻¹ * ghConnForm A x u, u 3, -u 2] :=
  PiLp.ext fun k ↦ by fin_cases k <;> rfl
@[simp, grind =] theorem ghProj_ghComplexStruct_one (f : E3 → ℝ) (A : E3 → E3 →L[ℝ] ℝ)
    (x u : E4) : ghProj (ghComplexStruct f A 1 x u) =
      toLp 2 ![-u 3, (f (ghProj x))⁻¹ * ghConnForm A x u, u 1] :=
  PiLp.ext fun k ↦ by fin_cases k <;> rfl
@[simp, grind =] theorem ghProj_ghComplexStruct_two (f : E3 → ℝ) (A : E3 → E3 →L[ℝ] ℝ)
    (x u : E4) : ghProj (ghComplexStruct f A 2 x u) =
      toLp 2 ![u 2, -u 1, (f (ghProj x))⁻¹ * ghConnForm A x u] :=
  PiLp.ext fun k ↦ by fin_cases k <;> rfl

@[grind =] theorem ghConnForm_ghComplexStruct (f : E3 → ℝ) (A : E3 → E3 →L[ℝ] ℝ)
    (i : Fin 3) (x u : E4) :
    ghConnForm A x (ghComplexStruct f A i x u) = -f (ghProj x) * u i.succ := by
  match i with
  | 0 => rw [ghConnForm_apply, ghProj_ghComplexStruct_zero]; exact sub_add_cancel _ _
  | 1 => rw [ghConnForm_apply, ghProj_ghComplexStruct_one]; exact sub_add_cancel _ _
  | 2 => rw [ghConnForm_apply, ghProj_ghComplexStruct_two]; exact sub_add_cancel _ _

/-- Compatibility with the Gibbons–Hawking metric and `2`-forms: `g(J_i u, v) = ω_i(u, v)`. -/
theorem ghMetric_ghComplexStruct_left {f : E3 → ℝ} {A : E3 → E3 →L[ℝ] ℝ} {x : E4}
    (hf : f (ghProj x) ≠ 0) (i : Fin 3) (u v : E4) :
    ghMetric f A x (ghComplexStruct f A i x u) v = ghForm f A i x ![u, v] := by
  rw [ghMetric_def, ghConnForm_ghComplexStruct, PiLp.inner_apply, Fin.sum_univ_three]
  match i with
  | 0 => rw [ghProj_ghComplexStruct_zero, ghForm_zero_apply]; simp; field_simp [hf]; ring
  | 1 => rw [ghProj_ghComplexStruct_one, ghForm_one_apply]; simp; field_simp [hf]; ring
  | 2 => rw [ghProj_ghComplexStruct_two, ghForm_two_apply]; simp; field_simp [hf]; ring

/-- Each `J_i` is an almost complex structure: `J_i ∘ J_i = -id`. -/
theorem ghComplexStruct_comp_self {f : E3 → ℝ} {A : E3 → E3 →L[ℝ] ℝ} {x : E4}
    (hf : f (ghProj x) ≠ 0) (i : Fin 3) :
    (ghComplexStruct f A i x).comp (ghComplexStruct f A i x) = -LinearMap.id := by
  refine LinearMap.ext fun u ↦ ghVec_ext_eta_proj A x _ _ ?_ ?_
  · rw [LinearMap.comp_apply, ghConnForm_ghComplexStruct, LinearMap.neg_apply, LinearMap.id_apply,
      map_neg]
    fin_cases i <;>
      (change -f (ghProj x) * ((f (ghProj x))⁻¹ * ghConnForm A x u) = -ghConnForm A x u
       field_simp [hf])
  · rw [LinearMap.comp_apply, LinearMap.neg_apply, LinearMap.id_apply, map_neg]
    match i with
    | 0 =>
      rw [ghProj_ghComplexStruct_zero, ghConnForm_ghComplexStruct]
      apply PiLp.ext; intro k; fin_cases k
      · change (f (ghProj x))⁻¹ * (-f (ghProj x) * u 1) = -u 1; field_simp [hf]
      · rfl
      · rfl
    | 1 =>
      rw [ghProj_ghComplexStruct_one, ghConnForm_ghComplexStruct]
      apply PiLp.ext; intro k; fin_cases k
      · rfl
      · change (f (ghProj x))⁻¹ * (-f (ghProj x) * u 2) = -u 2; field_simp [hf]
      · rfl
    | 2 =>
      rw [ghProj_ghComplexStruct_two, ghConnForm_ghComplexStruct]
      apply PiLp.ext; intro k; fin_cases k
      · rfl
      · rfl
      · change (f (ghProj x))⁻¹ * (-f (ghProj x) * u 3) = -u 3; field_simp [hf]

/-- Metric orthogonality of each `J_i`: `g(J_i u, J_i v) = g(u, v)`. -/
theorem ghMetric_ghComplexStruct_both {f : E3 → ℝ} {A : E3 → E3 →L[ℝ] ℝ} {x : E4}
    (hf : f (ghProj x) ≠ 0) (i : Fin 3) (u v : E4) :
    ghMetric f A x (ghComplexStruct f A i x u) (ghComplexStruct f A i x v) =
      ghMetric f A x u v := by
  rw [ghMetric_ghComplexStruct_left hf]
  have hswap : ghForm f A i x ![u, ghComplexStruct f A i x v] =
      -ghForm f A i x ![ghComplexStruct f A i x v, u] := by
    simpa using (ghForm f A i x).map_swap ![ghComplexStruct f A i x v, u]
      (i := 0) (j := 1) Fin.zero_ne_one
  rw [hswap, ← ghMetric_ghComplexStruct_left hf]
  have hsq : ghComplexStruct f A i x (ghComplexStruct f A i x v) = -v := by
    simpa using LinearMap.congr_fun (ghComplexStruct_comp_self hf i) v
  rw [hsq, ← neg_one_smul ℝ v, ghMetric_smul_left, ghMetric_symm]; ring

/-- Quaternionic relation `J₁ ∘ J₂ = -J₃`. -/
theorem ghComplexStruct_zero_comp_one {f : E3 → ℝ} {A : E3 → E3 →L[ℝ] ℝ} {x : E4}
    (hf : f (ghProj x) ≠ 0) :
    (ghComplexStruct f A 0 x).comp (ghComplexStruct f A 1 x) = -ghComplexStruct f A 2 x := by
  refine LinearMap.ext fun u ↦ ghVec_ext_eta_proj A x _ _ ?_ ?_
  · rw [LinearMap.comp_apply, ghConnForm_ghComplexStruct, LinearMap.neg_apply, map_neg,
      ghConnForm_ghComplexStruct]; change -f (ghProj x) * (-u 3) = -(-f (ghProj x) * u 3); ring
  · rw [LinearMap.comp_apply, LinearMap.neg_apply, map_neg, ghProj_ghComplexStruct_zero,
      ghProj_ghComplexStruct_two, ghConnForm_ghComplexStruct]
    apply PiLp.ext; intro k; fin_cases k
    · change (f (ghProj x))⁻¹ * (-f (ghProj x) * u 2) = -u 2; field_simp [hf]
    · change u 1 = -(-u 1); ring
    · rfl

/-- Quaternionic relation `J₂ ∘ J₃ = -J₁`. -/
theorem ghComplexStruct_one_comp_two {f : E3 → ℝ} {A : E3 → E3 →L[ℝ] ℝ} {x : E4}
    (hf : f (ghProj x) ≠ 0) :
    (ghComplexStruct f A 1 x).comp (ghComplexStruct f A 2 x) = -ghComplexStruct f A 0 x := by
  refine LinearMap.ext fun u ↦ ghVec_ext_eta_proj A x _ _ ?_ ?_
  · rw [LinearMap.comp_apply, ghConnForm_ghComplexStruct, LinearMap.neg_apply, map_neg,
      ghConnForm_ghComplexStruct]; change -f (ghProj x) * (-u 1) = -(-f (ghProj x) * u 1); ring
  · rw [LinearMap.comp_apply, LinearMap.neg_apply, map_neg, ghProj_ghComplexStruct_one,
      ghProj_ghComplexStruct_zero, ghConnForm_ghComplexStruct]
    apply PiLp.ext; intro k; fin_cases k
    · rfl
    · change (f (ghProj x))⁻¹ * (-f (ghProj x) * u 3) = -u 3; field_simp [hf]
    · change u 2 = -(-u 2); ring

/-- Quaternionic relation `J₃ ∘ J₁ = -J₂`. -/
theorem ghComplexStruct_two_comp_zero {f : E3 → ℝ} {A : E3 → E3 →L[ℝ] ℝ} {x : E4}
    (hf : f (ghProj x) ≠ 0) :
    (ghComplexStruct f A 2 x).comp (ghComplexStruct f A 0 x) = -ghComplexStruct f A 1 x := by
  refine LinearMap.ext fun u ↦ ghVec_ext_eta_proj A x _ _ ?_ ?_
  · rw [LinearMap.comp_apply, ghConnForm_ghComplexStruct, LinearMap.neg_apply, map_neg,
      ghConnForm_ghComplexStruct]; change -f (ghProj x) * (-u 2) = -(-f (ghProj x) * u 2); ring
  · rw [LinearMap.comp_apply, LinearMap.neg_apply, map_neg, ghProj_ghComplexStruct_two,
      ghProj_ghComplexStruct_one, ghConnForm_ghComplexStruct]
    apply PiLp.ext; intro k; fin_cases k
    · change u 3 = -(-u 3); ring
    · rfl
    · change (f (ghProj x))⁻¹ * (-f (ghProj x) * u 1) = -u 1; field_simp [hf]

/-- Positive Hamilton product `J₂ ∘ J₁ = J₃`. -/
theorem ghComplexStruct_one_comp_zero {f : E3 → ℝ} {A : E3 → E3 →L[ℝ] ℝ} {x : E4}
    (hf : f (ghProj x) ≠ 0) :
    (ghComplexStruct f A 1 x).comp (ghComplexStruct f A 0 x) = ghComplexStruct f A 2 x := by
  refine LinearMap.ext fun u ↦ ghVec_ext_eta_proj A x _ _ ?_ ?_
  · rw [LinearMap.comp_apply, ghConnForm_ghComplexStruct, ghConnForm_ghComplexStruct]; rfl
  · rw [LinearMap.comp_apply, ghProj_ghComplexStruct_one, ghProj_ghComplexStruct_two,
      ghConnForm_ghComplexStruct]
    apply PiLp.ext; intro k; fin_cases k
    · change -(-u 2) = u 2; ring
    · change (f (ghProj x))⁻¹ * (-f (ghProj x) * u 1) = -u 1; field_simp [hf]
    · rfl

end GibbonsHawkingAnsatz

/-! ### 3. Monopole Equation, Exterior Derivatives, and Harmonicity -/

section MonopoleEquation

/-- Euclidean gradient on `ℝ³` (`EuclideanSpace ℝ (Fin 3)`). -/
@[expose] def grad3 (f : E3 → ℝ) (y : E3) : E3 := toLp 2 ![
  fderiv ℝ f y (EuclideanSpace.single 0 1), fderiv ℝ f y (EuclideanSpace.single 1 1),
  fderiv ℝ f y (EuclideanSpace.single 2 1)]
theorem grad3_def (f : E3 → ℝ) (y : E3) : grad3 f y = toLp 2 ![
    fderiv ℝ f y (EuclideanSpace.single 0 1), fderiv ℝ f y (EuclideanSpace.single 1 1),
    fderiv ℝ f y (EuclideanSpace.single 2 1)] := rfl
@[simp, grind =] theorem grad3_apply (f : E3 → ℝ) (y : E3) (i : Fin 3) :
    grad3 f y i = fderiv ℝ f y (EuclideanSpace.single i 1) := by fin_cases i <;> rfl

/-- Euclidean curl of a `1`-form `A : ℝ³ → (ℝ³ →L[ℝ] ℝ)`. -/
@[expose] def curl3 (A : E3 → E3 →L[ℝ] ℝ) (y : E3) : E3 := toLp 2 ![
  fderiv ℝ (fun z ↦ A z (EuclideanSpace.single 2 1)) y (EuclideanSpace.single 1 1) -
    fderiv ℝ (fun z ↦ A z (EuclideanSpace.single 1 1)) y (EuclideanSpace.single 2 1),
  fderiv ℝ (fun z ↦ A z (EuclideanSpace.single 0 1)) y (EuclideanSpace.single 2 1) -
    fderiv ℝ (fun z ↦ A z (EuclideanSpace.single 2 1)) y (EuclideanSpace.single 0 1),
  fderiv ℝ (fun z ↦ A z (EuclideanSpace.single 1 1)) y (EuclideanSpace.single 0 1) -
    fderiv ℝ (fun z ↦ A z (EuclideanSpace.single 0 1)) y (EuclideanSpace.single 1 1)]
theorem curl3_def (A : E3 → E3 →L[ℝ] ℝ) (y : E3) : curl3 A y = toLp 2 ![
    fderiv ℝ (fun z ↦ A z (EuclideanSpace.single 2 1)) y (EuclideanSpace.single 1 1) -
      fderiv ℝ (fun z ↦ A z (EuclideanSpace.single 1 1)) y (EuclideanSpace.single 2 1),
    fderiv ℝ (fun z ↦ A z (EuclideanSpace.single 0 1)) y (EuclideanSpace.single 2 1) -
      fderiv ℝ (fun z ↦ A z (EuclideanSpace.single 2 1)) y (EuclideanSpace.single 0 1),
    fderiv ℝ (fun z ↦ A z (EuclideanSpace.single 1 1)) y (EuclideanSpace.single 0 1) -
      fderiv ℝ (fun z ↦ A z (EuclideanSpace.single 0 1)) y (EuclideanSpace.single 1 1)] := rfl
@[simp, grind =] theorem curl3_apply_zero (A : E3 → E3 →L[ℝ] ℝ) (y : E3) : curl3 A y 0 =
    fderiv ℝ (fun z ↦ A z (EuclideanSpace.single 2 1)) y (EuclideanSpace.single 1 1) -
      fderiv ℝ (fun z ↦ A z (EuclideanSpace.single 1 1)) y (EuclideanSpace.single 2 1) := rfl
@[simp, grind =] theorem curl3_apply_one (A : E3 → E3 →L[ℝ] ℝ) (y : E3) : curl3 A y 1 =
    fderiv ℝ (fun z ↦ A z (EuclideanSpace.single 0 1)) y (EuclideanSpace.single 2 1) -
      fderiv ℝ (fun z ↦ A z (EuclideanSpace.single 2 1)) y (EuclideanSpace.single 0 1) := rfl
@[simp, grind =] theorem curl3_apply_two (A : E3 → E3 →L[ℝ] ℝ) (y : E3) : curl3 A y 2 =
    fderiv ℝ (fun z ↦ A z (EuclideanSpace.single 1 1)) y (EuclideanSpace.single 0 1) -
      fderiv ℝ (fun z ↦ A z (EuclideanSpace.single 0 1)) y (EuclideanSpace.single 1 1) := rfl

/-- Hodge star `*_{ℝ³} df` as a `2`-form on `ℝ³`. -/
@[expose] def hodgeStarGrad3 (f : E3 → ℝ) (y : E3) : E3 [⋀^Fin 2]→L[ℝ] ℝ :=
  grad3 f y 0 • (coordOneForm 1).wedge (coordOneForm 2) +
    grad3 f y 1 • (coordOneForm 2).wedge (coordOneForm 0) +
    grad3 f y 2 • (coordOneForm 0).wedge (coordOneForm 1)
theorem hodgeStarGrad3_def (f : E3 → ℝ) (y : E3) : hodgeStarGrad3 f y =
    grad3 f y 0 • (coordOneForm 1).wedge (coordOneForm 2) +
      grad3 f y 1 • (coordOneForm 2).wedge (coordOneForm 0) +
      grad3 f y 2 • (coordOneForm 0).wedge (coordOneForm 1) := rfl
@[simp, grind =] theorem hodgeStarGrad3_apply (f : E3 → ℝ) (y u v : E3) :
    hodgeStarGrad3 f y ![u, v] = grad3 f y 0 * (u 1 * v 2 - v 1 * u 2) +
      grad3 f y 1 * (u 2 * v 0 - v 2 * u 0) + grad3 f y 2 * (u 0 * v 1 - v 0 * u 1) := by
  simp [hodgeStarGrad3_def, ContinuousAlternatingMap.wedge_apply_one_one]

/-- Euclidean Laplacian `Δ f = ∂₀² f + ∂₁² f + ∂₂² f` on `ℝ³`. -/
@[expose] def laplacian3 (f : E3 → ℝ) (y : E3) : ℝ := ∑ i : Fin 3,
  fderiv ℝ (fun z ↦ fderiv ℝ f z (EuclideanSpace.single i 1)) y (EuclideanSpace.single i 1)
theorem laplacian3_def (f : E3 → ℝ) (y : E3) : laplacian3 f y = ∑ i : Fin 3,
    fderiv ℝ (fun z ↦ fderiv ℝ f z (EuclideanSpace.single i 1)) y (EuclideanSpace.single i 1) := rfl

private lemma vec3_decomp (v : E3) : v = v 0 • EuclideanSpace.single 0 1 +
    v 1 • EuclideanSpace.single 1 1 + v 2 • EuclideanSpace.single 2 1 :=
  PiLp.ext fun i ↦ by fin_cases i <;> simp

private lemma linear_expand_three (L : E3 →L[ℝ] ℝ) (v : E3) : L v =
    v 0 * L (EuclideanSpace.single 0 1) + v 1 * L (EuclideanSpace.single 1 1) +
      v 2 * L (EuclideanSpace.single 2 1) := by
  conv_lhs => rw [vec3_decomp v]
  simp only [map_add, map_smul, smul_eq_mul]

private lemma bilinear_expand_three (B : E3 →L[ℝ] E3 →L[ℝ] ℝ) (p q : E3) : B p q =
    p 0 * (q 0 * B (EuclideanSpace.single 0 1) (EuclideanSpace.single 0 1) +
           q 1 * B (EuclideanSpace.single 0 1) (EuclideanSpace.single 1 1) +
           q 2 * B (EuclideanSpace.single 0 1) (EuclideanSpace.single 2 1)) +
    p 1 * (q 0 * B (EuclideanSpace.single 1 1) (EuclideanSpace.single 0 1) +
           q 1 * B (EuclideanSpace.single 1 1) (EuclideanSpace.single 1 1) +
           q 2 * B (EuclideanSpace.single 1 1) (EuclideanSpace.single 2 1)) +
    p 2 * (q 0 * B (EuclideanSpace.single 2 1) (EuclideanSpace.single 0 1) +
           q 1 * B (EuclideanSpace.single 2 1) (EuclideanSpace.single 1 1) +
           q 2 * B (EuclideanSpace.single 2 1) (EuclideanSpace.single 2 1)) := by
  conv_lhs => rw [vec3_decomp p]
  simp only [map_add, map_smul, _root_.add_apply, _root_.smul_apply, smul_eq_mul]
  rw [linear_expand_three _ q, linear_expand_three _ q, linear_expand_three _ q]

private lemma fderiv_eval_eq {A : E3 → E3 →L[ℝ] ℝ} {y : E3} (hA : DifferentiableAt ℝ A y)
    (u v : E3) : fderiv ℝ (fun z ↦ A z v) y u = fderiv ℝ A y u v := by
  have hd : HasFDerivAt (fun z ↦ A z v)
      ((ContinuousLinearMap.apply ℝ ℝ v).comp (fderiv ℝ A y)) y :=
    (ContinuousLinearMap.apply ℝ ℝ v).hasFDerivAt.comp y hA.hasFDerivAt
  rw [hd.fderiv]; rfl

private lemma differentiableAt_ghConnOneForm {A : E3 → E3 →L[ℝ] ℝ} {x : E4}
    (hA : DifferentiableAt ℝ A (ghProj x)) : DifferentiableAt ℝ (ghConnOneForm A) x := by
  let L : (E3 →L[ℝ] ℝ) →L[ℝ] (E4 [⋀^Fin 1]→L[ℝ] ℝ) := LinearMap.toContinuousLinearMap
    { toFun := fun a ↦ ContinuousAlternatingMap.ofSubsingleton ℝ E4 ℝ (0 : Fin 1) (a.comp ghProj)
      map_add' := fun a b ↦ by ext v; simp
      map_smul' := fun c a ↦ by ext v; simp }
  have heq : ghConnOneForm A = fun z ↦ coordOneForm (n := 4) 0 + L (A (ghProj z)) := by
    ext z v; simp [ghConnOneForm_apply, L]
  rw [heq]; exact (differentiableAt_const _).add (L.differentiableAt.comp x (hA.comp x
    ghProj.differentiableAt))

private lemma differentiableAt_ghForm {f : E3 → ℝ} {A : E3 → E3 →L[ℝ] ℝ} {x : E4}
    (hf : DifferentiableAt ℝ f (ghProj x)) (hA : DifferentiableAt ℝ A (ghProj x)) (i : Fin 3) :
    DifferentiableAt ℝ (ghForm f A i) x := by
  have wedgeCLM (β : E4 [⋀^Fin 1]→L[ℝ] ℝ) :
      DifferentiableAt ℝ (fun z ↦ (ghConnOneForm A z).wedge β) x := by
    let W : (E4 [⋀^Fin 1]→L[ℝ] ℝ) →L[ℝ] (E4 [⋀^Fin 2]→L[ℝ] ℝ) := LinearMap.toContinuousLinearMap
      { toFun := fun α ↦ α.wedge β
        map_add' := fun α₁ α₂ ↦ ContinuousAlternatingMap.wedge_add_left α₁ α₂ β
        map_smul' := fun c α ↦ ContinuousAlternatingMap.wedge_smul_left c α β }
    exact W.differentiableAt.comp x (differentiableAt_ghConnOneForm hA)
  have hf' : DifferentiableAt ℝ (fun z ↦ f (ghProj z)) x := hf.comp x ghProj.differentiableAt
  fin_cases i
  · exact (wedgeCLM (coordOneForm 1)).sub (hf'.smul_const _)
  · exact (wedgeCLM (coordOneForm 2)).sub (hf'.smul_const _)
  · exact (wedgeCLM (coordOneForm 3)).sub (hf'.smul_const _)

private lemma fderiv_ghConnForm_comp {A : E3 → E3 →L[ℝ] ℝ} {x : E4}
    (hA : DifferentiableAt ℝ A (ghProj x)) (v : E4) :
    HasFDerivAt (fun z ↦ ghConnForm A z v)
      (((ContinuousLinearMap.apply ℝ ℝ (ghProj v)).comp (fderiv ℝ A (ghProj x))).comp ghProj)
      x := by
  have h1 := ((ContinuousLinearMap.apply ℝ ℝ (ghProj v)).hasFDerivAt.comp x
    (hA.hasFDerivAt.comp x ghProj.hasFDerivAt)).const_add (v 0)
  have hassoc : (ContinuousLinearMap.apply ℝ ℝ (ghProj v)).comp
      ((fderiv ℝ A (ghProj x)).comp ghProj) =
      ((ContinuousLinearMap.apply ℝ ℝ (ghProj v)).comp (fderiv ℝ A (ghProj x))).comp ghProj :=
    (ContinuousLinearMap.comp_assoc _ _ _).symm
  exact hassoc ▸ h1

/-- Exterior derivative of `A : ℝ³ → (ℝ³ →L[ℝ] ℝ)` equals `*_{ℝ³} df` iff `curl A = grad f`. -/
theorem extDeriv_oneForm_eq_hodgeStarGrad3_iff {f : E3 → ℝ} {A : E3 → E3 →L[ℝ] ℝ} {y : E3}
    (hA : DifferentiableAt ℝ A y) :
    extDeriv (fun z ↦ ContinuousAlternatingMap.ofSubsingleton ℝ _ ℝ (0 : Fin 1) (A z)) y =
      hodgeStarGrad3 f y ↔ curl3 A y = grad3 f y := by
  let e1 := ContinuousAlternatingMap.ofSubsingletonLIE (𝕜 := ℝ) (E := E3) (F := ℝ) (0 : Fin 1)
  have hAf : DifferentiableAt ℝ (fun z ↦
      ContinuousAlternatingMap.ofSubsingleton ℝ _ ℝ (0 : Fin 1) (A z)) y :=
    e1.toContinuousLinearMap.differentiableAt.comp y hA
  have hformula (u v : E3) :
      extDeriv (fun z ↦ ContinuousAlternatingMap.ofSubsingleton ℝ _ ℝ (0 : Fin 1) (A z)) y
          ![u, v] = curl3 A y 0 * (u 1 * v 2 - v 1 * u 2) +
        curl3 A y 1 * (u 2 * v 0 - v 2 * u 0) + curl3 A y 2 * (u 0 * v 1 - v 0 * u 1) := by
    rw [extDeriv_apply hAf, Fin.sum_univ_two]
    have h0 : Fin.removeNth 0 ![u, v] = ![v] := by ext i; fin_cases i; rfl
    have h1 : Fin.removeNth 1 ![u, v] = ![u] := by ext i; fin_cases i; rfl
    simp only [Fin.val_zero, pow_zero, one_smul, Fin.val_one, pow_one, neg_smul, h0, h1,
      Matrix.cons_val_zero, Matrix.cons_val_one,
      show (fun z ↦ ContinuousAlternatingMap.ofSubsingleton ℝ _ ℝ (0 : Fin 1) (A z) ![v]) =
        fun z ↦ A z v from rfl,
      show (fun z ↦ ContinuousAlternatingMap.ofSubsingleton ℝ _ ℝ (0 : Fin 1) (A z) ![u]) =
        fun z ↦ A z u from rfl, fderiv_eval_eq hA, curl3_apply_zero, curl3_apply_one,
      curl3_apply_two]
    rw [bilinear_expand_three _ u v, bilinear_expand_three _ v u]; ring
  constructor
  · intro h; refine PiLp.ext fun i ↦ ?_
    fin_cases i
    · have hc := congrArg (fun ω ↦ ω ![EuclideanSpace.single 1 1, EuclideanSpace.single 2 1]) h
      simpa [hformula, hodgeStarGrad3_apply, PiLp.single_apply] using hc
    · have hc := congrArg (fun ω ↦ ω ![EuclideanSpace.single 2 1, EuclideanSpace.single 0 1]) h
      simpa [hformula, hodgeStarGrad3_apply, PiLp.single_apply] using hc
    · have hc := congrArg (fun ω ↦ ω ![EuclideanSpace.single 0 1, EuclideanSpace.single 1 1]) h
      simpa [hformula, hodgeStarGrad3_apply, PiLp.single_apply] using hc
  · intro h; ext w
    rw [show w = ![w 0, w 1] from (FinVec.etaExpand_eq w).symm, hformula, hodgeStarGrad3_apply, h]

/-- Pullback form of the monopole equation on `ℝ⁴`:
`dη = π^* (*_{ℝ³} df)` iff `curl A (π x) = grad f (π x)`. -/
theorem extDeriv_ghConnOneForm_eq_pullback_iff {f : E3 → ℝ} {A : E3 → E3 →L[ℝ] ℝ} {x : E4}
    (hA : DifferentiableAt ℝ A (ghProj x)) :
    extDeriv (ghConnOneForm A) x = (hodgeStarGrad3 f (ghProj x)).compContinuousLinearMap ghProj ↔
      curl3 A (ghProj x) = grad3 f (ghProj x) := by
  let e1 := ContinuousAlternatingMap.ofSubsingletonLIE (𝕜 := ℝ) (E := E3) (F := ℝ) (0 : Fin 1)
  have heq (u v : E4) : extDeriv (ghConnOneForm A) x ![u, v] =
      extDeriv (fun z ↦ ContinuousAlternatingMap.ofSubsingleton ℝ _ ℝ (0 : Fin 1) (A z))
        (ghProj x) ![ghProj u, ghProj v] := by
    have hAf : DifferentiableAt ℝ (fun z ↦
        ContinuousAlternatingMap.ofSubsingleton ℝ _ ℝ (0 : Fin 1) (A z)) (ghProj x) :=
      e1.toContinuousLinearMap.differentiableAt.comp _ hA
    rw [extDeriv_apply (differentiableAt_ghConnOneForm hA), extDeriv_apply hAf, Fin.sum_univ_two,
      Fin.sum_univ_two]
    have h0 : Fin.removeNth 0 ![u, v] = ![v] := by ext i; fin_cases i; rfl
    have h1 : Fin.removeNth 1 ![u, v] = ![u] := by ext i; fin_cases i; rfl
    have h0' : Fin.removeNth 0 ![ghProj u, ghProj v] = ![ghProj v] := by ext i; fin_cases i; rfl
    have h1' : Fin.removeNth 1 ![ghProj u, ghProj v] = ![ghProj u] := by ext i; fin_cases i; rfl
    simp only [Fin.val_zero, pow_zero, one_smul, Fin.val_one, pow_one, neg_smul, h0, h1, h0', h1',
      Matrix.cons_val_zero, Matrix.cons_val_one,
      show (fun z ↦ ghConnOneForm A z ![v]) = fun z ↦ ghConnForm A z v from rfl,
      show (fun z ↦ ghConnOneForm A z ![u]) = fun z ↦ ghConnForm A z u from rfl,
      (fderiv_ghConnForm_comp hA v).fderiv, (fderiv_ghConnForm_comp hA u).fderiv,
      ContinuousLinearMap.comp_apply, ContinuousLinearMap.apply_apply,
      show (fun z ↦ ContinuousAlternatingMap.ofSubsingleton ℝ _ ℝ (0 : Fin 1) (A z) ![ghProj v]) =
        fun z ↦ A z (ghProj v) from rfl,
      show (fun z ↦ ContinuousAlternatingMap.ofSubsingleton ℝ _ ℝ (0 : Fin 1) (A z) ![ghProj u]) =
        fun z ↦ A z (ghProj u) from rfl, fderiv_eval_eq hA]
  rw [← extDeriv_oneForm_eq_hodgeStarGrad3_iff hA]
  constructor
  · intro h; ext w; rw [show w = ![w 0, w 1] from (FinVec.etaExpand_eq w).symm]
    have hc := congrArg (fun Ω : E4 [⋀^Fin 2]→L[ℝ] ℝ ↦ Ω ![ghLift (w 0), ghLift (w 1)]) h
    rw [heq, ghProj_ghLift, ghProj_ghLift,
      ContinuousAlternatingMap.compContinuousLinearMap_apply] at hc
    convert hc using 2; ext i; fin_cases i <;> simp [ghProj_ghLift]
  · intro h; ext w
    rw [show w = ![w 0, w 1] from (FinVec.etaExpand_eq w).symm, heq, h,
      ContinuousAlternatingMap.compContinuousLinearMap_apply]
    congr 1; ext i; fin_cases i <;> rfl

/-- Exact exterior derivative formula for each Gibbons–Hawking `2`-form `ghForm f A i`. -/
theorem extDeriv_ghForm_apply {f : E3 → ℝ} {A : E3 → E3 →L[ℝ] ℝ} {x : E4}
    (hf : DifferentiableAt ℝ f (ghProj x)) (hA : DifferentiableAt ℝ A (ghProj x))
    (i : Fin 3) (u v w : E4) : extDeriv (ghForm f A i) x ![u, v, w] =
      (curl3 A (ghProj x) i - grad3 f (ghProj x) i) *
        (u 1 * (v 2 * w 3 - v 3 * w 2) - u 2 * (v 1 * w 3 - v 3 * w 1) +
          u 3 * (v 1 * w 2 - v 2 * w 1)) := by
  rw [extDeriv_apply (differentiableAt_ghForm hf hA i), Fin.sum_univ_three]
  have h0 : Fin.removeNth 0 ![u, v, w] = ![v, w] := by ext k; fin_cases k <;> rfl
  have h1 : Fin.removeNth 1 ![u, v, w] = ![u, w] := by ext k; fin_cases k <;> rfl
  have h2 : Fin.removeNth 2 ![u, v, w] = ![u, v] := by ext k; fin_cases k <;> rfl
  simp only [Fin.val_zero, pow_zero, one_smul, Fin.val_one, pow_one, neg_smul, Fin.val_two,
    neg_one_sq, h0, h1, h2, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two,
    Matrix.head_cons, Matrix.tail_cons]
  have hf_exp (p : E4) : fderiv ℝ f (ghProj x) (ghProj p) =
      p 1 * grad3 f (ghProj x) 0 + p 2 * grad3 f (ghProj x) 1 + p 3 * grad3 f (ghProj x) 2 := by
    rw [linear_expand_three]; rfl
  have hterm (c₁ c₂ c₃ : ℝ) (p q r : E4) :
      fderiv ℝ (fun z ↦ (ghConnForm A z p * c₁ - ghConnForm A z q * c₂) - f (ghProj z) * c₃) x r =
        fderiv ℝ A (ghProj x) (ghProj r) (ghProj p) * c₁ -
          fderiv ℝ A (ghProj x) (ghProj r) (ghProj q) * c₂ -
          fderiv ℝ f (ghProj x) (ghProj r) * c₃ := by
    have hfc : HasFDerivAt (fun z ↦ f (ghProj z))
        ((fderiv ℝ f (ghProj x)).comp ghProj) x :=
      hf.hasFDerivAt.comp x ghProj.hasFDerivAt
    have hd := (((fderiv_ghConnForm_comp hA p).mul_const c₁).fun_sub
      ((fderiv_ghConnForm_comp hA q).mul_const c₂)).fun_sub (hfc.mul_const c₃)
    rw [hd.fderiv]; simp [ContinuousLinearMap.comp_apply, ContinuousLinearMap.apply_apply]; ring
  fin_cases i <;> {
    simp only [Fin.zero_eta, Fin.mk_one, Fin.reduceFinMk, Fin.isValue, ghForm_zero_apply,
      ghForm_one_apply, ghForm_two_apply, hterm, hf_exp, curl3_apply_zero, curl3_apply_one,
      curl3_apply_two, fderiv_eval_eq hA]
    rw [bilinear_expand_three _ (ghProj u) (ghProj v),
      bilinear_expand_three _ (ghProj u) (ghProj w),
      bilinear_expand_three _ (ghProj v) (ghProj u),
      bilinear_expand_three _ (ghProj v) (ghProj w),
      bilinear_expand_three _ (ghProj w) (ghProj u),
      bilinear_expand_three _ (ghProj w) (ghProj v)]
    simp only [ghProj_apply, Fin.succ_zero_eq_one, Fin.succ_one_eq_two, Fin.reduceSucc]; ring }

/-- Each Gibbons–Hawking `2`-form `ω_i` is closed at `x` iff `(curl A)_i = (grad f)_i` at `π x`. -/
theorem extDeriv_ghForm_eq_zero_iff {f : E3 → ℝ} {A : E3 → E3 →L[ℝ] ℝ} {x : E4}
    (hf : DifferentiableAt ℝ f (ghProj x)) (hA : DifferentiableAt ℝ A (ghProj x)) (i : Fin 3) :
    extDeriv (ghForm f A i) x = 0 ↔ curl3 A (ghProj x) i = grad3 f (ghProj x) i := by
  constructor
  · intro h
    have hc := congrArg (fun Ω ↦ Ω ![EuclideanSpace.single 1 1, EuclideanSpace.single 2 1,
      EuclideanSpace.single 3 1]) h
    rw [extDeriv_ghForm_apply hf hA i] at hc
    change _ = (0 : ℝ) at hc
    simp only [PiLp.single_apply, Fin.reduceEq, ↓reduceIte] at hc; linarith
  · intro h; ext v
    rw [show v = ![v 0, v 1, v 2] from (FinVec.etaExpand_eq v).symm,
      extDeriv_ghForm_apply hf hA i, h, sub_self, zero_mul]
    rfl

/-- **Monopole equation iff closedness of the triple**: `∀ i, dω_i(x) = 0 ↔ curl A = grad f`. -/
theorem extDeriv_ghForm_eq_zero_iff_curl3_eq_grad3 {f : E3 → ℝ} {A : E3 → E3 →L[ℝ] ℝ} {x : E4}
    (hf : DifferentiableAt ℝ f (ghProj x)) (hA : DifferentiableAt ℝ A (ghProj x)) :
    (∀ i : Fin 3, extDeriv (ghForm f A i) x = 0) ↔ curl3 A (ghProj x) = grad3 f (ghProj x) := by
  simp only [extDeriv_ghForm_eq_zero_iff hf hA]
  exact ⟨fun h ↦ PiLp.ext h, fun h i ↦ congrFun (congrArg ofLp h) i⟩

/-- **Monopole equation iff closedness (`dη = π^* (*_{ℝ³} df)`)**. -/
theorem extDeriv_ghForm_eq_zero_iff_monopole {f : E3 → ℝ} {A : E3 → E3 →L[ℝ] ℝ} {x : E4}
    (hf : DifferentiableAt ℝ f (ghProj x)) (hA : DifferentiableAt ℝ A (ghProj x)) :
    (∀ i : Fin 3, extDeriv (ghForm f A i) x = 0) ↔
      extDeriv (ghConnOneForm A) x =
        (hodgeStarGrad3 f (ghProj x)).compContinuousLinearMap ghProj :=
  (extDeriv_ghForm_eq_zero_iff_curl3_eq_grad3 hf hA).trans
    (extDeriv_ghConnOneForm_eq_pullback_iff hA).symm

/-- Divergence of the curl vanishes identically for any `C²` `1`-form `A` on `ℝ³`. -/
theorem div_curl3_eq_zero {A : E3 → E3 →L[ℝ] ℝ} {y : E3} (hA : ContDiffAt ℝ 2 A y) :
    ∑ i : Fin 3, fderiv ℝ (fun z ↦ curl3 A z i) y (EuclideanSpace.single i 1) = 0 := by
  have hcomp (k : Fin 3) : ContDiffAt ℝ 2 (fun z ↦ A z (EuclideanSpace.single k 1)) y :=
    (ContinuousLinearMap.apply ℝ ℝ (EuclideanSpace.single k 1)).contDiff.contDiffAt.fun_comp y hA
  have hsym (k i j : Fin 3) :
      fderiv ℝ (fun z ↦ fderiv ℝ (fun w ↦ A w (EuclideanSpace.single k 1)) z
          (EuclideanSpace.single j 1)) y (EuclideanSpace.single i 1) =
        fderiv ℝ (fun z ↦ fderiv ℝ (fun w ↦ A w (EuclideanSpace.single k 1)) z
          (EuclideanSpace.single i 1)) y (EuclideanSpace.single j 1) := by
    have hd : DifferentiableAt ℝ (fderiv ℝ (fun w ↦ A w (EuclideanSpace.single k 1))) y :=
      (hcomp k).fderiv_right (by norm_num) |>.differentiableAt one_ne_zero
    rw [fderiv_eval_eq hd, fderiv_eval_eq hd]; exact (hcomp k).isSymmSndFDerivAt (by simp) _ _
  have hd_part (k j : Fin 3) : DifferentiableAt ℝ (fun z ↦
      fderiv ℝ (fun w ↦ A w (EuclideanSpace.single k 1)) z (EuclideanSpace.single j 1)) y :=
    (((hcomp k).fderiv_right (by norm_num)).differentiableAt one_ne_zero).clm_apply
      (differentiableAt_const _)
  rw [Fin.sum_univ_three]
  simp only [curl3_apply_zero, curl3_apply_one, curl3_apply_two]
  rw [fderiv_fun_sub (hd_part 2 1) (hd_part 1 2), fderiv_fun_sub (hd_part 0 2) (hd_part 2 0),
      fderiv_fun_sub (hd_part 1 0) (hd_part 0 1)]
  simp only [_root_.sub_apply]; rw [hsym 2 0 1, hsym 0 1 2, hsym 1 2 0]; ring

/-- **Harmonicity from the monopole equation**: if `A` is `C²` at `y` and `curl A = grad f`
near `y`, then `f` is harmonic at `y` (`Δ f(y) = 0`). -/
theorem laplacian3_eq_zero_of_curl3_eq_grad3 {f : E3 → ℝ} {A : E3 → E3 →L[ℝ] ℝ} {y : E3}
    (hA : ContDiffAt ℝ 2 A y) (hmono : curl3 A =ᶠ[𝓝 y] grad3 f) : laplacian3 f y = 0 := by
  rw [laplacian3_def]
  have hcoord (i : Fin 3) :
      fderiv ℝ (fun z ↦ fderiv ℝ f z (EuclideanSpace.single i 1)) y (EuclideanSpace.single i 1) =
        fderiv ℝ (fun z ↦ curl3 A z i) y (EuclideanSpace.single i 1) := by
    have hev : (fun z ↦ grad3 f z i) =ᶠ[𝓝 y] (fun z ↦ curl3 A z i) :=
      hmono.symm.mono fun z hz ↦ congrFun (congrArg ofLp hz) i
    simpa only [grad3_apply] using
      congrArg (fun L : E3 →L[ℝ] ℝ ↦ L (EuclideanSpace.single i 1)) hev.fderiv_eq
  simp_rw [hcoord]; exact div_curl3_eq_zero hA

/-- **Harmonicity from `dA = *_{ℝ³} df`**: if `A` is `C²` at `y` and `dA = *_{ℝ³} df` near `y`,
then `Δ f(y) = 0`. -/
theorem laplacian3_eq_zero_of_monopole {f : E3 → ℝ} {A : E3 → E3 →L[ℝ] ℝ} {y : E3}
    (hA : ContDiffAt ℝ 2 A y) (hmono : ∀ᶠ z in 𝓝 y,
      extDeriv (fun w ↦ ContinuousAlternatingMap.ofSubsingleton ℝ _ ℝ (0 : Fin 1) (A w)) z =
        hodgeStarGrad3 f z) : laplacian3 f y = 0 := by
  have hdiff : ∀ᶠ z in 𝓝 y, DifferentiableAt ℝ A z :=
    (hA.eventually (by norm_num)).mono fun z hz ↦ hz.differentiableAt (by norm_num)
  exact laplacian3_eq_zero_of_curl3_eq_grad3 hA <|
    (hdiff.and hmono).mono fun z ⟨hd, hm⟩ ↦ (extDeriv_oneForm_eq_hodgeStarGrad3_iff hd).mp hm

/-- **Flat cylinder special case**: constant `f = c > 0` and `A = 0` satisfy the monopole
equation, harmonicity, closedness of all `ghForm`, and positive-definiteness of `ghMetric`. -/
theorem flatCylinder_gh_properties {c : ℝ} (hc : 0 < c) (x : E4) (y : E3) :
    curl3 (fun _ ↦ 0) y = grad3 (fun _ ↦ c) y ∧ laplacian3 (fun _ ↦ c) y = 0 ∧
    (∀ i : Fin 3, extDeriv (ghForm (fun _ ↦ c) (fun _ ↦ 0) i) x = 0) ∧
    (∀ u : E4, u ≠ 0 → 0 < ghMetric (fun _ ↦ c) (fun _ ↦ 0) x u u) := by
  have hz (z : E3) : curl3 (fun _ ↦ 0) z = grad3 (fun _ ↦ c) z :=
    PiLp.ext fun i ↦ by fin_cases i <;> simp [curl3_apply_zero, curl3_apply_one, curl3_apply_two]
  refine ⟨hz y, by simp [laplacian3_def], fun i ↦ ?_, fun u hu ↦ ghMetric_pos_of_ne_zero hc hu⟩
  rw [extDeriv_ghForm_eq_zero_iff (differentiableAt_const c) (differentiableAt_const 0) i,
    hz (ghProj x)]

end MonopoleEquation

/-! ### 4. Hopf Fibration and Reverse Gibbons–Hawking on `ℝ⁴ \ {0} → ℝ³ \ {0}` -/

section HopfFibration

private lemma norm_sq_eq_sum4 (x : E4) : ‖x‖ ^ 2 = x 0 ^ 2 + x 1 ^ 2 + x 2 ^ 2 + x 3 ^ 2 := by
  rw [← real_inner_self_eq_norm_sq, PiLp.inner_apply, Fin.sum_univ_four]
  simp only [Fin.isValue, RCLike.inner_apply, conj_trivial]; ring

private lemma norm_sq_eq_sum3 (y : E3) : ‖y‖ ^ 2 = y 0 ^ 2 + y 1 ^ 2 + y 2 ^ 2 := by
  rw [← real_inner_self_eq_norm_sq, PiLp.inner_apply, Fin.sum_univ_three]
  simp only [Fin.isValue, RCLike.inner_apply, conj_trivial]; ring

/-- Isometric quaternionic identification `ℝ⁴ ≃ₗᵢ[ℝ] ℍ`,
`(x₀, x₁, x₂, x₃) ↦ x₀ + x₁ i + x₂ j - x₃ k`. -/
@[expose] def hopfToQuat : E4 ≃ₗᵢ[ℝ] ℍ where
  toFun x := ⟨x 0, x 1, x 2, -x 3⟩
  map_add' x y := by ext <;> simp [add_comm]
  map_smul' c x := by ext <;> simp
  invFun q := toLp 2 ![q.re, q.imI, q.imJ, -q.imK]
  left_inv x := PiLp.ext fun i ↦ by fin_cases i <;> simp
  right_inv q := by ext <;> simp
  norm_map' x := by
    refine (sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _)).mp ?_
    rw [← real_inner_self_eq_norm_sq, Quaternion.inner_self, Quaternion.normSq_def',
      norm_sq_eq_sum4]; dsimp; ring
theorem hopfToQuat_def (x : E4) : hopfToQuat x = ⟨x 0, x 1, x 2, -x 3⟩ := rfl
@[simp, grind =] theorem hopfToQuat_re (x : E4) : (hopfToQuat x).re = x 0 := rfl
@[simp, grind =] theorem hopfToQuat_imI (x : E4) : (hopfToQuat x).imI = x 1 := rfl
@[simp, grind =] theorem hopfToQuat_imJ (x : E4) : (hopfToQuat x).imJ = x 2 := rfl
@[simp, grind =] theorem hopfToQuat_imK (x : E4) : (hopfToQuat x).imK = -x 3 := rfl
@[simp, grind =] theorem hopfToQuat_symm_apply (q : ℍ) :
    hopfToQuat.symm q = toLp 2 ![q.re, q.imI, q.imJ, -q.imK] := rfl

/-- Left `-i` circle action `θ ↦ (cos θ - i sin θ) · hopfToQuat x` on `ℝ⁴`. -/
@[expose] def hopfCircleAction (θ : ℝ) (x : E4) : E4 :=
  hopfToQuat.symm (⟨Real.cos θ, -Real.sin θ, 0, 0⟩ * hopfToQuat x)
theorem hopfCircleAction_def (θ : ℝ) (x : E4) : hopfCircleAction θ x =
    hopfToQuat.symm (⟨Real.cos θ, -Real.sin θ, 0, 0⟩ * hopfToQuat x) := rfl
/-- Explicit coordinate formula for `hopfCircleAction θ x`. -/
theorem hopfCircleAction_eq (θ : ℝ) (x : E4) : hopfCircleAction θ x = toLp 2 ![
    x 0 * Real.cos θ + x 1 * Real.sin θ, -x 0 * Real.sin θ + x 1 * Real.cos θ,
    x 2 * Real.cos θ - x 3 * Real.sin θ, x 3 * Real.cos θ + x 2 * Real.sin θ] :=
  PiLp.ext fun i ↦ by fin_cases i <;> simp [hopfCircleAction_def] <;> ring
@[simp, grind =] theorem hopfCircleAction_zero (x : E4) : hopfCircleAction 0 x = x := by
  rw [hopfCircleAction_eq]; exact PiLp.ext fun i ↦ by fin_cases i <;> simp
theorem hopfCircleAction_add (θ₁ θ₂ : ℝ) (x : E4) :
    hopfCircleAction (θ₁ + θ₂) x = hopfCircleAction θ₁ (hopfCircleAction θ₂ x) := by
  rw [hopfCircleAction_def, hopfCircleAction_def, hopfCircleAction_def,
    hopfToQuat.apply_symm_apply, ← mul_assoc]
  congr 2; ext <;> simp [Real.cos_add, Real.sin_add]; ring

/-- Killing vector field `X = (x₁, -x₀, -x₃, x₂)` generating `hopfCircleAction`. -/
@[expose] def hopfKillingField (x : E4) : E4 := toLp 2 ![x 1, -x 0, -x 3, x 2]
theorem hopfKillingField_def (x : E4) : hopfKillingField x = toLp 2 ![x 1, -x 0, -x 3, x 2] := rfl
@[simp, grind =] theorem hopfKillingField_apply_zero (x : E4) : hopfKillingField x 0 = x 1 := rfl
@[simp, grind =] theorem hopfKillingField_apply_one (x : E4) : hopfKillingField x 1 = -x 0 := rfl
@[simp, grind =] theorem hopfKillingField_apply_two (x : E4) : hopfKillingField x 2 = -x 3 := rfl
@[simp, grind =] theorem hopfKillingField_apply_three (x : E4) : hopfKillingField x 3 = x 2 := rfl
/-- The Hopf Killing field has norm `‖X(x)‖ = ‖x‖`. -/
@[simp, grind =] theorem norm_hopfKillingField (x : E4) : ‖hopfKillingField x‖ = ‖x‖ := by
  refine (sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _)).mp ?_
  rw [norm_sq_eq_sum4, norm_sq_eq_sum4]; simp; ring
/-- The Hopf Killing field is orthogonal to the position vector: `⟪x, X(x)⟫ = 0`. -/
@[simp, grind =] theorem inner_hopfKillingField (x : E4) : ⟪x, hopfKillingField x⟫ = 0 := by
  rw [PiLp.inner_apply, Fin.sum_univ_four]
  simp only [Fin.isValue, RCLike.inner_apply, conj_trivial, hopfKillingField_apply_zero,
    hopfKillingField_apply_one, hopfKillingField_apply_two, hopfKillingField_apply_three]; ring

/-- `hopfKillingField x` is the infinitesimal generator of `hopfCircleAction` at `θ = 0`. -/
theorem hasDerivAt_hopfCircleAction_zero (x : E4) :
    HasDerivAt (fun θ ↦ hopfCircleAction θ x) (hopfKillingField x) 0 := by
  have heq : (fun θ ↦ hopfCircleAction θ x) =
      fun θ ↦ (EuclideanSpace.equiv (Fin 4) ℝ).symm ![
        x 0 * Real.cos θ + x 1 * Real.sin θ, -x 0 * Real.sin θ + x 1 * Real.cos θ,
        x 2 * Real.cos θ - x 3 * Real.sin θ, x 3 * Real.cos θ + x 2 * Real.sin θ] :=
    funext fun θ ↦ hopfCircleAction_eq θ x
  rw [heq]
  have hpi_f : HasFDerivAt (fun θ : ℝ ↦ (![
        x 0 * Real.cos θ + x 1 * Real.sin θ, -x 0 * Real.sin θ + x 1 * Real.cos θ,
        x 2 * Real.cos θ - x 3 * Real.sin θ, x 3 * Real.cos θ + x 2 * Real.sin θ] : Fin 4 → ℝ))
      (ContinuousLinearMap.pi fun i ↦
        ContinuousLinearMap.smulRight (1 : ℝ →L[ℝ] ℝ) (![x 1, -x 0, -x 3, x 2] i)) 0 := by
    rw [hasFDerivAt_pi]; intro i
    have hcos := (Real.hasDerivAt_cos 0).hasFDerivAt
    have hsin := (Real.hasDerivAt_sin 0).hasFDerivAt
    fin_cases i
    · refine Eq.mp ?_ ((hcos.const_mul (x 0)).fun_add (hsin.const_mul (x 1)))
      congr 1; ext; simp
    · refine Eq.mp ?_ ((hsin.const_mul (-x 0)).fun_add (hcos.const_mul (x 1)))
      congr 1; ext; simp
    · refine Eq.mp ?_ ((hcos.const_mul (x 2)).fun_sub (hsin.const_mul (x 3)))
      congr 1; ext; simp
    · refine Eq.mp ?_ ((hcos.const_mul (x 3)).fun_add (hsin.const_mul (x 2)))
      congr 1; ext; simp
  have hpi : HasDerivAt (fun θ : ℝ ↦ (![
        x 0 * Real.cos θ + x 1 * Real.sin θ, -x 0 * Real.sin θ + x 1 * Real.cos θ,
        x 2 * Real.cos θ - x 3 * Real.sin θ, x 3 * Real.cos θ + x 2 * Real.sin θ] : Fin 4 → ℝ))
      ![x 1, -x 0, -x 3, x 2] 0 := by
    simpa using hpi_f.hasDerivAt
  exact (EuclideanSpace.equiv (Fin 4) ℝ).symm.toContinuousLinearMap.hasFDerivAt.comp_hasDerivAt 0
    hpi

/-- HyperKähler moment map `μ : ℝ⁴ → ℝ³` for the Hopf `S¹` action. -/
@[expose] def hopfMomentMap (x : E4) : E3 := toLp 2 ![
  (1 / 2 : ℝ) * (x 0 ^ 2 + x 1 ^ 2 - x 2 ^ 2 - x 3 ^ 2),
  x 0 * x 3 + x 1 * x 2, x 0 * x 2 - x 1 * x 3]
theorem hopfMomentMap_def (x : E4) : hopfMomentMap x = toLp 2 ![
  (1 / 2 : ℝ) * (x 0 ^ 2 + x 1 ^ 2 - x 2 ^ 2 - x 3 ^ 2),
  x 0 * x 3 + x 1 * x 2, x 0 * x 2 - x 1 * x 3] := rfl
@[simp, grind =] theorem hopfMomentMap_apply_zero (x : E4) :
    hopfMomentMap x 0 = (1 / 2 : ℝ) * (x 0 ^ 2 + x 1 ^ 2 - x 2 ^ 2 - x 3 ^ 2) := rfl
@[simp, grind =] theorem hopfMomentMap_apply_one (x : E4) :
    hopfMomentMap x 1 = x 0 * x 3 + x 1 * x 2 := rfl
@[simp, grind =] theorem hopfMomentMap_apply_two (x : E4) :
    hopfMomentMap x 2 = x 0 * x 2 - x 1 * x 3 := rfl
@[simp, grind =] theorem hopfMomentMap_zero : hopfMomentMap 0 = 0 :=
  PiLp.ext fun i ↦ by fin_cases i <;> simp

/-- Quaternionic conjugation identity: `(1 / 2) • (star q * i * q) = ⟨0, μ₁, μ₂, μ₃⟩`. -/
theorem hopfMomentMap_eq_quat_conj (x : E4) :
    (1 / 2 : ℝ) • (star (hopfToQuat x) * ⟨0, 1, 0, 0⟩ * hopfToQuat x) =
      ⟨0, hopfMomentMap x 0, hopfMomentMap x 1, hopfMomentMap x 2⟩ := by
  ext <;> simp <;> ring

/-- Direct bridge to `TauCeti.quaternionicHopfOne` from
`PaperLib.Geometry.HyperkahlerHarmonicMorphisms.QuaternionicHopf`. -/
theorem hopfMomentMap_eq_neg_quaternionicHopfOne (x : E4) :
    hopfMomentMap x = -TauCeti.quaternionicHopfOne (star (hopfToQuat x)) := by
  rw [TauCeti.quaternionicHopfOne_eq_quadratic]
  exact PiLp.ext fun i ↦ by fin_cases i <;> simp <;> ring

/-- `S¹`-invariance of `hopfMomentMap` under `hopfCircleAction`. -/
@[simp, grind =] theorem hopfMomentMap_hopfCircleAction (θ : ℝ) (x : E4) :
    hopfMomentMap (hopfCircleAction θ x) = hopfMomentMap x := by
  let z : ℍ := ⟨Real.cos θ, -Real.sin θ, 0, 0⟩
  have hstar_z : star z * (⟨0, 1, 0, 0⟩ : ℍ) * z = ⟨0, 1, 0, 0⟩ := by
    ext <;> simp [z] <;> nlinarith [Real.cos_sq_add_sin_sq θ]
  have hprod : star (hopfToQuat (hopfCircleAction θ x)) * ⟨0, 1, 0, 0⟩ *
      hopfToQuat (hopfCircleAction θ x) =
      star (hopfToQuat x) * ⟨0, 1, 0, 0⟩ * hopfToQuat x := by
    rw [show hopfToQuat (hopfCircleAction θ x) = z * hopfToQuat x from
      hopfToQuat.apply_symm_apply _, star_mul]
    calc star (hopfToQuat x) * star z * ⟨0, 1, 0, 0⟩ * (z * hopfToQuat x)
        = star (hopfToQuat x) * (star z * ⟨0, 1, 0, 0⟩ * z) * hopfToQuat x := by
            simp only [mul_assoc]
      _ = star (hopfToQuat x) * ⟨0, 1, 0, 0⟩ * hopfToQuat x := by rw [hstar_z]
  have hconj := hopfMomentMap_eq_quat_conj (hopfCircleAction θ x)
  rw [hprod, hopfMomentMap_eq_quat_conj] at hconj
  refine PiLp.ext fun i ↦ ?_
  fin_cases i
  · exact (congrArg QuaternionAlgebra.imI hconj).symm
  · exact (congrArg QuaternionAlgebra.imJ hconj).symm
  · exact (congrArg QuaternionAlgebra.imK hconj).symm

/-- Exact norm law `‖hopfMomentMap x‖ = (1 / 2) * ‖x‖ ^ 2` via
`TauCeti.norm_quaternionicHopfOne`. -/
@[simp, grind =] theorem norm_hopfMomentMap (x : E4) :
    ‖hopfMomentMap x‖ = (1 / 2 : ℝ) * ‖x‖ ^ 2 := by
  rw [hopfMomentMap_eq_neg_quaternionicHopfOne, norm_neg, TauCeti.norm_quaternionicHopfOne,
    norm_star, hopfToQuat.norm_map]

/-- Squared norm law `‖hopfMomentMap x‖ ^ 2 = (1 / 4) * ‖x‖ ^ 4`. -/
theorem norm_hopfMomentMap_sq (x : E4) : ‖hopfMomentMap x‖ ^ 2 = (1 / 4 : ℝ) * ‖x‖ ^ 4 := by
  rw [norm_hopfMomentMap]; ring

/-- Quadratic homogeneity `hopfMomentMap (t • x) = t ^ 2 • hopfMomentMap x`. -/
theorem hopfMomentMap_smul (t : ℝ) (x : E4) : hopfMomentMap (t • x) = t ^ 2 • hopfMomentMap x :=
  PiLp.ext fun i ↦ by fin_cases i <;> simp <;> ring

/-- Surjectivity of `hopfMomentMap : ℝ⁴ → ℝ³` via `TauCeti.surjOn_quaternionicHopfOne_sphere`. -/
theorem hopfMomentMap_surjective : Function.Surjective hopfMomentMap := by
  intro y
  by_cases hy : y = 0
  · exact ⟨0, by simp [hy]⟩
  · have hr_pos : 0 < ‖y‖ := norm_pos_iff.mpr hy
    let u : E3 := (1 / (2 * ‖y‖)) • (-y)
    have hu : u ∈ Metric.sphere (0 : E3) (1 / 2) := by
      rw [mem_sphere_zero_iff_norm, norm_smul, norm_neg, Real.norm_of_nonneg (by positivity)]
      field_simp [hr_pos.ne']
    obtain ⟨q, _, hq⟩ := TauCeti.surjOn_quaternionicHopfOne_sphere hu
    refine ⟨Real.sqrt (2 * ‖y‖) • hopfToQuat.symm (star q), ?_⟩
    have hx_neg : hopfMomentMap (hopfToQuat.symm (star q)) = -TauCeti.quaternionicHopfOne q := by
      rw [hopfMomentMap_eq_neg_quaternionicHopfOne, hopfToQuat.apply_symm_apply, star_star]
    rw [hopfMomentMap_smul, hx_neg, hq, Real.sq_sqrt (by positivity)]
    simp only [u, smul_neg, neg_neg, smul_smul]
    rw [show (2 * ‖y‖) * (1 / (2 * ‖y‖)) = 1 by field_simp [hr_pos.ne'], one_smul]

/-- Hopf connection `1`-form `η = ‖x‖⁻² (x₁ dx₀ - x₀ dx₁ - x₃ dx₂ + x₂ dx₃)`. -/
@[expose] def hopfConnCLM (x : E4) : E4 →L[ℝ] ℝ := LinearMap.toContinuousLinearMap
  { toFun := fun u ↦ (‖x‖ ^ 2)⁻¹ * (x 1 * u 0 - x 0 * u 1 - x 3 * u 2 + x 2 * u 3)
    map_add' := fun u v ↦ by simp; ring
    map_smul' := fun c u ↦ by simp; ring }
theorem hopfConnCLM_def (x u : E4) : hopfConnCLM x u =
    (‖x‖ ^ 2)⁻¹ * (x 1 * u 0 - x 0 * u 1 - x 3 * u 2 + x 2 * u 3) := rfl
@[simp, grind =] theorem hopfConnCLM_apply (x u : E4) : hopfConnCLM x u =
    (‖x‖ ^ 2)⁻¹ * (x 1 * u 0 - x 0 * u 1 - x 3 * u 2 + x 2 * u 3) := rfl
/-- Normalization `η_x(X(x)) = 1` for every `x ≠ 0`. -/
@[grind =] theorem hopfConnCLM_hopfKillingField {x : E4} (hx : x ≠ 0) :
    hopfConnCLM x (hopfKillingField x) = 1 := by
  rw [hopfConnCLM_apply, show x 1 * hopfKillingField x 0 - x 0 * hopfKillingField x 1 -
      x 3 * hopfKillingField x 2 + x 2 * hopfKillingField x 3 = ‖x‖ ^ 2 by
    rw [norm_sq_eq_sum4]; simp; ring]
  exact inv_mul_cancel₀ (pow_ne_zero 2 (norm_ne_zero_iff.mpr hx))

/-- Hopf connection `1`-form bundled as a continuous alternating `1`-form. -/
@[expose] def hopfConnForm (x : E4) : E4 [⋀^Fin 1]→L[ℝ] ℝ :=
  ContinuousAlternatingMap.ofSubsingleton ℝ E4 ℝ (0 : Fin 1) (hopfConnCLM x)
theorem hopfConnForm_def (x : E4) : hopfConnForm x =
    ContinuousAlternatingMap.ofSubsingleton ℝ E4 ℝ (0 : Fin 1) (hopfConnCLM x) := rfl
@[simp, grind =] theorem hopfConnForm_apply (x : E4) (v : Fin 1 → E4) :
    hopfConnForm x v = hopfConnCLM x (v 0) := rfl

/-- Standard flat hyperKähler triple `(γ₁, γ₂, γ₃)` on `ℝ⁴`. -/
@[expose] def hopfGamma (i : Fin 3) : E4 [⋀^Fin 2]→L[ℝ] ℝ :=
  match i with
  | 0 => (coordOneForm 0).wedge (coordOneForm 1) + (coordOneForm 2).wedge (coordOneForm 3)
  | 1 => (coordOneForm 0).wedge (coordOneForm 2) + (coordOneForm 3).wedge (coordOneForm 1)
  | 2 => -((coordOneForm 0).wedge (coordOneForm 3) + (coordOneForm 1).wedge (coordOneForm 2))
theorem hopfGamma_zero_def : hopfGamma 0 =
    (coordOneForm 0).wedge (coordOneForm 1) + (coordOneForm 2).wedge (coordOneForm 3) := rfl
theorem hopfGamma_one_def : hopfGamma 1 =
    (coordOneForm 0).wedge (coordOneForm 2) + (coordOneForm 3).wedge (coordOneForm 1) := rfl
theorem hopfGamma_two_def : hopfGamma 2 =
    -((coordOneForm 0).wedge (coordOneForm 3) + (coordOneForm 1).wedge (coordOneForm 2)) := rfl
@[simp, grind =] theorem hopfGamma_zero_apply (u v : E4) :
    hopfGamma 0 ![u, v] = (u 0 * v 1 - v 0 * u 1) + (u 2 * v 3 - v 2 * u 3) := by
  simp [hopfGamma_zero_def, ContinuousAlternatingMap.wedge_apply_one_one]
@[simp, grind =] theorem hopfGamma_one_apply (u v : E4) :
    hopfGamma 1 ![u, v] = (u 0 * v 2 - v 0 * u 2) + (u 3 * v 1 - v 3 * u 1) := by
  simp [hopfGamma_one_def, ContinuousAlternatingMap.wedge_apply_one_one]
@[simp, grind =] theorem hopfGamma_two_apply (u v : E4) :
    hopfGamma 2 ![u, v] = -((u 0 * v 3 - v 0 * u 3) + (u 1 * v 2 - v 1 * u 2)) := by
  simp [hopfGamma_two_def, ContinuousAlternatingMap.wedge_apply_one_one]

/-- `(γ₁, γ₂, γ₃)` is a self-dual hyperKähler triple with respect to `stdVol4`. -/
theorem isHyperkahlerTriple_hopfGamma : IsHyperkahlerTriple hopfGamma stdVol4 := by
  intro i j
  rw [fourForm_eq_smul_stdVol4 ((1 / 2 : ℝ) • (hopfGamma i).wedge (hopfGamma j))]
  let b := EuclideanSpace.basisFun (Fin 4) ℝ
  have hb : (b : Fin 4 → E4) = ![b 0, b 1, b 2, b 3] := (FinVec.etaExpand_eq b).symm
  have hval : ((1 / 2 : ℝ) • (hopfGamma i).wedge (hopfGamma j)) b =
      if i = j then (1 : ℝ) else 0 := by
    rw [smul_apply, smul_eq_mul, hb, ContinuousAlternatingMap.wedge_def,
      ContinuousAlternatingMap.pairedWedge_mul_apply_two_two]
    fin_cases i <;> fin_cases j <;>
      simp [b, EuclideanSpace.basisFun_apply] <;> ring
  rw [hval]

/-- The harmonic Gibbons–Hawking potential `f(y) = (2 * ‖y‖)⁻¹` on `ℝ³ \ {0}`. -/
@[expose] def hopfPotential (y : E3) : ℝ := (2 * ‖y‖)⁻¹
theorem hopfPotential_def (y : E3) : hopfPotential y = (2 * ‖y‖)⁻¹ := rfl
/-- Along the Hopf moment map, `f(μ(x)) = (2 * ‖μ(x)‖)⁻¹ = ‖x‖⁻²`. -/
@[simp, grind =] theorem hopfPotential_hopfMomentMap (x : E4) :
    hopfPotential (hopfMomentMap x) = (‖x‖ ^ 2)⁻¹ := by
  rw [hopfPotential_def, norm_hopfMomentMap]; ring_nf

private def hopfMomentMapDerivCLM (x : E4) : E4 →L[ℝ] E3 := LinearMap.toContinuousLinearMap
  { toFun := fun u ↦ toLp 2 ![x 0 * u 0 + x 1 * u 1 - x 2 * u 2 - x 3 * u 3,
      x 3 * u 0 + x 2 * u 1 + x 1 * u 2 + x 0 * u 3,
      x 2 * u 0 - x 3 * u 1 + x 0 * u 2 - x 1 * u 3]
    map_add' := fun u v ↦ PiLp.ext fun i ↦ by fin_cases i <;> simp <;> ring
    map_smul' := fun c u ↦ PiLp.ext fun i ↦ by fin_cases i <;> simp <;> ring }

private lemma hasFDerivAt_hopfMomentMap (x : E4) :
    HasFDerivAt hopfMomentMap (hopfMomentMapDerivCLM x) x := by
  have hc (i : Fin 4) : HasFDerivAt (fun z : E4 ↦ z i)
      (PiLp.proj (𝕜 := ℝ) (p := 2) (fun _ : Fin 4 ↦ ℝ) i) x :=
    (PiLp.proj (𝕜 := ℝ) (p := 2) (fun _ : Fin 4 ↦ ℝ) i).hasFDerivAt
  have hpi : HasFDerivAt (fun z ↦ ofLp (hopfMomentMap z))
      (ContinuousLinearMap.pi fun i ↦
        (PiLp.proj (𝕜 := ℝ) (p := 2) (fun _ : Fin 3 ↦ ℝ) i).comp (hopfMomentMapDerivCLM x))
      x := by
    rw [hasFDerivAt_pi]; intro i; fin_cases i
    · have h0 := ((((hc 0).pow 2).fun_add ((hc 1).pow 2)).fun_sub ((hc 2).pow 2) |>.fun_sub
          ((hc 3).pow 2)).const_mul (1 / 2 : ℝ)
      refine Eq.mp ?_ h0; congr 1; ext u; simp [hopfMomentMapDerivCLM]; ring
    · have h1 := ((hc 0).fun_mul (hc 3)).fun_add ((hc 1).fun_mul (hc 2))
      refine Eq.mp ?_ h1; congr 1; ext u; simp [hopfMomentMapDerivCLM]; ring
    · have h2 := ((hc 0).fun_mul (hc 2)).fun_sub ((hc 1).fun_mul (hc 3))
      refine Eq.mp ?_ h2; congr 1; ext u; simp [hopfMomentMapDerivCLM]; ring
  have hcomp :=
    (EuclideanSpace.equiv (Fin 3) ℝ).symm.toContinuousLinearMap.hasFDerivAt.comp x hpi
  have hder : (EuclideanSpace.equiv (Fin 3) ℝ).symm.toContinuousLinearMap.comp
      (ContinuousLinearMap.pi fun i ↦
        (PiLp.proj (𝕜 := ℝ) (p := 2) (fun _ : Fin 3 ↦ ℝ) i).comp (hopfMomentMapDerivCLM x)) =
      hopfMomentMapDerivCLM x := by
    ext u i; fin_cases i <;> rfl
  exact hder ▸ hcomp

/-- Explicit Fréchet derivative of `hopfMomentMap` at `x`. -/
theorem fderiv_hopfMomentMap_apply (x u : E4) : fderiv ℝ hopfMomentMap x u = toLp 2 ![
    x 0 * u 0 + x 1 * u 1 - x 2 * u 2 - x 3 * u 3, x 3 * u 0 + x 2 * u 1 + x 1 * u 2 + x 0 * u 3,
    x 2 * u 0 - x 3 * u 1 + x 0 * u 2 - x 1 * u 3] := by
  rw [(hasFDerivAt_hopfMomentMap x).fderiv]; rfl

/-- Component differential `dμ_i` of `hopfMomentMap` as a continuous alternating `1`-form. -/
@[expose] def hopfDMu (i : Fin 3) (x : E4) : E4 [⋀^Fin 1]→L[ℝ] ℝ :=
  ContinuousAlternatingMap.ofSubsingleton ℝ E4 ℝ (0 : Fin 1)
    (fderiv ℝ (fun z ↦ hopfMomentMap z i) x)
theorem hopfDMu_def (i : Fin 3) (x : E4) : hopfDMu i x = ContinuousAlternatingMap.ofSubsingleton
    ℝ E4 ℝ (0 : Fin 1) (fderiv ℝ (fun z ↦ hopfMomentMap z i) x) := rfl
@[simp, grind =] theorem hopfDMu_apply (i : Fin 3) (x : E4) (v : Fin 1 → E4) :
    hopfDMu i x v = fderiv ℝ hopfMomentMap x (v 0) i := by
  let p := PiLp.proj (𝕜 := ℝ) (p := 2) (fun _ : Fin 3 ↦ ℝ) i
  have hd : HasFDerivAt (p ∘ hopfMomentMap) (p.comp (hopfMomentMapDerivCLM x)) x :=
    p.hasFDerivAt.comp x (hasFDerivAt_hopfMomentMap x)
  change fderiv ℝ (p ∘ hopfMomentMap) x (v 0) = _
  rw [hd.fderiv, (hasFDerivAt_hopfMomentMap x).fderiv]; rfl

private lemma hopfGamma_eq_gh_aux {x : E4} (hx : x ≠ 0) (i j k : Fin 3)
    (hpoly : ∀ u v : E4, hopfGamma i ![u, v] * (x 0 ^ 2 + x 1 ^ 2 + x 2 ^ 2 + x 3 ^ 2) =
      ((x 1 * u 0 - x 0 * u 1 - x 3 * u 2 + x 2 * u 3) * fderiv ℝ hopfMomentMap x v i -
        (x 1 * v 0 - x 0 * v 1 - x 3 * v 2 + x 2 * v 3) * fderiv ℝ hopfMomentMap x u i) -
      (fderiv ℝ hopfMomentMap x u j * fderiv ℝ hopfMomentMap x v k -
        fderiv ℝ hopfMomentMap x v j * fderiv ℝ hopfMomentMap x u k)) :
    hopfGamma i = (hopfConnForm x).wedge (hopfDMu i x) -
      hopfPotential (hopfMomentMap x) • (hopfDMu j x).wedge (hopfDMu k x) := by
  have hpos : ‖x‖ ^ 2 ≠ 0 := pow_ne_zero 2 (norm_ne_zero_iff.mpr hx)
  ext w
  rw [show w = ![w 0, w 1] from (FinVec.etaExpand_eq w).symm,
    sub_apply, smul_apply, smul_eq_mul,
    ContinuousAlternatingMap.wedge_apply_one_one, ContinuousAlternatingMap.wedge_apply_one_one,
    hopfConnForm_apply, hopfConnForm_apply, hopfConnCLM_apply, hopfConnCLM_apply,
    hopfDMu_apply, hopfDMu_apply, hopfDMu_apply, hopfDMu_apply, hopfDMu_apply, hopfDMu_apply,
    hopfPotential_hopfMomentMap]
  simp only [Matrix.cons_val_zero]
  field_simp [hpos]; rw [norm_sq_eq_sum4, hpoly (w 0) (w 1)]

/-- Reverse Gibbons–Hawking formula for `γ₁`: `γ₁ = η ∧ dμ₁ - f dμ₂ ∧ dμ₃` (`x ≠ 0`). -/
theorem hopfGamma_zero_eq_gh {x : E4} (hx : x ≠ 0) : hopfGamma 0 =
    (hopfConnForm x).wedge (hopfDMu 0 x) -
      hopfPotential (hopfMomentMap x) • (hopfDMu 1 x).wedge (hopfDMu 2 x) :=
  hopfGamma_eq_gh_aux hx 0 1 2 fun u v ↦ by
    simp only [hopfGamma_zero_apply, fderiv_hopfMomentMap_apply, Matrix.cons_val_zero,
      Matrix.cons_val_one, Matrix.cons_val_two, Matrix.tail_cons, Matrix.head_cons]; ring

/-- Reverse Gibbons–Hawking formula for `γ₂`: `γ₂ = η ∧ dμ₂ - f dμ₃ ∧ dμ₁` (`x ≠ 0`). -/
theorem hopfGamma_one_eq_gh {x : E4} (hx : x ≠ 0) : hopfGamma 1 =
    (hopfConnForm x).wedge (hopfDMu 1 x) -
      hopfPotential (hopfMomentMap x) • (hopfDMu 2 x).wedge (hopfDMu 0 x) :=
  hopfGamma_eq_gh_aux hx 1 2 0 fun u v ↦ by
    simp only [hopfGamma_one_apply, fderiv_hopfMomentMap_apply, Matrix.cons_val_zero,
      Matrix.cons_val_one, Matrix.cons_val_two, Matrix.tail_cons, Matrix.head_cons]; ring

/-- Reverse Gibbons–Hawking formula for `γ₃`: `γ₃ = η ∧ dμ₃ - f dμ₁ ∧ dμ₂` (`x ≠ 0`). -/
theorem hopfGamma_two_eq_gh {x : E4} (hx : x ≠ 0) : hopfGamma 2 =
    (hopfConnForm x).wedge (hopfDMu 2 x) -
      hopfPotential (hopfMomentMap x) • (hopfDMu 0 x).wedge (hopfDMu 1 x) :=
  hopfGamma_eq_gh_aux hx 2 0 1 fun u v ↦ by
    simp only [hopfGamma_two_apply, fderiv_hopfMomentMap_apply, Matrix.cons_val_zero,
      Matrix.cons_val_one, Matrix.cons_val_two, Matrix.tail_cons, Matrix.head_cons]; ring

/-- Reverse Gibbons–Hawking metric reconstruction on `ℝ⁴ \ {0}`:
`⟪u, v⟫ = f⁻¹ η(u) η(v) + f ⟪dμ(u), dμ(v)⟫` with `f = (2 ‖μ(x)‖)⁻¹ = ‖x‖⁻²`. -/
theorem hopf_metric_reconstruction {x : E4} (hx : x ≠ 0) (u v : E4) :
    ⟪u, v⟫ = (hopfPotential (hopfMomentMap x))⁻¹ * hopfConnCLM x u * hopfConnCLM x v +
      hopfPotential (hopfMomentMap x) *
        ⟪fderiv ℝ hopfMomentMap x u, fderiv ℝ hopfMomentMap x v⟫ := by
  have hpos : ‖x‖ ^ 2 ≠ 0 := pow_ne_zero 2 (norm_ne_zero_iff.mpr hx)
  rw [hopfPotential_hopfMomentMap, inv_inv, hopfConnCLM_apply, hopfConnCLM_apply,
    fderiv_hopfMomentMap_apply, fderiv_hopfMomentMap_apply,
    PiLp.inner_apply, PiLp.inner_apply, Fin.sum_univ_four, Fin.sum_univ_three]
  simp only [Fin.isValue, RCLike.inner_apply, conj_trivial, Matrix.cons_val_zero,
    Matrix.cons_val_one, Matrix.cons_val_two, Matrix.tail_cons, Matrix.head_cons]
  field_simp [hpos]; rw [norm_sq_eq_sum4]; ring

private lemma hasFDerivAt_norm_sq {n : ℕ} (y : EuclideanSpace ℝ (Fin n)) :
    HasFDerivAt (fun z : EuclideanSpace ℝ (Fin n) ↦ ‖z‖ ^ 2) ((2 : ℝ) • innerSL ℝ y) y := by
  have h := (hasStrictFDerivAt_norm_sq y).hasFDerivAt
  convert h using 1; ext v; simp [two_smul]

private lemma hasFDerivAt_norm_pos {n : ℕ} {y : EuclideanSpace ℝ (Fin n)} (hy : y ≠ 0) :
    HasFDerivAt (fun z : EuclideanSpace ℝ (Fin n) ↦ ‖z‖) ((‖y‖)⁻¹ • innerSL ℝ y) y := by
  have hny : ‖y‖ ≠ 0 := norm_ne_zero_iff.mpr hy
  have hc := (Real.hasDerivAt_sqrt (pow_ne_zero 2 hny)).comp_hasFDerivAt y (hasFDerivAt_norm_sq y)
  have hfun : Real.sqrt ∘ (fun z : EuclideanSpace ℝ (Fin n) ↦ ‖z‖ ^ 2) = fun z ↦ ‖z‖ :=
    funext fun z ↦ Real.sqrt_sq (norm_nonneg z)
  rw [hfun] at hc
  convert hc using 1; ext v
  rw [Real.sqrt_sq (norm_nonneg y)]
  simp only [_root_.smul_apply, innerSL_apply_apply, smul_eq_mul]; field_simp [hny]

private lemma hasFDerivAt_hopfPotential {y : E3} (hy : y ≠ 0) :
    HasFDerivAt hopfPotential (-(2 * ‖y‖ ^ 3)⁻¹ • innerSL ℝ y) y := by
  have hny : ‖y‖ ≠ 0 := norm_ne_zero_iff.mpr hy
  have h1 : HasFDerivAt (fun z : E3 ↦ 2 * ‖z‖) ((2 : ℝ) • ((‖y‖)⁻¹ • innerSL ℝ y)) y :=
    (hasFDerivAt_norm_pos hy).const_mul (2 : ℝ)
  have h2 := (hasDerivAt_inv (mul_ne_zero two_ne_zero hny)).comp_hasFDerivAt y h1
  have hder : -((2 * ‖y‖) ^ 2)⁻¹ • ((2 : ℝ) • ((‖y‖)⁻¹ • innerSL ℝ y)) =
      -(2 * ‖y‖ ^ 3)⁻¹ • innerSL ℝ y := by
    rw [smul_smul, smul_smul]; congr 1; field_simp [hny]
  exact hder ▸ h2

/-- Gradient formula for `hopfPotential` on `ℝ³ \ {0}`:
`∂_i ((2 ‖y‖)⁻¹) = -(2 ‖y‖³)⁻¹ y_i`. -/
theorem grad3_hopfPotential_apply {y : E3} (hy : y ≠ 0) (i : Fin 3) :
    grad3 hopfPotential y i = -(2 * ‖y‖ ^ 3)⁻¹ * y i := by
  rw [grad3_apply, (hasFDerivAt_hopfPotential hy).fderiv]
  simp only [_root_.smul_apply, innerSL_apply_apply, smul_eq_mul,
    ← EuclideanSpace.basisFun_apply, EuclideanSpace.inner_basisFun_real]

/-- **Harmonicity of `hopfPotential` on `ℝ³ \ {0}`**: `Δ ((2 ‖y‖)⁻¹) = 0`. -/
theorem laplacian3_hopfPotential {y : E3} (hy : y ≠ 0) : laplacian3 hopfPotential y = 0 := by
  have hny : ‖y‖ ≠ 0 := norm_ne_zero_iff.mpr hy
  have hpart (i : Fin 3) :
      fderiv ℝ (fun z ↦ fderiv ℝ hopfPotential z (EuclideanSpace.single i 1)) y
          (EuclideanSpace.single i 1) = (3 * y i ^ 2 - ‖y‖ ^ 2) / (2 * ‖y‖ ^ 5) := by
    have hev : (fun z ↦ fderiv ℝ hopfPotential z (EuclideanSpace.single i 1)) =ᶠ[𝓝 y]
        fun z ↦ -(2 * ‖z‖ ^ 3)⁻¹ * z i := by
      filter_upwards [isOpen_ne.mem_nhds hy] with z hz
      exact (grad3_apply hopfPotential z i).symm.trans (grad3_hopfPotential_apply hz i)
    rw [hev.fderiv_eq]
    have hd_cube : HasFDerivAt (fun z : E3 ↦ 2 * ‖z‖ ^ 3) ((6 * ‖y‖) • innerSL ℝ y) y := by
      have hp := ((hasFDerivAt_norm_pos hy).pow 3).const_mul (2 : ℝ)
      convert hp using 1; ext v
      simp only [_root_.smul_apply, innerSL_apply_apply, smul_eq_mul]; field_simp [hny]; ring
    have hd_inv : HasFDerivAt (fun z : E3 ↦ -(2 * ‖z‖ ^ 3)⁻¹)
        (-(-((2 * ‖y‖ ^ 3) ^ 2)⁻¹ • ((6 * ‖y‖) • innerSL ℝ y))) y :=
      ((hasDerivAt_inv (by positivity : (2 * ‖y‖ ^ 3) ≠ 0)).comp_hasFDerivAt y hd_cube).neg
    have hd_zi : HasFDerivAt (fun z : E3 ↦ z i)
        (PiLp.proj (𝕜 := ℝ) (p := 2) (fun _ : Fin 3 ↦ ℝ) i) y :=
      (PiLp.proj (𝕜 := ℝ) (p := 2) (fun _ : Fin 3 ↦ ℝ) i).hasFDerivAt
    rw [(hd_inv.fun_mul hd_zi).fderiv]
    simp only [_root_.add_apply, _root_.smul_apply, _root_.neg_apply, innerSL_apply_apply,
      PiLp.proj_apply, smul_eq_mul, ← EuclideanSpace.basisFun_apply,
      EuclideanSpace.inner_basisFun_real]
    rw [show (EuclideanSpace.basisFun (Fin 3) ℝ i).ofLp i = 1 by
      simp [EuclideanSpace.basisFun_apply]]
    field_simp [hny]; ring
  rw [laplacian3_def, Fin.sum_univ_three, hpart 0, hpart 1, hpart 2]
  field_simp [hny]; rw [norm_sq_eq_sum3]; ring

/-- **Monopole equation on `ℝ⁴ \ {0}`**: `dη = μ^* (*_{ℝ³} df)` for `f(y) = (2 ‖y‖)⁻¹`. -/
theorem extDeriv_hopfConnForm_eq_pullback {x : E4} (hx : x ≠ 0) :
    extDeriv hopfConnForm x =
      (hodgeStarGrad3 hopfPotential (hopfMomentMap x)).compContinuousLinearMap
        (fderiv ℝ hopfMomentMap x) := by
  have hnx : ‖x‖ ≠ 0 := norm_ne_zero_iff.mpr hx
  have hμ_ne : hopfMomentMap x ≠ 0 := by rw [← norm_ne_zero_iff, norm_hopfMomentMap]; positivity
  let α : E4 →L[ℝ] E4 →L[ℝ] ℝ := LinearMap.toContinuousLinearMap
    { toFun := fun z ↦ LinearMap.toContinuousLinearMap
        { toFun := fun u ↦ z 1 * u 0 - z 0 * u 1 - z 3 * u 2 + z 2 * u 3
          map_add' := fun u v ↦ by simp; ring
          map_smul' := fun c u ↦ by simp; ring }
      map_add' := fun z₁ z₂ ↦ by ext u; simp; ring
      map_smul' := fun c z ↦ by ext u; simp; ring }
  have hη_eq : hopfConnForm = fun z ↦
      (‖z‖ ^ 2)⁻¹ • ContinuousAlternatingMap.ofSubsingleton ℝ E4 ℝ (0 : Fin 1) (α z) := by
    ext z v; simp [hopfConnForm_apply, hopfConnCLM_apply, α]
  have hd_inv : HasFDerivAt (fun z : E4 ↦ (‖z‖ ^ 2)⁻¹)
      ((-(2 : ℝ) / (‖x‖ ^ 2) ^ 2) • innerSL ℝ x) x := by
    have h1 := (hasDerivAt_inv (pow_ne_zero 2 hnx)).comp_hasFDerivAt x (hasFDerivAt_norm_sq x)
    have hder : -((‖x‖ ^ 2) ^ 2)⁻¹ • ((2 : ℝ) • innerSL ℝ x) =
        (-(2 : ℝ) / (‖x‖ ^ 2) ^ 2) • innerSL ℝ x := by
      rw [smul_smul]; congr 1; ring
    exact hder ▸ h1
  let e1 := ContinuousAlternatingMap.ofSubsingletonLIE (𝕜 := ℝ) (E := E4) (F := ℝ) (0 : Fin 1)
  have hd_form : DifferentiableAt ℝ hopfConnForm x := by
    rw [hη_eq]; exact hd_inv.differentiableAt.smul (e1.toContinuousLinearMap.differentiableAt.comp
      x α.differentiableAt)
  ext w
  rw [show w = ![w 0, w 1] from (FinVec.etaExpand_eq w).symm,
    ContinuousAlternatingMap.compContinuousLinearMap_apply]
  have hw_comp : (fderiv ℝ hopfMomentMap x) ∘ ![w 0, w 1] =
      ![fderiv ℝ hopfMomentMap x (w 0), fderiv ℝ hopfMomentMap x (w 1)] := by
    ext i; fin_cases i <;> rfl
  rw [hw_comp, extDeriv_apply hd_form, Fin.sum_univ_two]
  have h0 : Fin.removeNth 0 ![w 0, w 1] = ![w 1] := by ext i; fin_cases i; rfl
  have h1 : Fin.removeNth 1 ![w 0, w 1] = ![w 0] := by ext i; fin_cases i; rfl
  simp only [Fin.val_zero, pow_zero, one_smul, Fin.val_one, pow_one, neg_smul, h0, h1,
    Matrix.cons_val_zero, Matrix.cons_val_one]
  have hfd_comp (q r : E4) : fderiv ℝ (fun z ↦ hopfConnForm z ![q]) x r =
      (-(2 * (x 0 * r 0 + x 1 * r 1 + x 2 * r 2 + x 3 * r 3)) / ‖x‖ ^ 4) *
        (x 1 * q 0 - x 0 * q 1 - x 3 * q 2 + x 2 * q 3) +
      (‖x‖ ^ 2)⁻¹ * (r 1 * q 0 - r 0 * q 1 - r 3 * q 2 + r 2 * q 3) := by
    have hfn : (fun z ↦ hopfConnForm z ![q]) =
        fun z ↦ (‖z‖ ^ 2)⁻¹ * ((ContinuousLinearMap.apply ℝ ℝ q) (α z)) := rfl
    have hα : HasFDerivAt (fun z : E4 ↦ (ContinuousLinearMap.apply ℝ ℝ q) (α z))
        ((ContinuousLinearMap.apply ℝ ℝ q).comp α) x :=
      ((ContinuousLinearMap.apply ℝ ℝ q).comp α).hasFDerivAt
    rw [hfn, (hd_inv.fun_mul hα).fderiv]
    simp only [_root_.add_apply, _root_.smul_apply, ContinuousLinearMap.comp_apply,
      ContinuousLinearMap.apply_apply, innerSL_apply_apply, smul_eq_mul]
    have hinner : ⟪x, r⟫ = x 0 * r 0 + x 1 * r 1 + x 2 * r 2 + x 3 * r 3 := by
      rw [PiLp.inner_apply, Fin.sum_univ_four]
      simp only [Fin.isValue, RCLike.inner_apply, conj_trivial]; ring
    have hα_val (z : E4) : α z q = z 1 * q 0 - z 0 * q 1 - z 3 * q 2 + z 2 * q 3 := rfl
    rw [hinner, hα_val r, hα_val x]; ring
  rw [hfd_comp (w 1) (w 0), hfd_comp (w 0) (w 1), hodgeStarGrad3_apply,
    grad3_hopfPotential_apply hμ_ne 0, grad3_hopfPotential_apply hμ_ne 1,
    grad3_hopfPotential_apply hμ_ne 2, norm_hopfMomentMap,
    hopfMomentMap_apply_zero, hopfMomentMap_apply_one, hopfMomentMap_apply_two,
    fderiv_hopfMomentMap_apply, fderiv_hopfMomentMap_apply]
  simp only [Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two, Matrix.tail_cons,
    Matrix.head_cons]
  field_simp [hnx]; simp only [norm_sq_eq_sum4]; ring

end HopfFibration

/-! ### 5. Positive and Negative `[Nontrivial]` Witnesses -/

section Witnesses

/-- Positive witness: the flat cylinder `(f = 1, A = 0)` gives a genuine ASD hyperKähler triple
with closed `2`-forms and harmonic potential. -/
theorem exists_positive_flatCylinder_witness :
    ∃ (f : E3 → ℝ) (A : E3 → E3 →L[ℝ] ℝ),
      (∀ x, IsASDHyperkahlerTriple (fun i ↦ ghForm f A i x) (f (ghProj x) • stdVol4)) ∧
      (∀ x i, extDeriv (ghForm f A i) x = 0) ∧ (∀ y, laplacian3 f y = 0) :=
  ⟨fun _ ↦ 1, fun _ ↦ 0, fun x ↦ isASDHyperkahlerTriple_ghForm _ _ x,
    fun x i ↦ (flatCylinder_gh_properties zero_lt_one x 0).2.2.1 i,
    fun y ↦ (flatCylinder_gh_properties zero_lt_one 0 y).2.1⟩

/-- Positive witness for `IsASDHyperkahlerTriple` on `stdVol4` (`f = 1, A = 0`). -/
theorem exists_isASDHyperkahlerTriple_witness :
    ∃ ω : Fin 3 → E4 [⋀^Fin 2]→L[ℝ] ℝ, IsASDHyperkahlerTriple ω stdVol4 :=
  ⟨fun i ↦ ghForm (fun _ ↦ 1) (fun _ ↦ 0) i 0, by
    simpa only [one_smul] using isASDHyperkahlerTriple_ghForm (fun _ ↦ (1 : ℝ)) (fun _ ↦ 0) 0⟩

/-- Positive witness for `IsHyperkahlerTriple` on `stdVol4` (`hopfGamma`). -/
theorem exists_isHyperkahlerTriple_witness :
    ∃ ω : Fin 3 → E4 [⋀^Fin 2]→L[ℝ] ℝ, IsHyperkahlerTriple ω stdVol4 :=
  ⟨hopfGamma, isHyperkahlerTriple_hopfGamma⟩

/-- Negative witness: `f(y) = ‖y‖ ^ 2` on `ℝ³` is NOT harmonic (`Δ (‖y‖²) = 6 ≠ 0`). -/
theorem laplacian3_norm_sq (y : E3) : laplacian3 (fun z : E3 ↦ ‖z‖ ^ 2) y = 6 := by
  have hpart (i : Fin 3) : fderiv ℝ (fun z : E3 ↦ fderiv ℝ (fun w : E3 ↦ ‖w‖ ^ 2) z
      (EuclideanSpace.single i 1)) y (EuclideanSpace.single i 1) = 2 := by
    have heq : (fun z : E3 ↦ fderiv ℝ (fun w : E3 ↦ ‖w‖ ^ 2) z (EuclideanSpace.single i 1)) =
        fun z ↦ (2 : ℝ) * z i := by
      funext z; rw [fderiv_norm_sq_apply]
      simp only [_root_.smul_apply, innerSL_apply_apply, ← EuclideanSpace.basisFun_apply,
        EuclideanSpace.inner_basisFun_real]; simp [two_smul]; ring
    rw [heq]
    have hd : HasFDerivAt (fun z : E3 ↦ (2 : ℝ) * z i)
        ((2 : ℝ) • PiLp.proj (𝕜 := ℝ) (p := 2) (fun _ : Fin 3 ↦ ℝ) i) y :=
      (PiLp.proj (𝕜 := ℝ) (p := 2) (fun _ : Fin 3 ↦ ℝ) i).hasFDerivAt.const_mul (2 : ℝ)
    rw [hd.fderiv]; simp
  rw [laplacian3_def, Fin.sum_univ_three, hpart 0, hpart 1, hpart 2]; norm_num

/-- `y ↦ ‖y‖ ^ 2` fails harmonicity at every point `y : EuclideanSpace ℝ (Fin 3)`. -/
theorem laplacian3_norm_sq_ne_zero (y : E3) : laplacian3 (fun z : E3 ↦ ‖z‖ ^ 2) y ≠ 0 := by
  rw [laplacian3_norm_sq]; norm_num

/-- Negative witness: `A = 0` with `f(y) = y 0 + 1` fails closedness of `ω₁` (`dω₁ ≠ 0`). -/
theorem extDeriv_ghForm_linear_ne_zero (x : E4) :
    extDeriv (ghForm (fun y : E3 ↦ y 0 + 1) (fun _ ↦ 0) 0) x ≠ 0 := by
  have hf : HasFDerivAt (fun y : E3 ↦ y 0 + 1)
      (PiLp.proj (𝕜 := ℝ) (p := 2) (fun _ : Fin 3 ↦ ℝ) 0) (ghProj x) := by
    simpa using (PiLp.proj (𝕜 := ℝ) (p := 2) (fun _ : Fin 3 ↦ ℝ) 0).hasFDerivAt.add_const (1 : ℝ)
  rw [ne_eq, extDeriv_ghForm_eq_zero_iff hf.differentiableAt (differentiableAt_const 0) 0]
  have hc : curl3 (fun _ ↦ 0) (ghProj x) 0 = 0 := by simp [curl3_apply_zero]
  have hg : grad3 (fun y : E3 ↦ y 0 + 1) (ghProj x) 0 = 1 := by
    rw [grad3_apply, hf.fderiv]; simp
  rw [hc, hg]; norm_num

/-- Negative witness for `IsHyperkahlerTriple` and `IsASDHyperkahlerTriple`: the zero triple
fails both criteria with respect to `stdVol4`. -/
theorem not_isHyperkahlerTriple_zero :
    ¬ IsHyperkahlerTriple (fun _ : Fin 3 ↦ (0 : E4 [⋀^Fin 2]→L[ℝ] ℝ)) stdVol4 ∧
    ¬ IsASDHyperkahlerTriple (fun _ : Fin 3 ↦ (0 : E4 [⋀^Fin 2]→L[ℝ] ℝ)) stdVol4 := by
  have hw0 : (0 : E4 [⋀^Fin 2]→L[ℝ] ℝ).wedge (0 : E4 [⋀^Fin 2]→L[ℝ] ℝ) = 0 := by
    simpa only [zero_smul] using ContinuousAlternatingMap.wedge_smul_left (0 : ℝ)
      (0 : E4 [⋀^Fin 2]→L[ℝ] ℝ) (0 : E4 [⋀^Fin 2]→L[ℝ] ℝ)
  refine ⟨fun h ↦ stdVol4_ne_zero ?_, fun h ↦ stdVol4_ne_zero ?_⟩
  · have h0 := h 0 0; simp only [hw0, smul_zero, ↓reduceIte, one_smul] at h0; exact h0.symm
  · have h0 := h 0 0; simp only [hw0, smul_zero, ↓reduceIte, one_smul] at h0
    exact neg_eq_zero.mp h0.symm

/-- Wrong-sign negative witness: the flat cylinder ASD triple `(f = 1, A = 0)` fails
`IsHyperkahlerTriple _ stdVol4`. -/
theorem not_isHyperkahlerTriple_flatCylinder_asd (x : E4) :
    ¬ IsHyperkahlerTriple (fun i ↦ ghForm (fun _ ↦ 1) (fun _ ↦ 0) i x) stdVol4 := by
  intro h
  have hsd := h 0 0
  have hasd := ghForm_wedge_ghForm (fun _ ↦ (1 : ℝ)) (fun _ ↦ 0) x 0 0
  simp only [↓reduceIte, one_smul] at hsd hasd
  have hval := congrArg (fun Ω : E4 [⋀^Fin 4]→L[ℝ] ℝ ↦ Ω (EuclideanSpace.basisFun (Fin 4) ℝ))
    (hsd.symm.trans hasd)
  simp only [neg_apply, stdVol4_apply_basisFun] at hval
  norm_num at hval

/-- Wrong-sign negative witness: the flat self-dual triple `hopfGamma` fails
`IsASDHyperkahlerTriple _ stdVol4`. -/
theorem not_isASDHyperkahlerTriple_hopfGamma : ¬ IsASDHyperkahlerTriple hopfGamma stdVol4 := by
  intro h
  have hasd := h 0 0
  have hsd := isHyperkahlerTriple_hopfGamma 0 0
  simp only [↓reduceIte, one_smul] at hasd hsd
  have hval := congrArg (fun Ω : E4 [⋀^Fin 4]→L[ℝ] ℝ ↦ Ω (EuclideanSpace.basisFun (Fin 4) ℝ))
    (hsd.symm.trans hasd)
  simp only [neg_apply, stdVol4_apply_basisFun] at hval
  norm_num at hval

end Witnesses

end SpecialHolonomy
