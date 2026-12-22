module

public import Mathlib.RingTheory.Derivation.Basic
public import TauCeti.Geometry.Manifold.Algebra.VanishingIdeal.Basic

import TauCeti.Analysis.Calculus.IteratedFDeriv.FDerivApply
import TauCeti.Analysis.Calculus.IteratedFDeriv.Mul

/-!
# Smooth Scalar Subalgebra, Evaluation Quotient, and Jet-Vanishing Filtration

Working directly on real normed vector spaces `E` without manifold charts, this module defines the
commutative `ℝ`-algebra `ContDiff.smoothSubalgebra E` of scalar smooth functions, identifies it with
`C^∞⟮modelWithCornersSelf ℝ E, E; ℝ⟯`, constructs the evaluation homomorphism `ContDiff.evalAlgHom`,
the maximal vanishing ideal `ContDiff.vanishingIdeal`, the descending filtration of jet-vanishing
ideals `ContDiff.jetVanishingIdeal a k`, and the directional derivative derivation
`ContDiff.lineDerivEnd`, establishing the graded multiplication and ideal-power inclusions in
arbitrary dimension.

## Main declarations

* `ContDiff.smoothSubalgebra`, `ContDiff.smoothSubalgebraAlgEquivContMDiffMap`: smooth scalar
  `ℝ`-subalgebra `{f : E → ℝ | ContDiff ℝ ∞ f}` and algebra equivalence to
  `C^∞⟮modelWithCornersSelf ℝ E, E; ℝ⟯`.
* `ContDiff.evalAlgHom`, `ContDiff.vanishingIdeal`, `ContDiff.quotientVanishingIdealAlgEquiv`,
  `ContDiff.isMaximal_vanishingIdeal`, `ContDiff.jetVanishingIdeal`: evaluation homomorphism,
  maximal vanishing ideal, evaluation quotient isomorphism, and order-`k` jet-vanishing ideals.
* `ContDiff.lineDerivEnd`, `ContDiff.mem_jetVanishingIdeal_succ_iff`,
  `ContDiff.jetVanishingIdeal_mul_le`, `ContDiff.vanishingIdeal_pow_le_jetVanishingIdeal`:
  directional derivative `Derivation ℝ` on `smoothSubalgebra E` and infinite-dimensional jet
  filtration properties.
-/

@[expose] public section

open scoped ContDiff Manifold

namespace ContDiff

/-! ### 1. Smooth scalar subalgebra, evaluation quotient, and jet-vanishing ideals -/

section SmoothAlgebra

variable (E : Type*) [NormedAddCommGroup E] [NormedSpace ℝ E]

/-- The commutative `ℝ`-subalgebra `C^∞(E, ℝ)` of smooth real-valued functions on a real normed
space `E` under pointwise algebra operations. -/
def smoothSubalgebra : Subalgebra ℝ (E → ℝ) where
  carrier := {f : E → ℝ | ContDiff ℝ ∞ f}
  mul_mem' {f g} (hf : ContDiff ℝ ∞ f) (hg : ContDiff ℝ ∞ g) :=
    show ContDiff ℝ ∞ (f * g) from ContDiff.mul hf hg
  one_mem' := show ContDiff ℝ ∞ (1 : E → ℝ) from contDiff_const
  add_mem' {f g} (hf : ContDiff ℝ ∞ f) (hg : ContDiff ℝ ∞ g) :=
    show ContDiff ℝ ∞ (f + g) from ContDiff.add hf hg
  zero_mem' := show ContDiff ℝ ∞ (0 : E → ℝ) from contDiff_const
  algebraMap_mem' r := show ContDiff ℝ ∞ (algebraMap ℝ (E → ℝ) r) from contDiff_const

variable {E}

/-- Carrier set characterization of `ContDiff.smoothSubalgebra E`. -/
theorem smoothSubalgebra_def :
    (smoothSubalgebra E : Set (E → ℝ)) = {f : E → ℝ | ContDiff ℝ ∞ f} := rfl

/-- Membership in `ContDiff.smoothSubalgebra E` holds iff `f` is `C^∞`. -/
@[simp, grind =] theorem mem_smoothSubalgebra_iff {f : E → ℝ} :
    f ∈ smoothSubalgebra E ↔ ContDiff ℝ ∞ f := Iff.rfl

/-- Every element of `smoothSubalgebra E` coerces to a `C^∞` map `E → ℝ`. -/
theorem contDiff_coe (f : smoothSubalgebra E) : ContDiff ℝ ∞ (f : E → ℝ) := f.property

/-- Evaluating the constant smooth function `algebraMap ℝ (smoothSubalgebra E) c` at `x` gives `c`.
-/
@[simp, grind =] theorem coe_algebraMap_smoothSubalgebra_apply (c : ℝ) (x : E) :
    (algebraMap ℝ (smoothSubalgebra E) c : E → ℝ) x = c := rfl

variable (E) in
/-- Canonical `ℝ`-algebra isomorphism identifying the chart-free subalgebra `smoothSubalgebra E`
with `C^∞⟮modelWithCornersSelf ℝ E, E; ℝ⟯`. -/
def smoothSubalgebraAlgEquivContMDiffMap :
    smoothSubalgebra E ≃ₐ[ℝ] C^∞⟮modelWithCornersSelf ℝ E, E; ℝ⟯ where
  toFun f := ⟨(f : E → ℝ), (contDiff_coe f).contMDiff⟩
  invFun g := ⟨(g : E → ℝ), g.contMDiff.contDiff⟩
  left_inv _ := rfl
  right_inv _ := rfl
  map_mul' _ _ := rfl
  map_add' _ _ := rfl
  map_smul' _ _ := rfl

/-- Definitional unfolding of `ContDiff.smoothSubalgebraAlgEquivContMDiffMap`. -/
theorem smoothSubalgebraAlgEquivContMDiffMap_def (f : smoothSubalgebra E) :
    smoothSubalgebraAlgEquivContMDiffMap E f = ⟨(f : E → ℝ), (contDiff_coe f).contMDiff⟩ := rfl

/-- Pointwise evaluation of `ContDiff.smoothSubalgebraAlgEquivContMDiffMap`. -/
@[simp, grind =] theorem smoothSubalgebraAlgEquivContMDiffMap_apply
    (f : smoothSubalgebra E) (x : E) :
    smoothSubalgebraAlgEquivContMDiffMap E f x = (f : E → ℝ) x := rfl

/-- Pointwise evaluation of `(ContDiff.smoothSubalgebraAlgEquivContMDiffMap E).symm`. -/
@[simp, grind =] theorem coe_smoothSubalgebraAlgEquivContMDiffMap_symm
    (g : C^∞⟮modelWithCornersSelf ℝ E, E; ℝ⟯) (x : E) :
    ((smoothSubalgebraAlgEquivContMDiffMap E).symm g : E → ℝ) x = g x := rfl

/-- Pointwise evaluation at `a : E` as an `ℝ`-algebra homomorphism `smoothSubalgebra E →ₐ[ℝ] ℝ`. -/
def evalAlgHom (a : E) : smoothSubalgebra E →ₐ[ℝ] ℝ where
  toFun f := (f : E → ℝ) a
  map_one' := rfl
  map_mul' _ _ := rfl
  map_zero' := rfl
  map_add' _ _ := rfl
  commutes' _ := rfl

/-- Pointwise evaluation formula for `ContDiff.evalAlgHom`. -/
@[simp, grind =] theorem evalAlgHom_apply (a : E) (f : smoothSubalgebra E) :
    evalAlgHom a f = (f : E → ℝ) a := rfl

/-- Pointwise evaluation `evalAlgHom a : smoothSubalgebra E →ₐ[ℝ] ℝ` is surjective. -/
theorem evalAlgHom_surjective (a : E) : Function.Surjective (evalAlgHom a) :=
  fun c ↦ ⟨algebraMap ℝ (smoothSubalgebra E) c, rfl⟩

/-- The ideal `𝔪_a` of smooth scalar functions on `E` vanishing at `a`. -/
def vanishingIdeal (a : E) : Ideal (smoothSubalgebra E) :=
  RingHom.ker (evalAlgHom a).toRingHom

/-- The kernel of `evalAlgHom a` is `vanishingIdeal a`. -/
theorem ker_evalAlgHom (a : E) : RingHom.ker (evalAlgHom a).toRingHom = vanishingIdeal a := rfl

/-- Membership in `ContDiff.vanishingIdeal a` holds iff `f a = 0`. -/
@[simp, grind =] theorem mem_vanishingIdeal_iff {a : E} {f : smoothSubalgebra E} :
    f ∈ vanishingIdeal a ↔ (f : E → ℝ) a = 0 := Iff.rfl

/-- Under `smoothSubalgebraAlgEquivContMDiffMap`, `vanishingIdeal a` maps onto
`TauCeti.smoothVanishingIdeal (modelWithCornersSelf ℝ E) a`. -/
theorem map_vanishingIdeal_smoothSubalgebraAlgEquivContMDiffMap (a : E) :
    (vanishingIdeal a).map (smoothSubalgebraAlgEquivContMDiffMap E) =
      TauCeti.smoothVanishingIdeal (modelWithCornersSelf ℝ E) a := by
  ext g
  rw [Ideal.mem_map_iff_of_surjective _ (smoothSubalgebraAlgEquivContMDiffMap E).surjective,
    TauCeti.mem_smoothVanishingIdeal_iff]
  exact ⟨fun ⟨f, hf, hfg⟩ ↦ hfg ▸ hf, fun hg ↦
    ⟨(smoothSubalgebraAlgEquivContMDiffMap E).symm g, hg,
      (smoothSubalgebraAlgEquivContMDiffMap E).apply_symm_apply g⟩⟩

/-- Canonical `ℝ`-algebra isomorphism `(smoothSubalgebra E ⧸ vanishingIdeal a) ≃ₐ[ℝ] ℝ` induced by
evaluation at `a`, with explicit inverse `algebraMap`. -/
def quotientVanishingIdealAlgEquiv (a : E) :
    (smoothSubalgebra E ⧸ vanishingIdeal a) ≃ₐ[ℝ] ℝ :=
  AlgEquiv.ofAlgHom
    (Ideal.Quotient.liftₐ (vanishingIdeal a) (evalAlgHom a) fun _ hf ↦ hf)
    (Algebra.ofId ℝ (smoothSubalgebra E ⧸ vanishingIdeal a))
    (AlgHom.ext fun _ ↦ rfl)
    (AlgHom.ext fun q ↦ Quotient.inductionOn q fun f ↦
      Ideal.Quotient.eq.mpr (mem_vanishingIdeal_iff.mpr (sub_self ((f : E → ℝ) a))))

/-- Definitional unfolding of `ContDiff.quotientVanishingIdealAlgEquiv`. -/
theorem quotientVanishingIdealAlgEquiv_def (a : E) (q : smoothSubalgebra E ⧸ vanishingIdeal a) :
    quotientVanishingIdealAlgEquiv a q =
      Ideal.Quotient.liftₐ (vanishingIdeal a) (evalAlgHom a) (fun _ hf ↦ hf) q := rfl

/-- Evaluating `ContDiff.quotientVanishingIdealAlgEquiv a` on a quotient class yields `f a`. -/
@[simp, grind =] theorem quotientVanishingIdealAlgEquiv_mk (a : E) (f : smoothSubalgebra E) :
    quotientVanishingIdealAlgEquiv a (Ideal.Quotient.mk (vanishingIdeal a) f) = (f : E → ℝ) a := rfl

/-- Evaluating `(ContDiff.quotientVanishingIdealAlgEquiv a).symm` sends `c : ℝ` to its constant
quotient class. -/
@[simp, grind =] theorem quotientVanishingIdealAlgEquiv_symm_apply (a : E) (c : ℝ) :
    (quotientVanishingIdealAlgEquiv a).symm c =
      algebraMap ℝ (smoothSubalgebra E ⧸ vanishingIdeal a) c := rfl

/-- The vanishing ideal `vanishingIdeal a` at any point `a : E` is maximal. -/
theorem isMaximal_vanishingIdeal (a : E) : (vanishingIdeal a).IsMaximal :=
  Ideal.Quotient.maximal_of_isField _
    ((quotientVanishingIdealAlgEquiv a).toMulEquiv.isField (Field.toIsField ℝ))

/-- Maximal-ideal instance on `ContDiff.vanishingIdeal a`. -/
instance instIsMaximalVanishingIdeal (a : E) : (vanishingIdeal a).IsMaximal :=
  isMaximal_vanishingIdeal a

/-- The `k`-th jet-vanishing ideal `𝒥_a^{(k)}` of `smoothSubalgebra E` at `a : E`, consisting of
smooth scalar functions whose iterated Fréchet derivatives of every order `j < k` vanish at `a`. -/
def jetVanishingIdeal (a : E) (k : ℕ) : Ideal (smoothSubalgebra E) where
  carrier := {f : smoothSubalgebra E | ∀ j < k, iteratedFDeriv ℝ j (f : E → ℝ) a = 0}
  zero_mem' j _ := by change iteratedFDeriv ℝ j (0 : E → ℝ) a = 0; simp
  add_mem' {f g} hf hg j hj := by
    change iteratedFDeriv ℝ j ((f : E → ℝ) + (g : E → ℝ)) a = 0
    rw [iteratedFDeriv_add_apply ((contDiff_coe f).contDiffAt.of_le (by simp))
      ((contDiff_coe g).contDiffAt.of_le (by simp)), hf j hj, hg j hj, add_zero]
  smul_mem' c {f} hf j hj := by
    change iteratedFDeriv ℝ j (fun y ↦ (c : E → ℝ) y * (f : E → ℝ) y) a = 0
    exact TauCeti.iteratedFDeriv_mul_eq_zero_of_lt_add (contDiff_coe c).contDiffAt
      (contDiff_coe f).contDiffAt (m := 0) (n := k) (fun _ hi ↦ absurd hi (Nat.not_lt_zero _))
      hf (by simpa using hj) (by exact_mod_cast le_top)

/-- Carrier set characterization of `ContDiff.jetVanishingIdeal a k`. -/
theorem jetVanishingIdeal_def (a : E) (k : ℕ) :
    (jetVanishingIdeal a k : Set (smoothSubalgebra E)) =
      {f : smoothSubalgebra E | ∀ j < k, iteratedFDeriv ℝ j (f : E → ℝ) a = 0} := rfl

/-- Membership in `ContDiff.jetVanishingIdeal a k` holds iff all iterated Fréchet derivatives of
order `j < k` vanish at `a`. -/
@[simp, grind =] theorem mem_jetVanishingIdeal_iff {a : E} {k : ℕ} {f : smoothSubalgebra E} :
    f ∈ jetVanishingIdeal a k ↔ ∀ j < k, iteratedFDeriv ℝ j (f : E → ℝ) a = 0 := Iff.rfl

/-- The `0`-th jet-vanishing ideal is `⊤`. -/
@[simp] theorem jetVanishingIdeal_zero (a : E) : jetVanishingIdeal a 0 = ⊤ :=
  Ideal.ext fun _ ↦ ⟨fun _ ↦ trivial, fun _ _ hj ↦ absurd hj (Nat.not_lt_zero _)⟩

/-- The `1`-st jet-vanishing ideal coincides with `vanishingIdeal a`. -/
@[simp] theorem jetVanishingIdeal_one (a : E) : jetVanishingIdeal a 1 = vanishingIdeal a := by
  ext f
  rw [mem_jetVanishingIdeal_iff, mem_vanishingIdeal_iff]
  refine ⟨fun h ↦ ?_, fun ha j hj ↦ ?_⟩
  · have h0 := h 0 Nat.zero_lt_one
    rwa [← norm_eq_zero, norm_iteratedFDeriv_zero, norm_eq_zero] at h0
  · obtain rfl : j = 0 := Nat.lt_one_iff.mp hj
    rwa [← norm_eq_zero, norm_iteratedFDeriv_zero, norm_eq_zero]

/-- Membership in `jetVanishingIdeal a 2` holds iff both `f a = 0` and `fderiv ℝ f a = 0`. -/
theorem mem_jetVanishingIdeal_two_iff (a : E) (f : smoothSubalgebra E) :
    f ∈ jetVanishingIdeal a 2 ↔ (f : E → ℝ) a = 0 ∧ fderiv ℝ (f : E → ℝ) a = 0 := by
  rw [mem_jetVanishingIdeal_iff]
  refine ⟨fun h ↦ ?_, fun ⟨h0, h1⟩ j hj ↦ ?_⟩
  · have h0 := h 0 (by omega)
    have h1 := h 1 (by omega)
    rw [← norm_eq_zero, norm_iteratedFDeriv_zero, norm_eq_zero] at h0
    rw [← norm_eq_zero, norm_iteratedFDeriv_one, norm_eq_zero] at h1
    exact ⟨h0, h1⟩
  · obtain rfl | rfl : j = 0 ∨ j = 1 := by omega
    · rwa [← norm_eq_zero, norm_iteratedFDeriv_zero, norm_eq_zero]
    · rwa [← norm_eq_zero, norm_iteratedFDeriv_one, norm_eq_zero]

end SmoothAlgebra

/-! ### 2. Directional derivative derivations and infinite-dimensional jet filtration -/

section Filtration

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]

/-- Directional differentiation along `v : E` as an `ℝ`-derivation on `smoothSubalgebra E`. -/
noncomputable def lineDerivEnd (v : E) :
    Derivation ℝ (smoothSubalgebra E) (smoothSubalgebra E) where
  toFun f := ⟨fun x ↦ fderiv ℝ (f : E → ℝ) x v,
    ((contDiff_coe f).fderiv_right (m := (⊤ : ℕ∞)) (by simp)).clm_apply contDiff_const⟩
  map_add' f g := by
    ext x
    change fderiv ℝ ((f : E → ℝ) + (g : E → ℝ)) x v =
      fderiv ℝ (f : E → ℝ) x v + fderiv ℝ (g : E → ℝ) x v
    rw [fderiv_add ((contDiff_coe f).differentiable (by simp) x)
      ((contDiff_coe g).differentiable (by simp) x), add_apply]
  map_smul' c f := by
    ext x
    change fderiv ℝ (c • (f : E → ℝ)) x v = c * fderiv ℝ (f : E → ℝ) x v
    rw [fderiv_const_smul ((contDiff_coe f).differentiable (by simp) x), smul_apply, smul_eq_mul]
  map_one_eq_zero' := by ext x; change fderiv ℝ (fun _ : E ↦ (1 : ℝ)) x v = 0; simp
  leibniz' f g := by
    ext x
    change fderiv ℝ ((f : E → ℝ) * (g : E → ℝ)) x v =
      (f : E → ℝ) x * fderiv ℝ (g : E → ℝ) x v + (g : E → ℝ) x * fderiv ℝ (f : E → ℝ) x v
    rw [fderiv_mul ((contDiff_coe f).differentiable (by simp) x)
      ((contDiff_coe g).differentiable (by simp) x)]
    simp

/-- Underlying function of `ContDiff.lineDerivEnd v f`. -/
theorem lineDerivEnd_def (v : E) (f : smoothSubalgebra E) :
    (lineDerivEnd v f : E → ℝ) = fun x ↦ fderiv ℝ (f : E → ℝ) x v := rfl

/-- Pointwise evaluation of `ContDiff.lineDerivEnd v f`. -/
@[simp, grind =] theorem coe_lineDerivEnd_apply (v : E) (f : smoothSubalgebra E) (x : E) :
    (lineDerivEnd v f : E → ℝ) x = fderiv ℝ (f : E → ℝ) x v := rfl

/-- Evaluating `iteratedFDeriv ℝ (j + 1) f x` on `m` equals evaluating
`iteratedFDeriv ℝ j (lineDerivEnd (m 0) f) x` on `Fin.tail m`. -/
theorem iteratedFDeriv_succ_apply_eq_lineDerivEnd (f : smoothSubalgebra E) (j : ℕ) (x : E)
    (m : Fin (j + 1) → E) :
    iteratedFDeriv ℝ (j + 1) (f : E → ℝ) x m =
      iteratedFDeriv ℝ j (lineDerivEnd (m 0) f : E → ℝ) x (Fin.tail m) := by
  rw [iteratedFDeriv_succ_apply_left,
    ← (contDiff_coe f).iteratedFDeriv_fderiv_apply (by simp) (m 0) x]
  rfl

/-- Evaluating `iteratedFDeriv ℝ k f a` on `k` copies of `v` equals `((lineDerivEnd v)^[k] f) a`. -/
theorem iteratedFDeriv_const_apply_eq_iterate_lineDerivEnd (f : smoothSubalgebra E) (k : ℕ)
    (a v : E) :
    iteratedFDeriv ℝ k (f : E → ℝ) a (fun _ ↦ v) =
      (((lineDerivEnd v)^[k] f : smoothSubalgebra E) : E → ℝ) a := by
  induction k generalizing f with
  | zero => simp
  | succ k ih =>
    rw [iteratedFDeriv_succ_apply_eq_lineDerivEnd, Function.iterate_succ_apply]
    exact ih (lineDerivEnd v f)

/-- **Directional derivative recursion for jet-vanishing ideals.** -/
theorem mem_jetVanishingIdeal_succ_iff (a : E) (k : ℕ) (f : smoothSubalgebra E) :
    f ∈ jetVanishingIdeal a (k + 1) ↔
      (f : E → ℝ) a = 0 ∧ ∀ v : E, lineDerivEnd v f ∈ jetVanishingIdeal a k := by
  rw [mem_jetVanishingIdeal_iff]
  refine ⟨fun hf ↦ ⟨?_, fun v ↦ mem_jetVanishingIdeal_iff.mpr fun j hj ↦ ?_⟩,
    fun ⟨ha, hv⟩ r hr ↦ ?_⟩
  · have h0 := hf 0 (Nat.zero_lt_succ k)
    rwa [← norm_eq_zero, norm_iteratedFDeriv_zero, norm_eq_zero] at h0
  · ext u
    have hsucc := DFunLike.congr_fun (hf (j + 1) (Nat.succ_lt_succ hj)) (Fin.cons v u)
    simpa [iteratedFDeriv_succ_apply_eq_lineDerivEnd] using hsucc
  · cases r with
    | zero => rwa [← norm_eq_zero, norm_iteratedFDeriv_zero, norm_eq_zero]
    | succ j =>
      ext m
      rw [iteratedFDeriv_succ_apply_eq_lineDerivEnd]
      exact DFunLike.congr_fun
        (mem_jetVanishingIdeal_iff.mp (hv (m 0)) j (Nat.lt_of_succ_lt_succ hr)) (Fin.tail m)

/-- Directional differentiation `lineDerivEnd v` maps `jetVanishingIdeal a (k + 1)` into
`jetVanishingIdeal a k`. -/
theorem lineDerivEnd_mem_jetVanishingIdeal {a : E} {k : ℕ} {f : smoothSubalgebra E}
    (hf : f ∈ jetVanishingIdeal a (k + 1)) (v : E) :
    lineDerivEnd v f ∈ jetVanishingIdeal a k :=
  ((mem_jetVanishingIdeal_succ_iff a k f).mp hf).2 v

/-- Adjacent descending inclusion `jetVanishingIdeal a (k + 1) ≤ jetVanishingIdeal a k`. -/
theorem jetVanishingIdeal_succ_le (a : E) (k : ℕ) :
    jetVanishingIdeal a (k + 1) ≤ jetVanishingIdeal a k :=
  fun _ hf j hj ↦ hf j (Nat.lt_succ_of_lt hj)

/-- The jet-vanishing ideals `k ↦ jetVanishingIdeal a k` form an antitone filtration. -/
theorem jetVanishingIdeal_antitone (a : E) : Antitone (jetVanishingIdeal a) :=
  antitone_nat_of_succ_le (jetVanishingIdeal_succ_le a)

/-- **Graded multiplication of jet-vanishing ideals.** For any real normed space `E` (without
`FiniteDimensional`), `jetVanishingIdeal a p * jetVanishingIdeal a q ≤
jetVanishingIdeal a (p + q)`. -/
theorem jetVanishingIdeal_mul_le (a : E) (p q : ℕ) :
    jetVanishingIdeal a p * jetVanishingIdeal a q ≤ jetVanishingIdeal a (p + q) := by
  rw [Submodule.mul_le]
  intro f hf g hg j hj
  change iteratedFDeriv ℝ j (fun y ↦ (f : E → ℝ) y * (g : E → ℝ) y) a = 0
  exact TauCeti.iteratedFDeriv_mul_eq_zero_of_lt_add (contDiff_coe f).contDiffAt
    (contDiff_coe g).contDiffAt hf hg hj (by exact_mod_cast le_top)

/-- Every algebraic power `vanishingIdeal a ^ k` lies in `jetVanishingIdeal a k` on any normed
space `E`. -/
theorem vanishingIdeal_pow_le_jetVanishingIdeal (a : E) (k : ℕ) :
    vanishingIdeal a ^ k ≤ jetVanishingIdeal a k := by
  induction k with
  | zero => simp
  | succ k ih =>
    calc
      vanishingIdeal a ^ (k + 1) = vanishingIdeal a ^ k * vanishingIdeal a := pow_succ _ k
      _ ≤ jetVanishingIdeal a k * jetVanishingIdeal a 1 := by
        rw [jetVanishingIdeal_one]; exact Ideal.mul_mono_left ih
      _ ≤ jetVanishingIdeal a (k + 1) := jetVanishingIdeal_mul_le a k 1

end Filtration

end ContDiff
