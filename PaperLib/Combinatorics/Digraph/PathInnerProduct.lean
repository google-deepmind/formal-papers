module

public import PaperLib.Combinatorics.Digraph.PathBoxComplex
public import Mathlib.Analysis.InnerProductSpace.Defs
public import Mathlib.Basic.Real.Basic
public import Mathlib.Data.Nat.Factorial.Basic

import Mathlib.Data.Nat.Choose.Basic

/-!
# Standard and Normalized Inner Products on GLMY Path Complexes

This module defines the standard bilinear pairing, the standard and factorial-normalized real
inner product cores on regular path spaces $\mathcal{R}_p(V; \mathbb{R})$, the induced
degreewise inner product structures on the GLMY chain complex $\Omega_\bullet(P; \mathbb{R})$,
and proves bidegree orthogonality and norm-multiplicativity for the Cartesian cross product
under standard Lean axioms:

1. **Standard pairing and ambient real inner product cores**: `regStdPairing`,
   `stdRegInnerCore`, and `normRegInnerCore` with rescaling factor $(p!)^{-1}$.
2. **Chain-complex inner product structures**: `PathComplex.stdInnerStructure`,
   `PathComplex.normInnerStructure`, and their rescaling relation
   `PathComplex.normInnerStructure_inner_eq_std`.
3. **Cross-product inner product multiplicativity and orthogonality**:
   `regStdPairing_crossProduct_eq`, `regStdPairing_crossProduct_of_ne`,
   `normRegInnerCore_crossProduct_eq`, `normRegInnerCore_crossProduct_of_ne`,
   `normInnerStructure_chainCrossProduct_eq`, and
   `normInnerStructure_chainCrossProduct_of_ne`.

## Literature references

- A. Grigor'yan, Y. Lin, Y. Muranov, S.-T. Yau, *Homotopy theory for digraphs*, Pure Appl.
  Math. Q. 10 (2014), no. 4, 619–674.
- A. Grigor'yan, Y. Muranov, S.-T. Yau, *Homologies of digraphs and Künneth formulas*,
  Comm. Anal. Geom. 25 (2017), 969–1018.
- A. Grigor'yan, Y. Lin, Y. Muranov, S.-T. Yau, *Path complexes and their homologies*,
  J. Math. Sci. 248 (2020), no. 5, 564–599.

## Main declarations

- `PathHomology.regStdPairing`, `PathHomology.stdRegInnerCore`,
  `PathHomology.normRegInnerCore`
- `PathHomology.PathComplex.stdInnerStructure`, `PathHomology.PathComplex.normInnerStructure`,
  `PathHomology.PathComplex.normInnerStructure_inner_eq_std`
- `PathHomology.regStdPairing_crossProduct_eq`,
  `PathHomology.regStdPairing_crossProduct_of_ne`,
  `PathHomology.normRegInnerCore_crossProduct_eq`,
  `PathHomology.normRegInnerCore_crossProduct_of_ne`,
  `PathHomology.normInnerStructure_chainCrossProduct_eq`,
  `PathHomology.normInnerStructure_chainCrossProduct_of_ne`

## References

* Alexander Grigor'yan, Yong Lin, Shing-Tung Yau, *Torsion of digraphs and path complexes*,
  arXiv:2012.07302 (2020) (source licensed under CC BY 4.0).
-/

public section

universe u v

namespace PathHomology

section RegularInnerProduct

/-- Bilinear standard inner pairing on $\mathcal{R}_p(V; R)$ over any commutative ring `R`,
defined by $\langle u, v \rangle = \sum_{\gamma} u(\gamma) v(\gamma)$. -/
noncomputable def regStdPairing (R : Type u) [CommRing R] (V : Type v) (p : ℕ) :
    RegularPathSpace R V p →ₗ[R] RegularPathSpace R V p →ₗ[R] R where
  toFun u :=
    { toFun := fun v ↦ u.sum fun γ c ↦ c * v γ
      map_add' := fun v₁ v₂ ↦ by simp_rw [add_apply, mul_add]; exact Finsupp.sum_add
      map_smul' := fun r v ↦ by
        simp only [smul_apply, smul_eq_mul, RingHom.id_apply, Finsupp.sum, Finset.mul_sum]
        exact Finset.sum_congr rfl fun γ _ ↦ by ring }
  map_add' u₁ u₂ := LinearMap.ext fun v ↦ by
    change (u₁ + u₂).sum (fun γ c ↦ c * v γ) =
      u₁.sum (fun γ c ↦ c * v γ) + u₂.sum (fun γ c ↦ c * v γ)
    exact Finsupp.sum_add_index' (fun _ ↦ zero_mul (v _)) (fun _ c₁ c₂ ↦ add_mul c₁ c₂ (v _))
  map_smul' r u := LinearMap.ext fun v ↦ by
    change (r • u).sum (fun γ c ↦ c * v γ) = r * u.sum (fun γ c ↦ c * v γ)
    rw [Finsupp.sum_smul_index' (fun _ ↦ zero_mul (v _)), Finsupp.mul_sum]
    exact Finsupp.sum_congr fun _ _ ↦ by rw [smul_eq_mul, mul_assoc]

theorem regStdPairing_apply {R : Type u} [CommRing R] {V : Type v} {p : ℕ}
    (u v : RegularPathSpace R V p) :
    regStdPairing R V p u v = u.sum fun γ c ↦ c * v γ := by rfl

@[simp] theorem regStdPairing_regBasisElem_self {R : Type u} [CommRing R] {V : Type v} {p : ℕ}
    (γ : RegularPath V p) :
    regStdPairing R V p (regBasisElem R γ) (regBasisElem R γ) = 1 := by
  rw [regStdPairing_apply, regBasisElem_def, Finsupp.sum_single_index (zero_mul _), one_mul,
    Finsupp.single_eq_same]

@[simp] theorem regStdPairing_regBasisElem_of_ne {R : Type u} [CommRing R] {V : Type v} {p : ℕ}
    {γ δ : RegularPath V p} (h : γ ≠ δ) :
    regStdPairing R V p (regBasisElem R γ) (regBasisElem R δ) = 0 := by
  rw [regStdPairing_apply, regBasisElem_def, Finsupp.sum_single_index (zero_mul _), one_mul,
    regBasisElem_of_ne h.symm]

@[simp] theorem regStdPairing_cast {R : Type u} [CommRing R] {V : Type v} {p q : ℕ} (h : p = q)
    (u v : RegularPathSpace R V p) :
    regStdPairing R V q (RegularPathSpace.cast R h u) (RegularPathSpace.cast R h v) =
      regStdPairing R V p u v := by
  subst h; simp

/-- Symmetry of the standard bilinear pairing on `RegularPathSpace R V p`. -/
theorem regStdPairing_comm {R : Type u} [CommRing R] {V : Type v} {p : ℕ}
    (u v : RegularPathSpace R V p) :
    regStdPairing R V p u v = regStdPairing R V p v u := by
  classical
  induction u using Finsupp.induction_linear with
  | zero => simp
  | add u₁ u₂ h₁ h₂ => simp [map_add, h₁, h₂]
  | single γ c =>
    induction v using Finsupp.induction_linear with
    | zero => simp
    | add v₁ v₂ h₁ h₂ => simp [map_add, h₁, h₂]
    | single δ d =>
      rw [regStdPairing_apply, regStdPairing_apply, Finsupp.sum_single_index (zero_mul _),
        Finsupp.sum_single_index (zero_mul _)]
      by_cases h : γ = δ <;> simp [h, mul_comm]

/-- Standard real inner product core on $\mathcal{R}_p(V; \mathbb{R})$ in which regular `p`-paths
form an orthonormal basis. -/
@[instance_reducible] noncomputable def stdRegInnerCore (V : Type v) (p : ℕ) :
    InnerProductSpace.Core ℝ (RegularPathSpace ℝ V p) where
  inner u v := regStdPairing ℝ V p u v
  conj_inner_symm u v := by
    change regStdPairing ℝ V p v u = regStdPairing ℝ V p u v; exact regStdPairing_comm v u
  re_inner_nonneg u := by
    change 0 ≤ regStdPairing ℝ V p u u
    rw [regStdPairing_apply]
    exact Finset.sum_nonneg fun γ _ ↦ mul_self_nonneg (u γ)
  add_left u₁ u₂ v := LinearMap.congr_fun (map_add (regStdPairing ℝ V p) u₁ u₂) v
  smul_left u v r := by
    change regStdPairing ℝ V p (r • u) v = r * regStdPairing ℝ V p u v
    rw [map_smul, LinearMap.smul_apply, smul_eq_mul]
  definite u hu := by
    change regStdPairing ℝ V p u u = 0 at hu
    rw [regStdPairing_apply] at hu
    change (∑ δ ∈ u.support, u δ * u δ) = 0 at hu
    ext γ; simp only [FunLike.coe_zero, Pi.zero_apply]; by_contra hne
    have hle : u γ * u γ ≤ ∑ δ ∈ u.support, u δ * u δ :=
      Finset.single_le_sum (fun δ _ ↦ mul_self_nonneg (u δ)) (Finsupp.mem_support_iff.mpr hne)
    linarith [mul_self_pos.mpr hne]

@[simp] theorem stdRegInnerCore_inner (V : Type v) (p : ℕ) (u v : RegularPathSpace ℝ V p) :
    (stdRegInnerCore V p).inner u v = regStdPairing ℝ V p u v := by rfl

/-- Normalized real inner product core on $\mathcal{R}_p(V; \mathbb{R})$ with inner product
$\langle u, v \rangle_{\mathrm{norm}} = (p!)^{-1} \sum_{\gamma} u(\gamma) v(\gamma)$. -/
@[instance_reducible] noncomputable def normRegInnerCore (V : Type v) (p : ℕ) :
    InnerProductSpace.Core ℝ (RegularPathSpace ℝ V p) where
  inner u v := (Nat.factorial p : ℝ)⁻¹ * regStdPairing ℝ V p u v
  conj_inner_symm u v := by
    change (Nat.factorial p : ℝ)⁻¹ * regStdPairing ℝ V p v u =
      (Nat.factorial p : ℝ)⁻¹ * regStdPairing ℝ V p u v
    rw [regStdPairing_comm]
  re_inner_nonneg u := by
    change 0 ≤ (Nat.factorial p : ℝ)⁻¹ * regStdPairing ℝ V p u u
    exact mul_nonneg (inv_nonneg.mpr (Nat.cast_nonneg _))
      ((stdRegInnerCore V p).re_inner_nonneg u)
  add_left u₁ u₂ v := by
    change (Nat.factorial p : ℝ)⁻¹ * regStdPairing ℝ V p (u₁ + u₂) v =
      (Nat.factorial p : ℝ)⁻¹ * regStdPairing ℝ V p u₁ v +
        (Nat.factorial p : ℝ)⁻¹ * regStdPairing ℝ V p u₂ v
    rw [map_add, LinearMap.add_apply, mul_add]
  smul_left u v r := by
    change (Nat.factorial p : ℝ)⁻¹ * regStdPairing ℝ V p (r • u) v =
      r * ((Nat.factorial p : ℝ)⁻¹ * regStdPairing ℝ V p u v)
    rw [map_smul, LinearMap.smul_apply, smul_eq_mul]; ring
  definite u hu := by
    change (Nat.factorial p : ℝ)⁻¹ * regStdPairing ℝ V p u u = 0 at hu
    have hpos : (0 : ℝ) < (Nat.factorial p : ℝ)⁻¹ :=
      inv_pos.mpr (Nat.cast_pos.mpr (Nat.factorial_pos p))
    exact (stdRegInnerCore V p).definite u ((mul_eq_zero.mp hu).resolve_left (ne_of_gt hpos))

@[simp] theorem normRegInnerCore_inner (V : Type v) (p : ℕ) (u v : RegularPathSpace ℝ V p) :
    (normRegInnerCore V p).inner u v = (Nat.factorial p : ℝ)⁻¹ * regStdPairing ℝ V p u v := by
  rfl

/-- Rescaling relation between the normalized and standard inner product cores on
$\mathcal{R}_p(V; \mathbb{R})$. -/
theorem normRegInnerCore_inner_eq_inv_factorial_mul (V : Type v) (p : ℕ)
    (u v : RegularPathSpace ℝ V p) :
    (normRegInnerCore V p).inner u v =
      (Nat.factorial p : ℝ)⁻¹ * (stdRegInnerCore V p).inner u v := by rfl

end RegularInnerProduct

section ChainComplexInnerProduct
variable {V : Type v}

/-- Standard real inner product structure on `P.chainComplex ℝ`. -/
@[instance_reducible] noncomputable def PathComplex.stdInnerStructure (P : PathComplex V) :
    ∀ i : ℤ, InnerProductSpace.Core ℝ ((P.chainComplex ℝ).X i)
  | Int.ofNat p =>
    { inner := fun u v ↦ regStdPairing ℝ V p u.val v.val
      conj_inner_symm := fun u v ↦ by
        change regStdPairing ℝ V p v.val u.val = regStdPairing ℝ V p u.val v.val
        exact regStdPairing_comm v.val u.val
      re_inner_nonneg := fun u ↦ (stdRegInnerCore V p).re_inner_nonneg u.val
      add_left := fun u₁ u₂ v ↦ by
        let u₁' : P.invariantSubmodule ℝ p := u₁
        let u₂' : P.invariantSubmodule ℝ p := u₂
        let v' : P.invariantSubmodule ℝ p := v
        change regStdPairing ℝ V p (u₁' + u₂').val v'.val =
          regStdPairing ℝ V p u₁'.val v'.val + regStdPairing ℝ V p u₂'.val v'.val
        rw [Submodule.coe_add, map_add, LinearMap.add_apply]
      smul_left := fun u v r ↦ by
        let u' : P.invariantSubmodule ℝ p := u
        let v' : P.invariantSubmodule ℝ p := v
        change regStdPairing ℝ V p (r • u').val v'.val = r * regStdPairing ℝ V p u'.val v'.val
        rw [Submodule.coe_smul, map_smul, LinearMap.smul_apply, smul_eq_mul]
      definite := fun u hu ↦ by
        let u' : P.invariantSubmodule ℝ p := u
        exact Subtype.ext ((stdRegInnerCore V p).definite u'.val hu) }
  | Int.negSucc k =>
    { inner := fun _ _ ↦ 0
      conj_inner_symm := fun _ _ ↦ by simp
      re_inner_nonneg := fun _ ↦ le_rfl
      add_left := fun _ _ _ ↦ by simp
      smul_left := fun _ _ _ ↦ by simp
      definite := fun u _ ↦
        @Subsingleton.elim _ (P.subsingleton_chainComplex_X_of_lt_zero ℝ (Int.negSucc_lt_zero k))
          u 0 }

@[simp] theorem PathComplex.stdInnerStructure_ofNat_inner (P : PathComplex V) (p : ℕ)
    (u v : P.invariantSubmodule ℝ p) :
    (P.stdInnerStructure (p : ℤ)).inner u v = regStdPairing ℝ V p u.val v.val := by rfl

@[simp] theorem PathComplex.stdInnerStructure_neg_inner (P : PathComplex V) {i : ℤ} (hi : i < 0)
    (u v : (P.chainComplex ℝ).X i) :
    (P.stdInnerStructure i).inner u v = 0 := by
  cases i with
  | ofNat p => exact absurd hi (Int.not_lt.mpr (Int.natCast_nonneg p))
  | negSucc _ => rfl

/-- Normalized real inner product structure on `P.chainComplex ℝ`, scaled by $(p!)^{-1}$ in
nonnegative degree `p`. -/
@[instance_reducible] noncomputable def PathComplex.normInnerStructure (P : PathComplex V) :
    ∀ i : ℤ, InnerProductSpace.Core ℝ ((P.chainComplex ℝ).X i)
  | Int.ofNat p =>
    { inner := fun u v ↦ (Nat.factorial p : ℝ)⁻¹ * regStdPairing ℝ V p u.val v.val
      conj_inner_symm := fun u v ↦ by
        change (Nat.factorial p : ℝ)⁻¹ * regStdPairing ℝ V p v.val u.val =
          (Nat.factorial p : ℝ)⁻¹ * regStdPairing ℝ V p u.val v.val
        rw [regStdPairing_comm]
      re_inner_nonneg := fun u ↦ (normRegInnerCore V p).re_inner_nonneg u.val
      add_left := fun u₁ u₂ v ↦ by
        let u₁' : P.invariantSubmodule ℝ p := u₁
        let u₂' : P.invariantSubmodule ℝ p := u₂
        let v' : P.invariantSubmodule ℝ p := v
        change (Nat.factorial p : ℝ)⁻¹ * regStdPairing ℝ V p (u₁' + u₂').val v'.val =
          (Nat.factorial p : ℝ)⁻¹ * regStdPairing ℝ V p u₁'.val v'.val +
            (Nat.factorial p : ℝ)⁻¹ * regStdPairing ℝ V p u₂'.val v'.val
        rw [Submodule.coe_add, map_add, LinearMap.add_apply, mul_add]
      smul_left := fun u v r ↦ by
        let u' : P.invariantSubmodule ℝ p := u
        let v' : P.invariantSubmodule ℝ p := v
        change (Nat.factorial p : ℝ)⁻¹ * regStdPairing ℝ V p (r • u').val v'.val =
          r * ((Nat.factorial p : ℝ)⁻¹ * regStdPairing ℝ V p u'.val v'.val)
        rw [Submodule.coe_smul, map_smul, LinearMap.smul_apply, smul_eq_mul]; ring
      definite := fun u hu ↦ by
        let u' : P.invariantSubmodule ℝ p := u
        exact Subtype.ext ((normRegInnerCore V p).definite u'.val hu) }
  | Int.negSucc k =>
    { inner := fun _ _ ↦ 0
      conj_inner_symm := fun _ _ ↦ by simp
      re_inner_nonneg := fun _ ↦ le_rfl
      add_left := fun _ _ _ ↦ by simp
      smul_left := fun _ _ _ ↦ by simp
      definite := fun u _ ↦
        @Subsingleton.elim _ (P.subsingleton_chainComplex_X_of_lt_zero ℝ (Int.negSucc_lt_zero k))
          u 0 }

@[simp] theorem PathComplex.normInnerStructure_ofNat_inner (P : PathComplex V) (p : ℕ)
    (u v : P.invariantSubmodule ℝ p) :
    (P.normInnerStructure (p : ℤ)).inner u v =
      (Nat.factorial p : ℝ)⁻¹ * regStdPairing ℝ V p u.val v.val := by rfl

@[simp] theorem PathComplex.normInnerStructure_neg_inner (P : PathComplex V) {i : ℤ} (hi : i < 0)
    (u v : (P.chainComplex ℝ).X i) :
    (P.normInnerStructure i).inner u v = 0 := by
  cases i with
  | ofNat p => exact absurd hi (Int.not_lt.mpr (Int.natCast_nonneg p))
  | negSucc _ => rfl

/-- Rescaling relation between the normalized and standard inner product structures on
`P.chainComplex ℝ` in nonnegative degree `p`. -/
theorem PathComplex.normInnerStructure_inner_eq_std (P : PathComplex V) (p : ℕ)
    (u v : (P.chainComplex ℝ).X (p : ℤ)) :
    (P.normInnerStructure (p : ℤ)).inner u v =
      (Nat.factorial p : ℝ)⁻¹ * (P.stdInnerStructure (p : ℤ)).inner u v := by rfl

end ChainComplexInnerProduct

section CrossProductInnerProduct
variable {X : Type u} {Y : Type v}

@[induction_eliminator]
private theorem reg_induct {R : Type*} [CommRing R] {W : Type*} {p : ℕ}
    {P : RegularPathSpace R W p → Prop} (zero : P 0)
    (add : ∀ u v, P u → P v → P (u + v))
    (single : ∀ (c : R) (γ : RegularPath W p), P (c • regBasisElem R γ))
    (u : RegularPathSpace R W p) : P u := by
  induction u using Finsupp.induction_linear with
  | zero => exact zero
  | add _ _ ha hb => exact add _ _ ha hb
  | single γ c =>
    have hs : Finsupp.single γ c = c • regBasisElem R γ := by
      ext; simp [regBasisElem_def]
    rw [hs]; exact single c γ

private theorem core_inner_zero_left {F : Type*} [AddCommGroup F] [Module ℝ F]
    (c : InnerProductSpace.Core ℝ F) (x : F) : c.inner 0 x = 0 := by
  have h := c.add_left 0 0 x
  rw [zero_add] at h
  linarith

private theorem core_inner_zero_right {F : Type*} [AddCommGroup F] [Module ℝ F]
    (c : InnerProductSpace.Core ℝ F) (x : F) : c.inner x 0 = 0 := by
  rw [← c.conj_inner_symm, starRingEnd_apply, star_trivial, core_inner_zero_left]

private theorem regStdPairing_crossProduct_regBasisElem {R : Type*} [CommRing R] {p q : ℕ}
    (x₁ x₂ : RegularPath X p) (y₁ y₂ : RegularPath Y q) :
    regStdPairing R (X × Y) (p + q)
      (crossProduct R p q (regBasisElem R x₁) (regBasisElem R y₁))
      (crossProduct R p q (regBasisElem R x₂) (regBasisElem R y₂)) =
    (Nat.choose (p + q) p : R) *
      regStdPairing R X p (regBasisElem R x₁) (regBasisElem R x₂) *
      regStdPairing R Y q (regBasisElem R y₁) (regBasisElem R y₂) := by
  classical
  rw [crossProduct_regBasisElem, crossProduct_regBasisElem]
  simp only [map_sum, LinearMap.sum_apply, map_smul, LinearMap.smul_apply, smul_eq_mul,
    Finset.mul_sum]
  by_cases hxy : x₁ = x₂ ∧ y₁ = y₂
  · rcases hxy with ⟨rfl, rfl⟩
    rw [regStdPairing_regBasisElem_self, regStdPairing_regBasisElem_self, mul_one, mul_one]
    have hdiag : ∀ τ : StepShuffle p q,
        (∑ σ : StepShuffle p q, (-1 : R) ^ shuffleElevation τ *
          ((-1 : R) ^ shuffleElevation σ *
            regStdPairing R (X × Y) (p + q)
              (regBasisElem R (interleave x₁ y₁ σ)) (regBasisElem R (interleave x₁ y₁ τ)))) =
        1 := fun τ ↦ by
      rw [Finset.sum_eq_single τ]
      · rw [regStdPairing_regBasisElem_self, mul_one, ← mul_pow]
        norm_num
      · intro σ _ hne
        have hinter : interleave x₁ y₁ σ ≠ interleave x₁ y₁ τ := fun h ↦
          hne (interleave_injective_triple h).2.2
        rw [regStdPairing_regBasisElem_of_ne hinter, mul_zero, mul_zero]
      · intro hmem; exact absurd (Finset.mem_univ τ) hmem
    rw [Finset.sum_congr rfl fun τ _ ↦ hdiag τ, Finset.sum_const, Finset.card_univ,
      card_stepShuffle, nsmul_eq_mul, mul_one]
  · have hzero : ∀ τ σ : StepShuffle p q,
        regStdPairing R (X × Y) (p + q)
          (regBasisElem R (interleave x₁ y₁ σ)) (regBasisElem R (interleave x₂ y₂ τ)) = 0 :=
      fun τ σ ↦ regStdPairing_regBasisElem_of_ne fun h ↦
        hxy ⟨(interleave_injective_triple h).1, (interleave_injective_triple h).2.1⟩
    simp only [hzero, mul_zero, Finset.sum_const_zero]
    rcases not_and_or.mp hxy with hx | hy
    · rw [regStdPairing_regBasisElem_of_ne hx, mul_zero, zero_mul]
    · rw [regStdPairing_regBasisElem_of_ne hy, mul_zero]

/-- On regular path spaces, the standard pairing of cross products scales by $\binom{p+q}{p}$. -/
theorem regStdPairing_crossProduct_eq (R : Type*) [CommRing R] {X : Type u} {Y : Type v}
    (p q : ℕ) (u₁ φ₁ : RegularPathSpace R X p) (u₂ φ₂ : RegularPathSpace R Y q) :
    regStdPairing R (X × Y) (p + q) (crossProduct R p q u₁ u₂) (crossProduct R p q φ₁ φ₂) =
      (Nat.choose (p + q) p : R) * regStdPairing R X p u₁ φ₁ * regStdPairing R Y q u₂ φ₂ := by
  induction u₁ using reg_induct with
  | zero => simp
  | add _ _ ha hb => simp only [map_add, LinearMap.add_apply, ha, hb]; ring
  | single c₁ x₁ =>
    induction u₂ using reg_induct with
    | zero => simp
    | add _ _ ha hb => simp only [map_add, LinearMap.add_apply, ha, hb]; ring
    | single d₁ y₁ =>
      induction φ₁ using reg_induct with
      | zero => simp
      | add _ _ ha hb => simp only [map_add, LinearMap.add_apply, ha, hb]; ring
      | single c₂ x₂ =>
        induction φ₂ using reg_induct with
        | zero => simp
        | add _ _ ha hb => simp only [map_add, ha, hb]; ring
        | single d₂ y₂ =>
          simp only [map_smul, LinearMap.smul_apply, smul_eq_mul,
            regStdPairing_crossProduct_regBasisElem]
          ring

private theorem regStdPairing_crossProduct_regBasisElem_of_ne {R : Type*} [CommRing R]
    {p₁ q₁ p₂ q₂ : ℕ} (h : p₁ + q₁ = p₂ + q₂) (hp : p₁ ≠ p₂)
    (x₁ : RegularPath X p₁) (y₁ : RegularPath Y q₁)
    (x₂ : RegularPath X p₂) (y₂ : RegularPath Y q₂) :
    regStdPairing R (X × Y) (p₂ + q₂)
      (RegularPathSpace.cast R h (crossProduct R p₁ q₁ (regBasisElem R x₁) (regBasisElem R y₁)))
      (crossProduct R p₂ q₂ (regBasisElem R x₂) (regBasisElem R y₂)) = 0 := by
  classical
  rw [crossProduct_regBasisElem, crossProduct_regBasisElem]
  simp only [map_sum, LinearMap.sum_apply, map_smul, LinearMap.smul_apply,
    RegularPathSpace.cast_regBasisElem, smul_eq_mul, Finset.mul_sum]
  refine Finset.sum_eq_zero fun τ _ ↦ Finset.sum_eq_zero fun σ _ ↦ ?_
  have hne : (interleave x₁ y₁ σ).cast h ≠ interleave x₂ y₂ τ := fun heq ↦
    hp (interleave_eq_cast_iff h rfl (heq.trans (RegularPath.cast_rfl _).symm)).1
  rw [regStdPairing_regBasisElem_of_ne hne, mul_zero, mul_zero]

/-- Cross products of distinct bidegrees `(p₁, q₁)` and `(p₂, q₂)` with `p₁ + q₁ = p₂ + q₂` and
`p₁ ≠ p₂` are orthogonal under the standard pairing. -/
theorem regStdPairing_crossProduct_of_ne (R : Type*) [CommRing R] {X : Type u} {Y : Type v}
    {p₁ q₁ p₂ q₂ : ℕ} (h : p₁ + q₁ = p₂ + q₂) (hp : p₁ ≠ p₂)
    (u₁ : RegularPathSpace R X p₁) (u₂ : RegularPathSpace R Y q₁)
    (φ₁ : RegularPathSpace R X p₂) (φ₂ : RegularPathSpace R Y q₂) :
    regStdPairing R (X × Y) (p₂ + q₂)
      (RegularPathSpace.cast R h (crossProduct R p₁ q₁ u₁ u₂))
      (crossProduct R p₂ q₂ φ₁ φ₂) = 0 := by
  induction u₁ using reg_induct with
  | zero => simp
  | add _ _ ha hb => simp only [map_add, LinearMap.add_apply, ha, hb, add_zero]
  | single c₁ x₁ =>
    induction u₂ using reg_induct with
    | zero => simp
    | add _ _ ha hb => simp only [map_add, LinearMap.add_apply, ha, hb, add_zero]
    | single d₁ y₁ =>
      induction φ₁ using reg_induct with
      | zero => simp
      | add _ _ ha hb => simp only [map_add, LinearMap.add_apply, ha, hb, add_zero]
      | single c₂ x₂ =>
        induction φ₂ using reg_induct with
        | zero => simp
        | add _ _ ha hb => simp only [map_add, ha, hb, add_zero]
        | single d₂ y₂ =>
          simp only [map_smul, LinearMap.smul_apply, smul_eq_mul,
            regStdPairing_crossProduct_regBasisElem_of_ne h hp, mul_zero]

/-- Multiplicativity of the factorial-normalized real inner product under the cross product on
regular path spaces. -/
theorem normRegInnerCore_crossProduct_eq {X : Type u} {Y : Type v} (p q : ℕ)
    (u₁ φ₁ : RegularPathSpace ℝ X p) (u₂ φ₂ : RegularPathSpace ℝ Y q) :
    (normRegInnerCore (X × Y) (p + q)).inner
        (crossProduct ℝ p q u₁ u₂) (crossProduct ℝ p q φ₁ φ₂) =
      (normRegInnerCore X p).inner u₁ φ₁ * (normRegInnerCore Y q).inner u₂ φ₂ := by
  simp only [normRegInnerCore_inner, regStdPairing_crossProduct_eq]
  have hnat : (p + q).choose p * p.factorial * q.factorial = (p + q).factorial := by
    rw [Nat.choose_symm_add]; exact Nat.add_choose_mul_factorial_mul_factorial p q
  have hreal : ((p + q).choose p : ℝ) * (p.factorial : ℝ) * (q.factorial : ℝ) =
      ((p + q).factorial : ℝ) := by exact_mod_cast hnat
  have hp : (p.factorial : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero p)
  have hq : (q.factorial : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero q)
  have hc : ((p + q).choose p : ℝ) ≠ 0 :=
    Nat.cast_ne_zero.mpr (Nat.choose_pos (Nat.le_add_right p q)).ne'
  have hcoeff : ((p + q).factorial : ℝ)⁻¹ * (Nat.choose (p + q) p : ℝ) =
      (p.factorial : ℝ)⁻¹ * (q.factorial : ℝ)⁻¹ := by
    rw [← hreal]
    field_simp [hc, hp, hq]
  calc
    ((p + q).factorial : ℝ)⁻¹ *
        ((Nat.choose (p + q) p : ℝ) * regStdPairing ℝ X p u₁ φ₁ * regStdPairing ℝ Y q u₂ φ₂)
      = (((p + q).factorial : ℝ)⁻¹ * (Nat.choose (p + q) p : ℝ)) *
          regStdPairing ℝ X p u₁ φ₁ * regStdPairing ℝ Y q u₂ φ₂ := by ring
    _ = ((p.factorial : ℝ)⁻¹ * (q.factorial : ℝ)⁻¹) *
          regStdPairing ℝ X p u₁ φ₁ * regStdPairing ℝ Y q u₂ φ₂ := by rw [hcoeff]
    _ = ((p.factorial : ℝ)⁻¹ * regStdPairing ℝ X p u₁ φ₁) *
          ((q.factorial : ℝ)⁻¹ * regStdPairing ℝ Y q u₂ φ₂) := by ring

/-- Bidegree orthogonality of the factorial-normalized real inner product under the cross
product on regular path spaces. -/
theorem normRegInnerCore_crossProduct_of_ne {X : Type u} {Y : Type v}
    {p₁ q₁ p₂ q₂ : ℕ} (h : p₁ + q₁ = p₂ + q₂) (hp : p₁ ≠ p₂)
    (u₁ : RegularPathSpace ℝ X p₁) (u₂ : RegularPathSpace ℝ Y q₁)
    (φ₁ : RegularPathSpace ℝ X p₂) (φ₂ : RegularPathSpace ℝ Y q₂) :
    (normRegInnerCore (X × Y) (p₂ + q₂)).inner
        (RegularPathSpace.cast ℝ h (crossProduct ℝ p₁ q₁ u₁ u₂))
        (crossProduct ℝ p₂ q₂ φ₁ φ₂) = 0 := by
  rw [normRegInnerCore_inner, regStdPairing_crossProduct_of_ne ℝ h hp u₁ u₂ φ₁ φ₂, mul_zero]

/-- Multiplicativity of the normalized chain-complex inner product under `chainCrossProduct`. -/
theorem normInnerStructure_chainCrossProduct_eq (PX : PathComplex X) (PY : PathComplex Y)
    (i j : ℤ) (u₁ φ₁ : (PX.chainComplex ℝ).X i) (u₂ φ₂ : (PY.chainComplex ℝ).X j) :
    ((PX.boxProd PY).normInnerStructure (i + j)).inner
        (chainCrossProduct PX PY ℝ i j u₁ u₂) (chainCrossProduct PX PY ℝ i j φ₁ φ₂) =
      (PX.normInnerStructure i).inner u₁ φ₁ * (PY.normInnerStructure j).inner u₂ φ₂ := by
  cases i with
  | negSucc p =>
    simp only [chainCrossProduct_neg_left _ _ ℝ (Int.negSucc_lt_zero p),
      LinearMap.zero_apply, core_inner_zero_left,
      PathComplex.normInnerStructure_neg_inner _ (Int.negSucc_lt_zero p), zero_mul]
  | ofNat p =>
    cases j with
    | negSucc q =>
      simp only [chainCrossProduct_neg_right _ _ ℝ _ (Int.negSucc_lt_zero q),
        LinearMap.zero_apply, core_inner_zero_left,
        PathComplex.normInnerStructure_neg_inner _ (Int.negSucc_lt_zero q), mul_zero]
    | ofNat q =>
      let u₁' : PX.invariantSubmodule ℝ p := u₁
      let φ₁' : PX.invariantSubmodule ℝ p := φ₁
      let u₂' : PY.invariantSubmodule ℝ q := u₂
      let φ₂' : PY.invariantSubmodule ℝ q := φ₂
      change ((PX.boxProd PY).normInnerStructure ((p + q : ℕ) : ℤ)).inner
          (chainCrossProduct PX PY ℝ (p : ℤ) (q : ℤ) u₁' u₂')
          (chainCrossProduct PX PY ℝ (p : ℤ) (q : ℤ) φ₁' φ₂') =
        (PX.normInnerStructure (p : ℤ)).inner u₁' φ₁' *
          (PY.normInnerStructure (q : ℤ)).inner u₂' φ₂'
      rw [chainCrossProduct_ofNat, chainCrossProduct_ofNat,
        PathComplex.normInnerStructure_ofNat_inner, PathComplex.normInnerStructure_ofNat_inner,
        PathComplex.normInnerStructure_ofNat_inner, invariantCrossProduct_coe,
        invariantCrossProduct_coe]
      exact normRegInnerCore_crossProduct_eq p q u₁'.val φ₁'.val u₂'.val φ₂'.val

/-- Bidegree orthogonality of the normalized chain-complex inner product under
`chainCrossProduct`. -/
theorem normInnerStructure_chainCrossProduct_of_ne (PX : PathComplex X) (PY : PathComplex Y)
    {i₁ j₁ i₂ j₂ : ℤ} (h : i₁ + j₁ = i₂ + j₂) (hi : i₁ ≠ i₂)
    (u₁ : (PX.chainComplex ℝ).X i₁) (u₂ : (PY.chainComplex ℝ).X j₁)
    (φ₁ : (PX.chainComplex ℝ).X i₂) (φ₂ : (PY.chainComplex ℝ).X j₂) :
    ((PX.boxProd PY).normInnerStructure (i₂ + j₂)).inner
        ((PX.boxProd PY).chainCast ℝ h (chainCrossProduct PX PY ℝ i₁ j₁ u₁ u₂))
        (chainCrossProduct PX PY ℝ i₂ j₂ φ₁ φ₂) = 0 := by
  cases i₁ with
  | negSucc p₁ =>
    simp only [chainCrossProduct_neg_left _ _ ℝ (Int.negSucc_lt_zero p₁),
      LinearMap.zero_apply, map_zero, core_inner_zero_left]
  | ofNat p₁ =>
    cases j₁ with
    | negSucc q₁ =>
      simp only [chainCrossProduct_neg_right _ _ ℝ _ (Int.negSucc_lt_zero q₁),
        LinearMap.zero_apply, map_zero, core_inner_zero_left]
    | ofNat q₁ =>
      cases i₂ with
      | negSucc p₂ =>
        simp only [chainCrossProduct_neg_left _ _ ℝ (Int.negSucc_lt_zero p₂),
          LinearMap.zero_apply, core_inner_zero_right]
      | ofNat p₂ =>
        cases j₂ with
        | negSucc q₂ =>
          simp only [chainCrossProduct_neg_right _ _ ℝ _ (Int.negSucc_lt_zero q₂),
            LinearMap.zero_apply, core_inner_zero_right]
        | ofNat q₂ =>
          have hpq : p₁ + q₁ = p₂ + q₂ := by
            simp only [Int.ofNat_eq_natCast] at h; omega
          have hp : p₁ ≠ p₂ := fun heq ↦ hi (congrArg Int.ofNat heq)
          let u₁' : PX.invariantSubmodule ℝ p₁ := u₁
          let u₂' : PY.invariantSubmodule ℝ q₁ := u₂
          let φ₁' : PX.invariantSubmodule ℝ p₂ := φ₁
          let φ₂' : PY.invariantSubmodule ℝ q₂ := φ₂
          have hcast : (PX.boxProd PY).chainCast ℝ h
              (chainCrossProduct PX PY ℝ (p₁ : ℤ) (q₁ : ℤ) u₁' u₂') =
              (PX.boxProd PY).invariantCast ℝ hpq
                (invariantCrossProduct PX PY ℝ p₁ q₁ u₁' u₂') := by
            rw [chainCrossProduct_ofNat]
            exact (PX.boxProd PY).chainCast_ofNat ℝ hpq
              (invariantCrossProduct PX PY ℝ p₁ q₁ u₁' u₂')
          change ((PX.boxProd PY).normInnerStructure ((p₂ + q₂ : ℕ) : ℤ)).inner
            ((PX.boxProd PY).chainCast ℝ h
              (chainCrossProduct PX PY ℝ (p₁ : ℤ) (q₁ : ℤ) u₁' u₂'))
            (chainCrossProduct PX PY ℝ (p₂ : ℤ) (q₂ : ℤ) φ₁' φ₂') = 0
          rw [hcast, chainCrossProduct_ofNat, PathComplex.normInnerStructure_ofNat_inner,
            PathComplex.invariantCast_coe, invariantCrossProduct_coe, invariantCrossProduct_coe]
          exact normRegInnerCore_crossProduct_of_ne hpq hp u₁'.val u₂'.val φ₁'.val φ₂'.val

end CrossProductInnerProduct
end PathHomology
