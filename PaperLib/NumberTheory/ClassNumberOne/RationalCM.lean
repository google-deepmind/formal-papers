module

public import PaperLib.Meta.Megatheorem
public import PaperLib.NumberTheory.ClassNumberOne.SingularModuliValues
public import TauCeti.AlgebraicGeometry.EllipticCurve.Isogeny.Hom.ComplexMultiplication
public import TauCeti.AlgebraicGeometry.EllipticCurve.ShortWeierstrass

import PaperLib.AlgebraicGeometry.EllipticCurve.EisensteinCM
import PaperLib.NumberTheory.ClassGroup.ClassNumberBounds
import PaperLib.NumberTheory.ClassFieldHecke.ComplexCM
import PaperLib.NumberTheory.ClassFieldHecke.ComplexTorus
import PaperLib.NumberTheory.ClassFieldHecke.SingularModuli
import Mathlib.AlgebraicGeometry.EllipticCurve.IsomOfJ
import TauCeti.AlgebraicGeometry.EllipticCurve.Isogeny.Dual.Degree
import TauCeti.AlgebraicGeometry.EllipticCurve.Isogeny.VariableChange
import TauCeti.Analysis.SpecialFunctions.Elliptic.LatticeClassification

/-!
# Rational CM Elliptic Curves and Classification of Rational CM $j$-Invariants

This module establishes the bidirectional algebraic-analytic bridge for geometric complex
multiplication of elliptic curves over $\mathbb{Q}$ under standard Lean axioms, and derives from
the Baker–Heegner–Stark completeness pillar the complete classification of rational CM
$j$-invariants:

1. **Algebraic-analytic CM bridge and sharpness witnesses**:
   - geometric isogeny and $j$-invariant invariance of `WeierstrassCurve.HasGeometricCM` over any
     field;
   - unconditional necessity over $\mathbb{Q}$
     (`exists_primitiveReducedForms_eq_one_of_hasGeometricCM` and `den_j_eq_one_of_hasGeometricCM`):
     every elliptic curve $E / \mathbb{Q}$ with geometric CM has $j(E) = j(\tau_{-\Delta}) \in
     \mathbb{Z}$ for some quadratic discriminant $-\Delta$ of Picard number one;
   - unconditional sufficiency (`hasGeometricCM_of_j_mem_rationalCMJInvariants`): every elliptic
     curve $E / \mathbb{Q}$ with $j(E) \in \mathrm{rationalCMJInvariants}$ has geometric CM, via
     CM number-field descent for the $9$ fundamental discriminants and explicit rational $2$- and
     $3$-isogenies for the $4$ non-fundamental discriminants $\{12, 16, 27, 28\}$;
   - concrete witnesses ($y^2 = x^3 + x$), a rational non-CM witness ($y^2 = x^3 - x + 1$,
     $j = -6912 / 23$), and a quadratic number-field sharpness witness at $\Delta = 15$
     ($h(-15) = 2$) exhibiting a CM curve whose $j$-invariant is irrational.
2. **Complete classification of rational CM $j$-invariants
**: `@[megatheorem_corollary]` equivalence
   `E.HasGeometricCM ↔ E.j ∈ WeierstrassCurve.rationalCMJInvariants` for every elliptic curve
   $E / \mathbb{Q}$ (depending on
   `PaperLib.NumberTheory.ClassGroup.effective_imagQuad_classNumber_bounds.1`),
   together with exact set identification and cardinality $13$.

## Main declarations

- `WeierstrassCurve.HasGeometricCM.of_geometric_isogeny`,
  `WeierstrassCurve.HasGeometricCM.of_isogeny`,
  `WeierstrassCurve.hasGeometricCM_iff_of_j_eq`,
  `WeierstrassCurve.exists_primitiveReducedForms_eq_one_of_hasGeometricCM`,
  `WeierstrassCurve.den_j_eq_one_of_hasGeometricCM`,
  `WeierstrassCurve.hasGeometricCM_of_j_mem_rationalCMJInvariants`,
  `WeierstrassCurve.hasGeometricCM_shortCurve_one_zero_rat`,
  `WeierstrassCurve.not_hasGeometricCM_shortCurve_neg_one_one_rat`,
  `WeierstrassCurve.exists_numberField_hasGeometricCM_j_notMem_rat`.
- `WeierstrassCurve.hasGeometricCM_rat_iff`,
  `WeierstrassCurve.setOf_hasGeometricCM_j_rat`,
  `WeierstrassCurve.ncard_setOf_hasGeometricCM_j_rat`.

## References

* Adrian Barquero-Sanchez, Jimmy Calvo-Monge, *The density and distribution of CM elliptic
  curves over $\mathbb{Q}$*, arXiv:2411.13526 (2024) (source licensed under CC BY 4.0).
-/

public section

open Complex Finset Polynomial
open UpperHalfPlane hiding I

namespace WeierstrassCurve

open TauCeti TauCeti.Isogeny

/-! ### 1. Algebraic-Analytic CM Bridge over $\mathbb{Q}$ and Sharpness Witnesses -/

section IsogenyAndJInvariance

variable {K : Type*} [Field K] {E₁ E₂ : WeierstrassCurve K} [E₁.IsElliptic] [E₂.IsElliptic]

private lemma notMem_range_intCast_conj_isogeny {F : Type*} [Field F]
    {W₁ W₂ : WeierstrassCurve.Affine F} [W₁.IsElliptic] [W₂.IsElliptic]
    (ψ : Isogeny W₁ W₂) {f : Hom W₁ W₁} (hf : f ∉ Set.range ((↑) : ℤ → Hom W₁ W₁)) :
    (Hom.ofIsogeny ψ).comp (f.comp (Hom.ofIsogeny ψ).dual) ∉ Set.range ((↑) : ℤ → Hom W₂ W₂) := by
  set g : Hom W₂ W₂ := (Hom.ofIsogeny ψ).comp (f.comp (Hom.ofIsogeny ψ).dual)
  rintro ⟨m, hm⟩
  have hcomp : (Hom.ofIsogeny ψ).dual.comp (g.comp (Hom.ofIsogeny ψ)) =
      ((ψ.degree ^ 2 : ℕ) : ℤ) • f := by
    dsimp only [g]
    rw [Hom.comp_assoc (Hom.ofIsogeny ψ), Hom.comp_assoc f, Hom.dual_ofIsogeny,
      Isogeny.ofIsogeny_dual_comp_ofIsogeny, Hom.comp_nsmul, Hom.comp_id, Hom.comp_nsmul,
      Hom.comp_nsmul, ← Hom.comp_assoc, Isogeny.ofIsogeny_dual_comp_ofIsogeny, Hom.nsmul_comp,
      Hom.id_comp, ← mul_smul, ← pow_two, natCast_zsmul]
  have hrhs : (Hom.ofIsogeny ψ).dual.comp (((m : Hom W₂ W₂)).comp (Hom.ofIsogeny ψ)) ∈
      Set.range (Int.castRingHom (Hom W₁ W₁)) := by
    refine ⟨m * ψ.degree, ?_⟩
    change ((m * ψ.degree : ℤ) : Hom W₁ W₁) = _
    rw [← zsmul_one, ← zsmul_one, Hom.one_def, Hom.one_def,
      Hom.zsmul_comp, Hom.id_comp, Hom.comp_zsmul, Hom.dual_ofIsogeny,
      Isogeny.ofIsogeny_dual_comp_ofIsogeny, ← natCast_zsmul, smul_smul]
  rw [hm, hcomp] at hrhs
  have hdeg0 : ((ψ.degree ^ 2 : ℕ) : ℤ) ≠ 0 :=
    Nat.cast_ne_zero.mpr (pow_ne_zero 2 ψ.degree_ne_zero)
  obtain ⟨k, hk⟩ := Hom.mem_range_of_zsmul_mem_range
    (ι := Int.castRingHom (Hom W₁ W₁)) Int.cast_injective hdeg0 hrhs
  exact hf ⟨k, hk⟩

/-- **Geometric-isogeny invariance of `HasGeometricCM`**: an isogeny over `SeparableClosure K`
transports geometric complex multiplication from `E₁` to `E₂` via `f ↦ ψ ∘ f ∘ ψ̂`. -/
theorem HasGeometricCM.of_geometric_isogeny
    (ψ : Isogeny (E₁.baseChange (SeparableClosure K)).toAffine
      (E₂.baseChange (SeparableClosure K)).toAffine)
    (h₁ : E₁.HasGeometricCM) : E₂.HasGeometricCM := by
  rw [hasGeometricCM_iff] at h₁ ⊢
  obtain ⟨f, hf⟩ := h₁
  exact ⟨_, notMem_range_intCast_conj_isogeny ψ hf⟩

/-- **Isogeny invariance of `HasGeometricCM`**: an isogeny `E₁ → E₂` over `K` transports geometric
complex multiplication from `E₁` to `E₂`. -/
theorem HasGeometricCM.of_isogeny (ψ : Isogeny E₁.toAffine E₂.toAffine)
    (h₁ : E₁.HasGeometricCM) : E₂.HasGeometricCM :=
  h₁.of_geometric_isogeny (ψ.map (algebraMap K (SeparableClosure K)))

/-- **`j`-invariance of `HasGeometricCM`**: over any field `K`, two elliptic curves with the same
`j`-invariant simultaneously satisfy or fail `HasGeometricCM`. -/
theorem hasGeometricCM_iff_of_j_eq (hj : E₁.j = E₂.j) :
    E₁.HasGeometricCM ↔ E₂.HasGeometricCM := by
  set L := SeparableClosure K
  have hjL : (E₁.baseChange L).j = (E₂.baseChange L).j := by
    change (E₁.map (algebraMap K L)).j = (E₂.map (algebraMap K L)).j
    rw [WeierstrassCurve.map_j, WeierstrassCurve.map_j, hj]
  obtain ⟨C, hC⟩ := exists_variableChange_of_j_eq (E₁.baseChange L) (E₂.baseChange L) hjL
  have hC_inv : C⁻¹ • E₂.baseChange L = E₁.baseChange L := by rw [← hC, inv_smul_smul]
  exact ⟨fun h ↦ h.of_geometric_isogeny (variableChangeIsogeny C hC),
    fun h ↦ h.of_geometric_isogeny (variableChangeIsogeny C⁻¹ hC_inv)⟩

end IsogenyAndJInvariance

section ComplexAnalyticBridge

private lemma ringHom_rat_apply {R : Type*} [DivisionRing R] [CharZero R] (f : ℚ →+* R) (r : ℚ) :
    f r = (r : R) := by
  rw [← Rat.num_div_den r, map_div₀, map_intCast, map_natCast, Rat.cast_div, Rat.cast_intCast,
    Rat.cast_natCast]

private lemma exists_singularModulus_of_complex_quadratic_endomorphism
    {W : WeierstrassCurve ℂ} [W.IsElliptic] {φ : Hom W.toAffine W.toAffine} {b c : ℤ}
    (hdisc : b ^ 2 - 4 * c < 0) (hφ : φ ^ 2 - b • φ + c • 1 = 0) :
    ∃ (Δ f : ℕ) (_ : NeZero Δ) (_ : NeZero f) (_ : (-Δ : ℤ) % 4 = 0 ∨ (-Δ : ℤ) % 4 = 1)
      (q : BinaryQuadraticForm.PosDefProperClass Δ),
      b ^ 2 - 4 * c = (f : ℤ) ^ 2 * (-Δ : ℤ) ∧ W.j = BinaryQuadraticForm.singularModulus Δ q := by
  obtain ⟨τ, C, hC⟩ := W.exists_variableChange_smul_weierstrassCurve_periodPair_eq
  have hj_eq : W.j = ModularForm.j τ := by
    have h := variableChange_j τ.periodPair.weierstrassCurve C
    simp only [hC] at h
    exact h.trans (UpperHalfPlane.weierstrassCurve_j_periodPair τ)
  let ι : Isogeny τ.periodPair.weierstrassCurve.toAffine W.toAffine := variableChangeIsogeny C hC
  let ι_inv : Isogeny W.toAffine τ.periodPair.weierstrassCurve.toAffine :=
    variableChangeIsogeny C⁻¹ (by rw [← hC, inv_smul_smul])
  let ψ : Hom τ.periodPair.weierstrassCurve.toAffine τ.periodPair.weierstrassCurve.toAffine :=
    (Hom.ofIsogeny ι_inv).comp (φ.comp (Hom.ofIsogeny ι))
  have hι_left : (Hom.ofIsogeny ι_inv).comp (Hom.ofIsogeny ι) = 1 := by
    rw [Hom.ofIsogeny_comp_ofIsogeny, variableChangeIsogeny_inv_comp, Hom.one_def, Hom.id_def]
  have hι_right : (Hom.ofIsogeny ι).comp (Hom.ofIsogeny ι_inv) = 1 := by
    rw [Hom.ofIsogeny_comp_ofIsogeny, variableChangeIsogeny_comp]
    simp [mul_inv_cancel C, variableChangeIsogeny_one, Hom.one_def, Hom.id_def]
  have hψ_eq : ψ ^ 2 - b • ψ + c • (1 : Hom _ _) = 0 := by
    have hψ_sq : ψ ^ 2 = (Hom.ofIsogeny ι_inv).comp ((φ ^ 2).comp (Hom.ofIsogeny ι)) := by
      simp only [sq, ψ, Hom.mul_def, Hom.comp_assoc]
      rw [← Hom.comp_assoc (Hom.ofIsogeny ι) (Hom.ofIsogeny ι_inv), hι_right, Hom.one_def,
        Hom.id_comp]
    calc ψ ^ 2 - b • ψ + c • 1
        = (Hom.ofIsogeny ι_inv).comp ((φ ^ 2 - b • φ + c • 1).comp (Hom.ofIsogeny ι)) := by
          rw [Hom.add_comp, Hom.sub_comp, Hom.zsmul_comp, Hom.zsmul_comp, Hom.comp_add,
            Hom.comp_sub, Hom.comp_zsmul, Hom.comp_zsmul, hψ_sq]
          congr 2; rw [← hι_left]; congr 1; rw [Hom.one_def, Hom.id_comp]
      _ = 0 := by rw [hφ, Hom.zero_comp, Hom.comp_zero]
  obtain ⟨lam, hlam⟩ := ComplexTorus.exists_mul_weierstrassPoint_eq τ.periodPair ψ
  have hlam_quad : lam ^ 2 - (b : ℂ) * lam + (c : ℂ) = 0 := by
    by_contra hne
    set z := (τ.periodPair.ω₁ / 2) / (lam ^ 2 - (b : ℂ) * lam + (c : ℂ))
    have h0 := congrArg (fun g : Hom _ _ ↦ g.pointMap (τ.periodPair.weierstrassPoint z)) hψ_eq
    rw [Hom.add_pointMap, Hom.sub_pointMap, Hom.pow_pointMap, Hom.zsmul_pointMap,
      Hom.zsmul_pointMap, Hom.one_def, Hom.id_pointMap, Hom.zero_pointMap] at h0
    simp only [Function.iterate_succ, Function.iterate_zero, Function.comp_apply, id_eq, hlam] at h0
    rw [← τ.periodPair.weierstrassPointHom_apply, ← τ.periodPair.weierstrassPointHom_apply,
      ← τ.periodPair.weierstrassPointHom_apply, ← map_zsmul, ← map_zsmul, ← map_sub,
      ← map_add, τ.periodPair.weierstrassPointHom_apply,
      τ.periodPair.weierstrassPoint_eq_zero_iff] at h0
    have hval : lam * (lam * z) - b • (lam * z) + c • z = τ.periodPair.ω₁ / 2 := by
      rw [zsmul_eq_mul, zsmul_eq_mul]
      have : lam * (lam * z) - (b : ℂ) * (lam * z) + (c : ℂ) * z =
          (lam ^ 2 - (b : ℂ) * lam + (c : ℂ)) * z := by ring
      rw [this, mul_div_cancel₀ _ hne]
    exact τ.periodPair.ω₁_div_two_notMem_lattice (hval ▸ h0)
  have hlam_im_ne : lam.im ≠ 0 := by
    intro h0
    have hre := congrArg Complex.re hlam_quad
    simp only [sub_re, add_re, sq, mul_re, h0, mul_zero, sub_zero, intCast_re, intCast_im,
      zero_re] at hre
    have hD_real : (b : ℝ) ^ 2 - 4 * (c : ℝ) < 0 := by exact_mod_cast hdisc
    nlinarith [sq_nonneg (2 * lam.re - (b : ℝ))]
  have hmem1 : lam ∈ τ.periodPair.lattice := by
    rw [← τ.periodPair.weierstrassPoint_eq_zero_iff, ← mul_one lam, ← hlam 1]
    have h1 : (1 : ℂ) ∈ τ.periodPair.lattice := by
      simpa [UpperHalfPlane.periodPair_ω₂] using τ.periodPair.ω₂_mem_lattice
    rw [τ.periodPair.weierstrassPoint_of_mem h1, Hom.pointMap_zero]
  have hmemτ : lam * (τ : ℂ) ∈ τ.periodPair.lattice := by
    rw [← τ.periodPair.weierstrassPoint_eq_zero_iff, ← hlam (τ : ℂ)]
    have h1 : (τ : ℂ) ∈ τ.periodPair.lattice := by
      simpa [UpperHalfPlane.periodPair_ω₁] using τ.periodPair.ω₁_mem_lattice
    rw [τ.periodPair.weierstrassPoint_of_mem h1, Hom.pointMap_zero]
  obtain ⟨p, q, hpq⟩ := PeriodPair.mem_lattice.mp hmem1
  obtain ⟨r, s, hrs⟩ := PeriodPair.mem_lattice.mp hmemτ
  have hlam_pq : lam = (p : ℂ) * (τ : ℂ) + (q : ℂ) := by
    simpa [UpperHalfPlane.periodPair_ω₁, UpperHalfPlane.periodPair_ω₂] using hpq.symm
  have hlam_rs : lam * (τ : ℂ) = (r : ℂ) * (τ : ℂ) + (s : ℂ) := by
    simpa [UpperHalfPlane.periodPair_ω₁, UpperHalfPlane.periodPair_ω₂] using hrs.symm
  have hp_ne : p ≠ 0 := fun hp0 ↦ hlam_im_ne (by
    have him := congrArg Complex.im hlam_pq; simpa [hp0] using him)
  have hτ_quad : (p : ℂ) * (τ : ℂ) ^ 2 + ((q - r : ℤ) : ℂ) * (τ : ℂ) + ((-s : ℤ) : ℂ) = 0 := by
    simp only [Int.cast_sub, Int.cast_neg]
    linear_combination -(τ : ℂ) * hlam_pq + hlam_rs
  have hlin : ((p * (q + r - b) : ℤ) : ℂ) * (τ : ℂ) +
      ((q ^ 2 - b * q + c + p * s : ℤ) : ℂ) = 0 := by
    have hsub := hlam_quad
    rw [hlam_pq] at hsub
    have hτ' : (p : ℂ) * (τ : ℂ) ^ 2 + ((q : ℂ) - (r : ℂ)) * (τ : ℂ) - (s : ℂ) = 0 := by
      simpa [Int.cast_sub, Int.cast_neg, sub_eq_add_neg] using hτ_quad
    simp only [Int.cast_add, Int.cast_sub, Int.cast_mul, Int.cast_pow]
    linear_combination hsub - (p : ℂ) * hτ'
  have hqr : r = b - q := by
    have him := congrArg Complex.im hlin
    simp only [add_im, mul_im, intCast_re, intCast_im, zero_mul, add_zero, zero_im] at him
    have h0 : ((p * (q + r - b) : ℤ) : ℝ) = 0 :=
      (mul_eq_zero.mp him).resolve_right τ.im_pos.ne'
    have hZ : p * (q + r - b) = 0 := by exact_mod_cast h0
    have := (mul_eq_zero.mp hZ).resolve_left hp_ne
    omega
  have hps : p * s = -(q ^ 2 - b * q + c) := by
    have hp0 : p * (q + r - b) = 0 := by rw [hqr]; ring
    have hre := congrArg Complex.re hlin
    rw [hp0, Int.cast_zero, zero_mul, zero_add] at hre
    have hZ : q ^ 2 - b * q + c + p * s = 0 := by exact_mod_cast hre
    omega
  let F₀ : BinaryQuadraticForm ℤ := if 0 < p then ⟨p, q - r, -s⟩ else ⟨-p, -(q - r), s⟩
  have hF₀_a : 0 < F₀.a := by
    dsimp only [F₀]
    split_ifs with hp
    · exact hp
    · dsimp only; omega
  have hF₀_ne : F₀ ≠ 0 := fun h0 ↦ by
    have := congrArg BinaryQuadraticForm.a h0; simp only [BinaryQuadraticForm.zero_a] at this; omega
  have hF₀_disc : F₀.discrim = b ^ 2 - 4 * c := by
    subst hqr
    dsimp only [F₀]
    split_ifs <;> simp only [BinaryQuadraticForm.discrim_def, discrim] <;>
      linear_combination 4 * hps
  have hF₀_root : (F₀.a : ℂ) * (τ : ℂ) ^ 2 + (F₀.b : ℂ) * (τ : ℂ) + (F₀.c : ℂ) = 0 := by
    dsimp only [F₀]
    split_ifs
    · exact hτ_quad
    · simp only [Int.cast_neg, Int.cast_sub] at hτ_quad ⊢
      linear_combination -hτ_quad
  set f := F₀.content
  have hf_pos : 0 < f := (F₀.content_pos_iff).mpr hF₀_ne
  let Q := F₀.primPart
  have hQ_prim : Q.IsPrimitive := F₀.isPrimitive_primPart hF₀_ne
  have hsmul : f • Q = F₀ := F₀.content_smul_primPart
  have hQ_a : 0 < Q.a := by
    have ha := congrArg BinaryQuadraticForm.a hsmul
    simp only [BinaryQuadraticForm.smul_a', nsmul_eq_mul] at ha
    nlinarith
  have hdisc_eq : b ^ 2 - 4 * c = (f : ℤ) ^ 2 * Q.discrim := by
    rw [← hF₀_disc, F₀.discrim_eq_content_sq_mul]
  have hQ_disc_neg : Q.discrim < 0 := by
    nlinarith [pow_pos (Nat.cast_pos.mpr hf_pos : (0 : ℤ) < f) 2]
  set Δ : ℕ := (-Q.discrim).toNat
  have : NeZero Δ := ⟨(by omega : 0 < Δ).ne'⟩
  have : NeZero f := ⟨hf_pos.ne'⟩
  have hQ_disc : Q.discrim = -(Δ : ℤ) := by omega
  have hΔ_mod : (-Δ : ℤ) % 4 = 0 ∨ (-Δ : ℤ) % 4 = 1 := by
    rw [← hQ_disc, BinaryQuadraticForm.discrim_def, discrim, mul_assoc]
    have hsq := Int.sq_emod_four Q.b
    generalize Q.b ^ 2 = b2 at hsq ⊢
    generalize Q.a * Q.c = ac
    omega
  have hQ_mem : Q ∈ BinaryQuadraticForm.posDef Δ ⊓ BinaryQuadraticForm.primitiveForms (-Δ) :=
    (BinaryQuadraticForm.mem_posDef_inf_primitiveForms Δ).mpr ⟨hQ_disc, hQ_a, hQ_prim⟩
  have hQ_root : (Q.a : ℂ) * (τ : ℂ) ^ 2 + (Q.b : ℂ) * (τ : ℂ) + (Q.c : ℂ) = 0 := by
    apply mul_left_cancel₀ (Nat.cast_ne_zero.mpr hf_pos.ne' : (f : ℂ) ≠ 0)
    have ha : (f : ℂ) * Q.a = F₀.a := by exact_mod_cast congrArg BinaryQuadraticForm.a hsmul
    have hb : (f : ℂ) * Q.b = F₀.b := by exact_mod_cast congrArg BinaryQuadraticForm.b hsmul
    have hc : (f : ℂ) * Q.c = F₀.c := by exact_mod_cast congrArg BinaryQuadraticForm.c hsmul
    rw [mul_zero]
    linear_combination (τ : ℂ) ^ 2 * ha + (τ : ℂ) * hb + hc + hF₀_root
  let Q_sub : ↥(BinaryQuadraticForm.posDef Δ ⊓ BinaryQuadraticForm.primitiveForms (-Δ)) :=
    ⟨Q, hQ_mem⟩
  have hτ_eq : τ = BinaryQuadraticForm.root
      ⟨Q, inf_le_left (b := BinaryQuadraticForm.primitiveForms (-Δ)) hQ_mem⟩ :=
    (BinaryQuadraticForm.eq_root_iff _ τ).mpr hQ_root
  refine ⟨Δ, f, inferInstance, inferInstance, hΔ_mod, Quotient.mk _ Q_sub, ?_, ?_⟩
  · rwa [← hQ_disc]
  · rw [hj_eq, hτ_eq, BinaryQuadraticForm.singularModulus_mk]

/-- **Necessity of Picard number one for CM elliptic curves over $\mathbb{Q}$**: if $E / \mathbb{Q}$
has geometric complex multiplication, then there exists a positive integer $\Delta$ with
$(-\Delta) \equiv 0 \text{ or } 1 \pmod{4}$ such that `#(primitiveReducedForms Δ) = 1`,
`(E.j : ℂ) = ModularForm.j (principalRoot Δ hΔ)`, and `E.j.den = 1`. -/
theorem exists_primitiveReducedForms_eq_one_of_hasGeometricCM (E : WeierstrassCurve ℚ)
    [E.IsElliptic] (hCM : E.HasGeometricCM) :
    ∃ (Δ : ℕ) (_ : NeZero Δ) (hΔ : (-Δ : ℤ) % 4 = 0 ∨ (-Δ : ℤ) % 4 = 1),
      #(TauCeti.primitiveReducedForms Δ) = 1 ∧
      (E.j : ℂ) = TauCeti.ModularForm.j (TauCeti.BinaryQuadraticForm.principalRoot Δ hΔ) ∧
      E.j.den = 1 := by
  rw [hasGeometricCM_iff] at hCM
  obtain ⟨f, hf⟩ := hCM
  set t : ℤ := QuadraticMap.polar (fun g : E.GeometricEnd ↦ (g.degree : ℤ)) f 1
  set u : E.GeometricEnd := 2 • f - t • 1
  have hu_ne : u ≠ 0 := fun hu0 ↦ by
    have h2f : (2 : ℤ) • f ∈ Set.range (Int.castRingHom E.GeometricEnd) := by
      refine ⟨t, ?_⟩
      change (t : E.GeometricEnd) = (2 : ℤ) • f
      rw [← zsmul_one, two_zsmul, ← two_nsmul]
      exact (sub_eq_zero.mp hu0).symm
    obtain ⟨m, hm⟩ := Hom.mem_range_of_zsmul_mem_range (ι := Int.castRingHom E.GeometricEnd)
      Int.cast_injective two_ne_zero h2f
    exact hf ⟨m, hm⟩
  have hd_pos : 0 < u.degree := Nat.pos_of_ne_zero ((Hom.degree_eq_zero_iff u).not.mpr hu_ne)
  have hu_dual : u.dual = -u := Hom.dual_two_nsmul_sub_polar_smul_one f
  have hu_sq : u ^ 2 - (0 : ℤ) • u + (u.degree : ℤ) • 1 = 0 := by
    rw [sq, zero_smul, sub_zero, Hom.mul_self_eq_neg_degree_of_dual_eq_neg hu_dual, neg_add_cancel]
  let ι : SeparableClosure ℚ →+* ℂ :=
    (IsAlgClosed.lift (R := ℚ) (S := SeparableClosure ℚ) (M := ℂ)).toRingHom
  let EC : WeierstrassCurve ℂ := (E.baseChange (SeparableClosure ℚ)).map ι
  have : EC.IsElliptic := inferInstanceAs ((E.baseChange (SeparableClosure ℚ)).map ι).IsElliptic
  let uC : Hom EC.toAffine EC.toAffine := Hom.mapRingHom ι u
  have huC_sq : uC ^ 2 - (0 : ℤ) • uC + (u.degree : ℤ) • 1 = 0 := by
    simpa only [map_add, map_sub, map_pow, map_zsmul, map_one, map_zero] using
      congrArg (Hom.mapRingHom ι) hu_sq
  obtain ⟨Δ, _, _, _, hΔ, q, -, hj_sm⟩ :=
    exists_singularModulus_of_complex_quadratic_endomorphism (by omega) huC_sq
  have hEC_j : EC.j = (E.j : ℂ) := by
    change ((E.map (algebraMap ℚ (SeparableClosure ℚ))).map ι).j = (E.j : ℂ)
    rw [WeierstrassCurve.map_j, WeierstrassCurve.map_j, ← RingHom.comp_apply, ringHom_rat_apply]
  rw [hEC_j] at hj_sm
  have hcor := BinaryQuadraticForm.complexMultiplication_ringClassField_corollaries.1 Δ hΔ
  obtain ⟨P, hP_map, -⟩ := hcor.1
  have hint_C : IsIntegral ℤ (algebraMap ℚ ℂ E.j) := by
    rw [ringHom_rat_apply, hj_sm]; exact hcor.2.1 q
  have hint_Q : IsIntegral ℤ E.j := isIntegral_algebraMap_iff.mp hint_C
  obtain ⟨m, hm⟩ := IsIntegrallyClosed.isIntegral_iff.mp hint_Q
  have hden : E.j.den = 1 := by rw [← hm, eq_intCast, Rat.den_intCast]
  have hmin : minpoly ℚ (BinaryQuadraticForm.singularModulus Δ q) = P.map (Int.castRingHom ℚ) :=
    hcor.2.2.2.2.2.2.2.1 q hP_map
  have hP_deg : P.natDegree = #(TauCeti.primitiveReducedForms Δ) := by
    rw [← BinaryQuadraticForm.natDegree_hilbertClassPolynomial Δ, ← hP_map,
      Polynomial.natDegree_map_eq_of_injective Int.cast_injective]
  have hmin_Q : minpoly ℚ (E.j : ℂ) = X - C E.j := by
    rw [← ringHom_rat_apply (algebraMap ℚ ℂ) E.j]; exact minpoly.eq_X_sub_C _ E.j
  have hcard1 : #(TauCeti.primitiveReducedForms Δ) = 1 := by
    have hdeg := congrArg Polynomial.natDegree hmin
    rw [← hj_sm, hmin_Q, Polynomial.natDegree_X_sub_C,
      Polynomial.natDegree_map_eq_of_injective Int.cast_injective, hP_deg] at hdeg
    exact hdeg.symm
  have hsing := (TauCeti.card_primitiveReducedForms_eq_one_iff_eq_singleton_principalForm hΔ).mp
    hcard1
  obtain ⟨⟨f_red, hf_red⟩, rfl⟩ :=
    (BinaryQuadraticForm.posDefProperClass_mk_primitiveReducedForms_bijective (D := Δ)).2 q
  have hf_eq : f_red = BinaryQuadraticForm.principalForm (-Δ) :=
    Finset.mem_singleton.mp (hsing ▸ hf_red)
  have hj_prin : (E.j : ℂ) =
      TauCeti.ModularForm.j (TauCeti.BinaryQuadraticForm.principalRoot Δ hΔ) := by
    rw [hj_sm, BinaryQuadraticForm.singularModulus_mk, BinaryQuadraticForm.principalRoot_def]
    congr 2; exact Subtype.ext hf_eq
  exact ⟨Δ, inferInstance, hΔ, hcard1, hj_prin, hden⟩

/-- **Integrality of rational CM $j$-invariants**: every elliptic curve over $\mathbb{Q}$ with
geometric complex multiplication has an integral $j$-invariant (`E.j.den = 1`). -/
theorem den_j_eq_one_of_hasGeometricCM (E : WeierstrassCurve ℚ) [E.IsElliptic]
    (hCM : E.HasGeometricCM) : E.j.den = 1 := by
  obtain ⟨_, _, _, -, -, hden⟩ := E.exists_primitiveReducedForms_eq_one_of_hasGeometricCM hCM
  exact hden

private lemma exists_numberField_cm_of_isFundamentalDiscr {Δ : ℕ} [NeZero Δ]
    (hfund : Int.IsFundamentalDiscr (-(Δ : ℤ))) :
    ∃ (L : Type) (_ : Field L) (_ : NumberField L)
      (W : WeierstrassCurve L) (_ : W.IsElliptic)
      (φ : Hom W.toAffine W.toAffine)
      (emb : L →ₐ[ℚ] SeparableClosure ℚ)
      (ι₀ : SeparableClosure ℚ →+* ℂ)
      (q : BinaryQuadraticForm.PosDefProperClass Δ),
      φ ∉ Set.range ((↑) : ℤ → Hom W.toAffine W.toAffine) ∧
      ι₀ (emb W.j) = BinaryQuadraticForm.singularModulus Δ q := by
  have hΔ : (-Δ : ℤ) % 4 = 0 ∨ (-Δ : ℤ) % 4 = 1 := hfund.emod_four_eq_zero_or_one
  let P₀ := BinaryQuadraticForm.principalForm (-Δ)
  have hP₀_disc : P₀.b ^ 2 - 4 * P₀.c = -(Δ : ℤ) := by
    have hd := BinaryQuadraticForm.discrim_principalForm hΔ
    rw [BinaryQuadraticForm.discrim_def, discrim, BinaryQuadraticForm.principalForm_a,
      mul_one] at hd
    exact hd
  have hdisc_neg : P₀.b ^ 2 - 4 * P₀.c < 0 := by have := NeZero.pos Δ; omega
  obtain ⟨L, hFieldL, hNFL, W, hEllW, φ, hφ⟩ :=
    ComplexCM.exists_numberField_ellipticCurve_with_quadratic_endomorphism hdisc_neg
  have hφ_not_int : φ ∉ Set.range ((↑) : ℤ → Hom W.toAffine W.toAffine) := by
    rintro ⟨m, rfl⟩
    have hm : ((m ^ 2 - P₀.b * m + P₀.c : ℤ) : Hom W.toAffine W.toAffine) = 0 := by
      push_cast; simpa only [zsmul_eq_mul, mul_one] using hφ
    have hmZ : m ^ 2 - P₀.b * m + P₀.c = 0 := Int.cast_eq_zero.mp hm
    nlinarith [sq_nonneg (2 * m - P₀.b)]
  let emb : L →ₐ[ℚ] SeparableClosure ℚ := IsSepClosed.lift
  let ι₀ : SeparableClosure ℚ →+* ℂ :=
    (IsAlgClosed.lift (R := ℚ) (S := SeparableClosure ℚ) (M := ℂ)).toRingHom
  let embC₀ : L →+* ℂ := ι₀.comp emb.toRingHom
  let WC₀ : WeierstrassCurve ℂ := W.map embC₀
  have : WC₀.IsElliptic := inferInstanceAs (W.map embC₀).IsElliptic
  have hφC₀ : (Hom.mapRingHom embC₀ φ) ^ 2 - P₀.b • (Hom.mapRingHom embC₀ φ) + P₀.c • 1 = 0 := by
    simpa only [map_add, map_sub, map_pow, map_zsmul, map_one, map_zero] using
      congrArg (Hom.mapRingHom embC₀) hφ
  obtain ⟨Δ₁, f, _, _, hΔ₁, q₁, hfac, hj_eq⟩ :=
    exists_singularModulus_of_complex_quadratic_endomorphism hdisc_neg hφC₀
  rw [hP₀_disc] at hfac
  have hf_pos : 0 < f := NeZero.pos f
  have hΔ₁_pos : 0 < Δ₁ := NeZero.pos Δ₁
  have hcp : f * (-(Δ₁ : ℤ)).conductorPart = 1 := by
    have h1 := hfund.conductorPart_eq_one
    rwa [hfac, Int.conductorPart_sq_mul hΔ₁ (by omega) hf_pos] at h1
  have hf1 : f = 1 := Nat.eq_one_of_mul_eq_one_right hcp
  have hΔ_eq : Δ₁ = Δ := by rw [hf1, Nat.cast_one, one_pow, one_mul] at hfac; omega
  subst hΔ_eq
  refine ⟨L, hFieldL, hNFL, W, hEllW, φ, emb, ι₀, q₁, hφ_not_int, ?_⟩
  have hWC_j : WC₀.j = ι₀ (emb W.j) := by
    change (W.map embC₀).j = ι₀ (emb W.j); rw [WeierstrassCurve.map_j]; rfl
  exact hWC_j.symm.trans hj_eq

private lemma hasGeometricCM_of_j_eq_of_mem_heegnerDiscriminants
    {E : WeierstrassCurve ℚ} [E.IsElliptic] {Δ : ℕ}
    (hmem : Δ ∈ TauCeti.heegnerDiscriminants)
    (hj : E.j = (heegnerOrderJValue Δ : ℚ)) : E.HasGeometricCM := by
  have hpos : 0 < Δ := by have := TauCeti.mem_heegnerDiscriminants.mp hmem; omega
  have : NeZero Δ := ⟨hpos.ne'⟩
  have hfund : Int.IsFundamentalDiscr (-(Δ : ℤ)) :=
    TauCeti.isFundamentalDiscr_neg_of_mem_heegnerDiscriminants hmem
  have hord : Δ ∈ TauCeti.heegnerOrderDiscriminants := by
    rw [← TauCeti.heegnerDiscriminants_union_nonFundamentalOrderDiscriminants, Finset.mem_union]
    exact Or.inl hmem
  obtain ⟨L, _, _, W, _, φ, emb, ι₀, q, hφ_not_int, hj_sm⟩ :=
    exists_numberField_cm_of_isFundamentalDiscr hfund
  rw [singularModulus_of_mem_heegnerOrderDiscriminants hord q] at hj_sm
  set Kbar := SeparableClosure ℚ
  let Wbar : WeierstrassCurve Kbar := W.map emb.toRingHom
  have : Wbar.IsElliptic := inferInstanceAs (W.map emb.toRingHom).IsElliptic
  have hWbar_j : Wbar.j = (E.baseChange Kbar).j := by
    have h1 : Wbar.j = (heegnerOrderJValue Δ : Kbar) := by
      apply ι₀.injective
      change ι₀ (W.map emb.toRingHom).j = ι₀ (heegnerOrderJValue Δ : Kbar)
      rw [WeierstrassCurve.map_j]
      change ι₀ (emb W.j) = _
      rw [hj_sm, map_intCast]
    have h2 : (E.baseChange Kbar).j = (heegnerOrderJValue Δ : Kbar) := by
      change (E.map (algebraMap ℚ Kbar)).j = _
      rw [WeierstrassCurve.map_j, hj, map_intCast]
    exact h1.trans h2.symm
  obtain ⟨C, hC⟩ := exists_variableChange_of_j_eq Wbar (E.baseChange Kbar) hWbar_j
  let ψ : Isogeny Wbar.toAffine (E.baseChange Kbar).toAffine := variableChangeIsogeny C hC
  let φbar : Hom Wbar.toAffine Wbar.toAffine := Hom.mapRingHom emb.toRingHom φ
  have hφbar_not_int : φbar ∉ Set.range ((↑) : ℤ → Hom Wbar.toAffine Wbar.toAffine) := by
    rintro ⟨m, hm⟩
    refine hφ_not_int ⟨m, Hom.map_injective emb.toRingHom ?_⟩
    dsimp only; rw [← Hom.mapRingHom_apply, ← Hom.mapRingHom_apply, map_intCast]; exact hm
  rw [hasGeometricCM_iff]
  exact ⟨_, notMem_range_intCast_conj_isogeny ψ hφbar_not_int⟩

private lemma isElliptic_shortCurve_of_ne_zero {A B : ℚ}
    (h : -16 * (4 * A ^ 3 + 27 * B ^ 2) ≠ 0) : (shortCurve A B).IsElliptic := by
  rw [isElliptic_iff, Δ_of_isShortNF, shortCurve_a₄, shortCurve_a₆, isUnit_iff_ne_zero]
  exact h

private lemma j_shortCurve_eq {A B : ℚ} [(shortCurve A B).IsElliptic] :
    (shortCurve A B).j = (-48 * A) ^ 3 / (-16 * (4 * A ^ 3 + 27 * B ^ 2)) := by
  rw [j_eq, c₄_of_isShortNF, Δ_of_isShortNF, shortCurve_a₄, shortCurve_a₆]
  ring

private noncomputable def shortCurveTwoIsogeny {A B x₀ : ℚ}
    (hroot : x₀ ^ 3 + A * x₀ + B = 0) :
    Isogeny (shortCurve A B).toAffine
      (shortCurve (A - 5 * (3 * x₀ ^ 2 + A)) (B - 7 * x₀ * (3 * x₀ ^ 2 + A))).toAffine := by
  set t : ℚ := 3 * x₀ ^ 2 + A
  set W₁ := shortCurve A B
  set W₂ := shortCurve (A - 5 * t) (B - 7 * x₀ * t)
  let F := W₁.toAffine.FunctionField
  let x : F := Affine.genericX W₁.toAffine
  let y : F := Affine.genericY W₁.toAffine
  have hx_ne : x - algebraMap ℚ F x₀ ≠ 0 :=
    sub_ne_zero.mpr (Affine.genericX_ne_algebraMap W₁.toAffine x₀)
  let X₂ : F := x + algebraMap ℚ F t / (x - algebraMap ℚ F x₀)
  let Y₂ : F := y * (1 - algebraMap ℚ F t / (x - algebraMap ℚ F x₀) ^ 2)
  have heq₁ : y ^ 2 = x ^ 3 + algebraMap ℚ F A * x + algebraMap ℚ F B := by
    have h := W₁.toAffine.equation_genericX_genericY
    change ((shortCurve A B).baseChange F).toAffine.Equation x y at h
    rwa [baseChange_shortCurve, shortCurve_equation_iff] at h
  have hB_eq : algebraMap ℚ F B = -(algebraMap ℚ F x₀) ^ 3 -
      algebraMap ℚ F A * algebraMap ℚ F x₀ := by
    have h := congrArg (algebraMap ℚ F) hroot
    simp only [map_add, map_pow, map_mul, map_zero] at h
    linear_combination h
  have heq₂ : (W₂.baseChange F).toAffine.Equation X₂ Y₂ := by
    change ((shortCurve (A - 5 * t) (B - 7 * x₀ * t)).baseChange F).toAffine.Equation X₂ Y₂
    rw [baseChange_shortCurve, shortCurve_equation_iff]
    dsimp only [X₂, Y₂, t]
    rw [mul_pow, heq₁]
    simp only [map_add, map_sub, map_mul, map_pow, map_ofNat]
    rw [hB_eq]
    field_simp [hx_ne]
    ring
  let p : CoordinatePullback W₁.toAffine W₂.toAffine := Affine.CoordinateRing.evalAlgHom heq₂
  refine ⟨p, (CoordinatePullback.mapsInfinity_iff_isIntegralElem_genericX p).mpr ?_⟩
  let Xc : W₂.toAffine.CoordinateRing := AdjoinRoot.of W₂.toAffine.polynomial Polynomial.X
  refine ⟨X ^ 2 - C (Xc + algebraMap ℚ _ x₀) * X +
      C (algebraMap ℚ _ x₀ * Xc + algebraMap ℚ _ t), by monicity!, ?_⟩
  change Polynomial.eval₂ p.toRingHom x _ = 0
  simp only [Polynomial.eval₂_add, Polynomial.eval₂_sub, Polynomial.eval₂_mul,
    Polynomial.eval₂_X_pow, Polynomial.eval₂_X, Polynomial.eval₂_C, AlgHom.toRingHom_eq_coe,
    RingHom.coe_coe, map_add, map_mul, AlgHom.commutes]
  have hpX : p Xc = X₂ := Affine.CoordinateRing.evalAlgHom_of_X heq₂
  rw [hpX]
  dsimp only [X₂]
  field_simp [hx_ne]
  ring

private noncomputable def shortCurveThreeIsogenyNeg432
    (hEll : (shortCurve (0 : ℚ) (-432)).IsElliptic) :
    Isogeny (shortCurve (0 : ℚ) (-432)).toAffine
      (shortCurve (-4320 : ℚ) (-109296)).toAffine := by
  let _ := hEll
  set W₁ := shortCurve (0 : ℚ) (-432)
  set W₂ := shortCurve (-4320 : ℚ) (-109296)
  let F := W₁.toAffine.FunctionField
  let x : F := Affine.genericX W₁.toAffine
  let y : F := Affine.genericY W₁.toAffine
  have hx_ne : x - 12 ≠ 0 := by
    simpa only [map_ofNat] using
      sub_ne_zero.mpr (Affine.genericX_ne_algebraMap W₁.toAffine (12 : ℚ))
  let X₃ : F := x + 864 / (x - 12) + 5184 / (x - 12) ^ 2
  let Y₃ : F := y * (1 - 864 / (x - 12) ^ 2 - 10368 / (x - 12) ^ 3)
  have heq₁ : y ^ 2 = x ^ 3 - 432 := by
    have h := W₁.toAffine.equation_genericX_genericY
    change ((shortCurve (0 : ℚ) (-432)).baseChange F).toAffine.Equation x y at h
    rw [baseChange_shortCurve, shortCurve_equation_iff] at h
    simpa [sub_eq_add_neg] using h
  have heq₂ : (W₂.baseChange F).toAffine.Equation X₃ Y₃ := by
    change ((shortCurve (-4320 : ℚ) (-109296)).baseChange F).toAffine.Equation X₃ Y₃
    rw [baseChange_shortCurve, shortCurve_equation_iff]
    dsimp only [X₃, Y₃]
    rw [mul_pow, heq₁]
    simp only [map_neg, map_ofNat]
    field_simp [hx_ne]
    ring
  let p : CoordinatePullback W₁.toAffine W₂.toAffine := Affine.CoordinateRing.evalAlgHom heq₂
  refine ⟨p, (CoordinatePullback.mapsInfinity_iff_isIntegralElem_genericX p).mpr ?_⟩
  let Xc : W₂.toAffine.CoordinateRing := AdjoinRoot.of W₂.toAffine.polynomial Polynomial.X
  refine ⟨X ^ 3 - C (Xc + algebraMap ℚ _ (24 : ℚ)) * X ^ 2 +
      C (algebraMap ℚ _ (24 : ℚ) * Xc + algebraMap ℚ _ (1008 : ℚ)) * X -
      C (algebraMap ℚ _ (144 : ℚ) * Xc + algebraMap ℚ _ (5184 : ℚ)), by monicity!, ?_⟩
  change Polynomial.eval₂ p.toRingHom x _ = 0
  simp only [Polynomial.eval₂_add, Polynomial.eval₂_sub, Polynomial.eval₂_mul,
    Polynomial.eval₂_X_pow, Polynomial.eval₂_X, Polynomial.eval₂_C, Polynomial.eval₂_ofNat,
    AlgHom.toRingHom_eq_coe, RingHom.coe_coe, map_add, map_mul, map_ofNat]
  have hpX : p Xc = X₃ := Affine.CoordinateRing.evalAlgHom_of_X heq₂
  rw [hpX]
  dsimp only [X₃]
  field_simp [hx_ne]
  ring

private lemma hasGeometricCM_of_two_isogeny {E : WeierstrassCurve ℚ} [E.IsElliptic]
    {A B x₀ A' B' : ℚ} (hΔ₀ : -16 * (4 * A ^ 3 + 27 * B ^ 2) ≠ 0)
    (hΔ₁ : -16 * (4 * A' ^ 3 + 27 * B' ^ 2) ≠ 0)
    (hCM₀ : ∀ [h : (shortCurve A B).IsElliptic], @HasGeometricCM ℚ _ (shortCurve A B) h)
    (hroot : x₀ ^ 3 + A * x₀ + B = 0)
    (hA' : A - 5 * (3 * x₀ ^ 2 + A) = A') (hB' : B - 7 * x₀ * (3 * x₀ ^ 2 + A) = B')
    (hj : (-48 * A') ^ 3 / (-16 * (4 * A' ^ 3 + 27 * B' ^ 2)) = E.j) : E.HasGeometricCM := by
  let _ : (shortCurve A B).IsElliptic := isElliptic_shortCurve_of_ne_zero hΔ₀
  let _ : (shortCurve A' B').IsElliptic := isElliptic_shortCurve_of_ne_zero hΔ₁
  let ψ₀ := shortCurveTwoIsogeny hroot
  have htarget : shortCurve (A - 5 * (3 * x₀ ^ 2 + A)) (B - 7 * x₀ * (3 * x₀ ^ 2 + A)) =
      shortCurve A' B' := by rw [hA', hB']
  refine (hasGeometricCM_iff_of_j_eq ?_).mp ((hCM₀).of_isogeny (htarget ▸ ψ₀))
  rw [j_shortCurve_eq, hj]

/-- **Unconditional sufficiency of `rationalCMJInvariants`**: every elliptic curve over $\mathbb{Q}$
whose $j$-invariant belongs to `WeierstrassCurve.rationalCMJInvariants` has geometric complex
multiplication. -/
theorem hasGeometricCM_of_j_mem_rationalCMJInvariants (E : WeierstrassCurve ℚ) [E.IsElliptic]
    (hj : E.j ∈ rationalCMJInvariants) : E.HasGeometricCM := by
  rw [← image_heegnerOrderJValue, Finset.mem_image] at hj
  obtain ⟨Δ, hΔ_ord, hj_eq⟩ := hj
  rw [← TauCeti.heegnerDiscriminants_union_nonFundamentalOrderDiscriminants,
    Finset.mem_union] at hΔ_ord
  rcases hΔ_ord with hfund | hnon
  · exact hasGeometricCM_of_j_eq_of_mem_heegnerDiscriminants hfund hj_eq.symm
  · rw [TauCeti.mem_nonFundamentalOrderDiscriminants] at hnon
    rcases hnon with rfl | rfl | rfl | rfl
    · exact hasGeometricCM_of_two_isogeny (A := 0) (B := 1) (x₀ := -1) (A' := -15) (B' := 22)
        (by norm_num) (by norm_num)
        (fun [_] ↦ hasGeometricCM_of_a₄_eq_zero (shortCurve (0 : ℚ) 1).toAffine (shortCurve_a₄ _ _))
        (by norm_num) (by norm_num) (by norm_num)
        (by rw [← hj_eq]; norm_num [heegnerOrderJValue_def])
    · exact hasGeometricCM_of_two_isogeny (A := -1) (B := 0) (x₀ := 1) (A' := -11) (B' := -14)
        (by norm_num) (by norm_num)
        (fun [_] ↦ hasGeometricCM_of_a₆_eq_zero (shortCurve (-1 : ℚ) 0).toAffine
          (shortCurve_a₆ _ _))
        (by norm_num) (by norm_num) (by norm_num)
        (by rw [← hj_eq]; norm_num [heegnerOrderJValue_def])
    · let hE₀ : (shortCurve (0 : ℚ) (-432)).IsElliptic :=
        isElliptic_shortCurve_of_ne_zero (by norm_num)
      let _ := hE₀
      let _ : (shortCurve (-4320 : ℚ) (-109296)).IsElliptic :=
        isElliptic_shortCurve_of_ne_zero (by norm_num)
      have hCM₀ : (shortCurve (0 : ℚ) (-432)).HasGeometricCM :=
        hasGeometricCM_of_a₄_eq_zero (shortCurve (0 : ℚ) (-432)).toAffine (shortCurve_a₄ _ _)
      refine (hasGeometricCM_iff_of_j_eq ?_).mp
        (hCM₀.of_isogeny (shortCurveThreeIsogenyNeg432 hE₀))
      rw [j_shortCurve_eq, ← hj_eq]; norm_num [heegnerOrderJValue_def]
    · exact hasGeometricCM_of_two_isogeny (A := -35) (B := -98) (x₀ := 7) (A' := -595)
        (B' := -5586) (by norm_num) (by norm_num)
        (fun [_] ↦ hasGeometricCM_of_j_eq_of_mem_heegnerDiscriminants (Δ := 7) (by simp)
          (by rw [j_shortCurve_eq]; norm_num [heegnerOrderJValue_def]))
        (by norm_num) (by norm_num) (by norm_num)
        (by rw [← hj_eq]; norm_num [heegnerOrderJValue_def])

/-- **Base-case witness over $\mathbb{Q}$ at $j = 1728$**: the Gaussian curve $y^2 = x^3 + x$ over
$\mathbb{Q}$ is elliptic, has $j$-invariant $1728 \in \mathrm{rationalCMJInvariants}$, and
satisfies `HasGeometricCM`. -/
theorem hasGeometricCM_shortCurve_one_zero_rat :
    ∃ hE : (shortCurve (1 : ℚ) 0).IsElliptic,
      @j ℚ _ (shortCurve (1 : ℚ) 0) hE = 1728 ∧
      @HasGeometricCM ℚ _ (shortCurve (1 : ℚ) 0) hE := by
  let hE : (shortCurve (1 : ℚ) 0).IsElliptic := isElliptic_shortCurve_of_ne_zero (by norm_num)
  refine ⟨hE, ?_, hasGeometricCM_of_a₆_eq_zero (shortCurve (1 : ℚ) 0).toAffine
    (shortCurve_a₆ _ _)⟩
  rw [@j_shortCurve_eq 1 0 hE]; norm_num

/-- **Non-CM witness over $\mathbb{Q}$**: the curve $y^2 = x^3 - x + 1$ over $\mathbb{Q}$ is
elliptic ($\Delta = -368 \ne 0$) with $j$-invariant $-6912 / 23$ of denominator $23 \ne 1$, hence
does not have geometric complex multiplication. -/
theorem not_hasGeometricCM_shortCurve_neg_one_one_rat :
    ∃ hE : (shortCurve (-1 : ℚ) 1).IsElliptic,
      @j ℚ _ (shortCurve (-1 : ℚ) 1) hE = -6912 / 23 ∧
      ¬ @HasGeometricCM ℚ _ (shortCurve (-1 : ℚ) 1) hE := by
  let hE : (shortCurve (-1 : ℚ) 1).IsElliptic := isElliptic_shortCurve_of_ne_zero (by norm_num)
  have hj : @j ℚ _ (shortCurve (-1 : ℚ) 1) hE = -6912 / 23 := by
    rw [@j_shortCurve_eq (-1) 1 hE]; norm_num
  refine ⟨hE, hj, fun hCM ↦ ?_⟩
  have hden := @den_j_eq_one_of_hasGeometricCM (shortCurve (-1 : ℚ) 1) hE hCM
  rw [hj] at hden; norm_num at hden

/-- **Base-field sharpness witness at $\Delta = 15$**: since $h(-15) = 2 > 1$, there exists a
number field $L$ and an elliptic curve $W / L$ with geometric complex multiplication whose
$j$-invariant does not lie in $\mathbb{Q}$ (`W.j ∉ Set.range (algebraMap ℚ L)`), showing that
$\mathbb{Q}$-rationality of the curve is essential for $j \in \mathrm{rationalCMJInvariants}$. -/
theorem exists_numberField_hasGeometricCM_j_notMem_rat :
    ∃ (L : Type) (_ : Field L) (_ : NumberField L)
      (W : WeierstrassCurve L) (_ : W.IsElliptic),
      W.HasGeometricCM ∧ W.j ∉ Set.range (algebraMap ℚ L) := by
  have hfund15 : Int.IsFundamentalDiscr (-(15 : ℕ) : ℤ) := by
    rw [Int.isFundamentalDiscr_iff_squarefree]
    refine Or.inl ⟨by decide, fun d hd ↦ ?_⟩
    have hd_nat : d.natAbs ^ 2 ∣ 15 := by
      have : (d.natAbs : ℤ) ^ 2 ∣ 15 := by
        rw [Int.natAbs_sq, sq]
        exact hd.trans ⟨-1, by norm_num⟩
      exact_mod_cast this
    have hle : d.natAbs ≤ 3 := by
      have := Nat.le_of_dvd (by decide) hd_nat
      nlinarith
    interval_cases h : d.natAbs
    · exfalso; norm_num at hd_nat
    · exact Int.isUnit_iff_natAbs_eq.mpr h
    · exfalso; norm_num at hd_nat
    · exfalso; norm_num at hd_nat
  obtain ⟨L, hFieldL, hNFL, W, hEllW, φ, emb, ι₀, q, hφ_not_int, hj_sm⟩ :=
    exists_numberField_cm_of_isFundamentalDiscr hfund15
  refine ⟨L, hFieldL, hNFL, W, hEllW, hasGeometricCM_of_notMem_range_intCast hφ_not_int, ?_⟩
  rintro ⟨r, hr⟩
  have hsm_rat : BinaryQuadraticForm.singularModulus 15 q = algebraMap ℚ ℂ r := by
    rw [← hj_sm, ← hr, AlgHom.commutes, ← RingHom.comp_apply, ringHom_rat_apply, ringHom_rat_apply]
  have hcor := BinaryQuadraticForm.complexMultiplication_ringClassField_corollaries.1 15
    (Or.inr rfl)
  obtain ⟨P, hP_map, -⟩ := hcor.1
  have hmin := hcor.2.2.2.2.2.2.2.1 q hP_map
  have hdeg2 : (minpoly ℚ (BinaryQuadraticForm.singularModulus 15 q)).natDegree = 2 := by
    rw [hmin, Polynomial.natDegree_map_eq_of_injective Int.cast_injective,
      ← Polynomial.natDegree_map_eq_of_injective (f := Int.castRingHom ℂ) Int.cast_injective,
      hP_map, BinaryQuadraticForm.natDegree_hilbertClassPolynomial,
      TauCeti.card_primitiveReducedForms_fifteen]
  rw [hsm_rat, minpoly.eq_X_sub_C, Polynomial.natDegree_X_sub_C] at hdeg2
  omega

end ComplexAnalyticBridge

/-! ### 2. Complete Classification of Rational CM $j$-Invariants (`@[megatheorem_corollary]`) -/

section RationalCMClassification

private lemma mem_heegnerOrderDiscriminants_of_card_eq_one_aux
    (hBHS : ∀ {n : ℕ}, Int.IsFundamentalDiscr (-(n : ℤ)) →
      #(TauCeti.primitiveReducedForms n) = 1 → n ∈ TauCeti.heegnerDiscriminants)
    {Δ : ℕ} [NeZero Δ] (hΔ : (-Δ : ℤ) % 4 = 0 ∨ (-Δ : ℤ) % 4 = 1)
    (h1 : #(TauCeti.primitiveReducedForms Δ) = 1) :
    Δ ∈ TauCeti.heegnerOrderDiscriminants := by
  have hΔ_pos : 0 < Δ := NeZero.pos Δ
  obtain ⟨⟨D₀, f⟩, ⟨hD₀, hf_pos, hDeq⟩, -⟩ :=
    Int.existsUnique_isFundamentalDiscr_mul_sq hΔ (by omega)
  dsimp only at hD₀ hf_pos hDeq
  have hD₀_neg : D₀ < 0 := by nlinarith [pow_pos (Nat.cast_pos.mpr hf_pos : (0 : ℤ) < f) 2]
  set n : ℕ := D₀.natAbs
  have hD₀_eq : D₀ = -(n : ℤ) := by
    have := Int.abs_eq_natAbs D₀; have := abs_of_neg hD₀_neg; omega
  have hfund : Int.IsFundamentalDiscr (-(n : ℤ)) := hD₀_eq ▸ hD₀
  have hn_pos : 0 < n := by omega
  have : NeZero n := ⟨hn_pos.ne'⟩
  have : NeZero f := ⟨hf_pos.ne'⟩
  have hΔ_eq : Δ = f ^ 2 * n := by
    rw [hD₀_eq] at hDeq
    exact_mod_cast (by linarith : (Δ : ℤ) = (f : ℤ) ^ 2 * (n : ℤ))
  have : Fact (¬ IsSquare (-(n : ℤ))) := TauCeti.instFactNotIsSquareNegNatCast n
  let K := QuadraticAlgebra ℚ ((-(n : ℤ) : ℤ) : ℚ) 0
  have hK : Module.finrank ℚ K = 2 := QuadraticAlgebra.finrank_eq_two _ _
  have hdiscr : NumberField.discr K = -(n : ℤ) := by
    rw [QuadraticOrder.discr_quadraticAlgebra_eq_fundamentalDiscrPart (-(n : ℤ))
      hfund.emod_four_eq_zero_or_one, hfund.fundamentalDiscrPart_eq]
  have hDeq' : (f : ℤ) ^ 2 * NumberField.discr K = -(Δ : ℤ) := by
    rw [hdiscr, hΔ_eq]; push_cast; ring
  have hpic : Nat.card (GlobalNumberFields.Pic (GlobalNumberFields.intAddMulOrder K f)) = 1 := by
    rw [BinaryQuadraticForm.card_pic_intAddMulOrder_eq_card_primitiveReducedForms hK hDeq', h1]
  have himp : NumberField.classNumber K = 1 → n ∈ TauCeti.heegnerDiscriminants := fun hcl ↦ by
    rw [BinaryQuadraticForm.classNumber_eq_card_primitiveReducedForms_of_discr_eq hK hdiscr] at hcl
    exact hBHS hfund hcl
  rw [hΔ_eq]
  open GlobalNumberFields in
  exact (NumberFieldOrder.card_pic_intAddMulOrder_eq_one_iff_of_classNumber_eq_one_imp
    hK hdiscr himp f).mp hpic

/-- **Complete classification of rational CM $j$-invariants** (Baker–Heegner–Stark + Complex
Multiplication): an elliptic curve $E$ over $\mathbb{Q}$ has geometric complex multiplication if
and only if $E.j$ belongs to the $13$-element set `WeierstrassCurve.rationalCMJInvariants`. -/
@[megatheorem_corollary]
theorem hasGeometricCM_rat_iff (E : WeierstrassCurve ℚ) [E.IsElliptic] :
    E.HasGeometricCM ↔ E.j ∈ rationalCMJInvariants := by
  refine ⟨fun hCM ↦ ?_, E.hasGeometricCM_of_j_mem_rationalCMJInvariants⟩
  obtain ⟨Δ, _, hΔ, hcard1, hj_C, -⟩ := E.exists_primitiveReducedForms_eq_one_of_hasGeometricCM hCM
  have hmem : Δ ∈ TauCeti.heegnerOrderDiscriminants :=
    mem_heegnerOrderDiscriminants_of_card_eq_one_aux
      PaperLib.NumberTheory.ClassGroup.effective_imagQuad_classNumber_bounds.1 hΔ hcard1
  rw [j_principalRoot_of_mem_heegnerOrderDiscriminants hmem hΔ] at hj_C
  have hj_Q : E.j = (heegnerOrderJValue Δ : ℚ) := by exact_mod_cast hj_C
  rw [hj_Q, ← image_heegnerOrderJValue]
  exact Finset.mem_image_of_mem _ hmem

private lemma exists_ellipticCurve_rat_j_eq (j₀ : ℚ) :
    ∃ (E : WeierstrassCurve ℚ) (_ : E.IsElliptic), E.j = j₀ := by
  by_cases h0 : j₀ = 0
  · let hE : (shortCurve (0 : ℚ) 1).IsElliptic := isElliptic_shortCurve_of_ne_zero (by norm_num)
    exact ⟨shortCurve (0 : ℚ) 1, hE, by rw [@j_shortCurve_eq 0 1 hE, h0]; norm_num⟩
  · by_cases h1728 : j₀ = 1728
    · let hE : (shortCurve (1 : ℚ) 0).IsElliptic := isElliptic_shortCurve_of_ne_zero (by norm_num)
      exact ⟨shortCurve (1 : ℚ) 0, hE, by rw [@j_shortCurve_eq 1 0 hE, h1728]; norm_num⟩
    · have hsub : j₀ - 1728 ≠ 0 := sub_ne_zero.mpr h1728
      let E : WeierstrassCurve ℚ := shortCurve (-3 * j₀ * (j₀ - 1728)) (-2 * j₀ * (j₀ - 1728) ^ 2)
      have hΔ : -16 * (4 * (-3 * j₀ * (j₀ - 1728)) ^ 3 + 27 * (-2 * j₀ * (j₀ - 1728) ^ 2) ^ 2) =
          1728 ^ 2 * j₀ ^ 2 * (j₀ - 1728) ^ 3 := by ring
      have hE : E.IsElliptic := isElliptic_shortCurve_of_ne_zero <| hΔ ▸
        mul_ne_zero (mul_ne_zero (by norm_num) (pow_ne_zero 2 h0)) (pow_ne_zero 3 hsub)
      exact ⟨E, hE, by rw [@j_shortCurve_eq _ _ hE, hΔ]; field_simp [h0, hsub]; ring⟩

/-- The set of rational numbers realized as the $j$-invariant of an elliptic curve over
$\mathbb{Q}$ with geometric complex multiplication equals `WeierstrassCurve.rationalCMJInvariants`.
-/
@[megatheorem_corollary]
theorem setOf_hasGeometricCM_j_rat :
    {j : ℚ | ∃ (E : WeierstrassCurve ℚ) (_ : E.IsElliptic), E.HasGeometricCM ∧ E.j = j} =
      (rationalCMJInvariants : Set ℚ) := by
  ext j₀
  simp only [Set.mem_ofPred_eq, Finset.mem_coe]
  constructor
  · rintro ⟨E, _, hCM, rfl⟩
    exact (E.hasGeometricCM_rat_iff).mp hCM
  · intro hj₀
    obtain ⟨E, hE, rfl⟩ := exists_ellipticCurve_rat_j_eq j₀
    exact ⟨E, hE, (E.hasGeometricCM_rat_iff).mpr hj₀, rfl⟩

/-- Exactly $13$ rational numbers occur as the $j$-invariant of an elliptic curve over $\mathbb{Q}$
with geometric complex multiplication. -/
@[megatheorem_corollary]
theorem ncard_setOf_hasGeometricCM_j_rat :
    {j : ℚ | ∃ (E : WeierstrassCurve ℚ) (_ : E.IsElliptic),
      E.HasGeometricCM ∧ E.j = j}.ncard = 13 := by
  rw [setOf_hasGeometricCM_j_rat, Set.ncard_coe_finset, card_rationalCMJInvariants]

end RationalCMClassification

end WeierstrassCurve
