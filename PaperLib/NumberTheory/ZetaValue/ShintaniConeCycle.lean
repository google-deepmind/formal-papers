/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import PaperLib.NumberTheory.ZetaValue.QuadraticFundamentalDomain

import Mathlib.Data.Int.GCD

/-!
# Unimodular Shintani Cone Cycles in Real Quadratic Sign Quadrants

This module constructs, for every real quadratic field $K$, real embedding
$\iota : K \hookrightarrow \mathbb{R}$, fundamental unit $\varepsilon$ with
$\iota(\varepsilon) > 1$, nonzero integral ideal $\mathfrak{a} \subseteq \mathcal{O}_K$, and
sign quadrant $\sigma_2 \in \mathbb{Z}^\times$, a finite closed cycle of positively-oriented
unimodular $\mathbb{Z}$-bases of $\mathfrak{a}$ partitioning the slope fundamental domain
`PaperLib.NumberTheory.quadFD` into half-open two-dimensional Shintani cones.

Rather than invoking reduced-form continued-fraction periodicity, the cycle is produced directly by
a terminating Euclidean subdivision on coprime integer coordinates.

## Main definitions

- `PaperLib.NumberTheory.IsQuadBasis`: predicate for a positively-oriented $\mathbb{Z}$-basis of
  an ideal lying inside sign quadrant $\sigma_2 \in \mathbb{Z}^\times$.
- `PaperLib.NumberTheory.coneSectorEquiv`: bijection between $\mathbb{N} \times \mathbb{N}$ and the
  half-open cone $\{\alpha \in \mathfrak{a} \cap Q_{\sigma_2} : s(v_0) \le s(\alpha) < s(v_1)\}$.
- `PaperLib.NumberTheory.quadFDEquivCones`: bijection partitioning `PaperLib.NumberTheory.quadFD`
  into the $L$ half-open unimodular cones of a closed cycle.

## Main results

- `PaperLib.NumberTheory.exists_quadConeCycle`: existence of an initial basis transform
  $P_0 \in \mathrm{GL}_2(\mathbb{Z})$ and a nonempty step list `ns : List ℤ` closing the
  totally-positive unit multiplication matrix
  `unitBasisGL (basisTransform b P₀) (posFundUnit ε) = listProdMatE ns`.

## References

- T. Shintani, *On evaluation of zeta functions of totally real algebraic number fields at
  non-positive integers*, J. Fac. Sci. Univ. Tokyo Sect. IA Math. **23** (1976), 393–417,
  DOI: `10.15083/00039702`, zbMATH: `0349.12007`.
- D. Zagier, *A Kronecker limit formula for real quadratic fields*, Mathematische Annalen
  **213** (1975), 153–184, DOI: `10.1007/bf01343950`.
- D. Zagier, *On the values at negative integers of the zeta-function of a real quadratic field*,
  L'Enseignement Mathématique (2) **22** (1976), 55–95, DOI: `10.5169/seals-48175`,
  zbMATH: `0334.12021`.
-/

public section

open NumberField
open scoped nonZeroDivisors NumberField

namespace PaperLib.NumberTheory

attribute [local instance] Classical.propDecidable

section ConeSubdivision

variable {K : Type*} [Field K] [NumberField K]

/-- Predicate for a positively-oriented $\mathbb{Z}$-basis $v = (v_0, v_1)$ of an ideal
$\mathfrak{a}$ lying in quadrant $\sigma_2 \in \mathbb{Z}^\times$. -/
def IsQuadBasis (hK : Module.finrank ℚ K = 2) (ι : K →+* ℝ) (σ₂ : ℤˣ)
    {𝔞 : Ideal (𝓞 K)} (v : Module.Basis (Fin 2) ℤ 𝔞) : Prop :=
  inQuad hK ι σ₂ (((v 0 : 𝔞) : 𝓞 K) : K) ∧
    inQuad hK ι σ₂ (((v 1 : 𝔞) : 𝓞 K) : K) ∧
    0 < ((σ₂ : ℤ) : ℝ) * ι (quadraticBasisDelta K v)

lemma isQuadBasis_iff (hK : Module.finrank ℚ K = 2) (ι : K →+* ℝ) (σ₂ : ℤˣ)
    {𝔞 : Ideal (𝓞 K)} (v : Module.Basis (Fin 2) ℤ 𝔞) :
    IsQuadBasis hK ι σ₂ v ↔
      inQuad hK ι σ₂ (((v 0 : 𝔞) : 𝓞 K) : K) ∧
        inQuad hK ι σ₂ (((v 1 : 𝔞) : 𝓞 K) : K) ∧
        0 < ((σ₂ : ℤ) : ℝ) * ι (quadraticBasisDelta K v) :=
  Iff.rfl

lemma IsQuadBasis.zero_inQuad {hK : Module.finrank ℚ K = 2} {ι : K →+* ℝ} {σ₂ : ℤˣ}
    {𝔞 : Ideal (𝓞 K)} {v : Module.Basis (Fin 2) ℤ 𝔞} (hv : IsQuadBasis hK ι σ₂ v) :
    inQuad hK ι σ₂ (((v 0 : 𝔞) : 𝓞 K) : K) :=
  hv.1

lemma IsQuadBasis.one_inQuad {hK : Module.finrank ℚ K = 2} {ι : K →+* ℝ} {σ₂ : ℤˣ}
    {𝔞 : Ideal (𝓞 K)} {v : Module.Basis (Fin 2) ℤ 𝔞} (hv : IsQuadBasis hK ι σ₂ v) :
    inQuad hK ι σ₂ (((v 1 : 𝔞) : 𝓞 K) : K) :=
  hv.2.1

lemma IsQuadBasis.delta_pos {hK : Module.finrank ℚ K = 2} {ι : K →+* ℝ} {σ₂ : ℤˣ}
    {𝔞 : Ideal (𝓞 K)} {v : Module.Basis (Fin 2) ℤ 𝔞} (hv : IsQuadBasis hK ι σ₂ v) :
    0 < ((σ₂ : ℤ) : ℝ) * ι (quadraticBasisDelta K v) :=
  hv.2.2

private lemma isQuadBasis_delta_eq (hK : Module.finrank ℚ K = 2) (ι : K →+* ℝ)
    (σ₂ : ℤˣ) {𝔞 : Ideal (𝓞 K)} (v : Module.Basis (Fin 2) ℤ 𝔞) :
    ((σ₂ : ℤ) : ℝ) * ι (quadraticBasisDelta K v) =
      ι (((v 0 : 𝔞) : 𝓞 K) : K) * (((σ₂ : ℤ) : ℝ) * conjEmb hK ι (((v 1 : 𝔞) : 𝓞 K) : K)) -
        (((σ₂ : ℤ) : ℝ) * conjEmb hK ι (((v 0 : 𝔞) : 𝓞 K) : K)) *
          ι (((v 1 : 𝔞) : 𝓞 K) : K) := by
  rw [quadraticBasisDelta_def, map_sub, map_mul, map_mul]
  simp only [← conjEmb_apply hK ι]
  ring

lemma quadSlope_lt_of_isQuadBasis {hK : Module.finrank ℚ K = 2} {ι : K →+* ℝ}
    {σ₂ : ℤˣ} {𝔞 : Ideal (𝓞 K)} {v : Module.Basis (Fin 2) ℤ 𝔞}
    (hv : IsQuadBasis hK ι σ₂ v) :
    quadSlope hK ι σ₂ (((v 0 : 𝔞) : 𝓞 K) : K) <
      quadSlope hK ι σ₂ (((v 1 : 𝔞) : 𝓞 K) : K) := by
  have h1 := hv.zero_inQuad.emb_pos
  have h2 := hv.one_inQuad.emb_pos
  have hδ := hv.delta_pos
  rw [isQuadBasis_delta_eq hK ι σ₂ v] at hδ
  rw [quadSlope_def, quadSlope_def, div_lt_div_iff₀ h1 h2]
  linarith

/-- Half-open cone bijection: for any positively-oriented $\mathbb{Z}$-basis $v$ of $\mathfrak{a}$
in quadrant $\sigma_2$, $(p, q) \mapsto (p + 1) v_0 + q v_1$ bijects $\mathbb{N} \times \mathbb{N}$
onto $\{\alpha \in \mathfrak{a} \cap Q_{\sigma_2} : s(v_0) \le s(\alpha) < s(v_1)\}$. -/
noncomputable def coneSectorEquiv (hK : Module.finrank ℚ K = 2) (ι : K →+* ℝ)
    (σ₂ : ℤˣ) {𝔞 : Ideal (𝓞 K)} (v : Module.Basis (Fin 2) ℤ 𝔞) (hv : IsQuadBasis hK ι σ₂ v) :
    (ℕ × ℕ) ≃ {x : 𝔞 // inQuad hK ι σ₂ ((x : 𝓞 K) : K) ∧
      quadSlope hK ι σ₂ (((v 0 : 𝔞) : 𝓞 K) : K) ≤ quadSlope hK ι σ₂ ((x : 𝓞 K) : K) ∧
      quadSlope hK ι σ₂ ((x : 𝓞 K) : K) < quadSlope hK ι σ₂ (((v 1 : 𝔞) : 𝓞 K) : K)} := by
  have hv0_1 := hv.zero_inQuad.emb_pos
  have hv0_2 := hv.zero_inQuad.conjEmb_mul_pos
  have hv1_1 := hv.one_inQuad.emb_pos
  have hv1_2 := hv.one_inQuad.conjEmb_mul_pos
  have hδ : 0 < ι (((v 0 : 𝔞) : 𝓞 K) : K) *
        (((σ₂ : ℤ) : ℝ) * conjEmb hK ι (((v 1 : 𝔞) : 𝓞 K) : K)) -
      (((σ₂ : ℤ) : ℝ) * conjEmb hK ι (((v 0 : 𝔞) : 𝓞 K) : K)) *
        ι (((v 1 : 𝔞) : 𝓞 K) : K) := by
    rw [← isQuadBasis_delta_eq hK ι σ₂ v]
    exact hv.delta_pos
  let toPt : ℕ × ℕ → 𝔞 := fun pq ↦ ((pq.1 + 1 : ℕ) : ℤ) • v 0 + (pq.2 : ℤ) • v 1
  have hmem : ∀ pq : ℕ × ℕ,
      inQuad hK ι σ₂ ((toPt pq : 𝓞 K) : K) ∧
        quadSlope hK ι σ₂ (((v 0 : 𝔞) : 𝓞 K) : K) ≤ quadSlope hK ι σ₂ ((toPt pq : 𝓞 K) : K) ∧
        quadSlope hK ι σ₂ ((toPt pq : 𝓞 K) : K) < quadSlope hK ι σ₂ (((v 1 : 𝔞) : 𝓞 K) : K) := by
    intro ⟨p, q⟩
    have hp : (0 : ℝ) < ((p + 1 : ℕ) : ℝ) := by positivity
    have hq : (0 : ℝ) ≤ (q : ℝ) := Nat.cast_nonneg q
    have h1 : ι ((toPt (p, q) : 𝓞 K) : K) =
        ((p + 1 : ℕ) : ℝ) * ι (((v 0 : 𝔞) : 𝓞 K) : K) +
          (q : ℝ) * ι (((v 1 : 𝔞) : 𝓞 K) : K) := by
      simp [toPt, zsmul_eq_mul]
    have h2 : ((σ₂ : ℤ) : ℝ) * conjEmb hK ι ((toPt (p, q) : 𝓞 K) : K) =
        ((p + 1 : ℕ) : ℝ) * (((σ₂ : ℤ) : ℝ) * conjEmb hK ι (((v 0 : 𝔞) : 𝓞 K) : K)) +
          (q : ℝ) * (((σ₂ : ℤ) : ℝ) * conjEmb hK ι (((v 1 : 𝔞) : 𝓞 K) : K)) := by
      simp only [toPt, Submodule.coe_add, Submodule.coe_smul_of_tower, zsmul_eq_mul,
        Int.cast_natCast, map_add, map_mul, map_natCast]; ring
    have hpos1 : 0 < ι ((toPt (p, q) : 𝓞 K) : K) := by rw [h1]; nlinarith
    have hpos2 : 0 < ((σ₂ : ℤ) : ℝ) * conjEmb hK ι ((toPt (p, q) : 𝓞 K) : K) := by
      rw [h2]; nlinarith
    refine ⟨(inQuad_iff hK ι σ₂ _).mpr ⟨hpos1, hpos2⟩, ?_, ?_⟩
    · rw [quadSlope_def, quadSlope_def, div_le_div_iff₀ hv0_1 hpos1, h1, h2]
      nlinarith
    · rw [quadSlope_def, quadSlope_def, div_lt_div_iff₀ hpos1 hv1_1, h1, h2]
      nlinarith
  refine Equiv.ofBijective (fun pq ↦ ⟨toPt pq, hmem pq⟩) ⟨?_, ?_⟩
  · intro ⟨p₁, q₁⟩ ⟨p₂, q₂⟩ heq
    have hpt : toPt (p₁, q₁) = toPt (p₂, q₂) := Subtype.ext_iff.mp heq
    have h0 := congrArg (fun z : 𝔞 ↦ v.repr z 0) hpt
    have h1 := congrArg (fun z : 𝔞 ↦ v.repr z 1) hpt
    simp only [toPt, map_add, map_smul, v.repr_self, FunLike.coe_add, FunLike.coe_smul,
      Pi.add_apply, Pi.smul_apply, smul_eq_mul, Finsupp.single_apply, Fin.reduceEq, ↓reduceIte,
      mul_one, mul_zero, add_zero, zero_add] at h0 h1
    exact Prod.ext (by omega) (by omega)
  · intro ⟨x, hx_quad, hlo, hhi⟩
    set a := v.repr x 0
    set b := v.repr x 1
    have hx_eq : x = a • v 0 + b • v 1 := by
      have h := (v.sum_repr x).symm
      rwa [Fin.sum_univ_two] at h
    have hx1 : ι ((x : 𝓞 K) : K) =
        (a : ℝ) * ι (((v 0 : 𝔞) : 𝓞 K) : K) + (b : ℝ) * ι (((v 1 : 𝔞) : 𝓞 K) : K) := by
      conv_lhs => rw [hx_eq]
      simp [zsmul_eq_mul]
    have hx2 : ((σ₂ : ℤ) : ℝ) * conjEmb hK ι ((x : 𝓞 K) : K) =
        (a : ℝ) * (((σ₂ : ℤ) : ℝ) * conjEmb hK ι (((v 0 : 𝔞) : 𝓞 K) : K)) +
          (b : ℝ) * (((σ₂ : ℤ) : ℝ) * conjEmb hK ι (((v 1 : 𝔞) : 𝓞 K) : K)) := by
      conv_lhs => rw [hx_eq]
      simp only [Submodule.coe_add, Submodule.coe_smul_of_tower, zsmul_eq_mul, map_add, map_mul,
        map_intCast]; ring
    rw [quadSlope_def, quadSlope_def, div_le_div_iff₀ hv0_1 hx_quad.emb_pos, hx1, hx2] at hlo
    rw [quadSlope_def, quadSlope_def, div_lt_div_iff₀ hx_quad.emb_pos hv1_1, hx1, hx2] at hhi
    have ha_pos : (0 : ℝ) < (a : ℝ) := by
      have : (0 : ℝ) < (a : ℝ) * (ι (((v 0 : 𝔞) : 𝓞 K) : K) *
          (((σ₂ : ℤ) : ℝ) * conjEmb hK ι (((v 1 : 𝔞) : 𝓞 K) : K)) -
          (((σ₂ : ℤ) : ℝ) * conjEmb hK ι (((v 0 : 𝔞) : 𝓞 K) : K)) *
            ι (((v 1 : 𝔞) : 𝓞 K) : K)) := by
        linarith
      nlinarith
    have hb_nn : (0 : ℝ) ≤ (b : ℝ) := by
      have : (0 : ℝ) ≤ (b : ℝ) * (ι (((v 0 : 𝔞) : 𝓞 K) : K) *
          (((σ₂ : ℤ) : ℝ) * conjEmb hK ι (((v 1 : 𝔞) : 𝓞 K) : K)) -
          (((σ₂ : ℤ) : ℝ) * conjEmb hK ι (((v 0 : 𝔞) : 𝓞 K) : K)) *
            ι (((v 1 : 𝔞) : 𝓞 K) : K)) := by
        linarith
      nlinarith
    have haZ : 1 ≤ a := by
      have : (0 : ℤ) < a := by exact_mod_cast ha_pos
      omega
    have hbZ : 0 ≤ b := by exact_mod_cast hb_nn
    refine ⟨((a - 1).toNat, b.toNat), Subtype.ext ?_⟩
    dsimp only [toPt]
    have ha_cast : (((a - 1).toNat + 1 : ℕ) : ℤ) = a := by omega
    have hb_cast : (b.toNat : ℤ) = b := Int.toNat_of_nonneg hbZ
    rw [ha_cast, hb_cast, ← hx_eq]

@[simp, grind =] lemma coneSectorEquiv_apply (hK : Module.finrank ℚ K = 2) (ι : K →+* ℝ)
    (σ₂ : ℤˣ) {𝔞 : Ideal (𝓞 K)} (v : Module.Basis (Fin 2) ℤ 𝔞) (hv : IsQuadBasis hK ι σ₂ v)
    (pq : ℕ × ℕ) :
    (coneSectorEquiv hK ι σ₂ v hv pq).val = ((pq.1 + 1 : ℕ) : ℤ) • v 0 + (pq.2 : ℤ) • v 1 := by
  rfl

lemma coneSectorEquiv_symm_apply (hK : Module.finrank ℚ K = 2) (ι : K →+* ℝ)
    (σ₂ : ℤˣ) {𝔞 : Ideal (𝓞 K)} (v : Module.Basis (Fin 2) ℤ 𝔞) (hv : IsQuadBasis hK ι σ₂ v)
    (x : {x : 𝔞 // inQuad hK ι σ₂ ((x : 𝓞 K) : K) ∧
      quadSlope hK ι σ₂ (((v 0 : 𝔞) : 𝓞 K) : K) ≤ quadSlope hK ι σ₂ ((x : 𝓞 K) : K) ∧
      quadSlope hK ι σ₂ ((x : 𝓞 K) : K) < quadSlope hK ι σ₂ (((v 1 : 𝔞) : 𝓞 K) : K)}) :
    (coneSectorEquiv hK ι σ₂ v hv).symm x =
      ((v.repr x.val 0 - 1).toNat, (v.repr x.val 1).toNat) := by
  set pq := (coneSectorEquiv hK ι σ₂ v hv).symm x
  have hpt : ((pq.1 + 1 : ℕ) : ℤ) • v 0 + (pq.2 : ℤ) • v 1 = x.val := by
    have h := congrArg Subtype.val ((coneSectorEquiv hK ι σ₂ v hv).apply_symm_apply x)
    simpa only [coneSectorEquiv_apply] using h
  have h0 : v.repr x.val 0 = ((pq.1 + 1 : ℕ) : ℤ) := by
    rw [← hpt]
    simp
  have h1 : v.repr x.val 1 = (pq.2 : ℤ) := by
    rw [← hpt]
    simp
  ext <;> simp [h0, h1]

/-- Deterministic nonzero witness inside $\mathfrak{a} \cap Q_{\sigma_2}$ for
$\sigma_2 \in \mathbb{Z}^\times$. -/
private lemma exists_mem_inQuad (hK : Module.finrank ℚ K = 2) (ι : K →+* ℝ)
    (𝔞 : (Ideal (𝓞 K))⁰) (b : Module.Basis (Fin 2) ℤ (𝔞 : Ideal (𝓞 K))) (σ₂ : ℤˣ) :
    ∃ w : (𝔞 : Ideal (𝓞 K)), inQuad hK ι σ₂ ((w : 𝓞 K) : K) := by
  have hN_pos : 0 < Ideal.absNorm (𝔞 : Ideal (𝓞 K)) :=
    Nat.pos_of_ne_zero
      (mt Ideal.absNorm_eq_zero_iff.mp (mem_nonZeroDivisors_iff_ne_zero.mp 𝔞.property))
  have hN_mem : ((Ideal.absNorm (𝔞 : Ideal (𝓞 K)) : ℕ) : 𝓞 K) ∈ (𝔞 : Ideal (𝓞 K)) :=
    Ideal.absNorm_mem (𝔞 : Ideal (𝓞 K))
  rcases Int.units_eq_one_or σ₂ with rfl | rfl
  · refine ⟨⟨(Ideal.absNorm (𝔞 : Ideal (𝓞 K)) : 𝓞 K), hN_mem⟩, (inQuad_iff hK ι 1 _).mpr ⟨?_, ?_⟩⟩
    · simp only [map_natCast]; exact_mod_cast hN_pos
    · simp only [Units.val_one, Int.cast_one, one_mul, map_natCast]; exact_mod_cast hN_pos
  · let r₀ : 𝓞 K := (b 0 : (𝔞 : Ideal (𝓞 K)))
    let r₁ : 𝓞 K := (b 1 : (𝔞 : Ideal (𝓞 K)))
    let δ₀ : 𝓞 K := r₀ * (Algebra.trace ℤ (𝓞 K) r₁ - r₁) - (Algebra.trace ℤ (𝓞 K) r₀ - r₀) * r₁
    have hδ_coe : (δ₀ : K) = quadraticBasisDelta K b := by
      have htr : ∀ x : 𝓞 K, (((Algebra.trace ℤ (𝓞 K) x - x : 𝓞 K) : K)) =
          quadraticTraceConj K (x : K) := fun x ↦ by
        have hsub : (((Algebra.trace ℤ (𝓞 K) x - x : 𝓞 K) : K)) =
            (Algebra.trace ℤ (𝓞 K) x : K) - (x : K) := by
          push_cast; rfl
        rw [quadraticTraceConj_def, hsub, ← Algebra.coe_trace_int]
        simp
      simp only [δ₀, quadraticBasisDelta_def, map_sub, map_mul, htr]; rfl
    have hδ_ne : ι (δ₀ : K) ≠ 0 := by rw [hδ_coe]; exact map_quadraticBasisDelta_ne_zero b ι
    have hδ_conj : conjEmb hK ι (δ₀ : K) = -ι (δ₀ : K) := by
      rw [conjEmb_apply hK ι, hδ_coe, quadraticTraceConj_quadraticBasisDelta, map_neg]
    rcases lt_or_gt_of_ne hδ_ne with hneg | hpos
    · refine ⟨⟨-(Ideal.absNorm (𝔞 : Ideal (𝓞 K)) : 𝓞 K) * δ₀,
          Ideal.mul_mem_right _ _ (Submodule.neg_mem _ hN_mem)⟩,
          (inQuad_iff hK ι (-1) _).mpr ⟨?_, ?_⟩⟩
      · simp only [map_mul, map_neg, map_natCast]
        have hNR : (0 : ℝ) < (Ideal.absNorm (𝔞 : Ideal (𝓞 K)) : ℝ) := by exact_mod_cast hN_pos
        nlinarith
      · simp only [Units.val_neg, Units.val_one, Int.cast_neg, Int.cast_one, map_mul, map_neg,
          map_natCast, hδ_conj]
        have hNR : (0 : ℝ) < (Ideal.absNorm (𝔞 : Ideal (𝓞 K)) : ℝ) := by exact_mod_cast hN_pos
        nlinarith
    · refine ⟨⟨(Ideal.absNorm (𝔞 : Ideal (𝓞 K)) : 𝓞 K) * δ₀,
          Ideal.mul_mem_right _ _ hN_mem⟩,
          (inQuad_iff hK ι (-1) _).mpr ⟨?_, ?_⟩⟩
      · simp only [map_mul, map_natCast]
        have hNR : (0 : ℝ) < (Ideal.absNorm (𝔞 : Ideal (𝓞 K)) : ℝ) := by exact_mod_cast hN_pos
        nlinarith
      · simp only [Units.val_neg, Units.val_one, Int.cast_neg, Int.cast_one, map_mul, map_natCast,
          hδ_conj]
        have hNR : (0 : ℝ) < (Ideal.absNorm (𝔞 : Ideal (𝓞 K)) : ℝ) := by exact_mod_cast hN_pos
        nlinarith

/-- Construction of an initial positively-oriented $\mathbb{Z}$-basis $w = (w_0, w_1)$ of
$\mathfrak{a}$ inside quadrant $\sigma_2$ with $s(w_0) < s(w_1) < s(\varepsilon_+^{-1} w_0)$. -/
private lemma exists_start_quadBasis (hK : Module.finrank ℚ K = 2) (ι : K →+* ℝ)
    {ε : (𝓞 K)ˣ} (hε_pos : 1 < ι ((ε : 𝓞 K) : K))
    (𝔞 : (Ideal (𝓞 K))⁰) (b : Module.Basis (Fin 2) ℤ (𝔞 : Ideal (𝓞 K))) (σ₂ : ℤˣ) :
    ∃ P : GL (Fin 2) ℤ,
      let w := basisTransform b P
      IsQuadBasis hK ι σ₂ w ∧
        quadSlope hK ι σ₂ (((w 1 : (𝔞 : Ideal (𝓞 K))) : 𝓞 K) : K) <
          quadSlope hK ι σ₂
            ((((posFundUnit ε⁻¹ : (𝓞 K)ˣ) : 𝓞 K) : K) *
              (((w 0 : (𝔞 : Ideal (𝓞 K))) : 𝓞 K) : K)) := by
  obtain ⟨w_raw, hw_raw⟩ := exists_mem_inQuad hK ι 𝔞 b σ₂
  set p := b.repr w_raw 0
  set q := b.repr w_raw 1
  have hraw_eq : w_raw = p • b 0 + q • b 1 := by
    have h := (b.sum_repr w_raw).symm
    rwa [Fin.sum_univ_two] at h
  have hpq_ne : p ≠ 0 ∨ q ≠ 0 := by
    by_contra h
    push Not at h
    have h0 : w_raw = 0 := by rw [hraw_eq, h.1, h.2]; simp
    have := hw_raw.emb_pos; simp [h0] at this
  set g : ℕ := Int.gcd p q
  have hg_pos : 0 < g := by
    rcases hpq_ne with hp | hq
    · exact Nat.pos_of_ne_zero (fun h0 ↦ hp ((Int.gcd_eq_zero_iff.mp h0).1))
    · exact Nat.pos_of_ne_zero (fun h0 ↦ hq ((Int.gcd_eq_zero_iff.mp h0).2))
  set p' : ℤ := p / (g : ℤ)
  set q' : ℤ := q / (g : ℤ)
  have hp_eq : p = (g : ℤ) * p' := (Int.mul_ediv_cancel' (Int.gcd_dvd_left p q)).symm
  have hq_eq : q = (g : ℤ) * q' := (Int.mul_ediv_cancel' (Int.gcd_dvd_right p q)).symm
  have hcop : Int.gcd p' q' = 1 := by
    have hmul : Int.gcd p q = g * Int.gcd p' q' := by
      rw [hp_eq, hq_eq, Int.gcd_mul_left, Int.natAbs_natCast]
    have : g * 1 = g * Int.gcd p' q' := by simpa [g] using hmul
    exact (Nat.mul_left_cancel hg_pos this).symm
  have hbez := Int.gcd_eq_gcd_ab p' q'
  rw [hcop, Nat.cast_one] at hbez
  let r : ℤ := -(Int.gcdB p' q')
  let s : ℤ := Int.gcdA p' q'
  let M₀ : Matrix (Fin 2) (Fin 2) ℤ := ![![p', q'], ![r, s]]
  have hP₀_det : M₀.det = 1 := by
    rw [Matrix.det_fin_two]; simp [M₀, r, s]; linarith
  let P₀ : GL (Fin 2) ℤ := Matrix.GeneralLinearGroup.mk'' M₀
    (by rw [hP₀_det]; exact isUnit_one)
  let v₀ := basisTransform b P₀
  have hv₀_0_scale : ((g : ℤ) • v₀ 0) = w_raw := by
    rw [basisTransform_apply, hraw_eq, hp_eq, hq_eq]
    have h00 : P₀ 0 0 = p' := rfl
    have h01 : P₀ 0 1 = q' := rfl
    simp only [h00, h01, smul_add, ← mul_smul]
  have hv₀_0_quad : inQuad hK ι σ₂ (((v₀ 0 : (𝔞 : Ideal (𝓞 K))) : 𝓞 K) : K) := by
    have hgR : (0 : ℝ) < (g : ℝ) := by exact_mod_cast hg_pos
    have h1 : (g : ℝ) * ι (((v₀ 0 : (𝔞 : Ideal (𝓞 K))) : 𝓞 K) : K) =
        ι ((w_raw : 𝓞 K) : K) := by
      simpa [zsmul_eq_mul] using
        congrArg (fun z : (𝔞 : Ideal (𝓞 K)) ↦ ι ((z : 𝓞 K) : K)) hv₀_0_scale
    have h2 : (g : ℝ) * (((σ₂ : ℤ) : ℝ) * conjEmb hK ι (((v₀ 0 : (𝔞 : Ideal (𝓞 K))) : 𝓞 K) : K)) =
        ((σ₂ : ℤ) : ℝ) * conjEmb hK ι ((w_raw : 𝓞 K) : K) := by
      have h := congrArg (fun z : (𝔞 : Ideal (𝓞 K)) ↦ conjEmb hK ι ((z : 𝓞 K) : K)) hv₀_0_scale
      simp only [Submodule.coe_smul_of_tower, zsmul_eq_mul, map_mul, Int.cast_natCast,
        map_natCast] at h
      linarith [congrArg (((σ₂ : ℤ) : ℝ) * ·) h]
    exact (inQuad_iff hK ι σ₂ _).mpr ⟨by nlinarith [hw_raw.emb_pos],
      by nlinarith [hw_raw.conjEmb_mul_pos]⟩
  have hδ_ne : ((σ₂ : ℤ) : ℝ) * ι (quadraticBasisDelta K v₀) ≠ 0 := by
    refine mul_ne_zero ?_ (map_quadraticBasisDelta_ne_zero v₀ ι)
    rcases Int.units_eq_one_or σ₂ with h | h <;> simp [h]
  let P₁ : GL (Fin 2) ℤ :=
    if 0 < ((σ₂ : ℤ) : ℝ) * ι (quadraticBasisDelta K v₀) then P₀ else matJ * P₀
  let v₁ := basisTransform b P₁
  have hv₁_0 : v₁ 0 = v₀ 0 := by
    dsimp only [v₁, P₁]
    split_ifs
    · rfl
    · rw [← basisTransform_mul b P₀ matJ, basisTransform_apply]
      change (matJ : Matrix (Fin 2) (Fin 2) ℤ) 0 0 • v₀ 0 +
        (matJ : Matrix (Fin 2) (Fin 2) ℤ) 0 1 • v₀ 1 = v₀ 0
      simp [val_matJ]
  have hv₁_δ : 0 < ((σ₂ : ℤ) : ℝ) * ι (quadraticBasisDelta K v₁) := by
    dsimp only [v₁, P₁]
    split_ifs with hpos
    · exact hpos
    · rw [← basisTransform_mul b P₀ matJ, quadraticBasisDelta_basisTransform hK, det_matJ]
      simp only [Units.val_neg, Units.val_one, Int.cast_neg, Int.cast_one, neg_one_mul, map_neg,
        mul_neg, neg_pos]
      exact lt_of_le_of_ne (not_lt.mp hpos) hδ_ne
  set u0_1 : ℝ := ι (((v₁ 0 : (𝔞 : Ideal (𝓞 K))) : 𝓞 K) : K)
  set u0_2 : ℝ := ((σ₂ : ℤ) : ℝ) * conjEmb hK ι (((v₁ 0 : (𝔞 : Ideal (𝓞 K))) : 𝓞 K) : K)
  set u1_1 : ℝ := ι (((v₁ 1 : (𝔞 : Ideal (𝓞 K))) : 𝓞 K) : K)
  set u1_2 : ℝ := ((σ₂ : ℤ) : ℝ) * conjEmb hK ι (((v₁ 1 : (𝔞 : Ideal (𝓞 K))) : 𝓞 K) : K)
  have hu0_quad : inQuad hK ι σ₂ (((v₁ 0 : (𝔞 : Ideal (𝓞 K))) : 𝓞 K) : K) := by
    rw [hv₁_0]; exact hv₀_0_quad
  have hu0_1 : 0 < u0_1 := hu0_quad.emb_pos
  have hu0_2 : 0 < u0_2 := hu0_quad.conjEmb_mul_pos
  have hlam : 1 < ι (((posFundUnit ε : (𝓞 K)ˣ) : 𝓞 K) : K) ^ 2 := by
    have := emb_posFundUnit_gt_one ι hε_pos; nlinarith
  set gap : ℝ := (ι (((posFundUnit ε : (𝓞 K)ˣ) : 𝓞 K) : K) ^ 2 - 1) * u0_2
  have hgap : 0 < gap := mul_pos (by linarith) hu0_2
  obtain ⟨k, hk⟩ := exists_nat_gt (max (max (-u1_1 / u0_1) (-u1_2 / u0_2))
    ((u1_2 - ι (((posFundUnit ε : (𝓞 K)ˣ) : 𝓞 K) : K) ^ 2 * (u0_2 / u0_1) * u1_1) / gap))
  have hk1 : -u1_1 / u0_1 < (k : ℝ) :=
    lt_of_le_of_lt (le_trans (le_max_left _ _) (le_max_left _ _)) hk
  have hk2 : -u1_2 / u0_2 < (k : ℝ) :=
    lt_of_le_of_lt (le_trans (le_max_right _ _) (le_max_left _ _)) hk
  have hk3 :
      (u1_2 - ι (((posFundUnit ε : (𝓞 K)ˣ) : 𝓞 K) : K) ^ 2 * (u0_2 / u0_1) * u1_1) / gap <
      (k : ℝ) := lt_of_le_of_lt (le_max_right _ _) hk
  let M_k : Matrix (Fin 2) (Fin 2) ℤ := ![![1, 0], ![(k : ℤ), 1]]
  have hSk_det : M_k.det = 1 := by
    rw [Matrix.det_fin_two]; simp [M_k]
  let S_k : GL (Fin 2) ℤ := Matrix.GeneralLinearGroup.mk'' M_k
    (by rw [hSk_det]; exact isUnit_one)
  have hdetSk : S_k.det = 1 := by
    apply Units.ext
    change (S_k : Matrix (Fin 2) (Fin 2) ℤ).det = 1
    simpa [S_k] using hSk_det
  have hw0 : basisTransform v₁ S_k 0 = v₁ 0 := by
    rw [basisTransform_apply]
    have hval : (S_k : Matrix (Fin 2) (Fin 2) ℤ) = M_k := by simp [S_k]
    change (S_k : Matrix (Fin 2) (Fin 2) ℤ) 0 0 • v₁ 0 +
      (S_k : Matrix (Fin 2) (Fin 2) ℤ) 0 1 • v₁ 1 = v₁ 0
    rw [hval]; simp [M_k]
  have hw1 : basisTransform v₁ S_k 1 = (k : ℤ) • v₁ 0 + v₁ 1 := by
    rw [basisTransform_apply]
    have hval : (S_k : Matrix (Fin 2) (Fin 2) ℤ) = M_k := by simp [S_k]
    change (S_k : Matrix (Fin 2) (Fin 2) ℤ) 1 0 • v₁ 0 +
      (S_k : Matrix (Fin 2) (Fin 2) ℤ) 1 1 • v₁ 1 = (k : ℤ) • v₁ 0 + v₁ 1
    rw [hval]; simp [M_k]
  have h1_1 : ι (((basisTransform v₁ S_k 1 : (𝔞 : Ideal (𝓞 K))) : 𝓞 K) : K) =
      (k : ℝ) * u0_1 + u1_1 := by
    rw [hw1]; simp [u0_1, u1_1]
  have h1_2 : ((σ₂ : ℤ) : ℝ) * conjEmb hK ι
      (((basisTransform v₁ S_k 1 : (𝔞 : Ideal (𝓞 K))) : 𝓞 K) : K) =
      (k : ℝ) * u0_2 + u1_2 := by
    rw [hw1]
    simp only [Submodule.coe_add, Submodule.coe_smul_of_tower, zsmul_eq_mul, map_add, map_mul,
      Int.cast_natCast, map_natCast, u0_2, u1_2]; ring
  refine ⟨S_k * P₁, ?_, ?_⟩
  · rw [← basisTransform_mul b P₁ S_k]
    refine (isQuadBasis_iff hK ι σ₂ _).mpr ⟨by rw [hw0]; exact hu0_quad,
      (inQuad_iff hK ι σ₂ _).mpr ⟨?_, ?_⟩, ?_⟩
    · rw [h1_1]; have := (div_lt_iff₀ hu0_1).mp hk1; linarith
    · rw [h1_2]; have := (div_lt_iff₀ hu0_2).mp hk2; linarith
    · rw [quadraticBasisDelta_basisTransform hK, hdetSk, Units.val_one, Int.cast_one, one_mul]
      exact hv₁_δ
  · rw [← basisTransform_mul b P₁ S_k]
    have hpos1 : 0 < (k : ℝ) * u0_1 + u1_1 := by have := (div_lt_iff₀ hu0_1).mp hk1; linarith
    have htop : quadSlope hK ι σ₂
        ((((posFundUnit ε⁻¹ : (𝓞 K)ˣ) : 𝓞 K) : K) *
          (((basisTransform v₁ S_k 0 : (𝔞 : Ideal (𝓞 K))) : 𝓞 K) : K)) =
        ι (((posFundUnit ε : (𝓞 K)ˣ) : 𝓞 K) : K) ^ 2 * (u0_2 / u0_1) := by
      have hinv : (((posFundUnit ε⁻¹ : (𝓞 K)ˣ) : 𝓞 K) : K) =
          (((posFundUnit ε ^ (-1 : ℤ) : (𝓞 K)ˣ) : 𝓞 K) : K) := by
        rw [posFundUnit_inv, zpow_neg_one]
      rw [hw0, hinv, quadSlope_mul_posFundUnit_zpow hK ι hε_pos]
      simp [quadSlope_def, u0_1, u0_2]
    rw [htop, quadSlope_def, h1_1, h1_2, div_lt_iff₀ hpos1]
    have h3 := (div_lt_iff₀ hgap).mp hk3
    have hmul : (k : ℝ) * (ι (((posFundUnit ε : (𝓞 K)ˣ) : 𝓞 K) : K) ^ 2 * (u0_2 / u0_1) * u0_1) =
        (k : ℝ) * (ι (((posFundUnit ε : (𝓞 K)ˣ) : 𝓞 K) : K) ^ 2 * u0_2) := by
      field_simp [hu0_1.ne']
    dsimp only [gap] at h3
    nlinarith [h3, hmul]

/-- **Euclidean unimodular cone subdivision**: given a positively-oriented $\mathbb{Z}$-basis
$v = (v_0, v_1)$ of $\mathfrak{a}$ in quadrant $\sigma_2$ and a target vector
$z = (-x) v_0 + y v_1 \in \mathfrak{a} \cap Q_{\sigma_2}$ with $x \in \mathbb{N}$, $x \ge 1$, and
$\gcd(x, y) = 1$, there exists a finite list of cone-step integers `ns : List ℤ` stepping from
$v$ via $E_{n_i}^{-1}$ so that every intermediate basis lies in $Q_{\sigma_2}$ and the final
basis has second vector equal to $z$. -/
private lemma exists_euclidean_cone_chain (hK : Module.finrank ℚ K = 2) (ι : K →+* ℝ)
    (σ₂ : ℤˣ) {𝔞 : Ideal (𝓞 K)} :
    ∀ (x : ℕ), 0 < x →
      ∀ (v : Module.Basis (Fin 2) ℤ 𝔞) (y : ℤ) (z : 𝔞),
        IsQuadBasis hK ι σ₂ v →
        inQuad hK ι σ₂ ((z : 𝓞 K) : K) →
        z = (-(x : ℤ)) • v 0 + y • v 1 →
        Int.gcd (x : ℤ) y = 1 →
        ∃ ns : List ℤ,
          (basisTransform v (listProdMatE ns)⁻¹ 1 = z) ∧
            ∀ k : ℕ, k ≤ ns.length →
              IsQuadBasis hK ι σ₂ (basisTransform v (listProdMatE (ns.take k))⁻¹) := by
  intro x
  induction x using Nat.strong_induction_on with
  | ind x ih =>
    intro hx v y z hv hz hz_eq hcop
    have hy_pos : 0 < y := by
      have h1 : ι ((z : 𝓞 K) : K) = -(x : ℝ) * ι (((v 0 : 𝔞) : 𝓞 K) : K) +
          (y : ℝ) * ι (((v 1 : 𝔞) : 𝓞 K) : K) := by
        rw [hz_eq]; simp [zsmul_eq_mul]
      have hxR : (0 : ℝ) < (x : ℝ) := by exact_mod_cast hx
      have hyR : (0 : ℝ) < (y : ℝ) := by
        nlinarith [hz.emb_pos, hv.zero_inQuad.emb_pos, hv.one_inQuad.emb_pos]
      exact_mod_cast hyR
    let n : ℤ := (y + (x : ℤ) - 1) / (x : ℤ)
    have hxZ : (0 : ℤ) < (x : ℤ) := by exact_mod_cast hx
    have hn_lo : y ≤ n * (x : ℤ) := by
      have hdiv := Int.mul_ediv_add_emod (y + (x : ℤ) - 1) (x : ℤ)
      have hmod_lt := Int.emod_lt_of_pos (y + (x : ℤ) - 1) hxZ
      dsimp only [n]; linarith
    have hn_hi : n * (x : ℤ) < y + (x : ℤ) := by
      have hdiv := Int.mul_ediv_add_emod (y + (x : ℤ) - 1) (x : ℤ)
      have hmod_nn := Int.emod_nonneg (y + (x : ℤ) - 1) hxZ.ne'
      dsimp only [n]; linarith
    let x' : ℤ := n * (x : ℤ) - y
    have hx'_nn : 0 ≤ x' := by omega
    have hx'_lt : x' < (x : ℤ) := by omega
    let v' := basisTransform v (matE n)⁻¹
    have hv'0 : v' 0 = v 1 := by
      rw [basisTransform_apply]
      change (((matE n)⁻¹ : GL (Fin 2) ℤ) : Matrix (Fin 2) (Fin 2) ℤ) 0 0 • v 0 +
        (((matE n)⁻¹ : GL (Fin 2) ℤ) : Matrix (Fin 2) (Fin 2) ℤ) 0 1 • v 1 = v 1
      rw [val_matE_inv]; simp
    have hv'1 : v' 1 = (-1 : ℤ) • v 0 + n • v 1 := by
      rw [basisTransform_apply]
      change (((matE n)⁻¹ : GL (Fin 2) ℤ) : Matrix (Fin 2) (Fin 2) ℤ) 1 0 • v 0 +
          (((matE n)⁻¹ : GL (Fin 2) ℤ) : Matrix (Fin 2) (Fin 2) ℤ) 1 1 • v 1 =
        (-1 : ℤ) • v 0 + n • v 1
      rw [val_matE_inv]; simp
    have hscale : (x : ℤ) • v' 1 = x' • v 1 + z := by
      rw [hv'1, hz_eq]; dsimp only [x']; module
    have hv'1_quad : inQuad hK ι σ₂ (((v' 1 : 𝔞) : 𝓞 K) : K) := by
      have hxR : (0 : ℝ) < (x : ℝ) := by exact_mod_cast hx
      have hx'R : (0 : ℝ) ≤ (x' : ℝ) := by exact_mod_cast hx'_nn
      have h1 : (x : ℝ) * ι (((v' 1 : 𝔞) : 𝓞 K) : K) =
          (x' : ℝ) * ι (((v 1 : 𝔞) : 𝓞 K) : K) + ι ((z : 𝓞 K) : K) := by
        simpa [zsmul_eq_mul] using congrArg (fun u : 𝔞 ↦ ι ((u : 𝓞 K) : K)) hscale
      have h2 : (x : ℝ) * (((σ₂ : ℤ) : ℝ) * conjEmb hK ι (((v' 1 : 𝔞) : 𝓞 K) : K)) =
          (x' : ℝ) * (((σ₂ : ℤ) : ℝ) * conjEmb hK ι (((v 1 : 𝔞) : 𝓞 K) : K)) +
            ((σ₂ : ℤ) : ℝ) * conjEmb hK ι ((z : 𝓞 K) : K) := by
        have h := congrArg (fun u : 𝔞 ↦ conjEmb hK ι ((u : 𝓞 K) : K)) hscale
        simp only [Submodule.coe_add, Submodule.coe_smul_of_tower, zsmul_eq_mul, map_add, map_mul,
          map_intCast, Int.cast_natCast, map_natCast] at h
        linarith [congrArg (((σ₂ : ℤ) : ℝ) * ·) h]
      exact (inQuad_iff hK ι σ₂ _).mpr ⟨by nlinarith [hv.one_inQuad.emb_pos, hz.emb_pos],
        by nlinarith [hv.one_inQuad.conjEmb_mul_pos, hz.conjEmb_mul_pos]⟩
    have hv'_quad : IsQuadBasis hK ι σ₂ v' := by
      refine (isQuadBasis_iff hK ι σ₂ _).mpr ⟨by rw [hv'0]; exact hv.one_inQuad, hv'1_quad, ?_⟩
      rw [quadraticBasisDelta_basisTransform hK, map_inv, det_matE, inv_one, Units.val_one,
        Int.cast_one, one_mul]
      exact hv.delta_pos
    by_cases hx'0 : x' = 0
    · have hx1 : x = 1 := by
        have hdvd : (x : ℤ) ∣ y := ⟨n, by linarith⟩
        have hdvd1 : x ∣ Int.gcd (x : ℤ) y := Int.dvd_gcd dvd_rfl hdvd
        rw [hcop] at hdvd1
        exact Nat.eq_one_of_dvd_one hdvd1
      have hz_v'1 : v' 1 = z := by
        have h1 : (1 : ℤ) • v' 1 = z := by simpa [hx1, hx'0] using hscale
        simpa using h1
      refine ⟨[n], ?_, ?_⟩
      · rw [listProdMatE_singleton]; exact hz_v'1
      · intro k hk
        have hk_cases : k = 0 ∨ k = 1 := by simp at hk; omega
        rcases hk_cases with rfl | rfl
        · simpa using hv
        · rw [List.take_succ_cons, List.take_zero, listProdMatE_singleton]; exact hv'_quad
    · have hx'_pos : 0 < x'.toNat := by omega
      have hx'_lt_x : x'.toNat < x := by omega
      have hz_eq' : z = (-(x'.toNat : ℤ)) • v' 0 + (x : ℤ) • v' 1 := by
        have hx'c : (x'.toNat : ℤ) = x' := Int.toNat_of_nonneg hx'_nn
        rw [hx'c, hv'0, hv'1, hz_eq]; dsimp only [x']; module
      have hcop' : Int.gcd (x'.toNat : ℤ) (x : ℤ) = 1 := by
        have hx'c : (x'.toNat : ℤ) = x' := Int.toNat_of_nonneg hx'_nn
        rw [hx'c]
        obtain ⟨u, w_c, huw⟩ := Int.isCoprime_iff_gcd_eq_one.mpr hcop
        exact Int.isCoprime_iff_gcd_eq_one.mp ⟨-w_c, u + w_c * n, by dsimp only [x']; linarith⟩
      obtain ⟨rest, hrest_end, hrest_quad⟩ :=
        ih x'.toNat hx'_lt_x hx'_pos v' (x : ℤ) z hv'_quad hz hz_eq' hcop'
      refine ⟨n :: rest, ?_, ?_⟩
      · rw [listProdMatE_cons, mul_inv_rev, ← basisTransform_mul]
        exact hrest_end
      · intro k hk
        cases k with
        | zero => simpa using hv
        | succ k =>
          have hk' : k ≤ rest.length := Nat.le_of_succ_le_succ hk
          rw [List.take_succ_cons, listProdMatE_cons, mul_inv_rev, ← basisTransform_mul]
          exact hrest_quad k hk'

/-- Existence of a closed unimodular Shintani cone cycle in quadrant
$\sigma_2 \in \mathbb{Z}^\times$ for $(\mathfrak{a}, \varepsilon_+)$. -/
theorem exists_quadConeCycle (hK : Module.finrank ℚ K = 2) (ι : K →+* ℝ)
    {ε : (𝓞 K)ˣ} (hε_pos : 1 < ι ((ε : 𝓞 K) : K))
    (𝔞 : (Ideal (𝓞 K))⁰) (b : Module.Basis (Fin 2) ℤ (𝔞 : Ideal (𝓞 K))) (σ₂ : ℤˣ) :
    ∃ (P₀ : GL (Fin 2) ℤ) (ns : List ℤ),
      0 < ns.length ∧
      (∀ k : ℕ, k < ns.length →
        IsQuadBasis hK ι σ₂
          (basisTransform (basisTransform b P₀) (listProdMatE (ns.take k))⁻¹)) ∧
      unitBasisGL (basisTransform b P₀) (posFundUnit ε) = listProdMatE ns := by
  obtain ⟨P₀, hw_quad, hw_slope⟩ := exists_start_quadBasis hK ι hε_pos 𝔞 b σ₂
  let w := basisTransform b P₀
  let εi : (𝓞 K)ˣ := posFundUnit ε⁻¹
  have hεi_eq : εi = (posFundUnit ε)⁻¹ := posFundUnit_inv ε
  let z : (𝔞 : Ideal (𝓞 K)) := ⟨(εi : 𝓞 K) * (w 0 : 𝓞 K), Ideal.mul_mem_left _ _ (w 0).property⟩
  have hz_quad : inQuad hK ι σ₂ ((z : 𝓞 K) : K) := by
    have hcoe : ((z : 𝓞 K) : K) =
        (((posFundUnit ε ^ (-1 : ℤ) : (𝓞 K)ˣ) : 𝓞 K) : K) *
          (((w 0 : (𝔞 : Ideal (𝓞 K))) : 𝓞 K) : K) := by
      simp [z, εi, hεi_eq]
    rw [hcoe]
    exact inQuad_mul_posFundUnit_zpow hK ι hε_pos hw_quad.zero_inQuad (-1)
  let M_inv : GL (Fin 2) ℤ := unitBasisGL w εi
  have hMinv_det : (M_inv.det : ℤ) = 1 := by
    rw [det_unitBasisGL, norm_posFundUnit]
  have hz_eq : z = M_inv 0 0 • w 0 + M_inv 0 1 • w 1 := by
    apply Subtype.ext
    simpa [z, M_inv, val_unitBasisGL] using mul_basis_zero_eq_unitBasisMatrix w (εi : 𝓞 K)
  have hδ : 0 < ι (((w 0 : (𝔞 : Ideal (𝓞 K))) : 𝓞 K) : K) *
        (((σ₂ : ℤ) : ℝ) * conjEmb hK ι (((w 1 : (𝔞 : Ideal (𝓞 K))) : 𝓞 K) : K)) -
      (((σ₂ : ℤ) : ℝ) * conjEmb hK ι (((w 0 : (𝔞 : Ideal (𝓞 K))) : 𝓞 K) : K)) *
        ι (((w 1 : (𝔞 : Ideal (𝓞 K))) : 𝓞 K) : K) := by
    rw [← isQuadBasis_delta_eq hK ι σ₂ w]
    exact hw_quad.delta_pos
  have hM00_neg : M_inv 0 0 < 0 := by
    have hz1 : ι ((z : 𝓞 K) : K) =
        (M_inv 0 0 : ℝ) * ι (((w 0 : (𝔞 : Ideal (𝓞 K))) : 𝓞 K) : K) +
          (M_inv 0 1 : ℝ) * ι (((w 1 : (𝔞 : Ideal (𝓞 K))) : 𝓞 K) : K) := by
      rw [hz_eq]; simp [zsmul_eq_mul]
    have hz2 : ((σ₂ : ℤ) : ℝ) * conjEmb hK ι ((z : 𝓞 K) : K) =
        (M_inv 0 0 : ℝ) *
            (((σ₂ : ℤ) : ℝ) * conjEmb hK ι (((w 0 : (𝔞 : Ideal (𝓞 K))) : 𝓞 K) : K)) +
          (M_inv 0 1 : ℝ) *
            (((σ₂ : ℤ) : ℝ) * conjEmb hK ι (((w 1 : (𝔞 : Ideal (𝓞 K))) : 𝓞 K) : K)) := by
      rw [hz_eq]
      simp only [Submodule.coe_add, Submodule.coe_smul_of_tower, zsmul_eq_mul, map_add, map_mul,
        map_intCast]; ring
    have hlt := hw_slope
    have hz_coe : ((z : 𝓞 K) : K) = (((posFundUnit ε⁻¹ : (𝓞 K)ˣ) : 𝓞 K) : K) *
        (((w 0 : (𝔞 : Ideal (𝓞 K))) : 𝓞 K) : K) := by simp [z, εi]
    rw [← hz_coe, quadSlope_def, quadSlope_def,
      div_lt_div_iff₀ hw_quad.one_inQuad.emb_pos hz_quad.emb_pos, hz1, hz2] at hlt
    have hmul : (M_inv 0 0 : ℝ) * (ι (((w 0 : (𝔞 : Ideal (𝓞 K))) : 𝓞 K) : K) *
        (((σ₂ : ℤ) : ℝ) * conjEmb hK ι (((w 1 : (𝔞 : Ideal (𝓞 K))) : 𝓞 K) : K)) -
        (((σ₂ : ℤ) : ℝ) * conjEmb hK ι (((w 0 : (𝔞 : Ideal (𝓞 K))) : 𝓞 K) : K)) *
          ι (((w 1 : (𝔞 : Ideal (𝓞 K))) : 𝓞 K) : K)) < 0 := by linarith
    have hR : (M_inv 0 0 : ℝ) < 0 := by nlinarith
    exact_mod_cast hR
  let x : ℕ := (-M_inv 0 0).toNat
  have hx_pos : 0 < x := by omega
  have hx_eq : -(x : ℤ) = M_inv 0 0 := by omega
  have hcop : Int.gcd (x : ℤ) (M_inv 0 1) = 1 := by
    have hdetZ : (M_inv.det : ℤ) = M_inv 0 0 * M_inv 1 1 - M_inv 0 1 * M_inv 1 0 :=
      Matrix.det_fin_two M_inv.val
    rw [hMinv_det] at hdetZ
    have hiscop : IsCoprime (x : ℤ) (M_inv 0 1) :=
      ⟨-M_inv 1 1, -M_inv 1 0, by linear_combination -hdetZ + M_inv 1 1 * hx_eq⟩
    exact Int.isCoprime_iff_gcd_eq_one.mp hiscop
  obtain ⟨ns₀, hns₀_end, hns₀_quad⟩ :=
    exists_euclidean_cone_chain hK ι σ₂ x hx_pos w (M_inv 0 1) z hw_quad hz_quad
      (by rwa [hx_eq]) hcop
  let P_end : GL (Fin 2) ℤ := (listProdMatE ns₀)⁻¹
  let B : GL (Fin 2) ℤ := M_inv * P_end⁻¹
  have hB_det : (B.det : ℤ) = 1 := by
    simp [B, P_end, hMinv_det]
  have hMinv_eq : M_inv = B * P_end := by simp [B]
  have hB_row0 : B 0 0 = 0 ∧ B 0 1 = 1 := by
    have htr : basisTransform w M_inv 0 = basisTransform (basisTransform w P_end) B 0 := by
      rw [basisTransform_mul w P_end B, ← hMinv_eq]
    have hlhs : basisTransform w M_inv 0 = z := by
      rw [basisTransform_apply, ← hz_eq]
    have hrhs : basisTransform (basisTransform w P_end) B 0 =
        B 0 0 • basisTransform w P_end 0 + B 0 1 • basisTransform w P_end 1 :=
      basisTransform_apply _ _ _
    have hpend1 : basisTransform w P_end 1 = z := hns₀_end
    rw [hlhs, hrhs, ← hpend1] at htr
    have h0 := congrArg (fun u ↦ (basisTransform w P_end).repr u 0) htr
    have h1 := congrArg (fun u ↦ (basisTransform w P_end).repr u 1) htr
    simp only [map_add, map_smul, Module.Basis.repr_self, FunLike.coe_add, FunLike.coe_smul,
      Pi.add_apply, Pi.smul_apply, smul_eq_mul, Finsupp.single_apply, Fin.reduceEq, ↓reduceIte,
      mul_one, mul_zero, add_zero, zero_add] at h0 h1
    exact ⟨h0.symm, h1.symm⟩
  have hB10 : B 1 0 = -1 := by
    have hdetB : (B.det : ℤ) = B 0 0 * B 1 1 - B 0 1 * B 1 0 := Matrix.det_fin_two B.val
    rw [hB_det, hB_row0.1, hB_row0.2] at hdetB; linarith
  let n_last : ℤ := B 1 1
  have hB_eq : B = (matE n_last)⁻¹ := by
    apply Matrix.GeneralLinearGroup.ext
    intro i j
    rw [val_matE_inv]
    fin_cases i <;> fin_cases j <;> simp [hB_row0.1, hB_row0.2, hB10, n_last]
  let ns := ns₀ ++ [n_last]
  have hns_prod : listProdMatE ns = listProdMatE ns₀ * matE n_last := by
    simp [ns]
  have hclose : unitBasisGL w (posFundUnit ε) = listProdMatE ns := by
    have hprod_one : unitBasisGL w (posFundUnit ε) * M_inv = 1 := by
      dsimp only [M_inv]
      rw [← unitBasisGL_mul, hεi_eq, mul_inv_cancel]
      apply Units.ext
      simp [val_unitBasisGL, unitBasisMatrix_one]
    have hMinv_inv : listProdMatE ns = M_inv⁻¹ := by
      rw [hMinv_eq, hB_eq, mul_inv_rev, inv_inv, inv_inv, hns_prod]
    rw [hMinv_inv]
    exact eq_inv_of_mul_eq_one_left hprod_one
  refine ⟨P₀, ns, by simp [ns], ?_, hclose⟩
  intro k hk
  have hkle : k ≤ ns₀.length := by simp [ns] at hk; omega
  have htake : ns.take k = ns₀.take k := by
    simp [ns, List.take_append_of_le_length hkle]
  rw [htake]
  exact hns₀_quad k hkle

/-- Partition of the quadrant fundamental domain `PaperLib.NumberTheory.quadFD` into the $L$
unimodular Shintani cones of a closed cycle `ns`. -/
noncomputable def quadFDEquivCones (hK : Module.finrank ℚ K = 2) (ι : K →+* ℝ)
    {ε : (𝓞 K)ˣ} {𝔞 : (Ideal (𝓞 K))⁰} (b : Module.Basis (Fin 2) ℤ (𝔞 : Ideal (𝓞 K)))
    {σ₂ : ℤˣ} {P₀ : GL (Fin 2) ℤ} {ns : List ℤ} (hns_pos : 0 < ns.length)
    (hquad : ∀ k : ℕ, k < ns.length →
      IsQuadBasis hK ι σ₂ (basisTransform (basisTransform b P₀) (listProdMatE (ns.take k))⁻¹))
    (hclose : unitBasisGL (basisTransform b P₀) (posFundUnit ε) = listProdMatE ns) :
    let w := basisTransform b P₀
    (Fin ns.length × (ℕ × ℕ)) ≃ quadFD hK ι ε (𝔞 : Ideal (𝓞 K)) σ₂ (w 0) := by
  dsimp only
  let w := basisTransform b P₀
  let bAt : ℕ → Module.Basis (Fin 2) ℤ (𝔞 : Ideal (𝓞 K)) := fun k ↦
    basisTransform w (listProdMatE (ns.take k))⁻¹
  have hbAt_zero : bAt 0 = w := by simp [bAt]
  have hbAt_step : ∀ k : ℕ, k < ns.length → bAt (k + 1) 0 = bAt k 1 := by
    intro k hk
    have htake : ns.take (k + 1) = ns.take k ++ [ns[k]] := List.take_succ_eq_append_getElem hk
    have htr : bAt (k + 1) = basisTransform (bAt k) (matE ns[k])⁻¹ := by
      dsimp only [bAt]
      rw [htake, listProdMatE_append, listProdMatE_singleton, mul_inv_rev, basisTransform_mul w]
    rw [htr, basisTransform_apply]
    change (((matE ns[k])⁻¹ : GL (Fin 2) ℤ) : Matrix (Fin 2) (Fin 2) ℤ) 0 0 • bAt k 0 +
      (((matE ns[k])⁻¹ : GL (Fin 2) ℤ) : Matrix (Fin 2) (Fin 2) ℤ) 0 1 • bAt k 1 = bAt k 1
    rw [val_matE_inv]; simp
  have hbAt_endK : (((bAt ns.length 0 : (𝔞 : Ideal (𝓞 K))) : 𝓞 K) : K) =
      (((posFundUnit ε⁻¹ : (𝓞 K)ˣ) : 𝓞 K) : K) * (((w 0 : (𝔞 : Ideal (𝓞 K))) : 𝓞 K) : K) := by
    have hbAt_end : ((bAt ns.length 0 : (𝔞 : Ideal (𝓞 K))) : 𝓞 K) =
        ((posFundUnit ε⁻¹ : (𝓞 K)ˣ) : 𝓞 K) * ((w 0 : (𝔞 : Ideal (𝓞 K))) : 𝓞 K) := by
      have hinv_eq : (listProdMatE ns)⁻¹ = unitBasisGL w (posFundUnit ε⁻¹) := by
        refine (eq_inv_of_mul_eq_one_right ?_).symm
        rw [← hclose, ← unitBasisGL_mul, posFundUnit_inv, mul_inv_cancel]
        apply Units.ext
        simp [val_unitBasisGL, unitBasisMatrix_one]
      dsimp only [bAt]
      rw [List.take_length, basisTransform_apply, hinv_eq]
      simpa [val_unitBasisGL] using
        (mul_basis_zero_eq_unitBasisMatrix w ((posFundUnit ε⁻¹ : (𝓞 K)ˣ) : 𝓞 K)).symm
    rw [hbAt_end]; push_cast; rfl
  let sl : ℕ → ℝ := fun k ↦ quadSlope hK ι σ₂ (((bAt k 0 : (𝔞 : Ideal (𝓞 K))) : 𝓞 K) : K)
  have hsl_step : ∀ k : ℕ, k < ns.length → sl k < sl (k + 1) := by
    intro k hk
    dsimp only [sl]
    rw [hbAt_step k hk]
    exact quadSlope_lt_of_isQuadBasis (hquad k hk)
  have hsl_mono : ∀ i j : ℕ, i ≤ j → j ≤ ns.length → sl i ≤ sl j := by
    intro i j hij hj
    induction j with
    | zero =>
      have hi0 : i = 0 := by omega
      rw [hi0]
    | succ j ih =>
      by_cases h : i = j + 1
      · rw [h]
      · exact le_trans (ih (by omega) (by omega)) (hsl_step j (by omega)).le
  have hto : ∀ ipq : Fin ns.length × (ℕ × ℕ),
      (coneSectorEquiv hK ι σ₂ (bAt ipq.1.val) (hquad ipq.1.val ipq.1.isLt) ipq.2).val ∈
        quadFDSet hK ι ε (𝔞 : Ideal (𝓞 K)) σ₂ (w 0) := by
    intro ⟨⟨i, hi⟩, pq⟩
    have hsec := (coneSectorEquiv hK ι σ₂ (bAt i) (hquad i hi) pq).property
    refine (mem_quadFDSet_iff hK ι ε _ σ₂ _ _).mpr ⟨hsec.1, ?_, ?_⟩
    · have h0 := hsl_mono 0 i (Nat.zero_le i) hi.le
      dsimp only [sl] at h0; rw [hbAt_zero] at h0
      exact le_trans h0 hsec.2.1
    · have h1 := hsl_mono (i + 1) ns.length hi le_rfl
      dsimp only [sl] at h1
      rw [hbAt_step i hi, hbAt_endK] at h1
      exact lt_of_lt_of_le hsec.2.2 h1
  refine Equiv.ofBijective
    (fun ipq ↦ ⟨(coneSectorEquiv hK ι σ₂ (bAt ipq.1.val) (hquad ipq.1.val ipq.1.isLt) ipq.2).val,
      hto ipq⟩)
    ⟨?_, ?_⟩
  · intro ⟨⟨i₁, hi₁⟩, pq₁⟩ ⟨⟨i₂, hi₂⟩, pq₂⟩ heq
    have hpt : (coneSectorEquiv hK ι σ₂ (bAt i₁) (hquad i₁ hi₁) pq₁).val =
        (coneSectorEquiv hK ι σ₂ (bAt i₂) (hquad i₂ hi₂) pq₂).val := Subtype.ext_iff.mp heq
    have hsec1 := (coneSectorEquiv hK ι σ₂ (bAt i₁) (hquad i₁ hi₁) pq₁).property
    have hsec2 := (coneSectorEquiv hK ι σ₂ (bAt i₂) (hquad i₂ hi₂) pq₂).property
    have hi_eq : i₁ = i₂ := by
      rcases lt_trichotomy i₁ i₂ with hlt | he | hgt
      · have hle := hsl_mono (i₁ + 1) i₂ hlt hi₂.le
        dsimp only [sl] at hle; rw [hbAt_step i₁ hi₁] at hle
        rw [hpt] at hsec1; linarith [hsec1.2.2, hsec2.2.1]
      · exact he
      · have hle := hsl_mono (i₂ + 1) i₁ hgt hi₁.le
        dsimp only [sl] at hle; rw [hbAt_step i₂ hi₂] at hle
        rw [hpt] at hsec1; linarith [hsec2.2.2, hsec1.2.1]
    subst hi_eq
    have hpq : pq₁ = pq₂ :=
      (coneSectorEquiv hK ι σ₂ (bAt i₁) (hquad i₁ hi₁)).injective (Subtype.ext hpt)
    exact Prod.ext rfl hpq
  · intro ⟨x, hx⟩
    obtain ⟨hx_quad, hlo, hhi⟩ := (mem_quadFDSet_iff hK ι ε _ σ₂ _ _).mp hx
    have hlo' : sl 0 ≤ quadSlope hK ι σ₂ ((x : 𝓞 K) : K) := by
      dsimp only [sl]; rw [hbAt_zero]; exact hlo
    have hhi' : quadSlope hK ι σ₂ ((x : 𝓞 K) : K) < sl ns.length := by
      dsimp only [sl]; rw [hbAt_endK]; exact hhi
    have hex : ∃ i : ℕ, i < ns.length ∧
        sl i ≤ quadSlope hK ι σ₂ ((x : 𝓞 K) : K) ∧
        quadSlope hK ι σ₂ ((x : 𝓞 K) : K) < sl (i + 1) := by
      let S := (Finset.range ns.length).filter
        (fun i ↦ sl i ≤ quadSlope hK ι σ₂ ((x : 𝓞 K) : K))
      have hne : S.Nonempty := ⟨0, Finset.mem_filter.mpr ⟨Finset.mem_range.mpr hns_pos, hlo'⟩⟩
      let i := S.max' hne
      have hi_mem := Finset.mem_filter.mp (S.max'_mem hne)
      have hi_lt : i < ns.length := Finset.mem_range.mp hi_mem.1
      refine ⟨i, hi_lt, hi_mem.2, ?_⟩
      by_contra hnot
      push Not at hnot
      by_cases hlast : i + 1 = ns.length
      · rw [hlast] at hnot; linarith
      · have hmem' : i + 1 ∈ S :=
          Finset.mem_filter.mpr ⟨Finset.mem_range.mpr (by omega), hnot⟩
        have := S.le_max' (i + 1) hmem'
        omega
    obtain ⟨i, hi, h1, h2⟩ := hex
    dsimp only [sl] at h1 h2
    rw [hbAt_step i hi] at h2
    let y : {u : (𝔞 : Ideal (𝓞 K)) // inQuad hK ι σ₂ ((u : 𝓞 K) : K) ∧
        quadSlope hK ι σ₂ (((bAt i 0 : (𝔞 : Ideal (𝓞 K))) : 𝓞 K) : K) ≤
          quadSlope hK ι σ₂ ((u : 𝓞 K) : K) ∧
        quadSlope hK ι σ₂ ((u : 𝓞 K) : K) <
          quadSlope hK ι σ₂ (((bAt i 1 : (𝔞 : Ideal (𝓞 K))) : 𝓞 K) : K)} :=
      ⟨x, hx_quad, h1, h2⟩
    refine ⟨(⟨i, hi⟩, (coneSectorEquiv hK ι σ₂ (bAt i) (hquad i hi)).symm y), ?_⟩
    apply Subtype.ext
    simp [y]

@[simp] lemma quadFDEquivCones_apply (hK : Module.finrank ℚ K = 2) (ι : K →+* ℝ)
    {ε : (𝓞 K)ˣ} {𝔞 : (Ideal (𝓞 K))⁰} (b : Module.Basis (Fin 2) ℤ (𝔞 : Ideal (𝓞 K)))
    {σ₂ : ℤˣ} {P₀ : GL (Fin 2) ℤ} {ns : List ℤ} (hns_pos : 0 < ns.length)
    (hquad : ∀ k : ℕ, k < ns.length →
      IsQuadBasis hK ι σ₂ (basisTransform (basisTransform b P₀) (listProdMatE (ns.take k))⁻¹))
    (hclose : unitBasisGL (basisTransform b P₀) (posFundUnit ε) = listProdMatE ns)
    (ipq : Fin ns.length × (ℕ × ℕ)) :
    ((quadFDEquivCones hK ι b hns_pos hquad hclose ipq).val : 𝓞 K) =
      ((ipq.2.1 + 1 : ℕ) : ℤ) •
          ((basisTransform (basisTransform b P₀) (listProdMatE (ns.take ipq.1.val))⁻¹ 0 :
              (𝔞 : Ideal (𝓞 K))) : 𝓞 K) +
        (ipq.2.2 : ℤ) •
          ((basisTransform (basisTransform b P₀) (listProdMatE (ns.take ipq.1.val))⁻¹ 1 :
              (𝔞 : Ideal (𝓞 K))) : 𝓞 K) := by
  rfl

end ConeSubdivision

end PaperLib.NumberTheory
