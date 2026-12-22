module

public import PaperLib.Geometry.PseudoRiemannian.Curvature
public import TauCeti.LinearAlgebra.BilinearForm.KulkarniNomizu

import Mathlib.LinearAlgebra.BilinearForm.Orthogonal
import TauCeti.LinearAlgebra.BilinearForm.Basic

/-!
# Trace-Free Bilinear Forms, Kulkarni–Nomizu Contractions, and the 4D Lanczos Identity

Linear-algebraic conformal curvature infrastructure on finite-dimensional vector spaces `(V, g)`
equipped with a nondegenerate (possibly indefinite) bilinear form:

1. **Trace-free part (`traceFreePart`)**: projects an arbitrary bilinear form `B` onto
   `ker(g.metricTrace hnd)`, preserving its skew part, annihilating `g`, fixing alternating forms
   away from characteristic `2`, remaining invariant under `c • g`, and vanishing iff `B` is a
   symmetric scalar multiple `(tr_g(B) / dim V) • g`.
2. **Indefinite Kulkarni–Nomizu contraction**: contracting slots `(1, 4)` of `kulkarniNomizu h g`
   against any dual-basis pair yields `(dim V - 2) • h + tr_g(h) • g` without assuming `h.IsSymm`,
   giving injectivity of `h ↦ kulkarniNomizu h g` in characteristic zero when `3 ≤ dim V`.
3. **Pseudo-orthonormal bases**: existence of a `±1`-orthonormal basis on any finite-dimensional
   real space with symmetric nondegenerate `g`.
4. **Algebraic Weyl tensors and 4D Lanczos identity**: `IsAlgebraicWeyl`, `weylQuadContract`
   ($W_{u b m p} W_v{}^{b m p}$), `weylQuadScalar` ($W_{a b m p} W^{a b m p}$), and the 4D identity
   `g.weylQuadContract hnd W = ((1 / 4 : ℝ) * g.weylQuadScalar hnd W) • g` in all signatures.
5. **Lorentzian witnesses**: a 4D Lorentzian algebraic Weyl tensor satisfying the cyclic first
   Bianchi identity with `weylQuadScalar = 48 ≠ 0`, and its 5D extension refuting proportionality
   of `weylQuadContract` to `g` in dimension `5`.

## Main declarations

- `LinearMap.BilinForm.traceFreePart`, `LinearMap.BilinForm.traceFreePart_apply`,
  `LinearMap.BilinForm.metricTrace_traceFreePart`, `LinearMap.BilinForm.traceFreePart_idem`,
  `LinearMap.BilinForm.traceFreePart_sub_swap`, `LinearMap.BilinForm.traceFreePart_of_isAlt`,
  `LinearMap.BilinForm.traceFreePart_smul_metric`, `LinearMap.BilinForm.traceFreePart_eq_zero_iff`.
- `LinearMap.BilinForm.sum_kulkarniNomizu_dualBasis`,
  `LinearMap.BilinForm.sum_kulkarniNomizu_dualBasis_symm`,
  `LinearMap.BilinForm.kulkarniNomizu_eq_zero_iff`,
  `LinearMap.BilinForm.kulkarniNomizu_left_injective`.
- `LinearMap.BilinForm.exists_pseudoOrthonormal_basis`.
- `LinearMap.BilinForm.IsAlgebraicWeyl`, `LinearMap.BilinForm.weylQuadContract`,
  `LinearMap.BilinForm.weylQuadScalar`,
  `LinearMap.BilinForm.weylQuadContract_eq_quarter_weylQuadScalar_smul`,
  `LinearMap.BilinForm.weylQuadContract_apply_eq_quarter_weylQuadScalar_mul`,
  `LinearMap.BilinForm.metricOp_weylQuadContract_eq_quarter_weylQuadScalar_smul_id`.
- `LinearMap.BilinForm.minkowskiForm4`, `LinearMap.BilinForm.lorentzWeylWitness4`,
  `LinearMap.BilinForm.isAlgebraicWeyl_lorentzWeylWitness4`,
  `LinearMap.BilinForm.weylQuadScalar_lorentzWeylWitness4_ne_zero`,
  `LinearMap.BilinForm.minkowskiForm5`, `LinearMap.BilinForm.weylCounterexample5`,
  `LinearMap.BilinForm.isAlgebraicWeyl_weylCounterexample5`,
  `LinearMap.BilinForm.weylQuadContract_weylCounterexample5_ne_smul`.

## References

* Alfonso García-Parrado, *The $\mathcal{C}$-connection and the 4-dimensional Einstein spaces*,
  arXiv:2409.17949 (2024) (source licensed under CC BY 4.0).
-/

public section

open LinearMap (BilinForm)

noncomputable section

namespace LinearMap.BilinForm

section BasisHelpers
variable {K : Type*} [Field K] {V : Type*} [AddCommGroup V] [Module K V]

private theorem dualBasis_smul_metric_apply {ι : Type*} [Finite ι] [DecidableEq ι]
    (g : BilinForm K V) (hnd : g.Nondegenerate) {c : K} (hc : c ≠ 0)
    (hnd' : (c • g).Nondegenerate) (b : Module.Basis ι K V) (i : ι) :
    (c • g).dualBasis hnd' b i = c⁻¹ • g.dualBasis hnd b i := by
  have hsub : hnd' =
      (TauCeti.BilinForm.nondegenerate_smul_iff (IsRegular.of_ne_zero hc)).mpr hnd :=
    Subsingleton.elim _ _
  rw [hsub]; exact b.dualBasis_smul_apply g hnd c hc i

private theorem dualBasis_eq_pseudoOrthonormal_local {ι : Type*} [Finite ι] [DecidableEq ι]
    (g : BilinForm K V) (hnd : g.Nondegenerate) (b : Module.Basis ι K V) (ε : ι → K)
    (hε : ∀ i, ε i ^ 2 = 1) (hb : ∀ i j, g (b i) (b j) = if i = j then ε i else 0) :
    (g.dualBasis hnd b : ι → V) = fun i ↦ ε i • b i := by
  refine (dualBasis_eq_iff hnd b (fun i ↦ ε i • b i)).2 fun i j ↦ ?_
  rw [map_smul, LinearMap.smul_apply, smul_eq_mul, hb i j]
  split_ifs with h1 h2 h2
  · subst h1; simpa only [sq] using hε i
  · exact False.elim (h2 h1.symm)
  · exact False.elim (h1 h2.symm)
  · simp

end BasisHelpers

/-! ### 1. Trace-Free Part of an Arbitrary Bilinear Form -/

section TraceFreePart
variable {K : Type*} [Field K] {V : Type*} [AddCommGroup V] [Module K V] [FiniteDimensional K V]

/-- Scaling a nondegenerate metric `g` by `c ≠ 0` scales `metricTrace` by `c⁻¹`. -/
theorem metricTrace_smul_metric (g : BilinForm K V) (hnd : g.Nondegenerate) {c : K} (hc : c ≠ 0)
    {hnd' : (c • g).Nondegenerate} (B : BilinForm K V) :
    (c • g).metricTrace hnd' B = c⁻¹ * g.metricTrace hnd B := by
  let b := Module.finBasis K V
  rw [metricTrace_eq_sum_dualBasis (c • g) hnd' B b, metricTrace_eq_sum_dualBasis g hnd B b,
    Finset.mul_sum]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  rw [dualBasis_smul_metric_apply g hnd hc hnd' b i, map_smul, LinearMap.smul_apply, smul_eq_mul]

/-- The **trace-free part** `B - (tr_g(B) / dim V) • g` of an arbitrary (not necessarily symmetric)
bilinear form `B` with respect to a nondegenerate bilinear form `g` on a finite-dimensional space
`V`. -/
def traceFreePart (g : BilinForm K V) (hnd : g.Nondegenerate) (B : BilinForm K V) :
    BilinForm K V :=
  B - (g.metricTrace hnd B / (Module.finrank K V : K)) • g

theorem traceFreePart_def (g : BilinForm K V) (hnd : g.Nondegenerate) (B : BilinForm K V) :
    g.traceFreePart hnd B = B - (g.metricTrace hnd B / (Module.finrank K V : K)) • g := by rfl

@[simp, grind =] theorem traceFreePart_apply (g : BilinForm K V) (hnd : g.Nondegenerate)
    (B : BilinForm K V) (u v : V) :
    g.traceFreePart hnd B u v =
      B u v - (g.metricTrace hnd B / (Module.finrank K V : K)) * g u v := by
  simp [traceFreePart_def]

@[simp] theorem traceFreePart_zero (g : BilinForm K V) (hnd : g.Nondegenerate) :
    g.traceFreePart hnd 0 = 0 := by simp [traceFreePart_def]

@[simp] theorem traceFreePart_add (g : BilinForm K V) (hnd : g.Nondegenerate)
    (B₁ B₂ : BilinForm K V) :
    g.traceFreePart hnd (B₁ + B₂) = g.traceFreePart hnd B₁ + g.traceFreePart hnd B₂ := by
  ext u v; simp only [traceFreePart_apply, add_apply, metricTrace_add, add_div]; ring

@[simp] theorem traceFreePart_neg (g : BilinForm K V) (hnd : g.Nondegenerate) (B : BilinForm K V) :
    g.traceFreePart hnd (-B) = -g.traceFreePart hnd B := by
  ext u v; simp only [traceFreePart_apply, neg_apply, metricTrace_neg, neg_div]; ring

@[simp] theorem traceFreePart_sub (g : BilinForm K V) (hnd : g.Nondegenerate)
    (B₁ B₂ : BilinForm K V) :
    g.traceFreePart hnd (B₁ - B₂) = g.traceFreePart hnd B₁ - g.traceFreePart hnd B₂ := by
  ext u v; simp only [traceFreePart_apply, sub_apply, metricTrace_sub, sub_div]; ring

@[simp] theorem traceFreePart_smul (g : BilinForm K V) (hnd : g.Nondegenerate) (c : K)
    (B : BilinForm K V) : g.traceFreePart hnd (c • B) = c • g.traceFreePart hnd B := by
  ext u v
  simp only [traceFreePart_apply, LinearMap.smul_apply, smul_eq_mul, metricTrace_smul,
    mul_div_assoc]; ring

/-- The trace-free part of `g` with respect to itself vanishes whenever `(finrank K V : K) ≠ 0`. -/
@[simp] theorem traceFreePart_self (g : BilinForm K V) (hnd : g.Nondegenerate)
    (hn : (Module.finrank K V : K) ≠ 0) : g.traceFreePart hnd g = 0 := by
  rw [traceFreePart_def, metricTrace_self, div_self hn, one_smul, sub_self]

/-- The metric trace of `g.traceFreePart hnd B` vanishes whenever `(finrank K V : K) ≠ 0`. -/
@[simp] theorem metricTrace_traceFreePart (g : BilinForm K V) (hnd : g.Nondegenerate)
    (B : BilinForm K V) (hn : (Module.finrank K V : K) ≠ 0) :
    g.metricTrace hnd (g.traceFreePart hnd B) = 0 := by
  rw [traceFreePart_def, metricTrace_sub, metricTrace_smul, metricTrace_self,
    div_mul_cancel₀ _ hn, sub_self]

/-- `traceFreePart` is idempotent whenever `(finrank K V : K) ≠ 0`. -/
theorem traceFreePart_idem (g : BilinForm K V) (hnd : g.Nondegenerate) (B : BilinForm K V)
    (hn : (Module.finrank K V : K) ≠ 0) :
    g.traceFreePart hnd (g.traceFreePart hnd B) = g.traceFreePart hnd B := by
  rw [traceFreePart_def, metricTrace_traceFreePart g hnd B hn, zero_div, zero_smul, sub_zero]

/-- If `g` and `B` are symmetric, then `g.traceFreePart hnd B` is symmetric. -/
theorem IsSymm.traceFreePart {g : BilinForm K V} (hg : g.IsSymm) (hnd : g.Nondegenerate)
    {B : BilinForm K V} (hB : B.IsSymm) : (g.traceFreePart hnd B).IsSymm := by
  rw [traceFreePart_def]; exact hB.sub (hg.smul _)

/-- When `g` is symmetric, `traceFreePart` commutes with transposition. -/
theorem traceFreePart_flip {g : BilinForm K V} (hg : g.IsSymm) (hnd : g.Nondegenerate)
    (B : BilinForm K V) : (g.traceFreePart hnd B).flip = g.traceFreePart hnd B.flip := by
  ext u v; simp only [flip_apply, traceFreePart_apply, metricTrace_flip hg hnd B, hg.eq v u]

/-- **Skew-part invariance**: when `g` is symmetric, taking the `g`-trace-free part of `B` leaves
the skew-symmetric difference `B u v - B v u` unchanged. -/
theorem traceFreePart_sub_swap {g : BilinForm K V} (hg : g.IsSymm) (hnd : g.Nondegenerate)
    (B : BilinForm K V) (u v : V) :
    g.traceFreePart hnd B u v - g.traceFreePart hnd B v u = B u v - B v u := by
  simp only [traceFreePart_apply, hg.eq u v]; ring

/-- Away from characteristic `2`, any alternating bilinear form `B` has zero metric trace against a
symmetric nondegenerate bilinear form `g`. -/
theorem metricTrace_eq_zero_of_isAlt [NeZero (2 : K)] {g : BilinForm K V} (hg : g.IsSymm)
    (hnd : g.Nondegenerate) {B : BilinForm K V} (hB : B.IsAlt) : g.metricTrace hnd B = 0 := by
  have hflip : B.flip = -B := by ext u v; exact (hB.neg_eq u v).symm
  have htr := metricTrace_flip hg hnd B; rw [hflip, metricTrace_neg] at htr
  have htwo : (2 : K) * g.metricTrace hnd B = 0 := by linear_combination -htr
  exact (mul_eq_zero.mp htwo).resolve_left (NeZero.ne (2 : K))

/-- Away from characteristic `2`, `traceFreePart` acts as the identity on alternating bilinear
forms when `g` is symmetric. -/
theorem traceFreePart_of_isAlt [NeZero (2 : K)] {g : BilinForm K V} (hg : g.IsSymm)
    (hnd : g.Nondegenerate) {B : BilinForm K V} (hB : B.IsAlt) : g.traceFreePart hnd B = B := by
  rw [traceFreePart_def, metricTrace_eq_zero_of_isAlt hg hnd hB, zero_div, zero_smul, sub_zero]

/-- **Conformal scaling invariance of `traceFreePart`**: rescaling `g` by `c ≠ 0` leaves
`traceFreePart` unchanged. -/
theorem traceFreePart_smul_metric (g : BilinForm K V) (hnd : g.Nondegenerate) {c : K} (hc : c ≠ 0)
    {hnd' : (c • g).Nondegenerate} (B : BilinForm K V) :
    (c • g).traceFreePart hnd' B = g.traceFreePart hnd B := by
  ext u v
  simp only [traceFreePart_apply, LinearMap.smul_apply, smul_eq_mul,
    metricTrace_smul_metric g hnd hc B]
  calc B u v - c⁻¹ * g.metricTrace hnd B / (Module.finrank K V : K) * (c * g u v)
      = B u v - (c⁻¹ * c * g.metricTrace hnd B) / (Module.finrank K V : K) * g u v := by ring
    _ = B u v - g.metricTrace hnd B / (Module.finrank K V : K) * g u v := by
        rw [inv_mul_cancel₀ hc, one_mul]

/-- **Kernel characterization of `traceFreePart`**: for symmetric `g`, the trace-free part of `B`
vanishes if and only if `B` is symmetric and equal to `(tr_g(B) / dim V) • g`. -/
theorem traceFreePart_eq_zero_iff {g : BilinForm K V} (hg : g.IsSymm) (hnd : g.Nondegenerate)
    (B : BilinForm K V) :
    g.traceFreePart hnd B = 0 ↔
      B.IsSymm ∧ B = (g.metricTrace hnd B / (Module.finrank K V : K)) • g := by
  rw [traceFreePart_def, sub_eq_zero]
  exact ⟨fun h ↦ ⟨by rw [h]; exact hg.smul _, h⟩, fun h ↦ h.2⟩

/-- When `(finrank K V : K) ≠ 0`, `g.traceFreePart hnd B = 0` holds if and only if `B` is a scalar
multiple of `g`. -/
theorem traceFreePart_eq_zero_iff_exists_smul (g : BilinForm K V) (hnd : g.Nondegenerate)
    (hn : (Module.finrank K V : K) ≠ 0) (B : BilinForm K V) :
    g.traceFreePart hnd B = 0 ↔ ∃ c : K, B = c • g := by
  refine ⟨fun h ↦ ⟨g.metricTrace hnd B / (Module.finrank K V : K),
    sub_eq_zero.mp (traceFreePart_def g hnd B ▸ h)⟩, ?_⟩
  rintro ⟨c, rfl⟩; rw [traceFreePart_smul, traceFreePart_self g hnd hn, smul_zero]

end TraceFreePart

/-! ### 2. Indefinite Contraction and Injectivity of Kulkarni–Nomizu -/

section KulkarniNomizuTrace
variable {K : Type*} [Field K] {V : Type*} [AddCommGroup V] [Module K V] [FiniteDimensional K V]

/-- **Indefinite contraction of the Kulkarni–Nomizu product**: for any nondegenerate `g`, any
(not necessarily symmetric) bilinear form `h`, and any finite basis `b`, contracting the outer
slots `(1, 4)` of `kulkarniNomizu h g` against `(g.dualBasis hnd b, b)` yields
`((dim V - 2) * h u v + tr_g(h) * g u v)`. -/
theorem sum_kulkarniNomizu_dualBasis {ι : Type*} [Fintype ι] [DecidableEq ι]
    (g : BilinForm K V) (hnd : g.Nondegenerate) (h : BilinForm K V)
    (b : Module.Basis ι K V) (u v : V) :
    ∑ i, kulkarniNomizu h g (g.dualBasis hnd b i) u v (b i) =
      ((Module.finrank K V : K) - 2) * h u v + g.metricTrace hnd h * g u v := by
  let d := g.dualBasis hnd b
  have hrepr_b (i : ι) : g (d i) v = b.repr v i := by
    conv_lhs => rw [← b.sum_repr v]
    simp only [map_sum, map_smul, smul_eq_mul, d, apply_dualBasis_left, mul_ite, mul_one, mul_zero,
      Finset.sum_ite_eq', Finset.mem_univ, ite_true]
  have hsum1 : ∑ i, h (d i) (b i) * g u v = g.metricTrace hnd h * g u v := by
    rw [← Finset.sum_mul, ← metricTrace_eq_sum_dualBasis g hnd h b]
  have hsum2 : ∑ i, h u v * g (d i) (b i) = (Module.finrank K V : K) * h u v := by
    simp only [d, apply_dualBasis_left, ↓reduceIte, Finset.sum_const, Finset.card_univ,
      nsmul_eq_mul, Module.finrank_eq_card_basis b]; ring
  have hsum3 : ∑ i, h (d i) v * g u (b i) = h u v := by
    calc ∑ i, h (d i) v * g u (b i)
        = ∑ i, d.repr u i * h (d i) v := Finset.sum_congr rfl fun i _ ↦ by
            dsimp only [d]; rw [dualBasis_repr_apply, mul_comm]
      _ = h (∑ i, d.repr u i • d i) v := by
          simp only [map_sum, map_smul, LinearMap.sum_apply, LinearMap.smul_apply, smul_eq_mul]
      _ = h u v := by rw [d.sum_repr u]
  have hsum4 : ∑ i, h u (b i) * g (d i) v = h u v := by
    calc ∑ i, h u (b i) * g (d i) v
        = ∑ i, b.repr v i * h u (b i) :=
          Finset.sum_congr rfl fun i _ ↦ by rw [hrepr_b i, mul_comm]
      _ = h u (∑ i, b.repr v i • b i) := by simp only [map_sum, map_smul, smul_eq_mul]
      _ = h u v := by rw [b.sum_repr v]
  simp only [kulkarniNomizu_apply, Finset.sum_sub_distrib, Finset.sum_add_distrib]
  change (∑ i, h (d i) (b i) * g u v) + (∑ i, h u v * g (d i) (b i)) -
    (∑ i, h (d i) v * g u (b i)) - (∑ i, h u (b i) * g (d i) v) = _
  rw [hsum1, hsum2, hsum3, hsum4]; ring

/-- Symmetric-slot variant of `sum_kulkarniNomizu_dualBasis` for symmetric `g`. -/
theorem sum_kulkarniNomizu_dualBasis_symm {ι : Type*} [Fintype ι] [DecidableEq ι]
    {g : BilinForm K V} (hg : g.IsSymm) (hnd : g.Nondegenerate) (h : BilinForm K V)
    (b : Module.Basis ι K V) (u v : V) :
    ∑ i, kulkarniNomizu h g (b i) u v (g.dualBasis hnd b i) =
      ((Module.finrank K V : K) - 2) * h u v + g.metricTrace hnd h * g u v := by
  simpa only [dualBasis_dualBasis hnd hg b] using
    sum_kulkarniNomizu_dualBasis g hnd h (g.dualBasis hnd b) u v

/-- Pseudo-orthonormal contraction of `kulkarniNomizu h g`. -/
theorem sum_kulkarniNomizu_pseudoOrthonormal {ι : Type*} [Fintype ι] [DecidableEq ι]
    (g : BilinForm K V) (hnd : g.Nondegenerate) (h : BilinForm K V)
    (b : Module.Basis ι K V) (ε : ι → K) (hε : ∀ i, ε i ^ 2 = 1)
    (hb : ∀ i j, g (b i) (b j) = if i = j then ε i else 0) (u v : V) :
    ∑ i, ε i * kulkarniNomizu h g (b i) u v (b i) =
      ((Module.finrank K V : K) - 2) * h u v + g.metricTrace hnd h * g u v := by
  have hd := dualBasis_eq_pseudoOrthonormal_local g hnd b ε hε hb
  rw [← sum_kulkarniNomizu_dualBasis g hnd h b u v]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  rw [congrFun hd i, map_smul, LinearMap.smul_apply, LinearMap.smul_apply, LinearMap.smul_apply,
    smul_eq_mul]

/-- **Vanishing of `kulkarniNomizu h g` in dimension `≥ 3`**: over a field of characteristic zero,
for any nondegenerate bilinear form `g` on a space of dimension at least `3` and any (not
necessarily symmetric) bilinear form `h`, `kulkarniNomizu h g = 0 ↔ h = 0`. -/
theorem kulkarniNomizu_eq_zero_iff [CharZero K] {g : BilinForm K V} (hnd : g.Nondegenerate)
    (hn : 3 ≤ Module.finrank K V) {h : BilinForm K V} :
    kulkarniNomizu h g = 0 ↔ h = 0 := by
  refine ⟨fun hzero ↦ ?_, fun hh ↦ by rw [hh, map_zero, LinearMap.zero_apply]⟩
  let b := Module.finBasis K V
  have hlin : ((Module.finrank K V : K) - 2) • h + g.metricTrace hnd h • g = 0 := by
    ext u v
    have hsum := sum_kulkarniNomizu_dualBasis g hnd h b u v; rw [hzero] at hsum
    simpa only [LinearMap.zero_apply, Finset.sum_const_zero, add_apply, LinearMap.smul_apply,
      smul_eq_mul] using hsum.symm
  have htr0 := congrArg (g.metricTrace hnd) hlin
  rw [metricTrace_add, metricTrace_smul, metricTrace_smul, metricTrace_self,
    metricTrace_zero] at htr0
  have hfac : 2 * ((Module.finrank K V : K) - 1) * g.metricTrace hnd h = 0 := by
    linear_combination htr0
  have hn1 : (Module.finrank K V : K) - 1 ≠ 0 := by
    rw [sub_ne_zero]; exact_mod_cast (by omega : Module.finrank K V ≠ 1)
  have hn2 : (Module.finrank K V : K) - 2 ≠ 0 := by
    rw [sub_ne_zero]; exact_mod_cast (by omega : Module.finrank K V ≠ 2)
  have htr_eq : g.metricTrace hnd h = 0 :=
    (mul_eq_zero.mp hfac).resolve_left (mul_ne_zero two_ne_zero hn1)
  rw [htr_eq, zero_smul, add_zero] at hlin
  exact (smul_eq_zero.mp hlin).resolve_left hn2

/-- Injectivity of `h ↦ kulkarniNomizu h g` in characteristic zero when `3 ≤ finrank K V`. -/
theorem kulkarniNomizu_left_injective [CharZero K] {g : BilinForm K V} (hnd : g.Nondegenerate)
    (hn : 3 ≤ Module.finrank K V) :
    Function.Injective (fun h : BilinForm K V ↦ kulkarniNomizu h g) := by
  intro h₁ h₂ heq
  have hsub : kulkarniNomizu (h₁ - h₂) g = 0 := by
    ext x y z w; have hpt := congr($heq x y z w)
    simp only [kulkarniNomizu_apply, sub_apply, LinearMap.zero_apply] at hpt ⊢
    linear_combination hpt
  exact sub_eq_zero.mp ((kulkarniNomizu_eq_zero_iff hnd hn).mp hsub)

end KulkarniNomizuTrace

/-! ### 3. Pseudo-Orthonormal Basis Existence over `ℝ` -/

section PseudoOrthonormalBasis

/-- Every finite-dimensional real vector space equipped with a symmetric nondegenerate bilinear
form `g` admits a **pseudo-orthonormal basis** `b` with sign vector `ε : Fin (finrank ℝ V) → ℝ`
satisfying `ε i ^ 2 = 1` and `g (b i) (b j) = if i = j then ε i else 0`. -/
theorem exists_pseudoOrthonormal_basis {V : Type*} [AddCommGroup V] [Module ℝ V]
    [FiniteDimensional ℝ V] {g : BilinForm ℝ V} (hg : g.IsSymm) (hnd : g.Nondegenerate) :
    ∃ (b : Module.Basis (Fin (Module.finrank ℝ V)) ℝ V) (ε : Fin (Module.finrank ℝ V) → ℝ),
      (∀ i, ε i ^ 2 = 1) ∧ ∀ i j, g (b i) (b j) = if i = j then ε i else 0 := by
  have : Invertible (2 : ℝ) := invertibleOfNonzero two_ne_zero
  obtain ⟨b₀, hb₀⟩ := exists_orthogonal_basis (isSymm_iff.mp hg)
  have hne (i : Fin (Module.finrank ℝ V)) : g (b₀ i) (b₀ i) ≠ 0 :=
    iIsOrtho.not_isOrtho_basis_self_of_nondegenerate hb₀ hnd i
  have hsqrt_ne (i : Fin (Module.finrank ℝ V)) : √|g (b₀ i) (b₀ i)| ≠ 0 :=
    (Real.sqrt_pos.mpr (abs_pos.mpr (hne i))).ne'
  let c (i : Fin (Module.finrank ℝ V)) : ℝˣ :=
    Units.mk0 (√|g (b₀ i) (b₀ i)|)⁻¹ (inv_ne_zero (hsqrt_ne i))
  let b : Module.Basis (Fin (Module.finrank ℝ V)) ℝ V := b₀.unitsSMul c
  let ε (i : Fin (Module.finrank ℝ V)) : ℝ := if 0 < g (b₀ i) (b₀ i) then 1 else -1
  refine ⟨b, ε, fun i ↦ ?_, fun i j ↦ ?_⟩
  · dsimp only [ε]; split_ifs <;> norm_num
  · simp only [b, Module.Basis.unitsSMul_apply, c, Units.smul_def, Units.val_mk0, map_smul,
      LinearMap.smul_apply, smul_eq_mul]
    by_cases hij : i = j
    · subst hij; simp only [↓reduceIte]
      have hsq : √|g (b₀ i) (b₀ i)| * √|g (b₀ i) (b₀ i)| = |g (b₀ i) (b₀ i)| :=
        Real.mul_self_sqrt (abs_nonneg _)
      have hcalc : (√|g (b₀ i) (b₀ i)|)⁻¹ * ((√|g (b₀ i) (b₀ i)|)⁻¹ * g (b₀ i) (b₀ i)) =
          |g (b₀ i) (b₀ i)|⁻¹ * g (b₀ i) (b₀ i) := by rw [← mul_assoc, ← mul_inv, hsq]
      rw [hcalc]; dsimp only [ε]
      split_ifs with hpos
      · rw [abs_of_pos hpos, inv_mul_cancel₀ hpos.ne']
      · have hneg : g (b₀ i) (b₀ i) < 0 := lt_of_le_of_ne (not_lt.mp hpos) (hne i)
        rw [abs_of_neg hneg, inv_neg, neg_mul, inv_mul_cancel₀ (hne i)]
    · simp only [hij, ↓reduceIte, hb₀ hij, mul_zero]

end PseudoOrthonormalBasis

/-! ### 4. Algebraic Weyl Tensors and the 4D Lanczos Quadratic Identity -/

section AlgebraicWeyl
variable {K : Type*} [Field K] {V : Type*} [AddCommGroup V] [Module K V] [FiniteDimensional K V]

/-- A quadrilinear form `W : V →ₗ[K] V →ₗ[K] V →ₗ[K] V →ₗ[K] K` is an **algebraic Weyl tensor**
with respect to a nondegenerate bilinear form `g` if it is antisymmetric in its first pair of
slots, antisymmetric in its last pair of slots, symmetric under interchanging the two pairs, and
has vanishing `(1, 4)`-metric trace `tr_g((x, y) ↦ W(x, u, v, y)) = 0` for all `u, v : V`. -/
def IsAlgebraicWeyl (g : BilinForm K V) (hnd : g.Nondegenerate)
    (W : V →ₗ[K] V →ₗ[K] V →ₗ[K] V →ₗ[K] K) : Prop :=
  (∀ u v w z, W u v w z = -W v u w z) ∧ (∀ u v w z, W u v w z = -W u v z w) ∧
    (∀ u v w z, W u v w z = W w z u v) ∧ ∀ u v, g.metricTrace hnd ((W.flip u).flip v) = 0

theorem isAlgebraicWeyl_def (g : BilinForm K V) (hnd : g.Nondegenerate)
    (W : V →ₗ[K] V →ₗ[K] V →ₗ[K] V →ₗ[K] K) :
    g.IsAlgebraicWeyl hnd W ↔
      (∀ u v w z, W u v w z = -W v u w z) ∧ (∀ u v w z, W u v w z = -W u v z w) ∧
        (∀ u v w z, W u v w z = W w z u v) ∧ ∀ u v, g.metricTrace hnd ((W.flip u).flip v) = 0 :=
  Iff.rfl

@[simp, grind =] theorem isAlgebraicWeyl_iff (g : BilinForm K V) (hnd : g.Nondegenerate)
    (W : V →ₗ[K] V →ₗ[K] V →ₗ[K] V →ₗ[K] K) :
    g.IsAlgebraicWeyl hnd W ↔
      (∀ u v w z, W u v w z = -W v u w z) ∧ (∀ u v w z, W u v w z = -W u v z w) ∧
        (∀ u v w z, W u v w z = W w z u v) ∧ ∀ u v, g.metricTrace hnd ((W.flip u).flip v) = 0 :=
  Iff.rfl

namespace IsAlgebraicWeyl
variable {g : BilinForm K V} {hnd : g.Nondegenerate} {W : V →ₗ[K] V →ₗ[K] V →ₗ[K] V →ₗ[K] K}

/-- First-pair antisymmetry of an algebraic Weyl tensor. -/
theorem antisymm_first (hW : g.IsAlgebraicWeyl hnd W) (u v w z : V) :
    W u v w z = -W v u w z := hW.1 u v w z

/-- Last-pair antisymmetry of an algebraic Weyl tensor. -/
theorem antisymm_last (hW : g.IsAlgebraicWeyl hnd W) (u v w z : V) :
    W u v w z = -W u v z w := hW.2.1 u v w z

/-- Pair-interchange symmetry of an algebraic Weyl tensor. -/
theorem swap_pairs (hW : g.IsAlgebraicWeyl hnd W) (u v w z : V) :
    W u v w z = W w z u v := hW.2.2.1 u v w z

/-- Vanishing of the `(1, 4)`-metric trace of an algebraic Weyl tensor. -/
theorem metricTrace_eq_zero (hW : g.IsAlgebraicWeyl hnd W) (u v : V) :
    g.metricTrace hnd ((W.flip u).flip v) = 0 := hW.2.2.2 u v

/-- Away from characteristic `2`, an algebraic Weyl tensor vanishes when its first two arguments
coincide. -/
theorem self_first [NeZero (2 : K)] (hW : g.IsAlgebraicWeyl hnd W) (u w z : V) : W u u w z = 0 := by
  have h2 : (2 : K) * W u u w z = 0 := by linear_combination hW.antisymm_first u u w z
  exact (mul_eq_zero.mp h2).resolve_left (NeZero.ne (2 : K))

/-- Away from characteristic `2`, an algebraic Weyl tensor vanishes when its last two arguments
coincide. -/
theorem self_last [NeZero (2 : K)] (hW : g.IsAlgebraicWeyl hnd W) (u v w : V) : W u v w w = 0 := by
  have h2 : (2 : K) * W u v w w = 0 := by linear_combination hW.antisymm_last u v w w
  exact (mul_eq_zero.mp h2).resolve_left (NeZero.ne (2 : K))

/-- Scalar multiples of algebraic Weyl tensors remain algebraic Weyl tensors. -/
theorem smul (hW : g.IsAlgebraicWeyl hnd W) (c : K) : g.IsAlgebraicWeyl hnd (c • W) := by
  refine ⟨fun u v w z ↦ ?_, fun u v w z ↦ ?_, fun u v w z ↦ ?_, fun u v ↦ ?_⟩
  · simp only [LinearMap.smul_apply, smul_eq_mul, hW.antisymm_first u v w z, mul_neg]
  · simp only [LinearMap.smul_apply, smul_eq_mul, hW.antisymm_last u v w z, mul_neg]
  · simp only [LinearMap.smul_apply, smul_eq_mul, hW.swap_pairs u v w z]
  · have hslice : (((c • W).flip u).flip v) = c • ((W.flip u).flip v) := by ext x y; rfl
    rw [hslice, metricTrace_smul, hW.metricTrace_eq_zero u v, mul_zero]

end IsAlgebraicWeyl

/-- The zero quadrilinear form is an algebraic Weyl tensor with respect to any nondegenerate
bilinear form `g`. -/
theorem isAlgebraicWeyl_zero (g : BilinForm K V) (hnd : g.Nondegenerate) :
    g.IsAlgebraicWeyl hnd 0 :=
  ⟨fun _ _ _ _ ↦ by simp, fun _ _ _ _ ↦ by simp, fun _ _ _ _ ↦ rfl,
    fun _ _ ↦ metricTrace_zero g hnd⟩

/-- Conformal invariance of `IsAlgebraicWeyl` under rescaling `g` by `c ≠ 0`. -/
theorem isAlgebraicWeyl_smul_metric_iff (g : BilinForm K V) (hnd : g.Nondegenerate) {c : K}
    (hc : c ≠ 0) {hnd' : (c • g).Nondegenerate} (W : V →ₗ[K] V →ₗ[K] V →ₗ[K] V →ₗ[K] K) :
    (c • g).IsAlgebraicWeyl hnd' W ↔ g.IsAlgebraicWeyl hnd W := by
  simp only [isAlgebraicWeyl_iff, metricTrace_smul_metric g hnd hc, mul_eq_zero,
    inv_eq_zero, hc, false_or]

/-- Dual-basis trace-vanishing identity for an algebraic Weyl tensor `W`. -/
theorem sum_dualBasis_eq_zero_of_isAlgebraicWeyl {ι : Type*} [Fintype ι] [DecidableEq ι]
    {g : BilinForm K V} {hnd : g.Nondegenerate} {W : V →ₗ[K] V →ₗ[K] V →ₗ[K] V →ₗ[K] K}
    (hW : g.IsAlgebraicWeyl hnd W) (b : Module.Basis ι K V) (u v : V) :
    ∑ i, W (g.dualBasis hnd b i) u v (b i) = 0 := by
  simpa only [metricTrace_eq_sum_dualBasis g hnd ((W.flip u).flip v) b, LinearMap.flip_apply] using
    hW.metricTrace_eq_zero u v

/-- Pseudo-orthonormal trace-vanishing identity for an algebraic Weyl tensor `W`. -/
theorem sum_pseudoOrthonormal_eq_zero_of_isAlgebraicWeyl {ι : Type*} [Fintype ι] [DecidableEq ι]
    {g : BilinForm K V} {hnd : g.Nondegenerate} {W : V →ₗ[K] V →ₗ[K] V →ₗ[K] V →ₗ[K] K}
    (hW : g.IsAlgebraicWeyl hnd W) (b : Module.Basis ι K V) (ε : ι → K) (hε : ∀ i, ε i ^ 2 = 1)
    (hb : ∀ i j, g (b i) (b j) = if i = j then ε i else 0) (u v : V) :
    ∑ i, ε i * W (b i) u v (b i) = 0 := by
  simpa only [metricTrace_eq_sum_pseudoOrthonormal g hnd ((W.flip u).flip v) b ε hε hb,
    LinearMap.flip_apply] using hW.metricTrace_eq_zero u v

/-- **Basis-free quadratic contraction** `weylQuadContract g hnd W : BilinForm K V` of a
`(0, 4)`-tensor `W` against nondegenerate `g`, representing $W_{u b m p} W_v{}^{b m p}$ and equal
in every finite basis `b` to
`∑ i, ∑ j, ∑ k, W u (d i) (d j) (d k) * W v (b i) (b j) (b k)` where `d = g.dualBasis hnd b`. -/
def weylQuadContract (g : BilinForm K V) (hnd : g.Nondegenerate)
    (W : V →ₗ[K] V →ₗ[K] V →ₗ[K] V →ₗ[K] K) : BilinForm K V :=
  let b := Module.finBasis K V; let d := g.dualBasis hnd b
  ∑ i, ∑ j, ∑ k, (((W.flip (d i)).flip (d j)).flip (d k)).smulRight
    (((W.flip (b i)).flip (b j)).flip (b k))

theorem weylQuadContract_def (g : BilinForm K V) (hnd : g.Nondegenerate)
    (W : V →ₗ[K] V →ₗ[K] V →ₗ[K] V →ₗ[K] K) :
    g.weylQuadContract hnd W =
      let b := Module.finBasis K V; let d := g.dualBasis hnd b
      ∑ i, ∑ j, ∑ k, (((W.flip (d i)).flip (d j)).flip (d k)).smulRight
        (((W.flip (b i)).flip (b j)).flip (b k)) := by rfl

private theorem sum_dualBasis_smulRight_eq {ι₁ ι₂ : Type*} [Fintype ι₁] [DecidableEq ι₁]
    [Fintype ι₂] [DecidableEq ι₂] (g : BilinForm K V) (hnd : g.Nondegenerate)
    (f₁ f₂ : Module.Dual K V) (b₁ : Module.Basis ι₁ K V) (b₂ : Module.Basis ι₂ K V) :
    ∑ i, f₁ (g.dualBasis hnd b₁ i) * f₂ (b₁ i) = ∑ j, f₁ (g.dualBasis hnd b₂ j) * f₂ (b₂ j) := by
  have h1 := metricTrace_eq_sum_dualBasis g hnd (f₁.smulRight f₂) b₁
  have h2 := metricTrace_eq_sum_dualBasis g hnd (f₁.smulRight f₂) b₂
  simpa only [LinearMap.smulRight_apply, LinearMap.smul_apply, smul_eq_mul] using h1.symm.trans h2

/-- Evaluation of `weylQuadContract` in any finite basis `b` and its `g`-dual basis
`g.dualBasis hnd b`. -/
theorem weylQuadContract_eq_sum_dualBasis {ι : Type*} [Fintype ι] [DecidableEq ι]
    (g : BilinForm K V) (hnd : g.Nondegenerate)
    (W : V →ₗ[K] V →ₗ[K] V →ₗ[K] V →ₗ[K] K) (b : Module.Basis ι K V) (u v : V) :
    g.weylQuadContract hnd W u v =
      ∑ i, ∑ j, ∑ k,
        W u (g.dualBasis hnd b i) (g.dualBasis hnd b j) (g.dualBasis hnd b k) *
          W v (b i) (b j) (b k) := by
  let b₀ := Module.finBasis K V; let d₀ := g.dualBasis hnd b₀; let d := g.dualBasis hnd b
  have hlhs : g.weylQuadContract hnd W u v =
      ∑ i, ∑ j, ∑ k, W u (d₀ i) (d₀ j) (d₀ k) * W v (b₀ i) (b₀ j) (b₀ k) := by
    rw [weylQuadContract_def]
    simp only [LinearMap.sum_apply, LinearMap.smulRight_apply, LinearMap.smul_apply,
      LinearMap.flip_apply, smul_eq_mul]; rfl
  rw [hlhs]
  have hstep3 (x₁ y₁ x₂ y₂ : V) :
      ∑ k, W u x₁ x₂ (d₀ k) * W v y₁ y₂ (b₀ k) = ∑ k, W u x₁ x₂ (d k) * W v y₁ y₂ (b k) :=
    sum_dualBasis_smulRight_eq g hnd (W u x₁ x₂) (W v y₁ y₂) b₀ b
  have hstep2 (x₁ y₁ x₃ y₃ : V) :
      ∑ j, W u x₁ (d₀ j) x₃ * W v y₁ (b₀ j) y₃ = ∑ j, W u x₁ (d j) x₃ * W v y₁ (b j) y₃ :=
    sum_dualBasis_smulRight_eq g hnd ((W u x₁).flip x₃) ((W v y₁).flip y₃) b₀ b
  have hstep1 (x₂ y₂ x₃ y₃ : V) :
      ∑ i, W u (d₀ i) x₂ x₃ * W v (b₀ i) y₂ y₃ = ∑ i, W u (d i) x₂ x₃ * W v (b i) y₂ y₃ :=
    sum_dualBasis_smulRight_eq g hnd (((W u).flip x₂).flip x₃) (((W v).flip y₂).flip y₃) b₀ b
  have h23 (i) : ∑ j, ∑ k, W u (d₀ i) (d₀ j) (d₀ k) * W v (b₀ i) (b₀ j) (b₀ k) =
      ∑ k, ∑ j, W u (d₀ i) (d j) (d k) * W v (b₀ i) (b j) (b k) :=
    (Finset.sum_congr rfl fun j _ ↦ hstep3 _ _ _ _).trans
      (Finset.sum_comm.trans (Finset.sum_congr rfl fun k _ ↦ hstep2 _ _ _ _))
  refine (Finset.sum_congr rfl fun i _ ↦ h23 i).trans (Finset.sum_comm.trans ?_)
  refine (Finset.sum_congr rfl fun k _ ↦ Finset.sum_comm.trans
    (Finset.sum_congr rfl fun j _ ↦ hstep1 _ _ _ _)).trans ?_
  exact Finset.sum_comm.trans ((Finset.sum_congr rfl fun _ _ ↦ Finset.sum_comm).trans
    Finset.sum_comm)

/-- For symmetric `g`, `weylQuadContract g hnd W` is symmetric for every quadrilinear form `W`. -/
theorem weylQuadContract_comm {g : BilinForm K V} (hg : g.IsSymm) (hnd : g.Nondegenerate)
    (W : V →ₗ[K] V →ₗ[K] V →ₗ[K] V →ₗ[K] K) (u v : V) :
    g.weylQuadContract hnd W u v = g.weylQuadContract hnd W v u := by
  let b := Module.finBasis K V
  rw [weylQuadContract_eq_sum_dualBasis g hnd W b u v,
    weylQuadContract_eq_sum_dualBasis g hnd W (g.dualBasis hnd b) v u]
  simp only [dualBasis_dualBasis hnd hg b, mul_comm]

/-- `IsSymm` wrapper for `weylQuadContract` when `g` is symmetric. -/
theorem weylQuadContract_isSymm {g : BilinForm K V} (hg : g.IsSymm) (hnd : g.Nondegenerate)
    (W : V →ₗ[K] V →ₗ[K] V →ₗ[K] V →ₗ[K] K) : (g.weylQuadContract hnd W).IsSymm :=
  ⟨weylQuadContract_comm hg hnd W⟩

/-- Pseudo-orthonormal basis formula for `weylQuadContract`: if
`g (b i) (b j) = if i = j then ε i else 0` with `ε i ^ 2 = 1`, then `weylQuadContract` equals
`∑ i, ∑ j, ∑ k, ε i * ε j * ε k * W u (b i) (b j) (b k) * W v (b i) (b j) (b k)`. -/
theorem weylQuadContract_eq_sum_pseudoOrthonormal {ι : Type*} [Fintype ι] [DecidableEq ι]
    (g : BilinForm K V) (hnd : g.Nondegenerate)
    (W : V →ₗ[K] V →ₗ[K] V →ₗ[K] V →ₗ[K] K) (b : Module.Basis ι K V) (ε : ι → K)
    (hε : ∀ i, ε i ^ 2 = 1) (hb : ∀ i j, g (b i) (b j) = if i = j then ε i else 0) (u v : V) :
    g.weylQuadContract hnd W u v =
      ∑ i, ∑ j, ∑ k, ε i * ε j * ε k * W u (b i) (b j) (b k) * W v (b i) (b j) (b k) := by
  have hd := dualBasis_eq_pseudoOrthonormal_local g hnd b ε hε hb
  rw [weylQuadContract_eq_sum_dualBasis g hnd W b u v]
  refine Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun j _ ↦
    Finset.sum_congr rfl fun k _ ↦ ?_
  rw [congrFun hd i, congrFun hd j, congrFun hd k]
  simp only [map_smul, LinearMap.smul_apply, smul_eq_mul]; ring

@[simp] theorem weylQuadContract_zero (g : BilinForm K V) (hnd : g.Nondegenerate) :
    g.weylQuadContract hnd 0 = 0 := by
  ext u v; rw [weylQuadContract_eq_sum_dualBasis g hnd 0 (Module.finBasis K V) u v]; simp

@[simp] theorem weylQuadContract_neg (g : BilinForm K V) (hnd : g.Nondegenerate)
    (W : V →ₗ[K] V →ₗ[K] V →ₗ[K] V →ₗ[K] K) :
    g.weylQuadContract hnd (-W) = g.weylQuadContract hnd W := by
  ext u v
  rw [weylQuadContract_eq_sum_dualBasis g hnd (-W) (Module.finBasis K V) u v,
    weylQuadContract_eq_sum_dualBasis g hnd W (Module.finBasis K V) u v]
  simp only [LinearMap.neg_apply, neg_mul_neg]

@[simp] theorem weylQuadContract_smul (g : BilinForm K V) (hnd : g.Nondegenerate) (c : K)
    (W : V →ₗ[K] V →ₗ[K] V →ₗ[K] V →ₗ[K] K) :
    g.weylQuadContract hnd (c • W) = (c ^ 2) • g.weylQuadContract hnd W := by
  ext u v
  simp only [LinearMap.smul_apply, smul_eq_mul,
    weylQuadContract_eq_sum_dualBasis g hnd _ (Module.finBasis K V) u v, Finset.mul_sum]
  exact Finset.sum_congr rfl fun _ _ ↦ Finset.sum_congr rfl fun _ _ ↦
    Finset.sum_congr rfl fun _ _ ↦ by ring

/-- Scaling law of `weylQuadContract` under rescaling `g` by `c ≠ 0` at fixed `(0, 4)`-tensor
`W`. -/
theorem weylQuadContract_smul_metric (g : BilinForm K V) (hnd : g.Nondegenerate) {c : K}
    (hc : c ≠ 0) {hnd' : (c • g).Nondegenerate} (W : V →ₗ[K] V →ₗ[K] V →ₗ[K] V →ₗ[K] K) :
    (c • g).weylQuadContract hnd' W = (c ^ 3)⁻¹ • g.weylQuadContract hnd W := by
  let b := Module.finBasis K V; ext u v
  simp only [LinearMap.smul_apply, smul_eq_mul, weylQuadContract_eq_sum_dualBasis _ _ W b u v,
    Finset.mul_sum]
  refine Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun j _ ↦
    Finset.sum_congr rfl fun k _ ↦ ?_
  rw [dualBasis_smul_metric_apply g hnd hc hnd' b i,
    dualBasis_smul_metric_apply g hnd hc hnd' b j,
    dualBasis_smul_metric_apply g hnd hc hnd' b k]
  simp only [map_smul, LinearMap.smul_apply, smul_eq_mul]; ring

/-- Joint scaling law of `weylQuadContract` under `(c • g)` (`c ≠ 0`) and `(d • W)`. -/
theorem weylQuadContract_smul_metric_smul (g : BilinForm K V) (hnd : g.Nondegenerate) {c : K}
    (hc : c ≠ 0) {hnd' : (c • g).Nondegenerate} (d : K)
    (W : V →ₗ[K] V →ₗ[K] V →ₗ[K] V →ₗ[K] K) :
    (c • g).weylQuadContract hnd' (d • W) = (d ^ 2 / c ^ 3) • g.weylQuadContract hnd W := by
  rw [weylQuadContract_smul, weylQuadContract_smul_metric g hnd hc W, smul_smul, div_eq_mul_inv]

/-- **Basis-free quadratic Weyl scalar** `weylQuadScalar g hnd W = tr_g(weylQuadContract g hnd W)`,
representing the full contraction $W_{a b m p} W^{a b m p}$. -/
def weylQuadScalar (g : BilinForm K V) (hnd : g.Nondegenerate)
    (W : V →ₗ[K] V →ₗ[K] V →ₗ[K] V →ₗ[K] K) : K :=
  g.metricTrace hnd (g.weylQuadContract hnd W)

theorem weylQuadScalar_def (g : BilinForm K V) (hnd : g.Nondegenerate)
    (W : V →ₗ[K] V →ₗ[K] V →ₗ[K] V →ₗ[K] K) :
    g.weylQuadScalar hnd W = g.metricTrace hnd (g.weylQuadContract hnd W) := by rfl

/-- Dual-basis formula for `weylQuadScalar` in any finite basis `b`. -/
theorem weylQuadScalar_eq_sum_dualBasis {ι : Type*} [Fintype ι] [DecidableEq ι]
    (g : BilinForm K V) (hnd : g.Nondegenerate)
    (W : V →ₗ[K] V →ₗ[K] V →ₗ[K] V →ₗ[K] K) (b : Module.Basis ι K V) :
    g.weylQuadScalar hnd W =
      ∑ a, ∑ i, ∑ j, ∑ k,
        W (g.dualBasis hnd b a) (g.dualBasis hnd b i) (g.dualBasis hnd b j) (g.dualBasis hnd b k) *
          W (b a) (b i) (b j) (b k) := by
  rw [weylQuadScalar_def, metricTrace_eq_sum_dualBasis g hnd _ b]
  exact Finset.sum_congr rfl fun a _ ↦
    weylQuadContract_eq_sum_dualBasis g hnd W b (g.dualBasis hnd b a) (b a)

/-- Pseudo-orthonormal basis formula for `weylQuadScalar`: equal in `(b, ε)` to
`∑ a, ∑ i, ∑ j, ∑ k, ε a * ε i * ε j * ε k * W (b a) (b i) (b j) (b k) ^ 2`. -/
theorem weylQuadScalar_eq_sum_pseudoOrthonormal {ι : Type*} [Fintype ι] [DecidableEq ι]
    (g : BilinForm K V) (hnd : g.Nondegenerate)
    (W : V →ₗ[K] V →ₗ[K] V →ₗ[K] V →ₗ[K] K) (b : Module.Basis ι K V) (ε : ι → K)
    (hε : ∀ i, ε i ^ 2 = 1) (hb : ∀ i j, g (b i) (b j) = if i = j then ε i else 0) :
    g.weylQuadScalar hnd W =
      ∑ a, ∑ i, ∑ j, ∑ k, ε a * ε i * ε j * ε k * W (b a) (b i) (b j) (b k) ^ 2 := by
  rw [weylQuadScalar_def, metricTrace_eq_sum_pseudoOrthonormal g hnd _ b ε hε hb]
  refine Finset.sum_congr rfl fun a _ ↦ ?_
  rw [weylQuadContract_eq_sum_pseudoOrthonormal g hnd W b ε hε hb (b a) (b a), Finset.mul_sum]
  refine Finset.sum_congr rfl fun _ _ ↦ ?_; rw [Finset.mul_sum]
  refine Finset.sum_congr rfl fun _ _ ↦ ?_; rw [Finset.mul_sum]
  exact Finset.sum_congr rfl fun _ _ ↦ by ring

@[simp] theorem weylQuadScalar_zero (g : BilinForm K V) (hnd : g.Nondegenerate) :
    g.weylQuadScalar hnd 0 = 0 := by
  rw [weylQuadScalar_def, weylQuadContract_zero, metricTrace_zero]

@[simp] theorem weylQuadScalar_neg (g : BilinForm K V) (hnd : g.Nondegenerate)
    (W : V →ₗ[K] V →ₗ[K] V →ₗ[K] V →ₗ[K] K) :
    g.weylQuadScalar hnd (-W) = g.weylQuadScalar hnd W := by
  rw [weylQuadScalar_def, weylQuadContract_neg, ← weylQuadScalar_def]

@[simp] theorem weylQuadScalar_smul (g : BilinForm K V) (hnd : g.Nondegenerate) (c : K)
    (W : V →ₗ[K] V →ₗ[K] V →ₗ[K] V →ₗ[K] K) :
    g.weylQuadScalar hnd (c • W) = c ^ 2 * g.weylQuadScalar hnd W := by
  rw [weylQuadScalar_def, weylQuadContract_smul, metricTrace_smul, ← weylQuadScalar_def]

/-- Scaling law of `weylQuadScalar` under rescaling `g` by `c ≠ 0` at fixed `(0, 4)`-tensor `W`. -/
theorem weylQuadScalar_smul_metric (g : BilinForm K V) (hnd : g.Nondegenerate) {c : K}
    (hc : c ≠ 0) {hnd' : (c • g).Nondegenerate} (W : V →ₗ[K] V →ₗ[K] V →ₗ[K] V →ₗ[K] K) :
    (c • g).weylQuadScalar hnd' W = (c ^ 4)⁻¹ * g.weylQuadScalar hnd W := by
  rw [weylQuadScalar_def, weylQuadContract_smul_metric g hnd hc W,
    metricTrace_smul_metric g hnd hc, metricTrace_smul, ← weylQuadScalar_def]; ring

/-- Joint scaling law of `weylQuadScalar` under `(c • g)` (`c ≠ 0`) and `(d • W)`. -/
theorem weylQuadScalar_smul_metric_smul (g : BilinForm K V) (hnd : g.Nondegenerate) {c : K}
    (hc : c ≠ 0) {hnd' : (c • g).Nondegenerate} (d : K)
    (W : V →ₗ[K] V →ₗ[K] V →ₗ[K] V →ₗ[K] K) :
    (c • g).weylQuadScalar hnd' (d • W) = (d ^ 2 / c ^ 4) * g.weylQuadScalar hnd W := by
  rw [weylQuadScalar_smul, weylQuadScalar_smul_metric g hnd hc W, div_eq_mul_inv]; ring

end AlgebraicWeyl

/-! ### 4b. The 4-Dimensional Lanczos Quadratic Identity -/

section LanczosFour

private def weylCanonPair (f : Fin 4 → Fin 4 → Fin 4 → Fin 4 → ℝ) (a b c d : Fin 4) : ℝ :=
  if a < c ∨ (a = c ∧ b ≤ d) then f a b c d else f c d a b

private def weylCanonLast (f : Fin 4 → Fin 4 → Fin 4 → Fin 4 → ℝ) (a b k l : Fin 4) : ℝ :=
  if k = l then 0 else if k < l then weylCanonPair f a b k l else -weylCanonPair f a b l k

private def weylCanon (f : Fin 4 → Fin 4 → Fin 4 → Fin 4 → ℝ) (i j k l : Fin 4) : ℝ :=
  if i = j then 0 else if i < j then weylCanonLast f i j k l else -weylCanonLast f j i k l

private theorem apply_eq_weylCanon {f : Fin 4 → Fin 4 → Fin 4 → Fin 4 → ℝ}
    (hf₀₁ : ∀ i k l, f i i k l = 0) (hf₂₃ : ∀ i j k, f i j k k = 0)
    (hf₁ : ∀ i j k l, f i j k l = -f j i k l) (hf₂ : ∀ i j k l, f i j k l = -f i j l k)
    (hf₃ : ∀ i j k l, f i j k l = f k l i j) (i j k l : Fin 4) :
    f i j k l = weylCanon f i j k l := by
  have hpair (a b c d : Fin 4) : f a b c d = weylCanonPair f a b c d := by
    dsimp only [weylCanonPair]; split_ifs
    · rfl
    · exact hf₃ a b c d
  have hlast (a b c d : Fin 4) : f a b c d = weylCanonLast f a b c d := by
    dsimp only [weylCanonLast]
    rcases lt_trichotomy c d with h | rfl | h
    · simp only [h.ne, h, ↓reduceIte]; exact hpair a b c d
    · simp only [↓reduceIte, hf₂₃]
    · simp only [h.ne', not_lt_of_gt h, ↓reduceIte, hf₂ a b c d]; rw [hpair]
  dsimp only [weylCanon]
  rcases lt_trichotomy i j with h | rfl | h
  · simp only [h.ne, h, ↓reduceIte]; exact hlast i j k l
  · simp only [↓reduceIte, hf₀₁]
  · simp only [h.ne', not_lt_of_gt h, ↓reduceIte, hf₁ i j k l]; rw [hlast]

private theorem weylCanon_trace_elim {ε : Fin 4 → ℝ} (hε : ∀ i, ε i ^ 2 = 1)
    {g : Fin 4 → Fin 4 → Fin 4 → Fin 4 → ℝ}
    (htr : ∀ u v, ∑ k : Fin 4, ε k * weylCanon g k u v k = 0) :
    g 2 3 2 3 = ε 0 * ε 1 * ε 2 * ε 3 * g 0 1 0 1 ∧
      g 1 3 1 3 = ε 0 * ε 1 * ε 2 * ε 3 * g 0 2 0 2 ∧
      g 1 2 1 2 = ε 0 * ε 1 * ε 2 * ε 3 * g 0 3 0 3 ∧
      g 0 3 0 3 = -ε 3 * ε 1 * g 0 1 0 1 - ε 3 * ε 2 * g 0 2 0 2 ∧
      g 0 3 1 3 = -ε 3 * ε 2 * g 0 2 1 2 ∧ g 0 3 2 3 = ε 3 * ε 1 * g 0 1 1 2 ∧
      g 0 2 2 3 = -ε 2 * ε 1 * g 0 1 1 3 ∧ g 1 3 2 3 = -ε 3 * ε 0 * g 0 1 0 2 ∧
      g 1 2 2 3 = ε 2 * ε 0 * g 0 1 0 3 ∧ g 1 2 1 3 = -ε 1 * ε 0 * g 0 2 0 3 := by
  have t00 := htr 0 0; have t11 := htr 1 1; have t22 := htr 2 2; have t33 := htr 3 3
  have t01 := htr 0 1; have t02 := htr 0 2; have t03 := htr 0 3
  have t12 := htr 1 2; have t13 := htr 1 3; have t23 := htr 2 3
  simp only [Fin.sum_univ_four, weylCanon, weylCanonLast, weylCanonPair, Fin.isValue]
    at t00 t11 t22 t33 t01 t02 t03 t12 t13 t23
  norm_num at t00 t11 t22 t33 t01 t02 t03 t12 t13 t23
  have e1 := hε 1; have e2 := hε 2; have e3 := hε 3
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · linear_combination
      (1 / 2 : ℝ) * ε 2 * ε 3 * (ε 0 * t00 + ε 1 * t11 - ε 2 * t22 - ε 3 * t33) -
        g 2 3 2 3 * ε 3 ^ 2 * e2 - g 2 3 2 3 * e3
  · linear_combination
      (1 / 2 : ℝ) * ε 1 * ε 3 * (ε 0 * t00 - ε 1 * t11 + ε 2 * t22 - ε 3 * t33) -
        g 1 3 1 3 * ε 3 ^ 2 * e1 - g 1 3 1 3 * e3
  · linear_combination
      (1 / 2 : ℝ) * ε 1 * ε 2 * (ε 0 * t00 - ε 1 * t11 - ε 2 * t22 + ε 3 * t33) -
        g 1 2 1 2 * ε 2 ^ 2 * e1 - g 1 2 1 2 * e2
  · linear_combination -ε 3 * t00 - g 0 3 0 3 * e3
  · linear_combination -ε 3 * t01 - g 0 3 1 3 * e3
  · linear_combination -ε 3 * t02 - g 0 3 2 3 * e3
  · linear_combination ε 2 * t03 - g 0 2 2 3 * e2
  · linear_combination -ε 3 * t12 - g 1 3 2 3 * e3
  · linear_combination ε 2 * t13 - g 1 2 2 3 * e2
  · linear_combination -ε 1 * t23 - g 1 2 1 3 * e1

private theorem lanczos_diagonal_zero {ε : Fin 4 → ℝ} (hε : ∀ i, ε i ^ 2 = 1)
    {f : Fin 4 → Fin 4 → Fin 4 → Fin 4 → ℝ}
    (hf₀₁ : ∀ i k l, f i i k l = 0) (hf₂₃ : ∀ i j k, f i j k k = 0)
    (hf₁ : ∀ i j k l, f i j k l = -f j i k l) (hf₂ : ∀ i j k l, f i j k l = -f i j l k)
    (hf₃ : ∀ i j k l, f i j k l = f k l i j)
    (htr : ∀ u v, ∑ k : Fin 4, ε k * f k u v k = 0) :
    4 * (∑ i : Fin 4, ∑ j : Fin 4, ∑ k : Fin 4, ε i * ε j * ε k * f 0 i j k * f 0 i j k) =
      (∑ a : Fin 4, ∑ i : Fin 4, ∑ j : Fin 4, ∑ k : Fin 4,
        ε a * ε i * ε j * ε k * f a i j k ^ 2) * ε 0 := by
  obtain ⟨g, hg⟩ : ∃ g, ∀ i j k l, f i j k l = weylCanon g i j k l :=
    ⟨f, apply_eq_weylCanon hf₀₁ hf₂₃ hf₁ hf₂ hf₃⟩
  have htr' : ∀ u v, ∑ k : Fin 4, ε k * weylCanon g k u v k = 0 := fun u v ↦ by
    simpa only [← hg] using htr u v
  obtain ⟨h1, h2, h3, h4, h5, h6, h7, h8, h9, h10⟩ := weylCanon_trace_elim hε htr'
  simp only [Fin.sum_univ_four, hg, weylCanon, weylCanonLast, weylCanonPair, Fin.isValue]; norm_num
  rw [h1, h2, h3, h4, h5, h6, h7, h8, h9, h10]
  have hε3 (k : Fin 4) : ε k ^ 3 = ε k := by linear_combination ε k * hε k
  have hε4 (k : Fin 4) : ε k ^ 4 = 1 := by linear_combination (ε k ^ 2 + 1) * hε k
  have hε5 (k : Fin 4) : ε k ^ 5 = ε k := by linear_combination ε k * (ε k ^ 2 + 1) * hε k
  have hε6 (k : Fin 4) : ε k ^ 6 = 1 := by linear_combination (ε k ^ 4 + ε k ^ 2 + 1) * hε k
  ring_nf; simp only [hε, hε3, hε4, hε5, hε6]; ring

private theorem lanczos_offdiag_zero_one {ε : Fin 4 → ℝ} (hε : ∀ i, ε i ^ 2 = 1)
    {f : Fin 4 → Fin 4 → Fin 4 → Fin 4 → ℝ}
    (hf₀₁ : ∀ i k l, f i i k l = 0) (hf₂₃ : ∀ i j k, f i j k k = 0)
    (hf₁ : ∀ i j k l, f i j k l = -f j i k l) (hf₂ : ∀ i j k l, f i j k l = -f i j l k)
    (hf₃ : ∀ i j k l, f i j k l = f k l i j)
    (htr : ∀ u v, ∑ k : Fin 4, ε k * f k u v k = 0) :
    ∑ i : Fin 4, ∑ j : Fin 4, ∑ k : Fin 4, ε i * ε j * ε k * f 0 i j k * f 1 i j k = 0 := by
  obtain ⟨g, hg⟩ : ∃ g, ∀ i j k l, f i j k l = weylCanon g i j k l :=
    ⟨f, apply_eq_weylCanon hf₀₁ hf₂₃ hf₁ hf₂ hf₃⟩
  have htr' : ∀ u v, ∑ k : Fin 4, ε k * weylCanon g k u v k = 0 := fun u v ↦ by
    simpa only [← hg] using htr u v
  obtain ⟨_, h2, h3, h4, h5, h6, h7, h8, h9, h10⟩ := weylCanon_trace_elim hε htr'
  simp only [Fin.sum_univ_four, hg, weylCanon, weylCanonLast, weylCanonPair, Fin.isValue]; norm_num
  rw [h2, h3, h4, h5, h6, h7, h8, h9, h10]
  have hε3 (k : Fin 4) : ε k ^ 3 = ε k := by linear_combination ε k * hε k
  have hε4 (k : Fin 4) : ε k ^ 4 = 1 := by linear_combination (ε k ^ 2 + 1) * hε k
  ring_nf; simp only [hε, hε3, hε4]; ring

section SpaceFour
variable {V : Type*} [AddCommGroup V] [Module ℝ V] [FiniteDimensional ℝ V] {g : BilinForm ℝ V}

private theorem weylQuadContract_basis_apply_of_pseudoOrthonormal4 (hnd : g.Nondegenerate)
    {W : V →ₗ[ℝ] V →ₗ[ℝ] V →ₗ[ℝ] V →ₗ[ℝ] ℝ} (hW : g.IsAlgebraicWeyl hnd W)
    (b : Module.Basis (Fin 4) ℝ V) (ε : Fin 4 → ℝ) (hε : ∀ k, ε k ^ 2 = 1)
    (hb : ∀ k l, g (b k) (b l) = if k = l then ε k else 0) (i j : Fin 4) :
    g.weylQuadContract hnd W (b i) (b j) =
      (1 / 4 : ℝ) * g.weylQuadScalar hnd W * g (b i) (b j) := by
  have hreidx (σ : Fin 4 ≃ Fin 4) (k l : Fin 4) :
      g (b.reindex σ.symm k) (b.reindex σ.symm l) = if k = l then ε (σ k) else 0 := by
    simp only [Module.Basis.reindex_apply, Equiv.symm_symm, hb (σ k) (σ l), σ.injective.eq_iff]
  by_cases hij : i = j
  · subst hij
    let σ : Fin 4 ≃ Fin 4 := Equiv.swap 0 i
    let b' := b.reindex σ.symm; let ε' := fun k ↦ ε (σ k)
    have hε' : ∀ k, ε' k ^ 2 = 1 := fun k ↦ hε (σ k)
    have hb' := hreidx σ
    have hdiag := lanczos_diagonal_zero hε'
      (f := fun p q r s ↦ W (b' p) (b' q) (b' r) (b' s))
      (fun _ _ _ ↦ hW.self_first _ _ _) (fun _ _ _ ↦ hW.self_last _ _ _)
      (fun _ _ _ _ ↦ hW.antisymm_first _ _ _ _) (fun _ _ _ _ ↦ hW.antisymm_last _ _ _ _)
      (fun _ _ _ _ ↦ hW.swap_pairs _ _ _ _)
      (fun p q ↦ sum_pseudoOrthonormal_eq_zero_of_isAlgebraicWeyl hW b' ε' hε' hb' (b' p) (b' q))
    have hb'0 : b' 0 = b i := by simp [b', σ]
    have hε'0 : ε' 0 = ε i := by simp [ε', σ]
    rw [← weylQuadContract_eq_sum_pseudoOrthonormal g hnd W b' ε' hε' hb' (b' 0) (b' 0),
      ← weylQuadScalar_eq_sum_pseudoOrthonormal g hnd W b' ε' hε' hb', hb'0, hε'0] at hdiag
    simp only [hb i i, ↓reduceIte]; linarith
  · let σ₁ : Fin 4 ≃ Fin 4 := Equiv.swap 0 i
    have hj0 : σ₁.symm j ≠ 0 := fun h0 ↦ hij (by simpa [σ₁] using (congrArg σ₁ h0).symm)
    let σ : Fin 4 ≃ Fin 4 := (Equiv.swap 1 (σ₁.symm j)).trans σ₁
    have hσ0 : σ 0 = i := by
      change σ₁ (Equiv.swap 1 (σ₁.symm j) 0) = i
      rw [Equiv.swap_apply_of_ne_of_ne (by decide) hj0.symm]; simp [σ₁]
    have hσ1 : σ 1 = j := by
      change σ₁ (Equiv.swap 1 (σ₁.symm j) 1) = j
      rw [Equiv.swap_apply_left, Equiv.apply_symm_apply]
    let b' := b.reindex σ.symm; let ε' := fun k ↦ ε (σ k)
    have hε' : ∀ k, ε' k ^ 2 = 1 := fun k ↦ hε (σ k)
    have hb' := hreidx σ
    have hoff := lanczos_offdiag_zero_one hε'
      (f := fun p q r s ↦ W (b' p) (b' q) (b' r) (b' s))
      (fun _ _ _ ↦ hW.self_first _ _ _) (fun _ _ _ ↦ hW.self_last _ _ _)
      (fun _ _ _ _ ↦ hW.antisymm_first _ _ _ _) (fun _ _ _ _ ↦ hW.antisymm_last _ _ _ _)
      (fun _ _ _ _ ↦ hW.swap_pairs _ _ _ _)
      (fun p q ↦ sum_pseudoOrthonormal_eq_zero_of_isAlgebraicWeyl hW b' ε' hε' hb' (b' p) (b' q))
    have hb'0 : b' 0 = b i := by simp [b', hσ0]
    have hb'1 : b' 1 = b j := by simp [b', hσ1]
    rw [← weylQuadContract_eq_sum_pseudoOrthonormal g hnd W b' ε' hε' hb' (b' 0) (b' 1),
      hb'0, hb'1] at hoff
    simp only [hoff, hb i j, hij, ↓reduceIte, mul_zero]

/-- **The 4-dimensional Lanczos quadratic identity** (pointwise form): on any 4-dimensional real
vector space `V` equipped with a symmetric nondegenerate bilinear form `g` of arbitrary signature
(`(4, 0)`, `(3, 1)`, `(2, 2)`, `(1, 3)`, or `(0, 4)`), every algebraic Weyl tensor `W` satisfies
`weylQuadContract g hnd W u v = (1 / 4) * weylQuadScalar g hnd W * g u v`. -/
theorem weylQuadContract_apply_eq_quarter_weylQuadScalar_mul (hg : g.IsSymm)
    (hnd : g.Nondegenerate) (hdim : Module.finrank ℝ V = 4)
    {W : V →ₗ[ℝ] V →ₗ[ℝ] V →ₗ[ℝ] V →ₗ[ℝ] ℝ} (hW : g.IsAlgebraicWeyl hnd W) (u v : V) :
    g.weylQuadContract hnd W u v = (1 / 4 : ℝ) * g.weylQuadScalar hnd W * g u v := by
  obtain ⟨b₀, ε₀, hε₀, hb₀⟩ := exists_pseudoOrthonormal_basis hg hnd
  let e : Fin (Module.finrank ℝ V) ≃ Fin 4 := finCongr hdim
  let b : Module.Basis (Fin 4) ℝ V := b₀.reindex e
  let ε : Fin 4 → ℝ := fun i ↦ ε₀ (e.symm i)
  have hε : ∀ i, ε i ^ 2 = 1 := fun i ↦ hε₀ (e.symm i)
  have hb : ∀ i j, g (b i) (b j) = if i = j then ε i else 0 := fun i j ↦ by
    simp only [b, Module.Basis.reindex_apply, hb₀ (e.symm i) (e.symm j), e.symm.injective.eq_iff, ε]
  suffices hform : g.weylQuadContract hnd W = ((1 / 4 : ℝ) * g.weylQuadScalar hnd W) • g from
    congr($hform u v)
  refine ext_basis b fun i j ↦ ?_
  simpa only [LinearMap.smul_apply, smul_eq_mul] using
    weylQuadContract_basis_apply_of_pseudoOrthonormal4 hnd hW b ε hε hb i j

/-- **The 4-dimensional Lanczos quadratic identity**: on any 4-dimensional real vector space `V`
equipped with a symmetric nondegenerate bilinear form `g` of arbitrary signature, every algebraic
Weyl tensor `W` satisfies
`g.weylQuadContract hnd W = ((1 / 4 : ℝ) * g.weylQuadScalar hnd W) • g`. -/
theorem weylQuadContract_eq_quarter_weylQuadScalar_smul (hg : g.IsSymm)
    (hnd : g.Nondegenerate) (hdim : Module.finrank ℝ V = 4)
    {W : V →ₗ[ℝ] V →ₗ[ℝ] V →ₗ[ℝ] V →ₗ[ℝ] ℝ} (hW : g.IsAlgebraicWeyl hnd W) :
    g.weylQuadContract hnd W = ((1 / 4 : ℝ) * g.weylQuadScalar hnd W) • g := by
  ext u v
  simpa only [LinearMap.smul_apply, smul_eq_mul] using
    weylQuadContract_apply_eq_quarter_weylQuadScalar_mul hg hnd hdim hW u v

/-- Operator form of the 4-dimensional Lanczos quadratic identity: raising an index of
`weylQuadContract` via `g.metricOp` yields `((1 / 4) * weylQuadScalar g hnd W) • LinearMap.id`. -/
theorem metricOp_weylQuadContract_eq_quarter_weylQuadScalar_smul_id (hg : g.IsSymm)
    (hnd : g.Nondegenerate) (hdim : Module.finrank ℝ V = 4)
    {W : V →ₗ[ℝ] V →ₗ[ℝ] V →ₗ[ℝ] V →ₗ[ℝ] ℝ} (hW : g.IsAlgebraicWeyl hnd W) :
    g.metricOp hnd (g.weylQuadContract hnd W) =
      ((1 / 4 : ℝ) * g.weylQuadScalar hnd W) • LinearMap.id := by
  rw [weylQuadContract_eq_quarter_weylQuadScalar_smul hg hnd hdim hW, metricOp_smul, metricOp_self]

end SpaceFour
end LanczosFour

/-! ### 5. Non-Vacuity in 4D Lorentzian Signature and 5D Hypothesis-Sharpness Counterexample -/

section LanczosWitnesses

private def diagBilinForm {m : ℕ} (w : Fin m → ℝ) : BilinForm ℝ (Fin m → ℝ) :=
  LinearMap.mk₂ ℝ (fun u v ↦ ∑ i : Fin m, w i * u i * v i)
    (fun _ _ _ ↦ by simp only [Pi.add_apply, ← Finset.sum_add_distrib]; congr 1; ext i; ring)
    (fun _ _ _ ↦ by simp only [Pi.smul_apply, smul_eq_mul, Finset.mul_sum]; congr 1; ext i; ring)
    (fun _ _ _ ↦ by simp only [Pi.add_apply, ← Finset.sum_add_distrib]; congr 1; ext i; ring)
    (fun _ _ _ ↦ by simp only [Pi.smul_apply, smul_eq_mul, Finset.mul_sum]; congr 1; ext i; ring)

private theorem diagBilinForm_isSymm {m : ℕ} (w : Fin m → ℝ) : (diagBilinForm w).IsSymm := by
  refine ⟨fun _ _ ↦ ?_⟩
  simp only [diagBilinForm, LinearMap.mk₂_apply]
  exact Finset.sum_congr rfl fun _ _ ↦ by ring

private def minkowskiSign (n : ℕ) (i : Fin (n + 1)) : ℝ := if i = 0 then -1 else 1

private theorem minkowskiSign_sq (n : ℕ) (i : Fin (n + 1)) : minkowskiSign n i ^ 2 = 1 := by
  dsimp only [minkowskiSign]; split_ifs <;> norm_num

private def minkowskiFormSucc (n : ℕ) : BilinForm ℝ (Fin (n + 1) → ℝ) :=
  diagBilinForm (minkowskiSign n)

private theorem minkowskiFormSucc_isSymm (n : ℕ) : (minkowskiFormSucc n).IsSymm :=
  diagBilinForm_isSymm _

private theorem minkowskiFormSucc_basisFun (n : ℕ) (i j : Fin (n + 1)) :
    minkowskiFormSucc n (Pi.basisFun ℝ (Fin (n + 1)) i) (Pi.basisFun ℝ (Fin (n + 1)) j) =
      if i = j then minkowskiSign n i else 0 := by
  simp only [minkowskiFormSucc, diagBilinForm, LinearMap.mk₂_apply, Pi.basisFun_apply]
  rw [Finset.sum_eq_single i]
  · simp only [Pi.single_eq_same, mul_one, Pi.single_apply]; split_ifs <;> ring
  · intro k _ hki; simp [Pi.single_eq_of_ne hki]
  · intro hi; exact False.elim (hi (Finset.mem_univ i))

private theorem minkowskiFormSucc_nondegenerate (n : ℕ) : (minkowskiFormSucc n).Nondegenerate := by
  have hleft : (minkowskiFormSucc n).SeparatingLeft := fun u hu ↦ by
    ext i; have hi := hu (Pi.single i 1)
    simp only [minkowskiFormSucc, diagBilinForm, LinearMap.mk₂_apply] at hi
    rw [Finset.sum_eq_single i (fun k _ hki ↦ by simp [Pi.single_eq_of_ne hki])
      (fun h ↦ False.elim (h (Finset.mem_univ i)))] at hi
    simp only [Pi.single_eq_same, mul_one] at hi
    have hs : minkowskiSign n i ≠ 0 := fun h0 ↦ by
      have hsq := minkowskiSign_sq n i; rw [h0] at hsq; norm_num at hsq
    exact (mul_eq_zero.mp hi).resolve_left hs
  exact ⟨hleft, fun v hv ↦ hleft v fun w ↦ by rw [(minkowskiFormSucc_isSymm n).eq]; exact hv w⟩

/-- The 4-dimensional Minkowski bilinear form of signature `(-, +, +, +)` on `Fin 4 → ℝ`. -/
def minkowskiForm4 : BilinForm ℝ (Fin 4 → ℝ) := minkowskiFormSucc 3

@[simp, grind =] theorem minkowskiForm4_apply (u v : Fin 4 → ℝ) :
    minkowskiForm4 u v = ∑ i : Fin 4, (if i = 0 then -1 else 1) * u i * v i := by rfl

/-- Symmetry of `minkowskiForm4`. -/
theorem minkowskiForm4_isSymm : minkowskiForm4.IsSymm := diagBilinForm_isSymm _

/-- Nondegeneracy of `minkowskiForm4`. -/
theorem minkowskiForm4_nondegenerate : minkowskiForm4.Nondegenerate :=
  minkowskiFormSucc_nondegenerate 3

private def planeForm01 : BilinForm ℝ (Fin 4 → ℝ) :=
  diagBilinForm fun i ↦ if i = 0 then -1 else if i = 1 then 1 else 0

private def planeForm23 : BilinForm ℝ (Fin 4 → ℝ) :=
  diagBilinForm fun i ↦ if i = 2 ∨ i = 3 then 1 else 0

private theorem planeForm01_isSymm : planeForm01.IsSymm := diagBilinForm_isSymm _

private theorem planeForm23_isSymm : planeForm23.IsSymm := diagBilinForm_isSymm _

/-- Concrete 4-dimensional Lorentzian algebraic Weyl tensor on `(Fin 4 → ℝ, minkowskiForm4)`
(static Schwarzschild-type curvature block `g₀₁ ⊙ g₀₁ + g₂₃ ⊙ g₂₃ - g₀₁ ⊙ g₂₃`). -/
def lorentzWeylWitness4 :
    (Fin 4 → ℝ) →ₗ[ℝ] (Fin 4 → ℝ) →ₗ[ℝ] (Fin 4 → ℝ) →ₗ[ℝ] (Fin 4 → ℝ) →ₗ[ℝ] ℝ :=
  kulkarniNomizu planeForm01 planeForm01 + kulkarniNomizu planeForm23 planeForm23 -
    kulkarniNomizu planeForm01 planeForm23

/-- `lorentzWeylWitness4` satisfies the cyclic first Bianchi identity on `Fin 4 → ℝ`. -/
theorem lorentzWeylWitness4_cyclic_eq_zero (u v w z : Fin 4 → ℝ) :
    lorentzWeylWitness4 u v w z + lorentzWeylWitness4 v w u z +
      lorentzWeylWitness4 w u v z = 0 := by
  have h1 := planeForm01_isSymm.kulkarniNomizu_cyclic_eq_zero planeForm01_isSymm u v w z
  have h2 := planeForm23_isSymm.kulkarniNomizu_cyclic_eq_zero planeForm23_isSymm u v w z
  have h3 := planeForm01_isSymm.kulkarniNomizu_cyclic_eq_zero planeForm23_isSymm u v w z
  simp only [lorentzWeylWitness4, LinearMap.sub_apply, LinearMap.add_apply]
  linear_combination h1 + h2 - h3

/-- `lorentzWeylWitness4` is a genuine algebraic Weyl tensor for `minkowskiForm4`. -/
theorem isAlgebraicWeyl_lorentzWeylWitness4 :
    minkowskiForm4.IsAlgebraicWeyl minkowskiForm4_nondegenerate lorentzWeylWitness4 := by
  refine ⟨fun u v w z ↦ ?_, fun u v w z ↦ ?_, fun u v w z ↦ ?_, fun u v ↦ ?_⟩
  · simp only [lorentzWeylWitness4, LinearMap.sub_apply, LinearMap.add_apply]
    rw [kulkarniNomizu_antisymm_first planeForm01 planeForm01 u v w z,
      kulkarniNomizu_antisymm_first planeForm23 planeForm23 u v w z,
      kulkarniNomizu_antisymm_first planeForm01 planeForm23 u v w z]; ring
  · simp only [lorentzWeylWitness4, LinearMap.sub_apply, LinearMap.add_apply]
    rw [kulkarniNomizu_antisymm_last planeForm01 planeForm01 u v w z,
      kulkarniNomizu_antisymm_last planeForm23 planeForm23 u v w z,
      kulkarniNomizu_antisymm_last planeForm01 planeForm23 u v w z]; ring
  · simp only [lorentzWeylWitness4, LinearMap.sub_apply, LinearMap.add_apply,
      planeForm01_isSymm.kulkarniNomizu_swap_pairs planeForm01_isSymm u v w z,
      planeForm23_isSymm.kulkarniNomizu_swap_pairs planeForm23_isSymm u v w z,
      planeForm01_isSymm.kulkarniNomizu_swap_pairs planeForm23_isSymm u v w z]
  · let b := Pi.basisFun ℝ (Fin 4)
    rw [metricTrace_eq_sum_pseudoOrthonormal minkowskiForm4 minkowskiForm4_nondegenerate _ b
      (minkowskiSign 3) (minkowskiSign_sq 3) (minkowskiFormSucc_basisFun 3)]
    simp only [Fin.sum_univ_four, LinearMap.flip_apply, b, Pi.basisFun_apply, minkowskiSign,
      lorentzWeylWitness4, LinearMap.sub_apply, LinearMap.add_apply, kulkarniNomizu_apply,
      planeForm01, planeForm23, diagBilinForm, LinearMap.mk₂_apply, Fin.isValue, ↓reduceIte,
      Pi.single_apply]
    norm_num; ring

/-- The quadratic Weyl scalar of `lorentzWeylWitness4` on 4D Minkowski space equals `48`. -/
theorem weylQuadScalar_lorentzWeylWitness4 :
    minkowskiForm4.weylQuadScalar minkowskiForm4_nondegenerate lorentzWeylWitness4 = 48 := by
  let b := Pi.basisFun ℝ (Fin 4)
  have hlan := weylQuadContract_apply_eq_quarter_weylQuadScalar_mul minkowskiForm4_isSymm
    minkowskiForm4_nondegenerate (Module.finrank_fin_fun ℝ) isAlgebraicWeyl_lorentzWeylWitness4
    (b 1) (b 1)
  have hb1 : minkowskiForm4 (b 1) (b 1) = 1 := by
    rw [minkowskiForm4, minkowskiFormSucc_basisFun 3 1 1]; simp [minkowskiSign]
  have hq1 : minkowskiForm4.weylQuadContract minkowskiForm4_nondegenerate lorentzWeylWitness4
      (b 1) (b 1) = 12 := by
    rw [weylQuadContract_eq_sum_pseudoOrthonormal minkowskiForm4 minkowskiForm4_nondegenerate
      lorentzWeylWitness4 b (minkowskiSign 3) (minkowskiSign_sq 3) (minkowskiFormSucc_basisFun 3)]
    simp only [Fin.sum_univ_four, b, Pi.basisFun_apply, minkowskiSign, lorentzWeylWitness4,
      LinearMap.sub_apply, LinearMap.add_apply, kulkarniNomizu_apply, planeForm01, planeForm23,
      diagBilinForm, LinearMap.mk₂_apply, Fin.isValue, ↓reduceIte, Pi.single_apply]; norm_num
  rw [hb1, hq1] at hlan; linarith

/-- Non-vacuity witness: `lorentzWeylWitness4` has nonzero quadratic Weyl scalar on 4D Minkowski
space. -/
theorem weylQuadScalar_lorentzWeylWitness4_ne_zero :
    minkowskiForm4.weylQuadScalar minkowskiForm4_nondegenerate lorentzWeylWitness4 ≠ 0 := by
  rw [weylQuadScalar_lorentzWeylWitness4]; norm_num

/-- The 5-dimensional Minkowski bilinear form of signature `(-, +, +, +, +)` on `Fin 5 → ℝ`. -/
def minkowskiForm5 : BilinForm ℝ (Fin 5 → ℝ) := minkowskiFormSucc 4

@[simp, grind =] theorem minkowskiForm5_apply (u v : Fin 5 → ℝ) :
    minkowskiForm5 u v = ∑ i : Fin 5, (if i = 0 then -1 else 1) * u i * v i := by rfl

/-- Symmetry of `minkowskiForm5`. -/
theorem minkowskiForm5_isSymm : minkowskiForm5.IsSymm := diagBilinForm_isSymm _

/-- Nondegeneracy of `minkowskiForm5`. -/
theorem minkowskiForm5_nondegenerate : minkowskiForm5.Nondegenerate :=
  minkowskiFormSucc_nondegenerate 4

private theorem minkowskiForm5_single_four :
    minkowskiForm5 (Pi.single 4 1) (Pi.single 4 1) = 1 := by
  rw [minkowskiForm5, ← Pi.basisFun_apply ℝ (Fin 5) 4, minkowskiFormSucc_basisFun 4 4 4]
  simp [minkowskiSign]

private def proj5to4 : (Fin 5 → ℝ) →ₗ[ℝ] (Fin 4 → ℝ) := LinearMap.funLeft ℝ ℝ Fin.castSucc

private def planeForm01_5 : BilinForm ℝ (Fin 5 → ℝ) := planeForm01.compl₁₂ proj5to4 proj5to4

private def planeForm23_5 : BilinForm ℝ (Fin 5 → ℝ) := planeForm23.compl₁₂ proj5to4 proj5to4

/-- Concrete 5-dimensional Lorentzian algebraic Weyl tensor on `(Fin 5 → ℝ, minkowskiForm5)`
extending `lorentzWeylWitness4` by zero along the fifth coordinate `Pi.single 4 1`. -/
def weylCounterexample5 :
    (Fin 5 → ℝ) →ₗ[ℝ] (Fin 5 → ℝ) →ₗ[ℝ] (Fin 5 → ℝ) →ₗ[ℝ] (Fin 5 → ℝ) →ₗ[ℝ] ℝ :=
  kulkarniNomizu planeForm01_5 planeForm01_5 + kulkarniNomizu planeForm23_5 planeForm23_5 -
    kulkarniNomizu planeForm01_5 planeForm23_5

private theorem weylCounterexample5_eq_proj (u v w z : Fin 5 → ℝ) :
    weylCounterexample5 u v w z =
      lorentzWeylWitness4 (proj5to4 u) (proj5to4 v) (proj5to4 w) (proj5to4 z) := by
  simp [weylCounterexample5, lorentzWeylWitness4, planeForm01_5, planeForm23_5]

private theorem proj5to4_single_castSucc (i : Fin 4) :
    proj5to4 (Pi.single i.castSucc (1 : ℝ)) = Pi.single i (1 : ℝ) := by
  ext j; simp [proj5to4, LinearMap.funLeft_apply, Pi.single_apply, Fin.castSucc_inj]

private theorem proj5to4_single_last : proj5to4 (Pi.single (Fin.last 4) (1 : ℝ)) = 0 := by
  ext j; have hne : j.castSucc ≠ Fin.last 4 := (Fin.castSucc_lt_last j).ne
  rw [proj5to4, LinearMap.funLeft_apply, Pi.single_eq_of_ne hne, Pi.zero_apply]

private theorem minkowskiSign4_castSucc (i : Fin 4) :
    minkowskiSign 4 i.castSucc = minkowskiSign 3 i := by
  simp only [minkowskiSign, Fin.ext_iff, Fin.val_castSucc, Fin.val_zero]

/-- `weylCounterexample5` satisfies the cyclic first Bianchi identity on `Fin 5 → ℝ`. -/
theorem weylCounterexample5_cyclic_eq_zero (u v w z : Fin 5 → ℝ) :
    weylCounterexample5 u v w z + weylCounterexample5 v w u z +
      weylCounterexample5 w u v z = 0 := by
  simp only [weylCounterexample5_eq_proj]; exact lorentzWeylWitness4_cyclic_eq_zero _ _ _ _

/-- `weylCounterexample5` is an algebraic Weyl tensor on `(Fin 5 → ℝ, minkowskiForm5)`. -/
theorem isAlgebraicWeyl_weylCounterexample5 :
    minkowskiForm5.IsAlgebraicWeyl minkowskiForm5_nondegenerate weylCounterexample5 := by
  have hW4 := isAlgebraicWeyl_lorentzWeylWitness4
  refine ⟨fun u v w z ↦ ?_, fun u v w z ↦ ?_, fun u v w z ↦ ?_, fun u v ↦ ?_⟩
  · simp only [weylCounterexample5_eq_proj]; exact hW4.antisymm_first _ _ _ _
  · simp only [weylCounterexample5_eq_proj]; exact hW4.antisymm_last _ _ _ _
  · simp only [weylCounterexample5_eq_proj]; exact hW4.swap_pairs _ _ _ _
  · let b₅ := Pi.basisFun ℝ (Fin 5); let b₄ := Pi.basisFun ℝ (Fin 4)
    have h4 := sum_pseudoOrthonormal_eq_zero_of_isAlgebraicWeyl hW4 b₄ (minkowskiSign 3)
      (minkowskiSign_sq 3) (minkowskiFormSucc_basisFun 3) (proj5to4 u) (proj5to4 v)
    rw [metricTrace_eq_sum_pseudoOrthonormal minkowskiForm5 minkowskiForm5_nondegenerate _ b₅
      (minkowskiSign 4) (minkowskiSign_sq 4) (minkowskiFormSucc_basisFun 4), Fin.sum_univ_castSucc]
    simp only [LinearMap.flip_apply, b₅, Pi.basisFun_apply, weylCounterexample5_eq_proj,
      proj5to4_single_castSucc, proj5to4_single_last, minkowskiSign4_castSucc, map_zero,
      LinearMap.zero_apply, mul_zero, add_zero]
    simpa only [b₄, Pi.basisFun_apply] using h4

/-- The quadratic Weyl scalar of `weylCounterexample5` on 5D Minkowski space equals `48`. -/
theorem weylQuadScalar_weylCounterexample5 :
    minkowskiForm5.weylQuadScalar minkowskiForm5_nondegenerate weylCounterexample5 = 48 := by
  let b₅ := Pi.basisFun ℝ (Fin 5); let b₄ := Pi.basisFun ℝ (Fin 4)
  rw [weylQuadScalar_eq_sum_pseudoOrthonormal minkowskiForm5 minkowskiForm5_nondegenerate
    weylCounterexample5 b₅ (minkowskiSign 4) (minkowskiSign_sq 4) (minkowskiFormSucc_basisFun 4),
    ← weylQuadScalar_lorentzWeylWitness4,
    weylQuadScalar_eq_sum_pseudoOrthonormal minkowskiForm4 minkowskiForm4_nondegenerate
      lorentzWeylWitness4 b₄ (minkowskiSign 3) (minkowskiSign_sq 3) (minkowskiFormSucc_basisFun 3)]
  simp only [Fin.sum_univ_castSucc, b₅, b₄, Pi.basisFun_apply, weylCounterexample5_eq_proj,
    proj5to4_single_castSucc, proj5to4_single_last, minkowskiSign4_castSucc, map_zero,
    LinearMap.zero_apply, ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true, zero_pow, mul_zero,
    Finset.sum_const_zero, add_zero]

/-- `weylCounterexample5` has nonzero quadratic Weyl scalar in dimension `5`. -/
theorem weylQuadScalar_weylCounterexample5_ne_zero :
    minkowskiForm5.weylQuadScalar minkowskiForm5_nondegenerate weylCounterexample5 ≠ 0 := by
  rw [weylQuadScalar_weylCounterexample5]; norm_num

/-- `weylQuadContract` of `weylCounterexample5` vanishes along the fifth basis vector
`Pi.single 4 1`. -/
theorem weylQuadContract_weylCounterexample5_single_four :
    minkowskiForm5.weylQuadContract minkowskiForm5_nondegenerate weylCounterexample5
      (Pi.single 4 1) (Pi.single 4 1) = 0 := by
  let b₅ := Pi.basisFun ℝ (Fin 5)
  rw [weylQuadContract_eq_sum_dualBasis minkowskiForm5 minkowskiForm5_nondegenerate
    weylCounterexample5 b₅]
  refine Finset.sum_eq_zero fun i _ ↦ Finset.sum_eq_zero fun j _ ↦ Finset.sum_eq_zero fun k _ ↦ ?_
  have h4 : (4 : Fin 5) = Fin.last 4 := rfl
  rw [weylCounterexample5_eq_proj (Pi.single 4 1), h4, proj5to4_single_last]; simp

/-- **5-dimensional sharpness of the Lanczos identity**: on `(Fin 5 → ℝ, minkowskiForm5)`
(`finrank = 5`), `weylCounterexample5` is an algebraic Weyl tensor satisfying the cyclic first
Bianchi identity with `weylQuadScalar ≠ 0`, yet `weylQuadContract ≠ (c * weylQuadScalar) • g` for
every `c ≠ 0` (in particular for `c = 1 / 4` and `c = 1 / 5`). -/
theorem weylQuadContract_weylCounterexample5_ne_smul {c : ℝ} (hc : c ≠ 0) :
    minkowskiForm5.weylQuadContract minkowskiForm5_nondegenerate weylCounterexample5 ≠
      (c * minkowskiForm5.weylQuadScalar minkowskiForm5_nondegenerate weylCounterexample5) •
        minkowskiForm5 := by
  intro heq; have hval := congr($heq (Pi.single 4 1) (Pi.single 4 1))
  simp only [weylQuadContract_weylCounterexample5_single_four, LinearMap.smul_apply, smul_eq_mul,
    weylQuadScalar_weylCounterexample5, minkowskiForm5_single_four, mul_one] at hval
  exact hc (by linarith)

/-- Stronger 5D failure: `weylQuadContract` of `weylCounterexample5` is not equal to `μ • g` for
any scalar `μ : ℝ` whatsoever. -/
theorem not_exists_weylQuadContract_weylCounterexample5_eq_smul :
    ¬ ∃ μ : ℝ,
      minkowskiForm5.weylQuadContract minkowskiForm5_nondegenerate weylCounterexample5 =
        μ • minkowskiForm5 := by
  rintro ⟨μ, hμ⟩
  have htr := congrArg (minkowskiForm5.metricTrace minkowskiForm5_nondegenerate) hμ
  rw [← weylQuadScalar_def, weylQuadScalar_weylCounterexample5, metricTrace_smul,
    metricTrace_self, Module.finrank_fin_fun] at htr
  have hμ_ne : μ ≠ 0 := fun h0 ↦ by rw [h0] at htr; norm_num at htr
  have h4 := congr($hμ (Pi.single 4 1) (Pi.single 4 1))
  simp only [weylQuadContract_weylCounterexample5_single_four, LinearMap.smul_apply, smul_eq_mul,
    minkowskiForm5_single_four, mul_one] at h4
  exact hμ_ne h4.symm

end LanczosWitnesses

end LinearMap.BilinForm

end
