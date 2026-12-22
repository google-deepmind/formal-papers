module

public import Mathlib.Data.Finset.Card
public import Mathlib.LinearAlgebra.BilinearForm.Orthogonal
public import Mathlib.LinearAlgebra.Dimension.Finrank
public import Mathlib.LinearAlgebra.QuadraticForm.Dual
public import Mathlib.LinearAlgebra.QuadraticForm.Prod
public import Mathlib.LinearAlgebra.QuadraticForm.Radical
public import TauCeti.LinearAlgebra.QuadraticForm.CharTwo
public import TauCeti.LinearAlgebra.QuadraticForm.Transfer.Basic

import PaperLib.FieldTheory.Finite.SubfieldLattice
import Mathlib.Algebra.CharP.Algebra
import Mathlib.Algebra.CharP.Two
import Mathlib.Algebra.Polynomial.SpecificDegree
import Mathlib.FieldTheory.Finite.Basic
import Mathlib.FieldTheory.Finiteness
import Mathlib.LinearAlgebra.Matrix.Determinant.Basic
import Mathlib.LinearAlgebra.Matrix.ToLin
import Mathlib.RingTheory.AdjoinRoot
import Mathlib.RingTheory.Norm.Defs
import TauCeti.LinearAlgebra.BilinearForm.Orthogonal
import TauCeti.LinearAlgebra.QuadraticForm.Basic
import TauCeti.LinearAlgebra.QuadraticForm.FiniteField
import TauCeti.LinearAlgebra.QuadraticForm.Prod
import TauCeti.LinearAlgebra.QuadraticForm.Radical

/-!
# Polar Kernel Transfer, Brouwer's Criterion, and Finite Quadric Fiber Counts

This module develops three foundational results for quadratic forms in arbitrary characteristic
(including characteristic `2`) and over finite fields, proved entirely under standard Lean axioms:

1. **Polar kernel transfer and Brouwer's trace-transfer criterion**:
   - For any nonzero `K`-linear functional `s : L →ₗ[K] K` on a field extension `L / K`, the polar
     kernel of the Scharlau transfer `Q.scharlauTransfer s` equals
     `Q.polarBilin.ker.restrictScalars K`; for a finite separable extension, the same holds for
     `Q.traceTransfer K`.
   - Over any field `K`, on a space of even finite dimension, `Q.polarBilin.Nondegenerate ↔
     Q.Nondegenerate`.
   - **Brouwer's lemma** (Brouwer 1985; Ma 1994): for a proper extension `L / K` of finite fields
     (`1 < Module.finrank K L`), `(Q.traceTransfer K).Nondegenerate ↔ Q.Nondegenerate ∧
     (Odd (Nat.card K) ∨ Even (Module.finrank L V))`.

2. **Characteristic-free hyperbolic plane splitting**:
   - Over any field `K`, any isotropic nonzero vector `x` outside `Q.polarBilin.ker` admits a
     hyperbolic partner `y` with `Q y = 0` and `QuadraticMap.polar Q x y = 1`.
   - The plane `H = span {x, y}` carries an explicit isometric equivalence to
     `QuadraticForm.dualProd K K`, has dimension `2`, satisfies
     `IsCompl H (LinearMap.BilinForm.orthogonal Q.polarBilin H)`, and has
     `(Q.restrict (LinearMap.BilinForm.orthogonal Q.polarBilin H)).polarBilin.ker = ⊥` when
     `Q.polarBilin.ker = ⊥`.

3. **Finite quadric fiber counts and the quadric sign**:
   - Counting fibers of `QuadraticForm.dualProd K K` and its orthogonal products, plus norm-fiber
     counting for anisotropic binary forms via `AdjoinRoot (X ^ 2 + C b * X + C c)` and
     `FiniteField.natCard_norm_fiber_of_ne_zero`, yields the exact fiber counts of every
     nondegenerate quadratic form on an even-dimensional space `V` (`finrank K V = 2 * m`,
     `1 ≤ m`) over a finite field of order `q`, governed by a unique sign `ε ∈ {1, -1}`
     (`QuadraticMap.finiteQuadricSign`), which is invariant under isometry and multiplicative under
     orthogonal direct sums `Q₁.prod Q₂` (Elman–Karpenko–Merkurjev 2008).

## Main declarations

- `QuadraticMap.ker_polarBilin_scharlauTransfer_of_ne_zero`,
  `QuadraticMap.ker_polarBilin_traceTransfer`
- `QuadraticMap.nondegenerate_traceTransfer_iff_finite`,
  `QuadraticMap.nondegenerate_traceTransfer_iff_fintype`
- `QuadraticMap.exists_hyperbolicPartner`, `QuadraticMap.hyperbolicPlaneIsometryEquiv`,
  `QuadraticMap.exists_hyperbolicPlane_splitting`
- `QuadraticMap.existsUnique_finiteQuadricSign`, `QuadraticMap.finiteQuadricSign`,
  `QuadraticMap.IsometryEquiv.finiteQuadricSign_eq`, `QuadraticMap.finiteQuadricSign_dualProd`,
  `QuadraticMap.finiteQuadricSign_prod`, `QuadraticMap.finiteQuadricSign_smul`

## References

* James A. Davis, Sophie Huczynska, Laura Johnson, John Polhill, *Denniston partial difference
  sets exist in the odd prime case*, arXiv:2311.00512 (2023) (source licensed under CC BY 4.0).
-/

public section

open QuadraticMap

namespace QuadraticMap

/-! ### 1. Polar Kernel Transfer and Brouwer's Trace-Transfer Criterion -/

section PolarKernelTransfer

variable {K L V : Type*} [CommRing K] [Field L] [Algebra K L]
  [AddCommGroup V] [Module L V] [Module K V] [IsScalarTower K L V]

/-- A nonzero `K`-linear functional `s : L →ₗ[K] K` on a field `L` preserves the kernel of the
polar bilinear form after restriction of scalars, in arbitrary characteristic. -/
theorem ker_polarBilin_scharlauTransfer_of_ne_zero (Q : QuadraticForm L V) (s : L →ₗ[K] K)
    (hs : s ≠ 0) :
    (Q.scharlauTransfer s).polarBilin.ker = Q.polarBilin.ker.restrictScalars K := by
  ext x
  simp only [Submodule.restrictScalars_mem, LinearMap.mem_ker, LinearMap.ext_iff,
    LinearMap.zero_apply, QuadraticMap.polarBilin_apply_apply, polar_scharlauTransfer]
  refine ⟨fun hx y ↦ ?_, fun hx y ↦ by simp [hx y]⟩
  by_contra hne
  obtain ⟨b, hb⟩ : ∃ b : L, s b ≠ 0 := by
    by_contra! h
    exact hs (LinearMap.ext h)
  have ha := hx ((b * (QuadraticMap.polar Q x y)⁻¹) • y)
  rw [QuadraticMap.polar_smul_right, smul_eq_mul, mul_assoc, inv_mul_cancel₀ hne, mul_one] at ha
  exact hb ha

end PolarKernelTransfer

section TraceKernelTransfer

variable {K L V : Type*} [Field K] [Field L] [Algebra K L]
  [AddCommGroup V] [Module L V] [Module K V] [IsScalarTower K L V]

/-- For a finite separable field extension `L / K`, the polar kernel of the trace transfer
`Q.traceTransfer K` equals `Q.polarBilin.ker.restrictScalars K` in arbitrary characteristic. -/
theorem ker_polarBilin_traceTransfer [FiniteDimensional K L] [Algebra.IsSeparable K L]
    (Q : QuadraticForm L V) :
    (Q.traceTransfer K).polarBilin.ker = Q.polarBilin.ker.restrictScalars K := by
  rw [traceTransfer_eq_scharlauTransfer]
  exact Q.ker_polarBilin_scharlauTransfer_of_ne_zero _ (Algebra.trace_ne_zero K L)

end TraceKernelTransfer

section EvenFinrankPolar

variable {K V : Type*} [Field K] [AddCommGroup V] [Module K V]

private lemma charP_two_of_two_eq_zero (h2 : (2 : K) = 0) : CharP K 2 :=
  (CharP.charP_iff_prime_eq_zero Nat.prime_two).mpr (by simpa using h2)

/-- In characteristic `2`, the complement of `Q.polarBilin.ker` in a finite-dimensional space `V`
has even dimension: `Even (Module.finrank K V - Module.finrank K Q.polarBilin.ker)`. -/
theorem even_finrank_sub_finrank_ker_polarBilin [CharP K 2] [FiniteDimensional K V]
    (Q : QuadraticForm K V) :
    Even (Module.finrank K V - Module.finrank K Q.polarBilin.ker) := by
  obtain ⟨C, hC⟩ := Q.polarBilin.ker.exists_isCompl
  have hC_polar : (Q.restrict C).polarBilin.Nondegenerate := by
    rw [polarBilin_restrict]
    exact LinearMap.IsSymm.nondegenerate_restrict_of_isCompl_ker
      (LinearMap.BilinForm.isSymm_iff.mp (isSymm_polarBilin Q)) hC.symm
  have hC_even : Even (Module.finrank K C) :=
    QuadraticMap.even_finrank_of_nondegenerate_polarBilin hC_polar
  have hsum : Module.finrank K Q.polarBilin.ker + Module.finrank K C = Module.finrank K V :=
    Submodule.finrank_add_eq_of_isCompl hC
  have hdiff : Module.finrank K C = Module.finrank K V - Module.finrank K Q.polarBilin.ker := by
    omega
  rwa [← hdiff]

end EvenFinrankPolar

section Brouwer

private lemma even_natCard_iff_charP_two {K : Type*} [Field K] [Finite K] :
    Even (Nat.card K) ↔ CharP K 2 := by
  let : Fintype K := Fintype.ofFinite K
  rw [Nat.card_eq_fintype_card, Nat.even_iff, ← FiniteField.even_card_iff_char_two]
  exact ⟨fun h ↦ h ▸ inferInstance, fun _ ↦ ringChar.eq K 2⟩

private lemma odd_natCard_iff_two_ne_zero {K : Type*} [Field K] [Finite K] :
    Odd (Nat.card K) ↔ (2 : K) ≠ 0 := by
  rw [← Nat.not_even_iff_odd, even_natCard_iff_charP_two]
  constructor
  · intro h h2
    exact h (charP_two_of_two_eq_zero h2)
  · intro h hchar
    have h2 : ((2 : ℕ) : K) = 0 := CharP.cast_eq_zero K 2
    exact h (by simpa using h2)

private lemma trace_ne_zero_of_finite {K L : Type*} [Field K] [Field L] [Finite L]
    [Algebra K L] : Algebra.trace K L ≠ 0 := by
  intro h0
  obtain ⟨x, hx⟩ := FiniteField.trace_surjective (K := K) (L := L) 1
  rw [h0, LinearMap.zero_apply] at hx
  exact one_ne_zero hx.symm

/-- **Brouwer's trace-transfer criterion** (Brouwer 1985; Ma 1994): for a proper extension `L / K`
of finite fields (`1 < Module.finrank K L`) and a finite-dimensional `L`-quadratic space `(V, Q)`,
the trace transfer `Q.traceTransfer K` is nondegenerate if and only if `Q` is nondegenerate and
either `|K|` is odd or `Module.finrank L V` is even. -/
theorem nondegenerate_traceTransfer_iff_finite {K L V : Type*}
    [Field K] [Finite K] [Field L] [Finite L] [Algebra K L]
    (hKL : 1 < Module.finrank K L) [AddCommGroup V] [Module L V] [Module K V]
    [IsScalarTower K L V] [Module.Finite L V] (Q : QuadraticForm L V) :
    (Q.traceTransfer K).Nondegenerate ↔
      Q.Nondegenerate ∧ (Odd (Nat.card K) ∨ Even (Module.finrank L V)) := by
  have : FiniteDimensional K L := Module.Finite.of_finite
  have : FiniteDimensional K V := Module.Finite.trans L V
  have hker_tr : (Q.traceTransfer K).polarBilin.ker = Q.polarBilin.ker.restrictScalars K := by
    rw [traceTransfer_eq_scharlauTransfer]
    exact Q.ker_polarBilin_scharlauTransfer_of_ne_zero _ trace_ne_zero_of_finite
  constructor
  · intro htr
    have hle_rank : Module.rank K (Q.traceTransfer K).polarBilin.ker ≤ 1 := htr.rank_rad_polar_le
    have hle_fin : Module.finrank K (Q.traceTransfer K).polarBilin.ker ≤ 1 := by
      have hfin_eq : (Module.finrank K (Q.traceTransfer K).polarBilin.ker : Cardinal) =
          Module.rank K (Q.traceTransfer K).polarBilin.ker :=
        Module.finrank_eq_rank K _
      exact Nat.cast_le.mp (hfin_eq.symm ▸ hle_rank)
    let eKer : (Q.polarBilin.ker.restrictScalars K) ≃ₗ[K] Q.polarBilin.ker :=
      { toFun := fun x ↦ ⟨x.val, x.property⟩
        invFun := fun x ↦ ⟨x.val, x.property⟩
        map_add' := fun _ _ ↦ rfl
        map_smul' := fun _ _ ↦ rfl
        left_inv := fun _ ↦ rfl
        right_inv := fun _ ↦ rfl }
    have hmul_fin :
        Module.finrank K (Q.traceTransfer K).polarBilin.ker =
          Module.finrank K L * Module.finrank L Q.polarBilin.ker := by
      rw [hker_tr, eKer.finrank_eq, Module.finrank_mul_finrank K L Q.polarBilin.ker]
    have hkerL0 : Module.finrank L Q.polarBilin.ker = 0 := by
      rw [hmul_fin] at hle_fin
      nlinarith
    have hkerL : Q.polarBilin.ker = ⊥ := Submodule.finrank_eq_zero.mp hkerL0
    have hQ : Q.Nondegenerate := nondegenerate_of_ker_polarBilin_eq_bot hkerL
    refine ⟨hQ, ?_⟩
    by_cases hodd : Odd (Nat.card K)
    · exact Or.inl hodd
    · right
      have hevenK : Even (Nat.card K) := Nat.not_odd_iff_even.mp hodd
      have : CharP K 2 := even_natCard_iff_charP_two.mp hevenK
      have : CharP L 2 := (Algebra.charP_iff K L 2).mp inferInstance
      have hpolarL : Q.polarBilin.Nondegenerate := by
        rw [LinearMap.IsRefl.nondegenerate_iff_separatingLeft (isSymm_polarBilin Q).isRefl,
          LinearMap.separatingLeft_iff_ker_eq_bot]
        exact hkerL
      exact QuadraticMap.even_finrank_of_nondegenerate_polarBilin hpolarL
  · rintro ⟨hQ, hcond⟩
    rcases hcond with hodd | heven
    · have h2 : (2 : K) ≠ 0 := odd_natCard_iff_two_ne_zero.mp hodd
      let : Invertible (2 : K) := invertibleOfNonzero h2
      rw [traceTransfer_eq_scharlauTransfer]
      exact (nondegenerate_scharlauTransfer_iff_of_ne_zero Q _ trace_ne_zero_of_finite).mpr hQ
    · have hpolarL : Q.polarBilin.Nondegenerate :=
        (QuadraticMap.nondegenerate_polar_iff_of_even_finrank (Q := Q) heven).mpr hQ
      have hkerL : Q.polarBilin.ker = ⊥ :=
        LinearMap.BilinForm.Nondegenerate.ker_eq_bot hpolarL
      apply nondegenerate_of_ker_polarBilin_eq_bot
      rw [hker_tr, hkerL, Submodule.restrictScalars_bot]

/-- `Fintype.card` variant of Brouwer's trace-transfer criterion. -/
theorem nondegenerate_traceTransfer_iff_fintype {K L V : Type*}
    [Field K] [Fintype K] [Field L] [Finite L] [Algebra K L]
    (hKL : 1 < Module.finrank K L) [AddCommGroup V] [Module L V] [Module K V]
    [IsScalarTower K L V] [Module.Finite L V] (Q : QuadraticForm L V) :
    (Q.traceTransfer K).Nondegenerate ↔
      Q.Nondegenerate ∧ (Odd (Fintype.card K) ∨ Even (Module.finrank L V)) := by
  simpa only [Nat.card_eq_fintype_card] using nondegenerate_traceTransfer_iff_finite hKL Q

end Brouwer

/-! ### 2. Characteristic-Free Hyperbolic Plane Splitting -/

section HyperbolicSplitting

variable {K V : Type*} [Field K] [AddCommGroup V] [Module K V]

/-- Given a nonzero isotropic vector `x` outside `Q.polarBilin.ker` over any field `K` (of
arbitrary characteristic), there exists a hyperbolic partner `y : V` satisfying `Q y = 0` and
`QuadraticMap.polar Q x y = 1`. -/
theorem exists_hyperbolicPartner {Q : QuadraticForm K V} (hker : Q.polarBilin.ker = ⊥)
    {x : V} (hx0 : x ≠ 0) (hx : Q x = 0) :
    ∃ y : V, Q y = 0 ∧ QuadraticMap.polar Q x y = 1 := by
  obtain ⟨y', hy'⟩ : ∃ y' : V, QuadraticMap.polar Q x y' ≠ 0 := by
    by_contra! h
    apply hx0
    rw [← Submodule.mem_bot (R := K) (M := V), ← hker, LinearMap.mem_ker]
    ext z
    simpa [QuadraticMap.polarBilin_apply_apply] using h z
  let u : V := (QuadraticMap.polar Q x y')⁻¹ • y'
  have hxu : QuadraticMap.polar Q x u = 1 := by
    dsimp only [u]
    rw [QuadraticMap.polar_smul_right, smul_eq_mul, inv_mul_cancel₀ hy']
  let y : V := u - Q u • x
  have h1 : Q (-(Q u • x)) = 0 := by
    rw [QuadraticMap.map_neg, QuadraticMap.map_smul, hx, smul_zero]
  have h2 : QuadraticMap.polar Q u (-(Q u • x)) = -Q u := by
    rw [QuadraticMap.polar_neg_right, QuadraticMap.polar_smul_right, smul_eq_mul,
      QuadraticMap.polar_comm Q u x, hxu, mul_one]
  refine ⟨y, ?_, ?_⟩
  · dsimp only [y]
    rw [sub_eq_add_neg, QuadraticMap.map_add Q, h1, h2, add_zero, add_neg_cancel]
  · dsimp only [y]
    rw [QuadraticMap.polar_sub_right, hxu, QuadraticMap.polar_smul_right, smul_eq_mul,
      QuadraticMap.polar_self, hx, smul_zero, mul_zero, sub_zero]

private lemma hyperbolicPair_polar_self {Q : QuadraticForm K V} {x : V} (hx : Q x = 0) :
    QuadraticMap.polar Q x x = 0 := by
  rw [QuadraticMap.polar_self, hx, smul_zero]

/-- Explicit isometric equivalence between `Q` restricted to `span K {x, y}` and
`QuadraticForm.dualProd K K` for any hyperbolic pair `(x, y)` (`Q x = 0`, `Q y = 0`,
`QuadraticMap.polar Q x y = 1`), valid in arbitrary characteristic. -/
noncomputable def hyperbolicPlaneIsometryEquiv {Q : QuadraticForm K V} {x y : V}
    (hx : Q x = 0) (hy : Q y = 0) (hxy : QuadraticMap.polar Q x y = 1) :
    (Q.restrict (Submodule.span K ({x, y} : Set V))).IsometryEquiv (QuadraticForm.dualProd K K) :=
  IsometryEquiv.symm
    { toFun := fun p ↦ ⟨p.1 1 • x + p.2 • y,
        Submodule.add_mem _ (Submodule.smul_mem _ _ (Submodule.subset_span (by simp)))
          (Submodule.smul_mem _ _ (Submodule.subset_span (by simp)))⟩
      invFun := fun v ↦
        (QuadraticMap.polar Q (v : V) y • (LinearMap.id : K →ₗ[K] K),
          QuadraticMap.polar Q x (v : V))
      map_add' := fun p q ↦ by
        ext
        simp only [Prod.fst_add, LinearMap.add_apply, add_smul, Prod.snd_add, Submodule.coe_add]
        abel
      map_smul' := fun a p ↦ by
        ext
        simp only [Prod.smul_fst, LinearMap.smul_apply, smul_eq_mul, Prod.smul_snd,
          RingHom.id_apply, Submodule.coe_smul, smul_add, mul_smul]
      left_inv := fun ⟨f, b⟩ ↦ by
        refine Prod.ext (LinearMap.ext fun t ↦ ?_) ?_
        · simp only [LinearMap.smul_apply, LinearMap.id_apply, smul_eq_mul]
          rw [QuadraticMap.polar_add_left, QuadraticMap.polar_smul_left,
            QuadraticMap.polar_smul_left, smul_eq_mul, smul_eq_mul, hxy,
            hyperbolicPair_polar_self hy, mul_one, mul_zero, add_zero]
          have hft : f t = t * f 1 := by
            calc f t = f (t • (1 : K)) := by simp
            _ = t * f 1 := by rw [map_smul, smul_eq_mul]
          rw [hft, mul_comm]
        · simp only [QuadraticMap.polar_add_right, QuadraticMap.polar_smul_right, smul_eq_mul,
            hyperbolicPair_polar_self hx, hxy, mul_zero, mul_one, zero_add]
      right_inv := fun ⟨v, hv⟩ ↦ by
        ext
        obtain ⟨a, b, rfl⟩ := Submodule.mem_span_pair.mp hv
        simp only [LinearMap.smul_apply, LinearMap.id_apply, smul_eq_mul, mul_one,
          QuadraticMap.polar_add_left, QuadraticMap.polar_smul_left, hxy,
          hyperbolicPair_polar_self hy, mul_one, mul_zero, add_zero,
          QuadraticMap.polar_add_right, QuadraticMap.polar_smul_right,
          hyperbolicPair_polar_self hx, zero_add]
      map_app' := fun ⟨f, b⟩ ↦ by
        change Q (f 1 • x + b • y) = f b
        rw [QuadraticMap.map_add Q, QuadraticMap.map_smul, QuadraticMap.map_smul, hx, hy,
          smul_zero, smul_zero, zero_add, zero_add, QuadraticMap.polar_smul_left,
          QuadraticMap.polar_smul_right, smul_eq_mul, smul_eq_mul, hxy, mul_one]
        calc f 1 * b = b * f 1 := mul_comm _ _
        _ = f (b • (1 : K)) := by rw [map_smul, smul_eq_mul]
        _ = f b := by simp }

/-- Applying `hyperbolicPlaneIsometryEquiv` evaluates via polar pairings with `y` and `x`. -/
@[simp]
theorem hyperbolicPlaneIsometryEquiv_apply {Q : QuadraticForm K V} {x y : V}
    (hx : Q x = 0) (hy : Q y = 0) (hxy : QuadraticMap.polar Q x y = 1)
    (v : Submodule.span K ({x, y} : Set V)) :
    hyperbolicPlaneIsometryEquiv hx hy hxy v =
      (QuadraticMap.polar Q (v : V) y • (LinearMap.id : K →ₗ[K] K),
        QuadraticMap.polar Q x (v : V)) := by rfl

/-- Applying `(hyperbolicPlaneIsometryEquiv hx hy hxy).symm` forms the linear combination
`p.1 1 • x + p.2 • y`. -/
@[simp]
theorem hyperbolicPlaneIsometryEquiv_symm_apply {Q : QuadraticForm K V} {x y : V}
    (hx : Q x = 0) (hy : Q y = 0) (hxy : QuadraticMap.polar Q x y = 1)
    (p : Module.Dual K K × K) :
    ((hyperbolicPlaneIsometryEquiv hx hy hxy).symm p : V) = p.1 1 • x + p.2 • y := by rfl

/-- The span of a hyperbolic pair has dimension `2`. -/
theorem finrank_span_hyperbolicPair {Q : QuadraticForm K V} {x y : V}
    (hx : Q x = 0) (hy : Q y = 0) (hxy : QuadraticMap.polar Q x y = 1) :
    Module.finrank K (Submodule.span K ({x, y} : Set V)) = 2 := by
  rw [(hyperbolicPlaneIsometryEquiv hx hy hxy).toLinearEquiv.finrank_eq,
    Module.finrank_prod, Subspace.dual_finrank_eq, Module.finrank_self]

/-- The span `H` of a hyperbolic pair is complementary to its polar orthogonal complement
`LinearMap.BilinForm.orthogonal Q.polarBilin H`, in arbitrary characteristic and arbitrary ambient
dimension. -/
theorem isCompl_orthogonal_span_hyperbolicPair {Q : QuadraticForm K V} {x y : V}
    (hx : Q x = 0) (hy : Q y = 0) (hxy : QuadraticMap.polar Q x y = 1) :
    IsCompl (Submodule.span K ({x, y} : Set V))
      (LinearMap.BilinForm.orthogonal Q.polarBilin (Submodule.span K ({x, y} : Set V))) := by
  set H := Submodule.span K ({x, y} : Set V)
  set W := LinearMap.BilinForm.orthogonal Q.polarBilin H
  rw [isCompl_iff, disjoint_iff, codisjoint_iff]
  refine ⟨eq_bot_iff.mpr fun v hv ↦ ?_, eq_top_iff.mpr fun v _ ↦ ?_⟩
  · obtain ⟨hvH, hvW⟩ := Submodule.mem_inf.mp hv
    obtain ⟨a, b, rfl⟩ := Submodule.mem_span_pair.mp hvH
    have hy0 := LinearMap.BilinForm.mem_orthogonal_iff.mp hvW y
      (Submodule.subset_span (by simp))
    have hx0 := LinearMap.BilinForm.mem_orthogonal_iff.mp hvW x
      (Submodule.subset_span (by simp))
    simp only [QuadraticMap.polarBilin_apply_apply, QuadraticMap.polar_add_right,
      QuadraticMap.polar_smul_right, smul_eq_mul, hyperbolicPair_polar_self hx,
      hyperbolicPair_polar_self hy, QuadraticMap.polar_comm Q y x, hxy, mul_one, mul_zero,
      zero_add, add_zero] at hx0 hy0
    simp [hx0, hy0]
  · let vH : V := QuadraticMap.polar Q v y • x + QuadraticMap.polar Q x v • y
    have hvH : vH ∈ H :=
      Submodule.add_mem _ (Submodule.smul_mem _ _ (Submodule.subset_span (by simp)))
        (Submodule.smul_mem _ _ (Submodule.subset_span (by simp)))
    have hvW : v - vH ∈ W := by
      rw [LinearMap.BilinForm.mem_orthogonal_iff]
      intro h hh
      obtain ⟨a, b, rfl⟩ := Submodule.mem_span_pair.mp hh
      simp only [QuadraticMap.polarBilin_apply_apply, QuadraticMap.polar_add_left,
        QuadraticMap.polar_smul_left, smul_eq_mul, QuadraticMap.polar_sub_right,
        QuadraticMap.polar_add_right, QuadraticMap.polar_smul_right,
        hyperbolicPair_polar_self hx, hyperbolicPair_polar_self hy, hxy,
        QuadraticMap.polar_comm Q y x, QuadraticMap.polar_comm Q y v, mul_one, mul_zero,
        zero_add, add_zero, vH]
      ring
    rw [← add_sub_cancel vH v]
    exact Submodule.add_mem_sup hvH hvW

/-- When `Q.polarBilin.ker = ⊥`, restricting `Q` to the polar orthogonal complement of a
hyperbolic plane again has trivial polar kernel. -/
theorem ker_polarBilin_restrict_orthogonal_hyperbolicPair {Q : QuadraticForm K V}
    (hker : Q.polarBilin.ker = ⊥) {x y : V}
    (hx : Q x = 0) (hy : Q y = 0) (hxy : QuadraticMap.polar Q x y = 1) :
    (Q.restrict (LinearMap.BilinForm.orthogonal Q.polarBilin
      (Submodule.span K ({x, y} : Set V)))).polarBilin.ker = ⊥ := by
  set H := Submodule.span K ({x, y} : Set V)
  set W := LinearMap.BilinForm.orthogonal Q.polarBilin H
  have hcomp := isCompl_orthogonal_span_hyperbolicPair hx hy hxy
  rw [LinearMap.ker_eq_bot']
  intro ⟨w, hw⟩ hwker
  ext
  have hw_bot : w ∈ Q.polarBilin.ker := by
    rw [LinearMap.mem_ker]
    ext v
    obtain ⟨h, hh, w', hw', hsum⟩ :=
      Submodule.mem_sup.mp (hcomp.sup_eq_top ▸ Submodule.mem_top (x := v))
    have hwh : QuadraticMap.polar Q w h = 0 := by
      rw [QuadraticMap.polar_comm]
      exact LinearMap.BilinForm.mem_orthogonal_iff.mp hw h hh
    have hww' : QuadraticMap.polar Q w w' = 0 := by
      have h0 := LinearMap.congr_fun hwker ⟨w', hw'⟩
      simpa [polarBilin_restrict, LinearMap.domRestrict₁₂_apply,
        QuadraticMap.polarBilin_apply_apply, LinearMap.zero_apply] using h0
    rw [← hsum]
    simpa [QuadraticMap.polarBilin_apply_apply, QuadraticMap.polar_add_right]
      using congrArg₂ (· + ·) hwh hww'
  rw [hker, Submodule.mem_bot] at hw_bot
  exact hw_bot

/-- **Characteristic-free hyperbolic plane splitting**: whenever `Q.polarBilin.ker = ⊥` and `Q`
admits a nonzero isotropic vector, `V` splits orthogonally as `H ⊕ H⊥` where `H` has dimension
`2`, `Q.restrict H` is isometric to `QuadraticForm.dualProd K K`, and `(Q.restrict H⊥).polarBilin`
has trivial kernel. -/
theorem exists_hyperbolicPlane_splitting {Q : QuadraticForm K V} (hker : Q.polarBilin.ker = ⊥)
    {x : V} (hx0 : x ≠ 0) (hx : Q x = 0) :
    ∃ H : Submodule K V, Module.finrank K H = 2 ∧
      Nonempty ((Q.restrict H).IsometryEquiv (QuadraticForm.dualProd K K)) ∧
      IsCompl H (LinearMap.BilinForm.orthogonal Q.polarBilin H) ∧
      (Q.restrict (LinearMap.BilinForm.orthogonal Q.polarBilin H)).polarBilin.ker = ⊥ := by
  obtain ⟨y, hy, hxy⟩ := exists_hyperbolicPartner hker hx0 hx
  refine ⟨Submodule.span K ({x, y} : Set V), finrank_span_hyperbolicPair hx hy hxy,
    ⟨hyperbolicPlaneIsometryEquiv hx hy hxy⟩, isCompl_orthogonal_span_hyperbolicPair hx hy hxy,
    ker_polarBilin_restrict_orthogonal_hyperbolicPair hker hx hy hxy⟩

end HyperbolicSplitting

/-! ### 3. Fiber Counts for `dualProd` and Orthogonal Products -/

section DualProdCounting

private lemma natCard_mul_eq_zero {K : Type*} [Field K] [Finite K] :
    Nat.card {p : K × K // p.1 * p.2 = 0} = 2 * Nat.card K - 1 := by
  classical
  let : Fintype K := Fintype.ofFinite K
  rw [Nat.card_eq_fintype_card, Nat.card_eq_fintype_card, Fintype.card_subtype]
  have hfilt : (Finset.univ : Finset (K × K)).filter (fun p ↦ p.1 * p.2 = 0) =
      ({0} ×ˢ (Finset.univ : Finset K)) ∪ ((Finset.univ : Finset K) ×ˢ {0}) := by
    ext ⟨a, b⟩
    simp [mul_eq_zero, eq_comm]
  have hinter :
      (({0} ×ˢ (Finset.univ : Finset K)) ∩ ((Finset.univ : Finset K) ×ˢ {0})).card = 1 := by
    have hs : ({0} ×ˢ (Finset.univ : Finset K)) ∩ ((Finset.univ : Finset K) ×ˢ {0}) =
        ({(0, 0)} : Finset (K × K)) := by
      ext ⟨a, b⟩
      simp [eq_comm]
    rw [hs, Finset.card_singleton]
  have hunion := Finset.card_union_add_card_inter
    ({0} ×ˢ (Finset.univ : Finset K)) ((Finset.univ : Finset K) ×ˢ {0})
  rw [hfilt]
  simp only [Finset.card_product, Finset.card_singleton, Finset.card_univ, one_mul, mul_one]
    at hunion
  rw [hinter] at hunion
  omega

private lemma natCard_mul_of_ne_zero {K : Type*} [Field K] [Finite K] {c : K} (hc : c ≠ 0) :
    Nat.card {p : K × K // p.1 * p.2 = c} = Nat.card K - 1 := by
  classical
  let : Fintype K := Fintype.ofFinite K
  have heq : {p : K × K // p.1 * p.2 = c} ≃ Kˣ :=
    { toFun := fun ⟨p, hp⟩ ↦ Units.mk0 p.1 (fun h0 ↦ hc (by simpa [h0] using hp.symm))
      invFun := fun u ↦ ⟨((u : K), (u : K)⁻¹ * c), by simp⟩
      left_inv := fun ⟨⟨a, b⟩, hp⟩ ↦ by
        ext
        · simp
        · have ha : a ≠ 0 := fun h0 ↦ hc (by simpa [h0] using hp.symm)
          simp [← hp, inv_mul_cancel_left₀ ha]
      right_inv := fun u ↦ by ext; simp }
  rw [Nat.card_congr heq, Nat.card_eq_fintype_card, Nat.card_eq_fintype_card, Fintype.card_units]

private def dualProd_equiv_mul {K : Type*} [CommRing K] (c : K) :
    {p : Module.Dual K K × K // QuadraticForm.dualProd K K p = c} ≃
      {q : K × K // q.1 * q.2 = c} := by
  let e : (Module.Dual K K × K) ≃ (K × K) :=
    (LinearMap.ringLmapEquivSelf K K K).toEquiv.prodCongr (Equiv.refl K)
  refine Equiv.subtypeEquiv e (fun ⟨f, b⟩ ↦ ?_)
  change f b = c ↔ f 1 * b = c
  have hfb : f b = f 1 * b := by
    calc f b = f (b • (1 : K)) := by simp
    _ = b * f 1 := by rw [map_smul, smul_eq_mul]
    _ = f 1 * b := mul_comm _ _
  rw [hfb]

/-- Zero-fiber cardinality of `QuadraticForm.dualProd K K` over a finite field `K`. -/
theorem natCard_dualProd_eq_zero {K : Type*} [Field K] [Finite K] :
    Nat.card {p : Module.Dual K K × K // QuadraticForm.dualProd K K p = 0} =
      2 * Nat.card K - 1 := by
  rw [Nat.card_congr (dualProd_equiv_mul 0), natCard_mul_eq_zero]

/-- Nonzero-fiber cardinality of `QuadraticForm.dualProd K K` over a finite field `K`. -/
theorem natCard_dualProd_of_ne_zero {K : Type*} [Field K] [Finite K] {c : K} (hc : c ≠ 0) :
    Nat.card {p : Module.Dual K K × K // QuadraticForm.dualProd K K p = c} = Nat.card K - 1 := by
  rw [Nat.card_congr (dualProd_equiv_mul c), natCard_mul_of_ne_zero hc]

/-- Fiber cardinality of `QuadraticForm.dualProd K K` over a finite field `K`. -/
theorem natCard_dualProd_eq {K : Type*} [Field K] [Finite K] [DecidableEq K] (c : K) :
    Nat.card {p : Module.Dual K K × K // QuadraticForm.dualProd K K p = c} =
      if c = 0 then 2 * Nat.card K - 1 else Nat.card K - 1 := by
  split_ifs with hc
  · subst hc
    exact natCard_dualProd_eq_zero
  · exact natCard_dualProd_of_ne_zero hc

/-- `Finset.filter` fiber count for `p.1 * p.2 = c` on `K × K` over a finite field `K`. -/
theorem card_filter_mul_eq {K : Type*} [Field K] [Fintype K] [DecidableEq K] (c : K) :
    ((Finset.univ : Finset (K × K)).filter fun p ↦ p.1 * p.2 = c).card =
      if c = 0 then 2 * Fintype.card K - 1 else Fintype.card K - 1 := by
  rw [← Fintype.card_subtype, ← Nat.card_eq_fintype_card, ← Nat.card_eq_fintype_card]
  split_ifs with hc
  · subst hc
    exact natCard_mul_eq_zero
  · exact natCard_mul_of_ne_zero hc

private lemma natCard_dualProd_prod_eq {K W : Type*} [Field K] [Finite K]
    [AddCommGroup W] [Module K W] [Finite W] (Q₂ : QuadraticForm K W) (c : K) :
    (Nat.card {p : (Module.Dual K K × K) × W //
        ((QuadraticForm.dualProd K K).prod Q₂) p = c} : ℤ) =
      (Nat.card W : ℤ) * ((Nat.card K : ℤ) - 1) +
        (Nat.card K : ℤ) * (Nat.card {w : W // Q₂ w = c} : ℤ) := by
  classical
  have : Finite (Module.Dual K K) :=
    Finite.of_equiv K (LinearMap.ringLmapEquivSelf K K K).toEquiv.symm
  let : Fintype K := Fintype.ofFinite K
  let : Fintype W := Fintype.ofFinite W
  let : Fintype (Module.Dual K K × K) := Fintype.ofFinite _
  let h := QuadraticForm.dualProd K K
  have hsig : {p : (Module.Dual K K × K) × W // (h.prod Q₂) p = c} ≃
      Σ w : W, {u : Module.Dual K K × K // h u = c - Q₂ w} :=
    { toFun := fun ⟨⟨u, w⟩, hp⟩ ↦ ⟨w, ⟨u, eq_sub_of_add_eq hp⟩⟩
      invFun := fun ⟨w, ⟨u, hu⟩⟩ ↦ ⟨⟨u, w⟩, add_eq_of_eq_sub hu⟩
      left_inv := fun ⟨⟨u, w⟩, _⟩ ↦ rfl
      right_inv := fun ⟨w, ⟨u, _⟩⟩ ↦ rfl }
  rw [Nat.card_congr hsig, Nat.card_eq_fintype_card, Fintype.card_sigma]
  push_cast
  have hterm : ∀ w : W, (Fintype.card {u : Module.Dual K K × K // h u = c - Q₂ w} : ℤ) =
      ((Nat.card K : ℤ) - 1) + if Q₂ w = c then (Nat.card K : ℤ) else 0 := by
    intro w
    rw [← Nat.card_eq_fintype_card, natCard_dualProd_eq]
    have h1 : 1 ≤ Nat.card K := Finite.card_pos
    have h2 : 1 ≤ 2 * Nat.card K := by omega
    by_cases hw : Q₂ w = c
    · have hsub : c - Q₂ w = 0 := sub_eq_zero.mpr hw.symm
      rw [ite_eq_left_iff.mpr (fun hn ↦ (hn hsub).elim),
        ite_eq_left_iff.mpr (fun hn ↦ (hn hw).elim)]
      zify [h1, h2]
      ring
    · have hsub : c - Q₂ w ≠ 0 := sub_ne_zero.mpr (Ne.symm hw)
      rw [ite_eq_right_iff.mpr (fun hn ↦ (hsub hn).elim),
        ite_eq_right_iff.mpr (fun hn ↦ (hw hn).elim)]
      zify [h1]
      rw [add_zero]
  simp_rw [hterm, Finset.sum_add_distrib, Finset.sum_const, Finset.card_univ, nsmul_eq_mul,
    ← Nat.card_eq_fintype_card, Finset.sum_ite, Finset.sum_const_zero, add_zero,
    Finset.sum_const, nsmul_eq_mul]
  have hfilter : ((Finset.univ : Finset W).filter (fun w ↦ Q₂ w = c)).card =
      Nat.card {w : W // Q₂ w = c} := by
    rw [Nat.card_eq_fintype_card, Fintype.card_subtype]
  rw [hfilter]
  ring

end DualProdCounting

/-! ### 4. Anisotropic Binary Forms via Field Norms and Main Quadric Counting Theorem -/

section AnisotropicBinary

private lemma natCard_fiber_of_finrank_eq_two_of_anisotropic {K V : Type*}
    [Field K] [Finite K] [AddCommGroup V] [Module K V]
    (Q : QuadraticForm K V) (hV : Module.finrank K V = 2) (hQ : Q.Anisotropic) :
    Nat.card {v : V // Q v = 0} = 1 ∧
      ∀ c : K, c ≠ 0 → Nat.card {v : V // Q v = c} = Nat.card K + 1 := by
  have : FiniteDimensional K V := Module.finite_of_finrank_pos (by omega)
  have : Finite V := Module.finite_of_finite K
  refine ⟨?_, fun d hd ↦ ?_⟩
  · have heq : {v : V // Q v = 0} ≃ Unit :=
      { toFun := fun _ ↦ ()
        invFun := fun _ ↦ ⟨0, map_zero Q⟩
        left_inv := fun ⟨v, hv⟩ ↦ Subtype.ext (hQ v hv).symm
        right_inv := fun _ ↦ rfl }
    rw [Nat.card_congr heq, Nat.card_unique]
  · let b₀ : Module.Basis (Fin 2) K V := Module.finBasisOfFinrankEq K V hV
    let e₁ : V := b₀ 0
    let e₂ : V := b₀ 1
    have ha : Q e₁ ≠ 0 := fun h0 ↦ b₀.ne_zero 0 (hQ e₁ h0)
    let a : K := Q e₁
    let Q' : QuadraticForm K V := a⁻¹ • Q
    have hQ'e₁ : Q' e₁ = 1 := by simp [Q', a, ha]
    let β : K := QuadraticMap.polar Q' e₁ e₂
    let γ : K := Q' e₂
    let f : Polynomial K := Polynomial.X ^ 2 + Polynomial.C β * Polynomial.X + Polynomial.C γ
    have hf_monic : f.Monic := by
      dsimp only [f]
      rw [add_assoc]
      exact Polynomial.monic_X_pow_add (by compute_degree!)
    have hf_deg : f.natDegree = 2 := by
      dsimp only [f]
      compute_degree!
    have hf_irr : Irreducible f := by
      refine Polynomial.irreducible_of_degree_le_three_of_not_isRoot
        (by rw [hf_deg]; decide) (fun r hr ↦ ?_)
      have hpoly : r ^ 2 + β * r + γ = 0 := by
        simpa [f, Polynomial.IsRoot.def, pow_two] using hr
      have hval : Q' (r • e₁ + e₂) = 0 := by
        rw [QuadraticMap.map_add Q', QuadraticMap.map_smul, hQ'e₁, smul_eq_mul, mul_one,
          QuadraticMap.polar_smul_left, smul_eq_mul]
        change r * r + γ + r * β = 0
        rw [← hpoly]
        ring
      have hQ'aniso : Q'.Anisotropic := fun v hv ↦ hQ v (by
        have : a⁻¹ * Q v = 0 := hv
        exact (mul_eq_zero.mp this).resolve_left (inv_ne_zero ha))
      have hzero : r • e₁ + e₂ = 0 := hQ'aniso _ hval
      have hcoord := congrArg (fun v ↦ b₀.repr v 1) hzero
      simp [e₁, e₂] at hcoord
    have : Fact (Irreducible f) := ⟨hf_irr⟩
    let E := AdjoinRoot f
    have : FiniteDimensional K E := hf_monic.finite_adjoinRoot
    have : Finite E := Module.finite_of_finite K
    let pb : PowerBasis K E := AdjoinRoot.powerBasis' hf_monic
    let bE : Module.Basis (Fin 2) K E := pb.basis.reindex (finCongr hf_deg)
    let α : E := AdjoinRoot.root f
    have hα0 : bE 0 = 1 := by simp [bE, pb, finCongr]
    have hα1 : bE 1 = α := by simp [bE, pb, α, finCongr]
    have hαsq : α ^ 2 = -(β • α + γ • (1 : E)) := by
      have haeval : Polynomial.aeval α f = 0 := by
        rw [AdjoinRoot.aeval_eq]
        exact AdjoinRoot.mk_self
      simp only [f, map_add, map_pow, map_mul, Polynomial.aeval_X, Polynomial.aeval_C] at haeval
      rw [Algebra.smul_def, Algebra.smul_def, mul_one]
      linear_combination haeval
    let φ : V →ₗ[K] E := b₀.constr K (fun i ↦ if i = 0 then (1 : E) else -α)
    let ψ : E →ₗ[K] V := bE.constr K (fun i ↦ if i = 0 then e₁ else -e₂)
    have hφ0 : φ e₁ = 1 := by simp [φ, e₁]
    have hφ1 : φ e₂ = -α := by simp [φ, e₂]
    have hψ0 : ψ 1 = e₁ := by
      rw [← hα0]
      simp [ψ]
    have hψ1 : ψ α = -e₂ := by
      rw [← hα1]
      simp [ψ]
    have hφψ : φ ∘ₗ ψ = LinearMap.id := by
      apply bE.ext
      intro i
      fin_cases i
      · simp [hα0, hψ0, hφ0]
      · simp [hα1, hψ1, hφ1]
    have hψφ : ψ ∘ₗ φ = LinearMap.id := by
      apply b₀.ext
      intro i
      fin_cases i
      · change ψ (φ e₁) = e₁
        rw [hφ0, hψ0]
      · change ψ (φ e₂) = e₂
        rw [hφ1, map_neg, hψ1, neg_neg]
    let eVE : V ≃ₗ[K] E := LinearEquiv.ofLinearMap φ ψ hφψ hψφ
    have hrepr0 : ∀ u v : K, bE.repr (u • bE 0 + v • bE 1) 0 = u := fun u v ↦ by
      simp [Module.Basis.repr_self]
    have hrepr1 : ∀ u v : K, bE.repr (u • bE 0 + v • bE 1) 1 = v := fun u v ↦ by
      simp [Module.Basis.repr_self]
    have hnorm : ∀ x y : K, Algebra.norm K (x • (1 : E) - y • α) =
        x ^ 2 + β * x * y + γ * y ^ 2 := by
      intro x y
      let z : E := x • (1 : E) - y • α
      rw [Algebra.norm_eq_matrix_det bE z, Matrix.det_fin_two]
      have hz0 : z * bE 0 = x • bE 0 + (-y) • bE 1 := by
        rw [hα0, hα1]
        simp only [z, mul_one, sub_eq_add_neg, neg_smul]
      have hz1 : z * bE 1 = (γ * y) • bE 0 + (x + β * y) • bE 1 := by
        rw [hα0, hα1]
        have hmul : (x • (1 : E) - y • α) * α = x • α - y • α ^ 2 := by
          simp only [sub_mul, smul_mul_assoc, one_mul, ← pow_two]
        rw [hmul, hαsq]
        simp only [Algebra.smul_def, map_add, map_mul, mul_one]
        ring
      have h00 : Algebra.leftMulMatrix bE z 0 0 = x := by
        rw [Algebra.leftMulMatrix_eq_repr_mul, hz0, hrepr0]
      have h10 : Algebra.leftMulMatrix bE z 1 0 = -y := by
        rw [Algebra.leftMulMatrix_eq_repr_mul, hz0, hrepr1]
      have h01 : Algebra.leftMulMatrix bE z 0 1 = γ * y := by
        rw [Algebra.leftMulMatrix_eq_repr_mul, hz1, hrepr0]
      have h11 : Algebra.leftMulMatrix bE z 1 1 = x + β * y := by
        rw [Algebra.leftMulMatrix_eq_repr_mul, hz1, hrepr1]
      rw [h00, h11, h01, h10]
      ring
    have hQnorm : ∀ v : V, Q v = a * Algebra.norm K (eVE v) := by
      intro v
      have hv : v = b₀.repr v 0 • e₁ + b₀.repr v 1 • e₂ := by
        calc v = ∑ i : Fin 2, b₀.repr v i • b₀ i := (b₀.sum_repr v).symm
        _ = b₀.repr v 0 • e₁ + b₀.repr v 1 • e₂ := by rw [Fin.sum_univ_two]
      have hev : eVE v = b₀.repr v 0 • (1 : E) - b₀.repr v 1 • α := by
        calc eVE v = φ v := rfl
        _ = b₀.repr v 0 • φ e₁ + b₀.repr v 1 • φ e₂ := by
              conv_lhs => rw [hv]
              rw [map_add, map_smul, map_smul]
        _ = b₀.repr v 0 • (1 : E) - b₀.repr v 1 • α := by
              rw [hφ0, hφ1, smul_neg, sub_eq_add_neg]
      rw [hev, hnorm (b₀.repr v 0) (b₀.repr v 1)]
      have hQ'v : Q' v = b₀.repr v 0 ^ 2 + β * b₀.repr v 0 * b₀.repr v 1 +
          γ * b₀.repr v 1 ^ 2 := by
        conv_lhs => rw [hv]
        rw [QuadraticMap.map_add Q', QuadraticMap.map_smul, QuadraticMap.map_smul, hQ'e₁,
          smul_eq_mul, mul_one, QuadraticMap.polar_smul_left, QuadraticMap.polar_smul_right,
          smul_eq_mul, smul_eq_mul, smul_eq_mul]
        change (b₀.repr v 0) * (b₀.repr v 0) + (b₀.repr v 1) * (b₀.repr v 1) * γ +
          (b₀.repr v 0) * ((b₀.repr v 1) * β) = _
        ring
      have hQv : Q v = a * Q' v := by
        simp [Q', a, mul_inv_cancel_left₀ ha]
      rw [hQv, hQ'v]
    have hbij : {v : V // Q v = d} ≃ {z : E // Algebra.norm K z = a⁻¹ * d} :=
      Equiv.subtypeEquiv eVE.toEquiv (fun v ↦ by
        change Q v = d ↔ Algebra.norm K (eVE v) = a⁻¹ * d
        rw [hQnorm v]
        exact ⟨fun h ↦ by rw [← h, inv_mul_cancel_left₀ ha],
          fun h ↦ by rw [h, mul_inv_cancel_left₀ ha]⟩)
    rw [Nat.card_congr hbij,
      FiniteField.natCard_norm_fiber_of_ne_zero (mul_ne_zero (inv_ne_zero ha) hd)]
    have hfinE : Module.finrank K E = 2 := by
      rw [Module.finrank_eq_card_basis bE, Fintype.card_fin]
    rw [Module.natCard_eq_pow_finrank (K := K) (V := E), hfinE]
    have hq1 : 1 ≤ Nat.card K := Finite.card_pos
    have hq2 : 2 ≤ Nat.card K := Finite.one_lt_card
    have hpow1 : 1 ≤ Nat.card K ^ 2 := Nat.one_le_pow 2 (Nat.card K) hq1
    have hdiv : Nat.card K ^ 2 - 1 = (Nat.card K + 1) * (Nat.card K - 1) := by
      zify [hq1, hpow1]
      ring
    rw [hdiv, Nat.mul_div_cancel _ (by omega)]

end AnisotropicBinary

section QuadricCounting

private lemma card_natCard_eq_of_isometryEquiv {K V W : Type*} [Field K]
    [AddCommGroup V] [Module K V] [AddCommGroup W] [Module K W]
    {Q₁ : QuadraticForm K V} {Q₂ : QuadraticForm K W} (e : Q₁.IsometryEquiv Q₂) (c : K) :
    Nat.card {v : V // Q₁ v = c} = Nat.card {w : W // Q₂ w = c} :=
  Nat.card_congr (Equiv.subtypeEquiv e.toEquiv (fun v ↦ by simp [e.map_app]))

private lemma natCard_fiber_base_one {K V : Type*} [Field K] [Finite K]
    [AddCommGroup V] [Module K V] (Q : QuadraticForm K V)
    (hQ : Q.Nondegenerate) (hV : Module.finrank K V = 2) :
    ∃ ε : ℤ, (ε = 1 ∨ ε = -1) ∧
      (Nat.card {v : V // Q v = 0} : ℤ) =
        (Nat.card K : ℤ) ^ 1 + ε * (Nat.card K : ℤ) ^ 0 * ((Nat.card K : ℤ) - 1) ∧
      ∀ c : K, c ≠ 0 →
        (Nat.card {v : V // Q v = c} : ℤ) =
          (Nat.card K : ℤ) ^ 1 - ε * (Nat.card K : ℤ) ^ 0 := by
  have : FiniteDimensional K V := Module.finite_of_finrank_pos (by omega)
  have hker : Q.polarBilin.ker = ⊥ :=
    LinearMap.BilinForm.Nondegenerate.ker_eq_bot
      ((QuadraticMap.nondegenerate_polar_iff_of_even_finrank (Q := Q) ⟨1, by omega⟩).mpr hQ)
  have hq1 : 1 ≤ Nat.card K := Finite.card_pos
  by_cases hiso : ∃ x : V, x ≠ 0 ∧ Q x = 0
  · obtain ⟨x, hx0, hx⟩ := hiso
    obtain ⟨y, hy, hxy⟩ := exists_hyperbolicPartner hker hx0 hx
    have hH : Submodule.span K ({x, y} : Set V) = ⊤ :=
      Submodule.eq_top_of_finrank_eq ((finrank_span_hyperbolicPair hx hy hxy).trans hV.symm)
    let eTop : (Q.restrict (⊤ : Submodule K V)).IsometryEquiv Q :=
      { toLinearEquiv := Submodule.topEquiv
        map_app' := fun _ ↦ rfl }
    let eEq : (Q.restrict (Submodule.span K ({x, y} : Set V))).IsometryEquiv
        (Q.restrict (⊤ : Submodule K V)) :=
      { toLinearEquiv := LinearEquiv.ofEq _ _ hH
        map_app' := fun _ ↦ rfl }
    let e : Q.IsometryEquiv (QuadraticForm.dualProd K K) :=
      (eEq.trans eTop).symm.trans (hyperbolicPlaneIsometryEquiv hx hy hxy)
    refine ⟨1, Or.inl rfl, ?_, fun c hc ↦ ?_⟩
    · rw [card_natCard_eq_of_isometryEquiv e, natCard_dualProd_eq_zero]
      have hq2 : 1 ≤ 2 * Nat.card K := by omega
      simp only [pow_one, pow_zero, one_mul]
      zify [hq1, hq2]
      ring
    · rw [card_natCard_eq_of_isometryEquiv e, natCard_dualProd_of_ne_zero hc]
      simp only [pow_one, pow_zero, one_mul]
      zify [hq1]
  · push Not at hiso
    have hAniso : Q.Anisotropic := fun x hx ↦ by_contra fun hx0 ↦ hiso x hx0 hx
    obtain ⟨h0, hc⟩ := natCard_fiber_of_finrank_eq_two_of_anisotropic Q hV hAniso
    refine ⟨-1, Or.inr rfl, ?_, fun c hcnz ↦ ?_⟩
    · rw [h0]
      ring
    · rw [hc c hcnz]
      push_cast
      ring

private lemma exists_finiteQuadricSign_aux {K : Type*} [Field K] [Finite K] :
    ∀ (m : ℕ) (V : Type*) [AddCommGroup V] [Module K V]
      (Q : QuadraticForm K V), Q.Nondegenerate → 1 ≤ m → Module.finrank K V = 2 * m →
      ∃ ε : ℤ, (ε = 1 ∨ ε = -1) ∧
        (Nat.card {v : V // Q v = 0} : ℤ) =
          (Nat.card K : ℤ) ^ (2 * m - 1) +
            ε * (Nat.card K : ℤ) ^ (m - 1) * ((Nat.card K : ℤ) - 1) ∧
        ∀ c : K, c ≠ 0 →
          (Nat.card {v : V // Q v = c} : ℤ) =
            (Nat.card K : ℤ) ^ (2 * m - 1) - ε * (Nat.card K : ℤ) ^ (m - 1) := by
  intro m
  induction m with
  | zero => intro _ _ _ _ _ hm0; omega
  | succ k ih =>
    intro V' _ _ Q' hQ' _ hV'
    rcases k with _ | k
    · simpa using natCard_fiber_base_one Q' hQ' hV'
    · set m' : ℕ := k + 1
      have hm' : 1 ≤ m' := by omega
      have : FiniteDimensional K V' := Module.finite_of_finrank_pos (by omega)
      have hker : Q'.polarBilin.ker = ⊥ :=
        LinearMap.BilinForm.Nondegenerate.ker_eq_bot
          ((QuadraticMap.nondegenerate_polar_iff_of_even_finrank (Q := Q') ⟨m' + 1, by omega⟩).mpr
            hQ')
      obtain ⟨x, hx, hx0⟩ : ∃ x : V', Q' x = 0 ∧ x ≠ 0 := by
        simpa [QuadraticMap.Anisotropic] using QuadraticForm.not_anisotropic_of_finite Q' (by omega)
      obtain ⟨H, hH_fin, ⟨eH⟩, hH_compl, hW_ker⟩ :=
        exists_hyperbolicPlane_splitting hker hx0 hx
      set W := LinearMap.BilinForm.orthogonal Q'.polarBilin H
      have hW_fin : Module.finrank K W = 2 * m' := by
        have hsum := Submodule.finrank_add_eq_of_isCompl hH_compl
        rw [hH_fin, hV'] at hsum
        omega
      have : FiniteDimensional K W := Module.finite_of_finrank_pos (by omega)
      have : Finite W := Module.finite_of_finite K
      have hW_nondeg : (Q'.restrict W).Nondegenerate :=
        nondegenerate_of_ker_polarBilin_eq_bot hW_ker
      obtain ⟨ε, hε, hW0, hWc⟩ := ih W (Q'.restrict W) hW_nondeg hm' hW_fin
      let eFull : ((QuadraticForm.dualProd K K).prod (Q'.restrict W)).IsometryEquiv Q' :=
        (eH.symm.prod (IsometryEquiv.refl (Q'.restrict W))).trans
          (IsometryEquiv.prodRestrictOrthogonal Q' H hH_compl)
      have hWcard : Nat.card W = Nat.card K ^ (2 * m') := by
        rw [Module.natCard_eq_pow_finrank (K := K) (V := W), hW_fin]
      have hpow1 : (Nat.card K : ℤ) ^ (2 * (m' + 1) - 1) =
          (Nat.card K : ℤ) * (Nat.card K : ℤ) ^ (2 * m') := by
        rw [show 2 * (m' + 1) - 1 = 2 * m' + 1 by omega, pow_succ']
      have hpow2 : (Nat.card K : ℤ) ^ (2 * m') =
          (Nat.card K : ℤ) * (Nat.card K : ℤ) ^ (2 * m' - 1) := by
        conv_lhs => rw [show 2 * m' = (2 * m' - 1) + 1 by omega, pow_succ']
      have hpow3 : (Nat.card K : ℤ) ^ m' =
          (Nat.card K : ℤ) * (Nat.card K : ℤ) ^ (m' - 1) := by
        conv_lhs => rw [show m' = (m' - 1) + 1 by omega, pow_succ']
      refine ⟨ε, hε, ?_, fun c hcnz ↦ ?_⟩
      · rw [card_natCard_eq_of_isometryEquiv eFull.symm, natCard_dualProd_prod_eq, hWcard, hW0]
        push_cast
        rw [hpow1, hpow2, hpow3]
        ring
      · rw [card_natCard_eq_of_isometryEquiv eFull.symm, natCard_dualProd_prod_eq, hWcard,
          hWc c hcnz]
        push_cast
        rw [hpow1, hpow2, hpow3]
        ring

/-- `Nat.card` version of the **Finite Quadric Fiber-Counting Theorem**. -/
theorem existsUnique_finiteQuadricSign_natCard {K V : Type*} [Field K] [Finite K]
    [AddCommGroup V] [Module K V] (Q : QuadraticForm K V)
    (hQ : Q.Nondegenerate) {m : ℕ} (hm : 1 ≤ m) (hV : Module.finrank K V = 2 * m) :
    ∃! ε : ℤ, (ε = 1 ∨ ε = -1) ∧
      (Nat.card {v : V // Q v = 0} : ℤ) =
        (Nat.card K : ℤ) ^ (2 * m - 1) +
          ε * (Nat.card K : ℤ) ^ (m - 1) * ((Nat.card K : ℤ) - 1) ∧
      ∀ c : K, c ≠ 0 →
        (Nat.card {v : V // Q v = c} : ℤ) =
          (Nat.card K : ℤ) ^ (2 * m - 1) - ε * (Nat.card K : ℤ) ^ (m - 1) := by
  obtain ⟨ε, hε, h0, hc⟩ := exists_finiteQuadricSign_aux m V Q hQ hm hV
  refine ⟨ε, ⟨hε, h0, hc⟩, fun ε' ⟨_, h0', _⟩ ↦ ?_⟩
  have hq : (2 : ℤ) ≤ Nat.card K := Int.ofNat_le.mpr Finite.one_lt_card
  have hpos : (0 : ℤ) < (Nat.card K : ℤ) ^ (m - 1) * ((Nat.card K : ℤ) - 1) :=
    mul_pos (pow_pos (by omega) _) (by omega)
  have heq : (ε' - ε) * ((Nat.card K : ℤ) ^ (m - 1) * ((Nat.card K : ℤ) - 1)) = 0 := by
    linarith
  exact sub_eq_zero.mp ((mul_eq_zero.mp heq).resolve_right hpos.ne')

/-- **Finite Quadric Fiber-Counting Theorem**: for a nondegenerate quadratic form `Q` on a
`2 * m`-dimensional vector space `V` (`1 ≤ m`) over a finite field `K` of order `q`, there exists
a unique sign `ε ∈ {1, -1}` determining every fiber cardinality `#{v ∈ V | Q v = c}`:
`q ^ (2m - 1) + ε q ^ (m - 1) (q - 1)` for `c = 0`, and `q ^ (2m - 1) - ε q ^ (m - 1)` for
`c ≠ 0`. -/
theorem existsUnique_finiteQuadricSign {K V : Type*} [Field K] [Fintype K]
    [AddCommGroup V] [Module K V] [Fintype V] [DecidableEq K] (Q : QuadraticForm K V)
    (hQ : Q.Nondegenerate) {m : ℕ} (hm : 1 ≤ m) (hV : Module.finrank K V = 2 * m) :
    ∃! ε : ℤ, (ε = 1 ∨ ε = -1) ∧
      (((Finset.univ : Finset V).filter fun v ↦ Q v = 0).card : ℤ) =
        (Fintype.card K : ℤ) ^ (2 * m - 1) +
          ε * (Fintype.card K : ℤ) ^ (m - 1) * ((Fintype.card K : ℤ) - 1) ∧
      ∀ c : K, c ≠ 0 →
        (((Finset.univ : Finset V).filter fun v ↦ Q v = c).card : ℤ) =
          (Fintype.card K : ℤ) ^ (2 * m - 1) - ε * (Fintype.card K : ℤ) ^ (m - 1) := by
  have hcast : ∀ c : K, ((Finset.univ : Finset V).filter fun v ↦ Q v = c).card =
      Nat.card {v : V // Q v = c} := fun c ↦ by
    rw [Nat.card_eq_fintype_card, Fintype.card_subtype]
  simpa only [hcast, Nat.card_eq_fintype_card] using
    existsUnique_finiteQuadricSign_natCard Q hQ hm hV

/-- The **finite quadric sign** `ε(Q) ∈ {1, -1}` of a nondegenerate quadratic form `Q` on a
finite-dimensional vector space `V` of positive even dimension over a finite field `K` (and `1`
outside that regime). -/
noncomputable def finiteQuadricSign {K V : Type*} [Field K] [Finite K]
    [AddCommGroup V] [Module K V] (Q : QuadraticForm K V) : ℤ :=
  @dite ℤ (Q.Nondegenerate ∧ ∃ m : ℕ, 1 ≤ m ∧ Module.finrank K V = 2 * m)
    (Classical.propDecidable _)
    (fun h ↦ Classical.choose
      (existsUnique_finiteQuadricSign_natCard Q h.1 h.2.choose_spec.1 h.2.choose_spec.2).exists)
    (fun _ ↦ 1)

/-- Definitional formula for `QuadraticMap.finiteQuadricSign`. -/
theorem finiteQuadricSign_def {K V : Type*} [Field K] [Finite K]
    [AddCommGroup V] [Module K V] (Q : QuadraticForm K V) :
    Q.finiteQuadricSign =
      @dite ℤ (Q.Nondegenerate ∧ ∃ m : ℕ, 1 ≤ m ∧ Module.finrank K V = 2 * m)
        (Classical.propDecidable _)
        (fun h ↦ Classical.choose
          (existsUnique_finiteQuadricSign_natCard
            Q h.1 h.2.choose_spec.1 h.2.choose_spec.2).exists)
        (fun _ ↦ 1) := by rfl

/-- The finite quadric sign belongs to `{1, -1}`. -/
theorem finiteQuadricSign_eq_one_or_neg_one {K V : Type*} [Field K] [Finite K]
    [AddCommGroup V] [Module K V] (Q : QuadraticForm K V) :
    Q.finiteQuadricSign = 1 ∨ Q.finiteQuadricSign = -1 := by
  rw [finiteQuadricSign_def]
  split_ifs with h
  · exact (Classical.choose_spec
      (existsUnique_finiteQuadricSign_natCard
        Q h.1 h.2.choose_spec.1 h.2.choose_spec.2).exists).1
  · exact Or.inl rfl

/-- Zero-fiber cardinality formula in terms of `Q.finiteQuadricSign` and `Nat.card`. -/
theorem natCard_eq_zero_of_finiteQuadricSign {K V : Type*} [Field K] [Finite K]
    [AddCommGroup V] [Module K V] (Q : QuadraticForm K V)
    (hQ : Q.Nondegenerate) {m : ℕ} (hm : 1 ≤ m) (hV : Module.finrank K V = 2 * m) :
    (Nat.card {v : V // Q v = 0} : ℤ) =
      (Nat.card K : ℤ) ^ (2 * m - 1) +
        Q.finiteQuadricSign * (Nat.card K : ℤ) ^ (m - 1) * ((Nat.card K : ℤ) - 1) := by
  rw [finiteQuadricSign_def]
  split_ifs with h'
  · have hspec := Classical.choose_spec
      (existsUnique_finiteQuadricSign_natCard Q h'.1 h'.2.choose_spec.1 h'.2.choose_spec.2).exists
    have hm_eq : h'.2.choose = m := by
      have := h'.2.choose_spec.2
      omega
    simpa only [hm_eq] using hspec.2.1
  · exact False.elim (h' ⟨hQ, m, hm, hV⟩)

/-- Nonzero-fiber cardinality formula in terms of `Q.finiteQuadricSign` and `Nat.card`. -/
theorem natCard_eq_of_ne_zero_of_finiteQuadricSign {K V : Type*} [Field K] [Finite K]
    [AddCommGroup V] [Module K V] (Q : QuadraticForm K V)
    (hQ : Q.Nondegenerate) {m : ℕ} (hm : 1 ≤ m) (hV : Module.finrank K V = 2 * m)
    {c : K} (hc : c ≠ 0) :
    (Nat.card {v : V // Q v = c} : ℤ) =
      (Nat.card K : ℤ) ^ (2 * m - 1) - Q.finiteQuadricSign * (Nat.card K : ℤ) ^ (m - 1) := by
  rw [finiteQuadricSign_def]
  split_ifs with h'
  · have hspec := Classical.choose_spec
      (existsUnique_finiteQuadricSign_natCard Q h'.1 h'.2.choose_spec.1 h'.2.choose_spec.2).exists
    have hm_eq : h'.2.choose = m := by
      have := h'.2.choose_spec.2
      omega
    simpa only [hm_eq] using hspec.2.2 c hc
  · exact False.elim (h' ⟨hQ, m, hm, hV⟩)

/-- Zero-fiber `Finset.filter` cardinality formula in terms of `Q.finiteQuadricSign`. -/
theorem card_filter_eq_zero_of_finiteQuadricSign {K V : Type*} [Field K] [Fintype K]
    [AddCommGroup V] [Module K V] [Fintype V] [DecidableEq K] (Q : QuadraticForm K V)
    (hQ : Q.Nondegenerate) {m : ℕ} (hm : 1 ≤ m) (hV : Module.finrank K V = 2 * m) :
    (((Finset.univ : Finset V).filter fun v ↦ Q v = 0).card : ℤ) =
      (Fintype.card K : ℤ) ^ (2 * m - 1) +
        Q.finiteQuadricSign * (Fintype.card K : ℤ) ^ (m - 1) * ((Fintype.card K : ℤ) - 1) := by
  rw [← Fintype.card_subtype, ← Nat.card_eq_fintype_card, ← Nat.card_eq_fintype_card]
  exact natCard_eq_zero_of_finiteQuadricSign Q hQ hm hV

/-- Nonzero-fiber `Finset.filter` cardinality formula in terms of `Q.finiteQuadricSign`. -/
theorem card_filter_eq_of_ne_zero_of_finiteQuadricSign {K V : Type*} [Field K] [Fintype K]
    [AddCommGroup V] [Module K V] [Fintype V] [DecidableEq K] (Q : QuadraticForm K V)
    (hQ : Q.Nondegenerate) {m : ℕ} (hm : 1 ≤ m) (hV : Module.finrank K V = 2 * m)
    {c : K} (hc : c ≠ 0) :
    (((Finset.univ : Finset V).filter fun v ↦ Q v = c).card : ℤ) =
      (Fintype.card K : ℤ) ^ (2 * m - 1) -
        Q.finiteQuadricSign * (Fintype.card K : ℤ) ^ (m - 1) := by
  rw [← Fintype.card_subtype, ← Nat.card_eq_fintype_card, ← Nat.card_eq_fintype_card]
  exact natCard_eq_of_ne_zero_of_finiteQuadricSign Q hQ hm hV hc

/-- Uniqueness of `Q.finiteQuadricSign` from the zero-fiber `Nat.card` identity. -/
theorem finiteQuadricSign_eq_of_natCard_eq_zero {K V : Type*} [Field K] [Finite K]
    [AddCommGroup V] [Module K V] (Q : QuadraticForm K V)
    (hQ : Q.Nondegenerate) {m : ℕ} (hm : 1 ≤ m) (hV : Module.finrank K V = 2 * m)
    {ε : ℤ} (h0 : (Nat.card {v : V // Q v = 0} : ℤ) =
      (Nat.card K : ℤ) ^ (2 * m - 1) + ε * (Nat.card K : ℤ) ^ (m - 1) * ((Nat.card K : ℤ) - 1)) :
    Q.finiteQuadricSign = ε := by
  have hQ0 := natCard_eq_zero_of_finiteQuadricSign Q hQ hm hV
  have hq : (2 : ℤ) ≤ Nat.card K := Int.ofNat_le.mpr Finite.one_lt_card
  have hpos : (0 : ℤ) < (Nat.card K : ℤ) ^ (m - 1) * ((Nat.card K : ℤ) - 1) :=
    mul_pos (pow_pos (by omega) _) (by omega)
  have heq : (Q.finiteQuadricSign - ε) *
      ((Nat.card K : ℤ) ^ (m - 1) * ((Nat.card K : ℤ) - 1)) = 0 := by
    linarith
  exact sub_eq_zero.mp ((mul_eq_zero.mp heq).resolve_right hpos.ne')

/-- Uniqueness of `Q.finiteQuadricSign` from the zero-fiber `Finset.filter` identity. -/
theorem finiteQuadricSign_eq_of_card_filter_eq_zero {K V : Type*} [Field K] [Fintype K]
    [AddCommGroup V] [Module K V] [Fintype V] [DecidableEq K] (Q : QuadraticForm K V)
    (hQ : Q.Nondegenerate) {m : ℕ} (hm : 1 ≤ m) (hV : Module.finrank K V = 2 * m)
    {ε : ℤ} (h0 : (((Finset.univ : Finset V).filter fun v ↦ Q v = 0).card : ℤ) =
      (Fintype.card K : ℤ) ^ (2 * m - 1) +
        ε * (Fintype.card K : ℤ) ^ (m - 1) * ((Fintype.card K : ℤ) - 1)) :
    Q.finiteQuadricSign = ε := by
  apply finiteQuadricSign_eq_of_natCard_eq_zero Q hQ hm hV
  simpa only [Nat.card_eq_fintype_card, Fintype.card_subtype] using h0

/-- Isometric quadratic forms have the same `finiteQuadricSign`. -/
theorem IsometryEquiv.finiteQuadricSign_eq {K V W : Type*} [Field K] [Finite K]
    [AddCommGroup V] [Module K V] [AddCommGroup W] [Module K W]
    {Q₁ : QuadraticForm K V} {Q₂ : QuadraticForm K W} (e : Q₁.IsometryEquiv Q₂)
    (hQ₁ : Q₁.Nondegenerate) {m : ℕ} (hm : 1 ≤ m) (hV : Module.finrank K V = 2 * m) :
    Q₁.finiteQuadricSign = Q₂.finiteQuadricSign := by
  have : FiniteDimensional K V := Module.finite_of_finrank_pos (by omega)
  have : FiniteDimensional K W := e.toLinearEquiv.finiteDimensional
  have hW : Module.finrank K W = 2 * m := by
    rw [← e.toLinearEquiv.finrank_eq, hV]
  have hker₁ : Q₁.polarBilin.ker = ⊥ :=
    LinearMap.BilinForm.Nondegenerate.ker_eq_bot
      ((QuadraticMap.nondegenerate_polar_iff_of_even_finrank (Q := Q₁) ⟨m, by omega⟩).mpr hQ₁)
  have hker₂ : Q₂.polarBilin.ker = ⊥ := by
    rw [LinearMap.ker_eq_bot']
    intro w hw
    apply e.toLinearEquiv.symm.injective
    rw [map_zero, ← Submodule.mem_bot (R := K) (M := V), ← hker₁, LinearMap.mem_ker]
    ext v
    have h0 := LinearMap.congr_fun hw (e v)
    simp only [QuadraticMap.polarBilin_apply_apply, LinearMap.zero_apply] at h0 ⊢
    have hpolar : QuadraticMap.polar Q₁ (e.symm w) v =
        QuadraticMap.polar Q₂ w (e v) := by
      have hadd : Q₁ (e.symm w + v) = Q₂ (w + e v) := by
        rw [← e.map_app (e.symm w + v), map_add, e.apply_symm_apply]
      have hw' : Q₁ (e.symm w) = Q₂ w := by
        rw [← e.map_app (e.symm w), e.apply_symm_apply]
      have hv' : Q₁ v = Q₂ (e v) := (e.map_app v).symm
      simp only [QuadraticMap.polar, hadd, hw', hv']
    exact hpolar.trans h0
  have hQ₂ : Q₂.Nondegenerate := nondegenerate_of_ker_polarBilin_eq_bot hker₂
  have h0 := natCard_eq_zero_of_finiteQuadricSign Q₁ hQ₁ hm hV
  rw [card_natCard_eq_of_isometryEquiv e] at h0
  exact (finiteQuadricSign_eq_of_natCard_eq_zero Q₂ hQ₂ hm hW h0).symm

/-- `QuadraticForm.dualProd K K` is nondegenerate over any field `K`. -/
theorem nondegenerate_dualProd (K : Type*) [Field K] :
    (QuadraticForm.dualProd K K).Nondegenerate := by
  apply nondegenerate_of_ker_polarBilin_eq_bot
  rw [LinearMap.ker_eq_bot']
  intro ⟨f, b⟩ h
  have hf1 : f 1 = 0 := by
    have h0 := LinearMap.congr_fun h (0, 1)
    simpa [QuadraticMap.polarBilin_apply_apply, QuadraticMap.polar, QuadraticForm.dualProd_apply]
      using h0
  have hb : b = 0 := by
    have h0 := LinearMap.congr_fun h (LinearMap.id, 0)
    simpa [QuadraticMap.polarBilin_apply_apply, QuadraticMap.polar, QuadraticForm.dualProd_apply]
      using h0
  refine Prod.ext (LinearMap.ext fun t ↦ ?_) hb
  calc f t = f (t • (1 : K)) := by simp
  _ = t * f 1 := by rw [map_smul, smul_eq_mul]
  _ = 0 := by rw [hf1, mul_zero]

/-- Over any finite field `K`, the hyperbolic plane `QuadraticForm.dualProd K K` has
`finiteQuadricSign` equal to `1`. -/
@[simp]
theorem finiteQuadricSign_dualProd (K : Type*) [Field K] [Finite K] :
    (QuadraticForm.dualProd K K).finiteQuadricSign = 1 := by
  have hfin : Module.finrank K (Module.Dual K K × K) = 2 * 1 := by
    rw [Module.finrank_prod, Subspace.dual_finrank_eq, Module.finrank_self]
  apply finiteQuadricSign_eq_of_natCard_eq_zero _ (nondegenerate_dualProd K) le_rfl hfin
  rw [natCard_dualProd_eq_zero]
  have hq : 1 ≤ Nat.card K := Finite.card_pos
  have hq2 : 1 ≤ 2 * Nat.card K := by omega
  simp only [Nat.sub_self, pow_zero, mul_one, one_mul]
  zify [hq, hq2]
  ring

/-- Scaling a quadratic form by a nonzero scalar preserves `finiteQuadricSign`. -/
theorem finiteQuadricSign_smul {K V : Type*} [Field K] [Finite K]
    [AddCommGroup V] [Module K V] (Q : QuadraticForm K V)
    (hQ : Q.Nondegenerate) {m : ℕ} (hm : 1 ≤ m) (hV : Module.finrank K V = 2 * m)
    {a : K} (ha : a ≠ 0) :
    (a • Q).finiteQuadricSign = Q.finiteQuadricSign := by
  have hQa : (a • Q).Nondegenerate := (nondegenerate_smul_iff (isUnit_iff_ne_zero.mpr ha) Q).mpr hQ
  have hbij : {v : V // (a • Q) v = 0} ≃ {v : V // Q v = 0} :=
    Equiv.subtypeEquiv (Equiv.refl V) (fun v ↦ by simp [ha])
  have h0 := natCard_eq_zero_of_finiteQuadricSign Q hQ hm hV
  rw [← Nat.card_congr hbij] at h0
  exact finiteQuadricSign_eq_of_natCard_eq_zero (a • Q) hQa hm hV h0

/-- The polar kernel of an orthogonal product `Q₁.prod Q₂` is the product of the two polar
kernels, in arbitrary characteristic. -/
theorem ker_polarBilin_prod {R M₁ M₂ : Type*} [CommRing R]
    [AddCommGroup M₁] [Module R M₁] [AddCommGroup M₂] [Module R M₂]
    (Q₁ : QuadraticForm R M₁) (Q₂ : QuadraticForm R M₂) :
    (Q₁.prod Q₂).polarBilin.ker = Q₁.polarBilin.ker.prod Q₂.polarBilin.ker := by
  ext ⟨x₁, x₂⟩
  simp only [Submodule.mem_prod, LinearMap.mem_ker, LinearMap.ext_iff, LinearMap.zero_apply,
    QuadraticMap.polarBilin_apply_apply, QuadraticMap.polar_prod]
  refine ⟨fun hx ↦ ⟨fun y₁ ↦ by simpa using hx (y₁, 0), fun y₂ ↦ by simpa using hx (0, y₂)⟩,
    fun ⟨h₁, h₂⟩ ⟨y₁, y₂⟩ ↦ by simpa using congrArg₂ (· + ·) (h₁ y₁) (h₂ y₂)⟩

/-- On spaces of even finite dimension over any field `K`, the orthogonal product `Q₁.prod Q₂` of
two nondegenerate quadratic forms is nondegenerate (including in characteristic `2`). -/
theorem nondegenerate_prod_of_even_finrank {K V₁ V₂ : Type*} [Field K]
    [AddCommGroup V₁] [Module K V₁] [FiniteDimensional K V₁]
    [AddCommGroup V₂] [Module K V₂] [FiniteDimensional K V₂]
    {Q₁ : QuadraticForm K V₁} {Q₂ : QuadraticForm K V₂}
    (hQ₁ : Q₁.Nondegenerate) (hQ₂ : Q₂.Nondegenerate)
    (hV₁ : Even (Module.finrank K V₁)) (hV₂ : Even (Module.finrank K V₂)) :
    (Q₁.prod Q₂).Nondegenerate := by
  apply nondegenerate_of_ker_polarBilin_eq_bot
  rw [ker_polarBilin_prod,
    LinearMap.BilinForm.Nondegenerate.ker_eq_bot
      ((QuadraticMap.nondegenerate_polar_iff_of_even_finrank (Q := Q₁) hV₁).mpr hQ₁),
    LinearMap.BilinForm.Nondegenerate.ker_eq_bot
      ((QuadraticMap.nondegenerate_polar_iff_of_even_finrank (Q := Q₂) hV₂).mpr hQ₂),
    Submodule.prod_bot]

/-- **Multiplicativity of the finite quadric sign**: for nondegenerate quadratic forms `Q₁`, `Q₂`
on finite-dimensional spaces of positive even dimensions over a finite field `K`,
`(Q₁.prod Q₂).finiteQuadricSign = Q₁.finiteQuadricSign * Q₂.finiteQuadricSign`. -/
theorem finiteQuadricSign_prod {K V₁ V₂ : Type*} [Field K] [Finite K]
    [AddCommGroup V₁] [Module K V₁] [AddCommGroup V₂] [Module K V₂]
    (Q₁ : QuadraticForm K V₁) (Q₂ : QuadraticForm K V₂)
    (hQ₁ : Q₁.Nondegenerate) (hQ₂ : Q₂.Nondegenerate)
    {m₁ m₂ : ℕ} (hm₁ : 1 ≤ m₁) (hm₂ : 1 ≤ m₂)
    (hV₁ : Module.finrank K V₁ = 2 * m₁) (hV₂ : Module.finrank K V₂ = 2 * m₂) :
    (Q₁.prod Q₂).finiteQuadricSign = Q₁.finiteQuadricSign * Q₂.finiteQuadricSign := by
  classical
  have : FiniteDimensional K V₁ := Module.finite_of_finrank_pos (by omega)
  have : FiniteDimensional K V₂ := Module.finite_of_finrank_pos (by omega)
  have : Finite V₁ := Module.finite_of_finite K
  have : Finite V₂ := Module.finite_of_finite K
  let : Fintype K := Fintype.ofFinite K
  let : Fintype V₁ := Fintype.ofFinite V₁
  let : Fintype V₂ := Fintype.ofFinite V₂
  have hQ₁₂ : (Q₁.prod Q₂).Nondegenerate :=
    nondegenerate_prod_of_even_finrank hQ₁ hQ₂ ⟨m₁, by omega⟩ ⟨m₂, by omega⟩
  have hV₁₂ : Module.finrank K (V₁ × V₂) = 2 * (m₁ + m₂) := by
    rw [Module.finrank_prod, hV₁, hV₂, mul_add]
  have hm₁₂ : 1 ≤ m₁ + m₂ := by omega
  apply finiteQuadricSign_eq_of_natCard_eq_zero (Q₁.prod Q₂) hQ₁₂ hm₁₂ hV₁₂
  let N₁ : K → ℤ := fun c ↦ Nat.card {v : V₁ // Q₁ v = c}
  let N₂ : K → ℤ := fun c ↦ Nat.card {v : V₂ // Q₂ v = c}
  have hsig : {p : V₁ × V₂ // (Q₁.prod Q₂) p = 0} ≃
      Σ c : K, {v₁ : V₁ // Q₁ v₁ = c} × {v₂ : V₂ // Q₂ v₂ = -c} :=
    { toFun := fun ⟨⟨v₁, v₂⟩, hp⟩ ↦ ⟨Q₁ v₁, ⟨v₁, rfl⟩, ⟨v₂, eq_neg_of_add_eq_zero_right hp⟩⟩
      invFun := fun ⟨c, ⟨v₁, hv₁⟩, ⟨v₂, hv₂⟩⟩ ↦ ⟨⟨v₁, v₂⟩, by simp [hv₁, hv₂]⟩
      left_inv := fun ⟨⟨_, _⟩, _⟩ ↦ rfl
      right_inv := fun ⟨c, ⟨v₁, hv₁⟩, ⟨v₂, hv₂⟩⟩ ↦ by subst hv₁; rfl }
  have hcard_sum : (Nat.card {p : V₁ × V₂ // (Q₁.prod Q₂) p = 0} : ℤ) =
      ∑ c : K, N₁ c * N₂ (-c) := by
    rw [Nat.card_congr hsig, Nat.card_eq_fintype_card, Fintype.card_sigma]
    push_cast
    refine Finset.sum_congr rfl fun c _ ↦ ?_
    rw [Fintype.card_prod]
    push_cast
    simp [N₁, N₂, Nat.card_eq_fintype_card]
  let q : ℤ := Nat.card K
  let A₁ : ℤ := q ^ (2 * m₁ - 1)
  let B₁ : ℤ := Q₁.finiteQuadricSign * q ^ (m₁ - 1)
  let A₂ : ℤ := q ^ (2 * m₂ - 1)
  let B₂ : ℤ := Q₂.finiteQuadricSign * q ^ (m₂ - 1)
  have hN₁0 : N₁ 0 = A₁ + B₁ * (q - 1) :=
    natCard_eq_zero_of_finiteQuadricSign Q₁ hQ₁ hm₁ hV₁
  have hN₂0 : N₂ 0 = A₂ + B₂ * (q - 1) :=
    natCard_eq_zero_of_finiteQuadricSign Q₂ hQ₂ hm₂ hV₂
  rw [hcard_sum, ← Finset.add_sum_erase Finset.univ _ (Finset.mem_univ (0 : K)),
    neg_zero, hN₁0, hN₂0]
  have hsum_ne : ∑ c ∈ Finset.univ.erase (0 : K), N₁ c * N₂ (-c) =
      ((Fintype.card K - 1 : ℕ) : ℤ) * ((A₁ - B₁) * (A₂ - B₂)) := by
    have hcongr : ∑ c ∈ Finset.univ.erase (0 : K), N₁ c * N₂ (-c) =
        ∑ _c ∈ Finset.univ.erase (0 : K), (A₁ - B₁) * (A₂ - B₂) := by
      refine Finset.sum_congr rfl fun c hc ↦ ?_
      have hc0 : c ≠ 0 := (Finset.mem_erase.mp hc).1
      dsimp only [N₁, N₂]
      rw [natCard_eq_of_ne_zero_of_finiteQuadricSign Q₁ hQ₁ hm₁ hV₁ hc0,
        natCard_eq_of_ne_zero_of_finiteQuadricSign Q₂ hQ₂ hm₂ hV₂ (neg_ne_zero.mpr hc0)]
    rw [hcongr, Finset.sum_const, Finset.card_erase_of_mem (Finset.mem_univ (0 : K)),
      Finset.card_univ, nsmul_eq_mul]
  rw [hsum_ne]
  have hq1 : 1 ≤ Fintype.card K := Fintype.card_pos
  have hq_cast : ((Fintype.card K - 1 : ℕ) : ℤ) = q - 1 := by
    change ((Fintype.card K - 1 : ℕ) : ℤ) = (Nat.card K : ℤ) - 1
    rw [Nat.card_eq_fintype_card, Nat.cast_sub hq1, Nat.cast_one]
  rw [hq_cast]
  have hexp1 : q ^ (2 * (m₁ + m₂) - 1) = q * A₁ * A₂ := by
    dsimp only [A₁, A₂]
    rw [mul_assoc, ← pow_add, ← pow_succ']
    congr 1
    omega
  have hexp2 : q ^ (m₁ + m₂ - 1) = q * q ^ (m₁ - 1) * q ^ (m₂ - 1) := by
    rw [mul_assoc, ← pow_add, ← pow_succ']
    congr 1
    omega
  calc (A₁ + B₁ * (q - 1)) * (A₂ + B₂ * (q - 1)) + (q - 1) * ((A₁ - B₁) * (A₂ - B₂))
      = q * A₁ * A₂ + q * B₁ * B₂ * (q - 1) := by ring
    _ = q ^ (2 * (m₁ + m₂) - 1) +
          (Q₁.finiteQuadricSign * Q₂.finiteQuadricSign) * q ^ (m₁ + m₂ - 1) * (q - 1) := by
          dsimp only [B₁, B₂]
          rw [hexp1, hexp2]
          ring

end QuadricCounting

end QuadraticMap

end
