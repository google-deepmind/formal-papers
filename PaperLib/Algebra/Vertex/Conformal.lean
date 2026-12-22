module

public import PaperLib.Algebra.Vertex.Morphism.Basic
public import Mathlib.Algebra.Polynomial.Derivation
public import TauCeti.Algebra.Vertex.Commutative

import PaperLib.Algebra.Vertex.Borcherds.Basic
import PaperLib.Algebra.Vertex.Morphism.Quotient

/-!
# Virasoro Modes, Conformal Vectors, and Primary States

This module develops the conformal structure theory of formal vertex algebras
(`TauCeti.FormalVertexAxioms`), extending `PaperLib.Algebra.Vertex.Borcherds`:

1. **Virasoro / conformal mode indexing & conformal vectors**: Over any commutative ring $R$,
   `TauCeti.FormalVertexAxioms.virasoroMode` shifts normalized field modes by $+1$ via
   $L_n = \omega_{(n+1)} \in \mathrm{End}_R(V)$ so that $Y(\omega, z) = \sum_{n \in \mathbb{Z}}
   L_n z^{-n-2}$. Over a $\mathbb{Q}$-algebra $R$, `TauCeti.FormalVertexAxioms.IsConformalVector`
   axiomatizes a conformal vector $\omega \in V$ of central charge $c \in R$ by $\omega_{(0)} = T$,
   $\omega_{(1)} \omega = 2 \omega$, $\omega_{(2)} \omega = 0$,
   $\omega_{(3)} \omega = \frac{c}{2} \lvert 0 \rangle$, and $\omega_{(j)} \omega = 0$ for all
   $j \ge 4$, yielding central-charge uniqueness under faithful vacuum scalar action, invariance
   under `TauCeti.FormalVertexEquiv`, and order-$4$ self-locality.
2. **Two-way Virasoro Lie algebra equivalence & $\mathfrak{sl}_2$-triple**: Over any
   $\mathbb{Q}$-algebra $R$, $\omega$ is a conformal vector of central charge $c$ if and only if
   $L_{-1} = T$ and $[L_m, L_n] = (m - n) L_{m+n} + \frac{m^3 - m}{12} c\,\delta_{m+n, 0}\,
   \mathrm{id}_V$ for all $m, n \in \mathbb{Z}$ (`isConformalVector_iff_virasoro`), specializing to
   the global conformal $\mathfrak{sl}_2$-triple $[L_0, L_1] = -L_1$, $[L_0, L_{-1}] = L_{-1}$,
   and $[L_1, L_{-1}] = 2 L_0$.
3. **Conformal weight, quasi-primary states, and primary states**: Defines
   `HasConformalWeight`, `IsQuasiPrimary`, and `IsPrimary`, their $R$-submodule closures
   (`conformalWeightSubmodule`, `quasiPrimarySubmodule`, `primarySubmodule`), vacuum primality of
   weight $0$, conformal-vector quasi-primality of weight $2$ and non-primality when
   $\frac{c}{2} \lvert 0 \rangle \ne 0$, translation weight shifts, and equivalence transport.
4. **Mode weight shifts & commutator characterizations**: Establishes $[L_0, v_{(n)}] =
   (\Delta - n - 1) v_{(n)}$, the weight shift of $v_{(n)} w$, and two-way commutator
   characterizations of primary and quasi-primary states
   (`isPrimary_iff_lie_virasoroMode_of_ge_neg_one`, `isPrimary_iff_lie_virasoroMode`,
   `isQuasiPrimary_iff_lie_virasoroMode`), plus order-$2$
   locality of $\omega$ with any primary state.
5. **Non-vacuity & polynomial differential separation witnesses**: Exhibits $\omega = 0$ as a
   central-charge-$0$ conformal vector on $(\mathbb{Q}[X], 0)$ with every $p \in \mathbb{Q}[X]$
   primary of weight $0$ while $\omega = 1$ fails conformality, and proves that
   $(\mathbb{Q}[X], \mathrm{d}/\mathrm{d}X)$ admits no conformal vector of any central charge.

## Main declarations

- `TauCeti.FormalVertexAxioms.virasoroMode`,
  `TauCeti.FormalVertexAxioms.IsConformalVector`,
  `TauCeti.FormalVertexAxioms.isConformalVector_iff_field`,
  `TauCeti.FormalVertexAxioms.IsConformalVector.eq_of_vacuum_smul_injective`,
  `TauCeti.FormalVertexAxioms.IsConformalVector.eq_of_nontrivial`,
  `TauCeti.FormalVertexAxioms.IsConformalVector.isLocalOfOrder_four`,
  `TauCeti.FormalVertexEquiv.isConformalVector_map_iff`.
- `TauCeti.FormalVertexAxioms.isConformalVector_iff_virasoro`,
  `TauCeti.FormalVertexAxioms.isConformalVector_iff_virasoro_field`,
  `TauCeti.FormalVertexAxioms.IsConformalVector.lie_virasoroMode`,
  `TauCeti.FormalVertexAxioms.IsConformalVector.lie_virasoroMode_zero_one`,
  `TauCeti.FormalVertexAxioms.IsConformalVector.lie_virasoroMode_zero_neg_one`,
  `TauCeti.FormalVertexAxioms.IsConformalVector.lie_virasoroMode_one_neg_one`.
- `TauCeti.FormalVertexAxioms.HasConformalWeight`,
  `TauCeti.FormalVertexAxioms.IsQuasiPrimary`,
  `TauCeti.FormalVertexAxioms.IsPrimary`,
  `TauCeti.FormalVertexAxioms.conformalWeightSubmodule`,
  `TauCeti.FormalVertexAxioms.quasiPrimarySubmodule`,
  `TauCeti.FormalVertexAxioms.primarySubmodule`,
  `TauCeti.FormalVertexAxioms.isPrimary_vacuum`,
  `TauCeti.FormalVertexAxioms.IsConformalVector.isQuasiPrimary`,
  `TauCeti.FormalVertexAxioms.HasConformalWeight.translation`,
  `TauCeti.FormalVertexAxioms.not_isPrimary_conformalVector`,
  `TauCeti.FormalVertexAxioms.not_isPrimary_conformalVector_of_ne_zero`.
- `TauCeti.FormalVertexAxioms.HasConformalWeight.lie_virasoroMode_zero_ncoeff`,
  `TauCeti.FormalVertexAxioms.HasConformalWeight.ncoeff_apply`,
  `TauCeti.FormalVertexAxioms.isPrimary_iff_lie_virasoroMode_of_ge_neg_one`,
  `TauCeti.FormalVertexAxioms.isPrimary_iff_lie_virasoroMode`,
  `TauCeti.FormalVertexAxioms.IsPrimary.isLocalOfOrder_two`,
  `TauCeti.FormalVertexAxioms.isQuasiPrimary_iff_lie_virasoroMode`.
- `TauCeti.FormalVertexAxioms.isConformalVector_zero_zero_derivation_polynomial_rat`,
  `TauCeti.FormalVertexAxioms.isPrimary_zero_derivation_polynomial_rat`,
  `TauCeti.FormalVertexAxioms.not_isConformalVector_one_zero_derivation_polynomial_rat`,
  `TauCeti.FormalVertexAxioms.not_isConformalVector_derivative_polynomial_rat`.

## References

* Bora Basa, Gabriele La Nave, Philip W. Phillips, *Nonlocal Conformal Field Theory*,
  arXiv:2011.04662 (2020) (source licensed under CC BY 4.0).
-/

public section

noncomputable section

open Finset VertexOperator PaperLib.Algebra.Vertex
open scoped VertexOperator

namespace TauCeti.FormalVertexAxioms

attribute [local instance 100] LieRing.ofAssociativeRing

/-! ### Internal binomial and locality truncation helpers -/

section InternalHelpers

private lemma six_mul_choose_add_one_three (m : ℤ) : 6 * Ring.choose (m + 1) 3 = m ^ 3 - m := by
  have h1 := Ring.choose_smul_choose (m + 1) (n := 3) (k := 1) (by decide)
  have h2 := Ring.choose_smul_choose m (n := 2) (k := 1) (by decide)
  simp only [Nat.choose, Ring.choose_one_right, Nat.cast_one, add_sub_cancel_right] at h1 h2
  have h1' : (3 : ℤ) * Ring.choose (m + 1) 3 = (m + 1) * Ring.choose m 2 := by
    simpa [nsmul_eq_mul] using h1
  have h2' : (2 : ℤ) * Ring.choose m 2 = m * (m - 1) := by
    simpa [nsmul_eq_mul] using h2
  linear_combination 2 * h1' + (m + 1) * h2'

private lemma choose_add_one_three_smul_half_eq {R M : Type*} [CommRing R] [Algebra ℚ R]
    [AddCommGroup M] [Module R M] (m : ℤ) (c : R) (x : M) :
    Ring.choose (m + 1) 3 • ((algebraMap ℚ R (2⁻¹ : ℚ) * c) • x) =
      (algebraMap ℚ R (((m ^ 3 - m : ℤ) : ℚ) / 12) * c) • x := by
  rw [← Int.cast_smul_eq_zsmul R, smul_smul, ← mul_assoc]
  congr 2
  rw [← map_intCast (algebraMap ℚ R), ← map_mul]
  congr 1
  have h6 : (6 : ℚ) * (Ring.choose (m + 1) 3 : ℤ) = ((m ^ 3 - m : ℤ) : ℚ) := by
    exact_mod_cast six_mul_choose_add_one_three m
  linear_combination (1 / 12 : ℚ) * h6

private lemma lie_ncoeff_eq_sum_of_ncoeff_apply_eq_zero {R V : Type*} [CommRing R] [Algebra ℚ R]
    [AddCommGroup V] [Module R V] (A : FormalVertexAxioms R V) {a b : V} {N : ℕ}
    (h : ∀ j : ℕ, N ≤ j → ((A.field a)[[j]]) b = 0) (m n : ℤ) :
    ⁅(A.field a)[[m]], (A.field b)[[n]]⁆ =
      ∑ j ∈ range N, Ring.choose m j • (A.field (((A.field a)[[j]]) b))[[m + n - j]] := by
  obtain ⟨M, hM⟩ := A.exists_isLocalOfOrder a b
  rw [A.lie_ncoeff_eq_sum_of_isLocalOfOrder (hM.mono (le_max_left M N)) m n]
  symm
  refine sum_subset (range_mono (le_max_right M N)) fun j _ hj ↦ ?_
  rw [mem_range, not_lt] at hj
  rw [h j hj, map_zero, map_zero, Pi.zero_apply, smul_zero]

private lemma isLocalOfOrder_of_ncoeff_apply_eq_zero {R V : Type*} [CommRing R] [Algebra ℚ R]
    [AddCommGroup V] [Module R V] (A : FormalVertexAxioms R V) {a b : V} {N : ℕ}
    (h : ∀ j : ℕ, N ≤ j → ((A.field a)[[j]]) b = 0) :
    (A.field a).IsLocalOfOrder (A.field b) N := by
  rw [isLocalOfOrder_iff_mulSub_pow_eq_zero]
  have hsum : (A.field a).commutatorDistribution (A.field b) =
      ∑ j ∈ range N, FormalDistribution.deltaTerm j
        (fun s ↦ (A.field (((A.field a)[[j]]) b))[[s]]) := by
    ext m n : 2
    rw [commutatorDistribution_apply, ← Ring.lie_def,
      A.lie_ncoeff_eq_sum_of_ncoeff_apply_eq_zero h m n, Finset.sum_apply m, Finset.sum_apply n]
    exact sum_congr rfl fun j _ ↦ (FormalDistribution.deltaTerm_apply j _ m n).symm
  rw [hsum, FormalDistribution.mulSub_pow_sum_deltaTerm_eq_zero]

end InternalHelpers

/-! ### 1. Virasoro / conformal mode indexing and conformal vectors -/

section VirasoroMode

variable {R V W : Type*} [CommRing R] [AddCommGroup V] [Module R V] [AddCommGroup W] [Module R W]

/-- The $n$-th Virasoro (conformal) mode $L_n = \omega_{(n+1)} \in \mathrm{End}_R(V)$ of a state
$\omega \in V$, corresponding to the spin-$2$ expansion
$Y(\omega, z) = \sum_{n \in \mathbb{Z}} L_n z^{-n-2}$. -/
def virasoroMode (A : FormalVertexAxioms R V) (ω : V) (n : ℤ) : Module.End R V :=
  (A.field ω)[[n + 1]]

/-- Definitional equation for `TauCeti.FormalVertexAxioms.virasoroMode`. -/
lemma virasoroMode_def (A : FormalVertexAxioms R V) (ω : V) (n : ℤ) :
    A.virasoroMode ω n = (A.field ω)[[n + 1]] := by rfl

/-- Evaluation of the $n$-th Virasoro mode `A.virasoroMode ω n` on a state $v \in V$. -/
theorem virasoroMode_apply (A : FormalVertexAxioms R V) (ω : V) (n : ℤ) (v : V) :
    A.virasoroMode ω n v = ((A.field ω)[[n + 1]]) v := by rfl

/-- The $n$-th Virasoro mode of the zero state vanishes. -/
@[simp, grind =]
theorem virasoroMode_zero_left (A : FormalVertexAxioms R V) (n : ℤ) :
    A.virasoroMode 0 n = 0 := by simp [virasoroMode]

/-- The $n$-th Virasoro mode is additive in the state $\omega$. -/
@[simp, grind =]
theorem virasoroMode_add_left (A : FormalVertexAxioms R V) (ω₁ ω₂ : V) (n : ℤ) :
    A.virasoroMode (ω₁ + ω₂) n = A.virasoroMode ω₁ n + A.virasoroMode ω₂ n := by simp [virasoroMode]

/-- The $n$-th Virasoro mode preserves negation in the state $\omega$. -/
@[simp, grind =]
theorem virasoroMode_neg_left (A : FormalVertexAxioms R V) (ω : V) (n : ℤ) :
    A.virasoroMode (-ω) n = -A.virasoroMode ω n := by simp [virasoroMode]

/-- The $n$-th Virasoro mode preserves subtraction in the state $\omega$. -/
@[simp, grind =]
theorem virasoroMode_sub_left (A : FormalVertexAxioms R V) (ω₁ ω₂ : V) (n : ℤ) :
    A.virasoroMode (ω₁ - ω₂) n = A.virasoroMode ω₁ n - A.virasoroMode ω₂ n := by simp [virasoroMode]

/-- The $n$-th Virasoro mode is $R$-linear in the state $\omega$. -/
@[simp, grind =]
theorem virasoroMode_smul_left (A : FormalVertexAxioms R V) (r : R) (ω : V) (n : ℤ) :
    A.virasoroMode (r • ω) n = r • A.virasoroMode ω n := by simp [virasoroMode]

/-- Creation identity in Virasoro indexing: $L_{-2} \lvert 0 \rangle = \omega$. -/
@[simp, grind =]
theorem virasoroMode_neg_two_apply_vacuum (A : FormalVertexAxioms R V) (ω : V) :
    A.virasoroMode ω (-2) A.vacuum = ω := by simp [virasoroMode]

/-- Every Virasoro mode $L_n$ with $n \ge -1$ annihilates the vacuum vector $\lvert 0 \rangle$. -/
@[simp, grind =]
theorem virasoroMode_apply_vacuum_of_ge_neg_one (A : FormalVertexAxioms R V) (ω : V) {n : ℤ}
    (hn : -1 ≤ n) : A.virasoroMode ω n A.vacuum = 0 :=
  A.ncoeff_field_apply_vacuum_of_nonneg ω (n + 1) (by omega)

/-- Every homomorphism of formal vertex algebras intertwines all Virasoro modes $L_n$. -/
@[simp, grind =]
theorem _root_.TauCeti.FormalVertexHom.map_virasoroMode {A : FormalVertexAxioms R V}
    {B : FormalVertexAxioms R W} (f : PaperLib.Algebra.Vertex.FormalVertexHom A B)
    (ω v : V) (n : ℤ) :
    f (A.virasoroMode ω n v) = B.virasoroMode (f ω) n (f v) :=
  f.map_ncoeff ω v (n + 1)

/-- Every equivalence of formal vertex algebras intertwines all Virasoro modes $L_n$. -/
@[simp, grind =]
theorem _root_.TauCeti.FormalVertexEquiv.map_virasoroMode {A : FormalVertexAxioms R V}
    {B : FormalVertexAxioms R W} (e : PaperLib.Algebra.Vertex.FormalVertexEquiv A B)
    (ω v : V) (n : ℤ) :
    e (A.virasoroMode ω n v) = B.virasoroMode (e ω) n (e v) :=
  e.map_ncoeff ω v (n + 1)

end VirasoroMode

section ConformalVector

variable {R V W : Type*} [CommRing R] [Algebra ℚ R] [AddCommGroup V] [Module R V]
  [AddCommGroup W] [Module R W]

/-- A state $\omega \in V$ in a formal vertex algebra over a $\mathbb{Q}$-algebra $R$ is a
**conformal vector of central charge $c \in R$** if $\omega_{(0)} = T$,
$\omega_{(1)} \omega = 2 \omega$, $\omega_{(2)} \omega = 0$,
$\omega_{(3)} \omega = \frac{c}{2} \lvert 0 \rangle$, and $\omega_{(j)} \omega = 0$ for every
integer $j \ge 4$. -/
def IsConformalVector (A : FormalVertexAxioms R V) (ω : V) (c : R) : Prop :=
  (A.field ω)[[0]] = A.translation ∧
    ((A.field ω)[[1]]) ω = (2 : R) • ω ∧
    ((A.field ω)[[2]]) ω = 0 ∧
    ((A.field ω)[[3]]) ω = (algebraMap ℚ R (2⁻¹ : ℚ) * c) • A.vacuum ∧
    ∀ j : ℤ, 4 ≤ j → ((A.field ω)[[j]]) ω = 0

/-- Definitional equation for `TauCeti.FormalVertexAxioms.IsConformalVector`. -/
lemma isConformalVector_def (A : FormalVertexAxioms R V) (ω : V) (c : R) :
    A.IsConformalVector ω c =
      ((A.field ω)[[0]] = A.translation ∧
        ((A.field ω)[[1]]) ω = (2 : R) • ω ∧
        ((A.field ω)[[2]]) ω = 0 ∧
        ((A.field ω)[[3]]) ω = (algebraMap ℚ R (2⁻¹ : ℚ) * c) • A.vacuum ∧
        ∀ j : ℤ, 4 ≤ j → ((A.field ω)[[j]]) ω = 0) := by rfl

/-- Characterization of `A.IsConformalVector ω c` by its defining mode equations. -/
@[simp, grind =]
theorem isConformalVector_iff {A : FormalVertexAxioms R V} {ω : V} {c : R} :
    A.IsConformalVector ω c ↔
      (A.field ω)[[0]] = A.translation ∧
        ((A.field ω)[[1]]) ω = (2 : R) • ω ∧
        ((A.field ω)[[2]]) ω = 0 ∧
        ((A.field ω)[[3]]) ω = (algebraMap ℚ R (2⁻¹ : ℚ) * c) • A.vacuum ∧
        ∀ j : ℤ, 4 ≤ j → ((A.field ω)[[j]]) ω = 0 := by rfl

namespace IsConformalVector

variable {A : FormalVertexAxioms R V} {ω : V} {c c₁ c₂ : R}

/-- For a conformal vector $\omega$, the $0$-th normalized mode $\omega_{(0)}$ equals $T$. -/
theorem ncoeff_zero_eq_translation (h : A.IsConformalVector ω c) :
    (A.field ω)[[0]] = A.translation := h.1

/-- For a conformal vector $\omega$, the Virasoro mode $L_{-1}$ equals $T$. -/
theorem virasoroMode_neg_one_eq_translation (h : A.IsConformalVector ω c) :
    A.virasoroMode ω (-1) = A.translation := by
  simpa [virasoroMode_def] using h.1

/-- For a conformal vector $\omega$, $\omega_{(1)} \omega = (2 : R) \bullet \omega$. -/
theorem ncoeff_one_apply_self (h : A.IsConformalVector ω c) :
    ((A.field ω)[[1]]) ω = (2 : R) • ω := h.2.1

/-- Natural-number scalar bridge $\omega_{(1)} \omega = 2 \bullet \omega$ for a conformal vector. -/
theorem ncoeff_one_apply_self_nsmul (h : A.IsConformalVector ω c) :
    ((A.field ω)[[1]]) ω = (2 : ℕ) • ω := by
  rw [h.ncoeff_one_apply_self, ← Nat.cast_smul_eq_nsmul R, Nat.cast_ofNat]

/-- For a conformal vector $\omega$, $\omega_{(2)} \omega = 0$. -/
theorem ncoeff_two_apply_self (h : A.IsConformalVector ω c) :
    ((A.field ω)[[2]]) ω = 0 := h.2.2.1

/-- For a conformal vector $\omega$ of central charge $c$,
$\omega_{(3)} \omega = \frac{c}{2} \lvert 0 \rangle$. -/
theorem ncoeff_three_apply_self (h : A.IsConformalVector ω c) :
    ((A.field ω)[[3]]) ω = (algebraMap ℚ R (2⁻¹ : ℚ) * c) • A.vacuum := h.2.2.2.1

/-- For a conformal vector $\omega$, $\omega_{(j)} \omega = 0$ for all integers $j \ge 4$. -/
theorem ncoeff_apply_self_eq_zero_of_ge_four (h : A.IsConformalVector ω c) {j : ℤ} (hj : 4 ≤ j) :
    ((A.field ω)[[j]]) ω = 0 := h.2.2.2.2 j hj

/-- Uniqueness of the central charge of a conformal vector whenever $R$-scalar multiples of the
vacuum vector $\lvert 0 \rangle$ are injective (i.e. $\lvert 0 \rangle$ is $R$-torsion-free). -/
theorem eq_of_vacuum_smul_injective (h₁ : A.IsConformalVector ω c₁)
    (h₂ : A.IsConformalVector ω c₂) (hvac : Function.Injective fun r : R ↦ r • A.vacuum) :
    c₁ = c₂ := by
  have heq : (algebraMap ℚ R (2⁻¹ : ℚ) * c₁) • A.vacuum =
      (algebraMap ℚ R (2⁻¹ : ℚ) * c₂) • A.vacuum :=
    h₁.ncoeff_three_apply_self.symm.trans h₂.ncoeff_three_apply_self
  have hsc := hvac heq
  calc
    c₁ = algebraMap ℚ R 2 * (algebraMap ℚ R (2⁻¹ : ℚ) * c₁) := by
      rw [← mul_assoc, ← map_mul]; norm_num
    _ = algebraMap ℚ R 2 * (algebraMap ℚ R (2⁻¹ : ℚ) * c₂) := by rw [hsc]
    _ = c₂ := by rw [← mul_assoc, ← map_mul]; norm_num

/-- Every conformal vector $\omega$ has self-locality order $4$:
$(z - w)^4 [Y(\omega, z), Y(\omega, w)] = 0$. -/
theorem isLocalOfOrder_four (h : A.IsConformalVector ω c) :
    (A.field ω).IsLocalOfOrder (A.field ω) 4 :=
  A.isLocalOfOrder_of_ncoeff_apply_eq_zero fun j hj ↦
    h.ncoeff_apply_self_eq_zero_of_ge_four (by omega)

end IsConformalVector

/-- Formal vertex algebra equivalences preserve and reflect conformal vectors of central charge
$c$. -/
theorem _root_.TauCeti.FormalVertexEquiv.isConformalVector_map_iff
    {A : FormalVertexAxioms R V} {B : FormalVertexAxioms R W}
    (e : PaperLib.Algebra.Vertex.FormalVertexEquiv A B) (ω : V) (c : R) :
    B.IsConformalVector (e ω) c ↔ A.IsConformalVector ω c := by
  refine ⟨fun h ↦ ?_, fun h ↦ ?_⟩
  · refine ⟨?_, ?_, ?_, ?_, fun j hj ↦ ?_⟩
    · ext v
      apply EquivLike.injective e
      rw [e.map_ncoeff, h.ncoeff_zero_eq_translation, e.map_translation]
    · apply EquivLike.injective e
      rw [e.map_ncoeff, h.ncoeff_one_apply_self, map_smul]
    · apply EquivLike.injective e
      rw [e.map_ncoeff, h.ncoeff_two_apply_self, map_zero]
    · apply EquivLike.injective e
      rw [e.map_ncoeff, h.ncoeff_three_apply_self, map_smul, e.map_vacuum]
    · apply EquivLike.injective e
      rw [e.map_ncoeff, h.ncoeff_apply_self_eq_zero_of_ge_four hj, map_zero]
  · refine ⟨?_, ?_, ?_, ?_, fun j hj ↦ ?_⟩
    · ext w
      obtain ⟨v, rfl⟩ := EquivLike.surjective e w
      rw [← e.map_ncoeff, h.ncoeff_zero_eq_translation, e.map_translation]
    · rw [← e.map_ncoeff, h.ncoeff_one_apply_self, map_smul]
    · rw [← e.map_ncoeff, h.ncoeff_two_apply_self, map_zero]
    · rw [← e.map_ncoeff, h.ncoeff_three_apply_self, map_smul, e.map_vacuum]
    · rw [← e.map_ncoeff, h.ncoeff_apply_self_eq_zero_of_ge_four hj, map_zero]

end ConformalVector

section ConformalVectorField

variable {K V : Type*} [Field K] [CharZero K] [AddCommGroup V] [Module K V]

/-- Specialization of `IsConformalVector` over a field $K$ of characteristic zero, writing the
third-mode condition directly as $\omega_{(3)} \omega = (c / 2) \bullet \lvert 0 \rangle$. -/
theorem isConformalVector_iff_field (A : FormalVertexAxioms K V) (ω : V) (c : K) :
    A.IsConformalVector ω c ↔
      (A.field ω)[[0]] = A.translation ∧
        ((A.field ω)[[1]]) ω = (2 : K) • ω ∧
        ((A.field ω)[[2]]) ω = 0 ∧
        ((A.field ω)[[3]]) ω = (c / 2) • A.vacuum ∧
        ∀ j : ℤ, 4 ≤ j → ((A.field ω)[[j]]) ω = 0 := by
  have hhalf : algebraMap ℚ K (2⁻¹ : ℚ) * c = c / 2 := by
    rw [map_inv₀, map_ofNat]
    ring
  rw [isConformalVector_iff, hhalf]

/-- Over a field $K$ of characteristic zero, $\omega_{(3)} \omega = (c / 2) \lvert 0 \rangle$ for
any conformal vector $\omega$ of central charge $c$. -/
theorem IsConformalVector.ncoeff_three_apply_self_field {A : FormalVertexAxioms K V} {ω : V} {c : K}
    (h : A.IsConformalVector ω c) :
    ((A.field ω)[[3]]) ω = (c / 2) • A.vacuum :=
  ((A.isConformalVector_iff_field ω c).mp h).2.2.2.1

/-- Over a field $K$ of characteristic zero, the central charge of a conformal vector in any
nontrivial formal vertex algebra is unique. -/
theorem IsConformalVector.eq_of_nontrivial [Nontrivial V] {A : FormalVertexAxioms K V} {ω : V}
    {c₁ c₂ : K} (h₁ : A.IsConformalVector ω c₁) (h₂ : A.IsConformalVector ω c₂) :
    c₁ = c₂ :=
  h₁.eq_of_vacuum_smul_injective h₂ (smul_left_injective K A.vacuum_ne_zero)

end ConformalVectorField

/-! ### 2. Two-way Virasoro Lie algebra equivalence and the $\mathfrak{sl}_2$-triple -/

section VirasoroEquivalence

variable {R V : Type*} [CommRing R] [Algebra ℚ R] [AddCommGroup V] [Module R V]

/-- **Two-way equivalence with the Virasoro Lie algebra relations**: over any $\mathbb{Q}$-algebra
$R$, a state $\omega \in V$ is a conformal vector of central charge $c \in R$ if and only if
$L_{-1} = T$ and for all $m, n \in \mathbb{Z}$,
$[L_m, L_n] = (m - n) L_{m+n} + \frac{m^3 - m}{12} c\,\delta_{m+n, 0}\,\mathrm{id}_V$. -/
theorem isConformalVector_iff_virasoro (A : FormalVertexAxioms R V) (ω : V) (c : R) :
    A.IsConformalVector ω c ↔
      A.virasoroMode ω (-1) = A.translation ∧
      ∀ m n : ℤ, ⁅A.virasoroMode ω m, A.virasoroMode ω n⁆ =
        (m - n) • A.virasoroMode ω (m + n) +
          if m + n = 0 then
            (algebraMap ℚ R (((m ^ 3 - m : ℤ) : ℚ) / 12) * c) • (1 : Module.End R V)
          else 0 := by
  refine ⟨fun h ↦ ⟨h.virasoroMode_neg_one_eq_translation, fun m n ↦ ?_⟩, fun ⟨hT, hvir⟩ ↦ ?_⟩
  · obtain ⟨h0, h1, h2, h3, hge4⟩ := h
    have hsum : ⁅A.virasoroMode ω m, A.virasoroMode ω n⁆ =
        ∑ j ∈ range 4, Ring.choose (m + 1) j •
          (A.field (((A.field ω)[[j]]) ω))[[(m + 1) + (n + 1) - j]] :=
      A.lie_ncoeff_eq_sum_of_ncoeff_apply_eq_zero (fun j hj ↦ hge4 j (by omega)) (m + 1) (n + 1)
    rw [hsum, sum_range_succ, sum_range_succ, sum_range_succ, sum_range_one]
    simp only [Nat.cast_zero, Nat.cast_one, Nat.cast_ofNat, Ring.choose_zero_right,
      Ring.choose_one_right, one_smul]
    have hj0 : (A.field (((A.field ω)[[0]]) ω))[[(m + 1) + (n + 1) - 0]] =
        (-(m + n + 2)) • A.virasoroMode ω (m + n) := by
      rw [h0, A.ncoeff_field_translation, virasoroMode_def,
        show m + 1 + (n + 1) - 0 - 1 = m + n + 1 by omega,
        show -(m + 1 + (n + 1) - 0) = -(m + n + 2) by omega]
    have hj1 : (m + 1) • (A.field (((A.field ω)[[1]]) ω))[[(m + 1) + (n + 1) - 1]] =
        (2 * m + 2) • A.virasoroMode ω (m + n) := by
      rw [h1, map_smul, map_smul, Pi.smul_apply,
        show (2 : R) • (A.field ω)[[(m + 1) + (n + 1) - 1]] =
          (2 : ℤ) • (A.field ω)[[(m + 1) + (n + 1) - 1]] by
          rw [← Int.cast_smul_eq_zsmul R, Int.cast_ofNat],
        virasoroMode_def, show (m + 1) + (n + 1) - 1 = m + n + 1 by omega, smul_smul]
      congr 1; ring
    have hj2 : Ring.choose (m + 1) 2 • (A.field (((A.field ω)[[2]]) ω))[[(m + 1) + (n + 1) - 2]] =
        0 := by
      rw [h2, map_zero, map_zero, Pi.zero_apply, smul_zero]
    have hj3 : Ring.choose (m + 1) 3 • (A.field (((A.field ω)[[3]]) ω))[[(m + 1) + (n + 1) - 3]] =
        if m + n = 0 then
          (algebraMap ℚ R (((m ^ 3 - m : ℤ) : ℚ) / 12) * c) • (1 : Module.End R V)
        else 0 := by
      rw [h3, map_smul, map_smul, Pi.smul_apply, A.ncoeff_field_vacuum]
      split_ifs with hcond hmn hmn
      · exact choose_add_one_three_smul_half_eq m c 1
      · omega
      · omega
      · simp
    rw [hj0, hj1, hj2, add_zero, hj3, ← add_smul]
    congr 2; ring
  · have hmode (m : ℤ) (hm : 0 ≤ m) :
        ((A.field ω)[[m + 1]]) ω =
          (if m = 0 then (2 : R) • ω else 0) +
            if m = 2 then (algebraMap ℚ R (2⁻¹ : ℚ) * c) • A.vacuum else 0 := by
      have happ := LinearMap.congr_fun (hvir m (-2)) A.vacuum
      rw [Ring.lie_def, LinearMap.sub_apply, mul_apply_eq_comp, mul_apply_eq_comp,
        A.virasoroMode_neg_two_apply_vacuum,
        A.virasoroMode_apply_vacuum_of_ge_neg_one ω (by omega), map_zero, sub_zero,
        virasoroMode_def] at happ
      rw [happ, LinearMap.add_apply, LinearMap.smul_apply]
      congr 1
      · by_cases hm0 : m = 0
        · subst hm0
          simp [← Int.cast_smul_eq_zsmul R]
        · simp only [hm0, ↓reduceIte]
          rw [A.virasoroMode_apply_vacuum_of_ge_neg_one ω (by omega), smul_zero]
      · split_ifs with hmn hm2 hm2
        · have hm2' : m = 2 := by omega
          subst hm2'
          simp only [LinearMap.smul_apply, one_apply_eq_self]
          congr 2
          norm_num
        · omega
        · omega
        · rfl
    refine ⟨by simpa [virasoroMode_def] using hT, ?_, ?_, ?_, fun j hj ↦ ?_⟩
    · simpa using hmode 0 (by omega)
    · simpa using hmode 1 (by omega)
    · simpa using hmode 2 (by omega)
    · have hj' := hmode (j - 1) (by omega)
      have hj0 : j - 1 ≠ 0 := by omega
      have hj2 : j - 1 ≠ 2 := by omega
      simp only [show j - 1 + 1 = j by omega, hj0, hj2, ↓reduceIte, add_zero] at hj'
      exact hj'

namespace IsConformalVector

variable {A : FormalVertexAxioms R V} {ω : V} {c : R}

/-- The Virasoro commutation relation $[L_m, L_n] = (m - n) L_{m+n} +
\frac{m^3 - m}{12} c\,\delta_{m+n, 0}\,\mathrm{id}_V$ for a conformal vector $\omega$ of central
charge $c$. -/
theorem lie_virasoroMode (h : A.IsConformalVector ω c) (m n : ℤ) :
    ⁅A.virasoroMode ω m, A.virasoroMode ω n⁆ =
      (m - n) • A.virasoroMode ω (m + n) +
        if m + n = 0 then
          (algebraMap ℚ R (((m ^ 3 - m : ℤ) : ℚ) / 12) * c) • (1 : Module.End R V)
        else 0 :=
  ((A.isConformalVector_iff_virasoro ω c).mp h).2 m n

/-- First $\mathfrak{sl}_2$-triple relation $[L_0, L_1] = -L_1$ for a conformal vector $\omega$. -/
theorem lie_virasoroMode_zero_one (h : A.IsConformalVector ω c) :
    ⁅A.virasoroMode ω 0, A.virasoroMode ω 1⁆ = -A.virasoroMode ω 1 := by
  simpa using h.lie_virasoroMode 0 1

/-- Second $\mathfrak{sl}_2$-triple relation $[L_0, L_{-1}] = L_{-1}$ for a conformal vector
$\omega$. -/
theorem lie_virasoroMode_zero_neg_one (h : A.IsConformalVector ω c) :
    ⁅A.virasoroMode ω 0, A.virasoroMode ω (-1)⁆ = A.virasoroMode ω (-1) := by
  simpa using h.lie_virasoroMode 0 (-1)

/-- Third $\mathfrak{sl}_2$-triple relation $[L_1, L_{-1}] = 2 L_0$ for a conformal vector
$\omega$. -/
theorem lie_virasoroMode_one_neg_one (h : A.IsConformalVector ω c) :
    ⁅A.virasoroMode ω 1, A.virasoroMode ω (-1)⁆ = (2 : ℤ) • A.virasoroMode ω 0 := by
  have h1 := h.lie_virasoroMode 1 (-1)
  rw [sub_neg_eq_add, add_neg_cancel, show (1 : ℤ) + 1 = 2 by omega,
    show ((1 : ℤ) ^ 3 - 1 : ℤ) = 0 by omega] at h1
  simpa using h1

end IsConformalVector

end VirasoroEquivalence

section VirasoroEquivalenceField

variable {K V : Type*} [Field K] [CharZero K] [AddCommGroup V] [Module K V]

/-- Specialization of `isConformalVector_iff_virasoro` over a field $K$ of characteristic zero,
expressing the central Virasoro cocycle directly via division in $K$:
$(((m : K)^3 - m) / 12 * c) \bullet 1$. -/
theorem isConformalVector_iff_virasoro_field (A : FormalVertexAxioms K V) (ω : V) (c : K) :
    A.IsConformalVector ω c ↔
      A.virasoroMode ω (-1) = A.translation ∧
      ∀ m n : ℤ, ⁅A.virasoroMode ω m, A.virasoroMode ω n⁆ =
        (m - n) • A.virasoroMode ω (m + n) +
          if m + n = 0 then (((m : K) ^ 3 - m) / 12 * c) • (1 : Module.End K V) else 0 := by
  have hcocycle (m : ℤ) :
      algebraMap ℚ K (((m ^ 3 - m : ℤ) : ℚ) / 12) * c = ((m : K) ^ 3 - m) / 12 * c := by
    rw [map_div₀, map_intCast, map_ofNat]
    push_cast
    rfl
  simp only [isConformalVector_iff_virasoro, hcocycle]

/-- Over a field $K$ of characteristic zero, the Virasoro modes of a conformal vector $\omega$ of
central charge $c \in K$ satisfy
$[L_m, L_n] = (m - n) L_{m+n} + \frac{m^3 - m}{12} c\,\delta_{m+n, 0}\,\mathrm{id}_V$. -/
theorem IsConformalVector.lie_virasoroMode_field {A : FormalVertexAxioms K V} {ω : V} {c : K}
    (h : A.IsConformalVector ω c) (m n : ℤ) :
    ⁅A.virasoroMode ω m, A.virasoroMode ω n⁆ =
      (m - n) • A.virasoroMode ω (m + n) +
        if m + n = 0 then (((m : K) ^ 3 - m) / 12 * c) • (1 : Module.End K V) else 0 :=
  ((A.isConformalVector_iff_virasoro_field ω c).mp h).2 m n

end VirasoroEquivalenceField

/-! ### 3. Conformal weight, quasi-primary states, and primary states -/

section PrimaryDefs

variable {R V W : Type*} [CommRing R] [AddCommGroup V] [Module R V] [AddCommGroup W] [Module R W]

/-- A state $v \in V$ has **conformal weight** $\Delta \in R$ with respect to $\omega \in V$ if
$L_0 v = \Delta v$. -/
def HasConformalWeight (A : FormalVertexAxioms R V) (ω v : V) (Δ : R) : Prop :=
  A.virasoroMode ω 0 v = Δ • v

/-- Definitional unfolding of `FormalVertexAxioms.HasConformalWeight`. -/
lemma hasConformalWeight_def (A : FormalVertexAxioms R V) (ω v : V) (Δ : R) :
    A.HasConformalWeight ω v Δ = (A.virasoroMode ω 0 v = Δ • v) := by rfl

/-- Characterization of `FormalVertexAxioms.HasConformalWeight`: $v$ has conformal weight
$\Delta$ if and only if $L_0 v = \Delta v$. -/
@[simp, grind =]
theorem hasConformalWeight_iff {A : FormalVertexAxioms R V} {ω v : V} {Δ : R} :
    A.HasConformalWeight ω v Δ ↔ A.virasoroMode ω 0 v = Δ • v := by rfl

/-- A state $v \in V$ is **quasi-primary** of conformal weight $\Delta \in R$ with respect to
$\omega \in V$ if $L_0 v = \Delta v$ and $L_1 v = 0$. -/
def IsQuasiPrimary (A : FormalVertexAxioms R V) (ω v : V) (Δ : R) : Prop :=
  A.HasConformalWeight ω v Δ ∧ A.virasoroMode ω 1 v = 0

/-- Definitional unfolding of `FormalVertexAxioms.IsQuasiPrimary`. -/
lemma isQuasiPrimary_def (A : FormalVertexAxioms R V) (ω v : V) (Δ : R) :
    A.IsQuasiPrimary ω v Δ = (A.HasConformalWeight ω v Δ ∧ A.virasoroMode ω 1 v = 0) := by rfl

/-- Characterization of `FormalVertexAxioms.IsQuasiPrimary`: $v$ is quasi-primary of weight
$\Delta$ if and only if $L_0 v = \Delta v$ and $L_1 v = 0$. -/
@[simp, grind =]
theorem isQuasiPrimary_iff {A : FormalVertexAxioms R V} {ω v : V} {Δ : R} :
    A.IsQuasiPrimary ω v Δ ↔ A.virasoroMode ω 0 v = Δ • v ∧ A.virasoroMode ω 1 v = 0 := by rfl

/-- Every quasi-primary state of weight $\Delta$ has conformal weight $\Delta$. -/
theorem IsQuasiPrimary.hasConformalWeight {A : FormalVertexAxioms R V} {ω v : V} {Δ : R}
    (h : A.IsQuasiPrimary ω v Δ) : A.HasConformalWeight ω v Δ := h.1

/-- For a quasi-primary state $v$, $L_1 v = 0$. -/
theorem IsQuasiPrimary.virasoroMode_one_apply {A : FormalVertexAxioms R V} {ω v : V} {Δ : R}
    (h : A.IsQuasiPrimary ω v Δ) : A.virasoroMode ω 1 v = 0 := h.2

/-- A state $v \in V$ is **primary** of conformal weight $\Delta \in R$ with respect to
$\omega \in V$ if $L_0 v = \Delta v$ and $L_n v = 0$ for every integer $n \ge 1$. -/
def IsPrimary (A : FormalVertexAxioms R V) (ω v : V) (Δ : R) : Prop :=
  A.HasConformalWeight ω v Δ ∧ ∀ n : ℤ, 1 ≤ n → A.virasoroMode ω n v = 0

/-- Definitional unfolding of `FormalVertexAxioms.IsPrimary`. -/
lemma isPrimary_def (A : FormalVertexAxioms R V) (ω v : V) (Δ : R) :
    A.IsPrimary ω v Δ =
      (A.HasConformalWeight ω v Δ ∧ ∀ n : ℤ, 1 ≤ n → A.virasoroMode ω n v = 0) := by rfl

/-- Characterization of `FormalVertexAxioms.IsPrimary`: $v$ is primary of weight $\Delta$ if and
only if $L_0 v = \Delta v$ and $L_n v = 0$ for all $n \ge 1$. -/
@[simp, grind =]
theorem isPrimary_iff {A : FormalVertexAxioms R V} {ω v : V} {Δ : R} :
    A.IsPrimary ω v Δ ↔
      A.virasoroMode ω 0 v = Δ • v ∧ ∀ n : ℤ, 1 ≤ n → A.virasoroMode ω n v = 0 := by rfl

/-- Every primary state of weight $\Delta$ has conformal weight $\Delta$. -/
theorem IsPrimary.hasConformalWeight {A : FormalVertexAxioms R V} {ω v : V} {Δ : R}
    (h : A.IsPrimary ω v Δ) : A.HasConformalWeight ω v Δ := h.1

/-- Every primary state of weight $\Delta$ is quasi-primary of weight $\Delta$. -/
theorem IsPrimary.isQuasiPrimary {A : FormalVertexAxioms R V} {ω v : V} {Δ : R}
    (h : A.IsPrimary ω v Δ) : A.IsQuasiPrimary ω v Δ :=
  ⟨h.1, h.2 1 (le_refl 1)⟩

/-- For a primary state $v$, $L_n v = 0$ for every integer $n \ge 1$. -/
theorem IsPrimary.virasoroMode_apply_eq_zero_of_ge_one {A : FormalVertexAxioms R V} {ω v : V}
    {Δ : R} (h : A.IsPrimary ω v Δ) {n : ℤ} (hn : 1 ≤ n) :
    A.virasoroMode ω n v = 0 := h.2 n hn

/-- The $R$-submodule $\{v \in V \mid L_0 v = \Delta v\}$ of states of conformal weight $\Delta$
with respect to $\omega$. -/
def conformalWeightSubmodule (A : FormalVertexAxioms R V) (ω : V) (Δ : R) : Submodule R V where
  carrier := {v : V | A.HasConformalWeight ω v Δ}
  zero_mem' := by simp [HasConformalWeight]
  add_mem' {u v} hu hv := by
    change A.virasoroMode ω 0 (u + v) = Δ • (u + v)
    rw [map_add, hu, hv, smul_add]
  smul_mem' r {v} hv := by
    change A.virasoroMode ω 0 (r • v) = Δ • (r • v)
    rw [map_smul, hv, smul_comm]

/-- Definitional carrier of `FormalVertexAxioms.conformalWeightSubmodule`. -/
lemma conformalWeightSubmodule_def (A : FormalVertexAxioms R V) (ω : V) (Δ : R) :
    (A.conformalWeightSubmodule ω Δ : Set V) = {v : V | A.HasConformalWeight ω v Δ} := by rfl

/-- Membership in `FormalVertexAxioms.conformalWeightSubmodule` is equivalent to
`FormalVertexAxioms.HasConformalWeight`. -/
@[simp, grind =]
theorem mem_conformalWeightSubmodule_iff {A : FormalVertexAxioms R V} {ω v : V} {Δ : R} :
    v ∈ A.conformalWeightSubmodule ω Δ ↔ A.HasConformalWeight ω v Δ := by rfl

/-- The $R$-submodule of quasi-primary states of conformal weight $\Delta$ with respect to
$\omega$. -/
def quasiPrimarySubmodule (A : FormalVertexAxioms R V) (ω : V) (Δ : R) : Submodule R V where
  carrier := {v : V | A.IsQuasiPrimary ω v Δ}
  zero_mem' := by simp [IsQuasiPrimary, HasConformalWeight]
  add_mem' {u v} hu hv :=
    ⟨(A.conformalWeightSubmodule ω Δ).add_mem hu.1 hv.1, by rw [map_add, hu.2, hv.2, add_zero]⟩
  smul_mem' r {v} hv :=
    ⟨(A.conformalWeightSubmodule ω Δ).smul_mem r hv.1, by rw [map_smul, hv.2, smul_zero]⟩

/-- Definitional carrier of `FormalVertexAxioms.quasiPrimarySubmodule`. -/
lemma quasiPrimarySubmodule_def (A : FormalVertexAxioms R V) (ω : V) (Δ : R) :
    (A.quasiPrimarySubmodule ω Δ : Set V) = {v : V | A.IsQuasiPrimary ω v Δ} := by rfl

/-- Membership in `FormalVertexAxioms.quasiPrimarySubmodule` is equivalent to
`FormalVertexAxioms.IsQuasiPrimary`. -/
@[simp, grind =]
theorem mem_quasiPrimarySubmodule_iff {A : FormalVertexAxioms R V} {ω v : V} {Δ : R} :
    v ∈ A.quasiPrimarySubmodule ω Δ ↔ A.IsQuasiPrimary ω v Δ := by rfl

/-- The $R$-submodule of primary states of conformal weight $\Delta$ with respect to $\omega$. -/
def primarySubmodule (A : FormalVertexAxioms R V) (ω : V) (Δ : R) : Submodule R V where
  carrier := {v : V | A.IsPrimary ω v Δ}
  zero_mem' := by simp [IsPrimary, HasConformalWeight]
  add_mem' {u v} hu hv :=
    ⟨(A.conformalWeightSubmodule ω Δ).add_mem hu.1 hv.1,
      fun n hn ↦ by rw [map_add, hu.2 n hn, hv.2 n hn, add_zero]⟩
  smul_mem' r {v} hv :=
    ⟨(A.conformalWeightSubmodule ω Δ).smul_mem r hv.1,
      fun n hn ↦ by rw [map_smul, hv.2 n hn, smul_zero]⟩

/-- Definitional carrier of `FormalVertexAxioms.primarySubmodule`. -/
lemma primarySubmodule_def (A : FormalVertexAxioms R V) (ω : V) (Δ : R) :
    (A.primarySubmodule ω Δ : Set V) = {v : V | A.IsPrimary ω v Δ} := by rfl

/-- Membership in `FormalVertexAxioms.primarySubmodule` is equivalent to
`FormalVertexAxioms.IsPrimary`. -/
@[simp, grind =]
theorem mem_primarySubmodule_iff {A : FormalVertexAxioms R V} {ω v : V} {Δ : R} :
    v ∈ A.primarySubmodule ω Δ ↔ A.IsPrimary ω v Δ := by rfl

/-- Every primary state of conformal weight `Δ` lies in `quasiPrimarySubmodule`. -/
theorem primarySubmodule_le_quasiPrimarySubmodule (A : FormalVertexAxioms R V) (ω : V) (Δ : R) :
    A.primarySubmodule ω Δ ≤ A.quasiPrimarySubmodule ω Δ :=
  fun _ hv ↦ hv.isQuasiPrimary

/-- Every quasi-primary state of conformal weight `Δ` lies in `conformalWeightSubmodule`. -/
theorem quasiPrimarySubmodule_le_conformalWeightSubmodule (A : FormalVertexAxioms R V) (ω : V)
    (Δ : R) : A.quasiPrimarySubmodule ω Δ ≤ A.conformalWeightSubmodule ω Δ :=
  fun _ hv ↦ hv.hasConformalWeight

/-- The vacuum vector $\lvert 0 \rangle$ is primary of conformal weight $0$ with respect to any
state $\omega \in V$, since $L_n \lvert 0 \rangle = \omega_{(n+1)} \lvert 0 \rangle = 0$ for all
$n \ge 0$. -/
theorem isPrimary_vacuum (A : FormalVertexAxioms R V) (ω : V) :
    A.IsPrimary ω A.vacuum 0 :=
  ⟨by simp [HasConformalWeight], fun n hn ↦ A.virasoroMode_apply_vacuum_of_ge_neg_one ω (by omega)⟩

/-- Formal vertex algebra equivalences preserve and reflect conformal weight $\Delta$. -/
theorem _root_.TauCeti.FormalVertexEquiv.hasConformalWeight_map_iff
    {A : FormalVertexAxioms R V} {B : FormalVertexAxioms R W}
    (e : PaperLib.Algebra.Vertex.FormalVertexEquiv A B) (ω v : V) (Δ : R) :
    B.HasConformalWeight (e ω) (e v) Δ ↔ A.HasConformalWeight ω v Δ := by
  rw [hasConformalWeight_iff, hasConformalWeight_iff,
    ← TauCeti.FormalVertexEquiv.map_virasoroMode e, ← map_smul, (EquivLike.injective e).eq_iff]

/-- Formal vertex algebra equivalences preserve and reflect quasi-primary states of weight
$\Delta$. -/
theorem _root_.TauCeti.FormalVertexEquiv.isQuasiPrimary_map_iff
    {A : FormalVertexAxioms R V} {B : FormalVertexAxioms R W}
    (e : PaperLib.Algebra.Vertex.FormalVertexEquiv A B) (ω v : V) (Δ : R) :
    B.IsQuasiPrimary (e ω) (e v) Δ ↔ A.IsQuasiPrimary ω v Δ := by
  rw [isQuasiPrimary_def, isQuasiPrimary_def,
    TauCeti.FormalVertexEquiv.hasConformalWeight_map_iff e,
    ← TauCeti.FormalVertexEquiv.map_virasoroMode e, ← map_zero e, (EquivLike.injective e).eq_iff]

/-- Formal vertex algebra equivalences preserve and reflect primary states of weight $\Delta$. -/
theorem _root_.TauCeti.FormalVertexEquiv.isPrimary_map_iff
    {A : FormalVertexAxioms R V} {B : FormalVertexAxioms R W}
    (e : PaperLib.Algebra.Vertex.FormalVertexEquiv A B) (ω v : V) (Δ : R) :
    B.IsPrimary (e ω) (e v) Δ ↔ A.IsPrimary ω v Δ := by
  rw [isPrimary_def, isPrimary_def, TauCeti.FormalVertexEquiv.hasConformalWeight_map_iff e]
  refine and_congr_right' (forall₂_congr fun n _ ↦ ?_)
  rw [← TauCeti.FormalVertexEquiv.map_virasoroMode e, ← map_zero e, (EquivLike.injective e).eq_iff]

end PrimaryDefs

section PrimaryConformalProperties

variable {R V : Type*} [CommRing R] [Algebra ℚ R] [AddCommGroup V] [Module R V]

/-- Every conformal vector $\omega$ is quasi-primary of conformal weight $2$ with respect to
itself: $L_0 \omega = \omega_{(1)} \omega = 2 \omega$ and $L_1 \omega = \omega_{(2)} \omega = 0$. -/
theorem IsConformalVector.isQuasiPrimary {A : FormalVertexAxioms R V} {ω : V} {c : R}
    (hω : A.IsConformalVector ω c) : A.IsQuasiPrimary ω ω 2 :=
  ⟨hω.ncoeff_one_apply_self, hω.ncoeff_two_apply_self⟩

/-- If $v \in V$ has conformal weight $\Delta$ with respect to a conformal vector $\omega$, then
$T v$ has conformal weight $\Delta + 1$ since $[L_0, L_{-1}] = L_{-1}$. -/
theorem HasConformalWeight.translation {A : FormalVertexAxioms R V} {ω v : V} {c Δ : R}
    (hω : A.IsConformalVector ω c) (hv : A.HasConformalWeight ω v Δ) :
    A.HasConformalWeight ω (A.translation v) (Δ + 1) := by
  rw [hasConformalWeight_iff]
  have hcomm := LinearMap.congr_fun hω.lie_virasoroMode_zero_neg_one v
  rw [hω.virasoroMode_neg_one_eq_translation, Ring.lie_def, LinearMap.sub_apply,
    mul_apply_eq_comp, mul_apply_eq_comp, hv, map_smul] at hcomm
  rw [eq_add_of_sub_eq hcomm, add_smul, one_smul, add_comm]

/-- A conformal vector $\omega$ of central charge $c$ is not primary (of any conformal weight
$\Delta$) whenever $\frac{c}{2} \lvert 0 \rangle \ne 0$, since
$L_2 \omega = \omega_{(3)} \omega = \frac{c}{2} \lvert 0 \rangle \ne 0$. -/
theorem not_isPrimary_conformalVector {A : FormalVertexAxioms R V} {ω : V} {c : R}
    (hω : A.IsConformalVector ω c) (hc : (algebraMap ℚ R (2⁻¹ : ℚ) * c) • A.vacuum ≠ 0)
    (Δ : R) : ¬ A.IsPrimary ω ω Δ := by
  intro hp
  have hL2 : A.virasoroMode ω 2 ω = 0 := hp.virasoroMode_apply_eq_zero_of_ge_one (by omega)
  rw [virasoroMode_apply, show (2 : ℤ) + 1 = 3 by omega, hω.ncoeff_three_apply_self] at hL2
  exact hc hL2

end PrimaryConformalProperties

section PrimaryConformalField

variable {K V : Type*} [Field K] [CharZero K] [AddCommGroup V] [Module K V] [Nontrivial V]

/-- Over a field $K$ of characteristic zero, a conformal vector $\omega$ of nonzero central charge
$c \ne 0$ in a nontrivial formal vertex algebra is not primary of any weight $\Delta \in K$. -/
theorem not_isPrimary_conformalVector_of_ne_zero {A : FormalVertexAxioms K V} {ω : V} {c : K}
    (hω : A.IsConformalVector ω c) (hc : c ≠ 0) (Δ : K) :
    ¬ A.IsPrimary ω ω Δ := by
  refine A.not_isPrimary_conformalVector hω ?_ Δ
  have hhalf : algebraMap ℚ K (2⁻¹ : ℚ) * c ≠ 0 :=
    mul_ne_zero (by rw [map_inv₀, map_ofNat]; exact inv_ne_zero two_ne_zero) hc
  exact smul_ne_zero hhalf A.vacuum_ne_zero

end PrimaryConformalField

/-! ### 4. Mode weight shifts and commutator characterizations -/

private lemma apply_vacuum_of_lie_virasoroMode_neg_one {R V : Type*} [CommRing R]
    [AddCommGroup V] [Module R V] {A : FormalVertexAxioms R V} {ω v : V} {Δ : R} {m : ℤ}
    (hm : -1 ≤ m) (hcomm : ⁅A.virasoroMode ω m, (A.field v)[[-1]]⁆ =
      (((m : R) + 1) * Δ - (m : R) - ((-1 : ℤ) : R) - 1) • (A.field v)[[m + (-1)]]) :
    A.virasoroMode ω m v =
      (((m : R) + 1) * Δ - (m : R)) • ((A.field v)[[m - 1]]) A.vacuum := by
  have happ := LinearMap.congr_fun hcomm A.vacuum
  rw [Ring.lie_def, LinearMap.sub_apply, mul_apply_eq_comp, mul_apply_eq_comp,
    A.ncoeff_neg_one_field_apply_vacuum, A.virasoroMode_apply_vacuum_of_ge_neg_one ω hm,
    map_zero, sub_zero, LinearMap.smul_apply, show m + (-1 : ℤ) = m - 1 by omega] at happ
  rw [happ]; congr 1; push_cast; ring

section ModeCommutators

variable {R V : Type*} [CommRing R] [Algebra ℚ R] [AddCommGroup V] [Module R V]

private lemma lie_virasoroMode_ncoeff_of_vanish {A : FormalVertexAxioms R V} {ω v : V} {Δ : R}
    {m n : ℤ} (hT : (A.field ω)[[0]] = A.translation) (hw : A.HasConformalWeight ω v Δ)
    (hvan : ∀ j : ℕ, 2 ≤ j → Ring.choose (m + 1) j •
      (A.field (((A.field ω)[[j]]) v))[[(m + 1) + n - j]] = 0) :
    ⁅A.virasoroMode ω m, (A.field v)[[n]]⁆ =
      (((m : R) + 1) * Δ - (m : R) - (n : R) - 1) • (A.field v)[[m + n]] := by
  obtain ⟨N, hN⟩ := A.exists_isLocalOfOrder ω v
  have hsum : ⁅A.virasoroMode ω m, (A.field v)[[n]]⁆ =
      ∑ j ∈ range 2, Ring.choose (m + 1) j •
        (A.field (((A.field ω)[[j]]) v))[[(m + 1) + n - j]] := by
    rw [virasoroMode_def,
      A.lie_ncoeff_eq_sum_of_isLocalOfOrder (hN.mono (le_max_left N 2)) (m + 1) n]
    symm
    refine sum_subset (range_mono (le_max_right N 2)) fun j _ hj ↦ ?_
    rw [mem_range, not_lt] at hj
    exact hvan j hj
  rw [hsum, sum_range_succ, sum_range_one]
  simp only [Nat.cast_zero, Nat.cast_one, Ring.choose_zero_right, Ring.choose_one_right, one_smul]
  have hw' : ((A.field ω)[[1]]) v = Δ • v := hw
  have hj0 : (A.field (((A.field ω)[[0]]) v))[[(m + 1) + n - 0]] =
      (-(m : R) - (n : R) - 1) • (A.field v)[[m + n]] := by
    rw [hT, A.ncoeff_field_translation, show m + 1 + n - 0 - 1 = m + n by omega,
      ← Int.cast_smul_eq_zsmul R]
    congr 1; push_cast; ring
  have hj1 : (m + 1) • (A.field (((A.field ω)[[1]]) v))[[(m + 1) + n - 1]] =
      (((m : R) + 1) * Δ) • (A.field v)[[m + n]] := by
    rw [hw', map_smul, map_smul, Pi.smul_apply, show m + 1 + n - 1 = m + n by omega,
      ← Int.cast_smul_eq_zsmul R, smul_smul]
    congr 1; push_cast; ring
  rw [hj0, hj1, ← add_smul]
  congr 1; ring


/-- **Mode weight shift (commutator form)**: if $L_0 v = \Delta v$ with respect to a conformal
vector $\omega$, then $[L_0, v_{(n)}] = (\Delta - n - 1) v_{(n)}$ for every $n \in \mathbb{Z}$. -/
theorem HasConformalWeight.lie_virasoroMode_zero_ncoeff {A : FormalVertexAxioms R V} {ω v : V}
    {c Δ : R} (hω : A.IsConformalVector ω c) (hv : A.HasConformalWeight ω v Δ) (n : ℤ) :
    ⁅A.virasoroMode ω 0, (A.field v)[[n]]⁆ = (Δ - (n : R) - 1) • (A.field v)[[n]] := by
  have h := lie_virasoroMode_ncoeff_of_vanish (m := 0) (n := n) hω.ncoeff_zero_eq_translation hv
    fun j hj ↦ by
      rw [zero_add, show (1 : ℤ) = ↑(1 : ℕ) from rfl, Ring.choose_natCast,
        Nat.choose_eq_zero_of_lt hj, Nat.cast_zero, zero_smul]
  rw [zero_add] at h
  rw [h]
  congr 1
  push_cast
  ring

/-- **Mode weight shift (state form)**: if $L_0 v = \Delta v$ and $L_0 w = \mu w$ with respect to a
conformal vector $\omega$, then $v_{(n)} w$ has conformal weight $\mu + \Delta - n - 1$. -/
theorem HasConformalWeight.ncoeff_apply {A : FormalVertexAxioms R V} {ω v w : V} {c Δ μ : R}
    (hω : A.IsConformalVector ω c) (hv : A.HasConformalWeight ω v Δ)
    (hw : A.HasConformalWeight ω w μ) (n : ℤ) :
    A.HasConformalWeight ω (((A.field v)[[n]]) w) (μ + Δ - (n : R) - 1) := by
  rw [hasConformalWeight_iff]
  have hcomm := LinearMap.congr_fun (hv.lie_virasoroMode_zero_ncoeff hω n) w
  rw [Ring.lie_def, LinearMap.sub_apply, mul_apply_eq_comp, mul_apply_eq_comp,
    LinearMap.smul_apply, hw, map_smul] at hcomm
  rw [eq_add_of_sub_eq hcomm, ← add_smul]
  congr 1
  ring

/-- **Primary state commutator equivalence ($m \ge -1$ form)**: for a conformal vector $\omega$, a
state $v \in V$ is primary of conformal weight $\Delta \in R$ if and only if
$[L_m, v_{(n)}] = ((m + 1) \Delta - m - n - 1) v_{(m+n)}$ for all integers $m \ge -1$ and
$n \in \mathbb{Z}$. -/
theorem isPrimary_iff_lie_virasoroMode_of_ge_neg_one {A : FormalVertexAxioms R V} {ω : V} {c : R}
    (hω : A.IsConformalVector ω c) (v : V) (Δ : R) :
    A.IsPrimary ω v Δ ↔
      ∀ m : ℤ, -1 ≤ m → ∀ n : ℤ,
        ⁅A.virasoroMode ω m, (A.field v)[[n]]⁆ =
          (((m : R) + 1) * Δ - (m : R) - (n : R) - 1) • (A.field v)[[m + n]] := by
  refine ⟨fun ⟨hw, hp⟩ m _ n ↦ lie_virasoroMode_ncoeff_of_vanish hω.ncoeff_zero_eq_translation hw
    fun j hj ↦ ?_, fun h ↦ ?_⟩
  · have hjp : ((A.field ω)[[j]]) v = 0 := by
      simpa [virasoroMode_def, show (j : ℤ) - 1 + 1 = j by omega] using hp (j - 1) (by omega)
    rw [hjp, map_zero, map_zero, Pi.zero_apply, smul_zero]
  · refine ⟨?_, fun m hm ↦ ?_⟩
    · have h0 := apply_vacuum_of_lie_virasoroMode_neg_one (by omega : (-1 : ℤ) ≤ 0)
        (h 0 (by omega) (-1))
      simpa [HasConformalWeight] using h0
    · have hm' := apply_vacuum_of_lie_virasoroMode_neg_one (by omega : (-1 : ℤ) ≤ m)
        (h m (by omega) (-1))
      rw [hm', A.ncoeff_field_apply_vacuum_of_nonneg v (m - 1) (by omega), smul_zero]

/-- **Primary state commutator equivalence (all-mode form)**: for a conformal vector $\omega$, a
state $v \in V$ is primary of conformal weight $\Delta \in R$ if and only if
$[L_m, v_{(n)}] = ((m + 1) \Delta - m - n - 1) v_{(m+n)}$ for **all** $m, n \in \mathbb{Z}$. -/
theorem isPrimary_iff_lie_virasoroMode {A : FormalVertexAxioms R V} {ω : V} {c : R}
    (hω : A.IsConformalVector ω c) (v : V) (Δ : R) :
    A.IsPrimary ω v Δ ↔
      ∀ m n : ℤ,
        ⁅A.virasoroMode ω m, (A.field v)[[n]]⁆ =
          (((m : R) + 1) * Δ - (m : R) - (n : R) - 1) • (A.field v)[[m + n]] := by
  refine ⟨fun ⟨hw, hp⟩ m n ↦ lie_virasoroMode_ncoeff_of_vanish hω.ncoeff_zero_eq_translation hw
    fun j hj ↦ ?_, fun h ↦
      (isPrimary_iff_lie_virasoroMode_of_ge_neg_one hω v Δ).mpr fun m _ n ↦ h m n⟩
  have hjp : ((A.field ω)[[j]]) v = 0 := by
    simpa [virasoroMode_def, show (j : ℤ) - 1 + 1 = j by omega] using hp (j - 1) (by omega)
  rw [hjp, map_zero, map_zero, Pi.zero_apply, smul_zero]

/-- For a primary state $v$ with respect to $\omega$, $[L_m, v_{(n)}] =
((m + 1) \Delta - m - n - 1) v_{(m+n)}$ holds for every $m, n \in \mathbb{Z}$. -/
theorem IsPrimary.lie_virasoroMode_ncoeff {A : FormalVertexAxioms R V} {ω v : V} {c Δ : R}
    (hω : A.IsConformalVector ω c) (hv : A.IsPrimary ω v Δ) (m n : ℤ) :
    ⁅A.virasoroMode ω m, (A.field v)[[n]]⁆ =
      (((m : R) + 1) * Δ - (m : R) - (n : R) - 1) • (A.field v)[[m + n]] :=
  (isPrimary_iff_lie_virasoroMode hω v Δ).mp hv m n

/-- Every primary state $v$ with respect to $\omega$ is mutually local of order $2$ with $\omega$:
$(z - w)^2 [Y(\omega, z), Y(v, w)] = 0$. -/
theorem IsPrimary.isLocalOfOrder_two {A : FormalVertexAxioms R V} {ω v : V} {Δ : R}
    (hv : A.IsPrimary ω v Δ) : (A.field ω).IsLocalOfOrder (A.field v) 2 :=
  A.isLocalOfOrder_of_ncoeff_apply_eq_zero fun j hj ↦ by
    simpa [virasoroMode_def, show (j : ℤ) - 1 + 1 = j by omega] using
      hv.virasoroMode_apply_eq_zero_of_ge_one (n := (j : ℤ) - 1) (by omega)

/-- **Quasi-primary state commutator equivalence**: for a conformal vector $\omega$, a state
$v \in V$ is quasi-primary of conformal weight $\Delta \in R$ if and only if
$[L_m, v_{(n)}] = ((m + 1) \Delta - m - n - 1) v_{(m+n)}$ for all $m \in \{-1, 0, 1\}$ and all
$n \in \mathbb{Z}$. -/
theorem isQuasiPrimary_iff_lie_virasoroMode {A : FormalVertexAxioms R V} {ω : V} {c : R}
    (hω : A.IsConformalVector ω c) (v : V) (Δ : R) :
    A.IsQuasiPrimary ω v Δ ↔
      ∀ m ∈ ({-1, 0, 1} : Set ℤ), ∀ n : ℤ,
        ⁅A.virasoroMode ω m, (A.field v)[[n]]⁆ =
          (((m : R) + 1) * Δ - (m : R) - (n : R) - 1) • (A.field v)[[m + n]] := by
  refine ⟨fun ⟨hw, hq⟩ m hm n ↦ lie_virasoroMode_ncoeff_of_vanish hω.ncoeff_zero_eq_translation hw
    fun j hj ↦ ?_, fun h ↦ ?_⟩
  · rcases eq_or_lt_of_le hj with rfl | hj3
    · have h2 : ((A.field ω)[[2]]) v = 0 := hq
      rw [Nat.cast_ofNat, h2, map_zero, map_zero, Pi.zero_apply, smul_zero]
    · rcases hm with rfl | rfl | rfl
      · rw [neg_add_cancel, show (0 : ℤ) = ↑(0 : ℕ) from rfl, Ring.choose_natCast,
          Nat.choose_eq_zero_of_lt (by omega), Nat.cast_zero, zero_smul]
      · rw [zero_add, show (1 : ℤ) = ↑(1 : ℕ) from rfl, Ring.choose_natCast,
          Nat.choose_eq_zero_of_lt (by omega), Nat.cast_zero, zero_smul]
      · rw [show (1 : ℤ) + 1 = ↑(2 : ℕ) by omega, Ring.choose_natCast,
          Nat.choose_eq_zero_of_lt hj3, Nat.cast_zero, zero_smul]
  · refine ⟨?_, ?_⟩
    · have h0 := apply_vacuum_of_lie_virasoroMode_neg_one (by omega : (-1 : ℤ) ≤ 0)
        (h 0 (by simp) (-1))
      simpa [HasConformalWeight] using h0
    · have h1 := apply_vacuum_of_lie_virasoroMode_neg_one (by omega : (-1 : ℤ) ≤ 1)
        (h 1 (by simp) (-1))
      rw [h1, sub_self, A.ncoeff_field_apply_vacuum_of_nonneg v 0 (le_refl 0), smul_zero]

end ModeCommutators

/-! ### 5. Non-vacuity and polynomial differential separation witnesses -/

section PolynomialWitnesses

open Polynomial

/-- Positive `[Nontrivial]` conformal-vector witness on
`A₀ := Derivation.formalVertexAxioms (0 : Derivation ℚ ℚ[X] ℚ[X])`: since $T = 0$, the state
$\omega = 0$ is a conformal vector of central charge $0$. -/
theorem isConformalVector_zero_zero_derivation_polynomial_rat :
    (Derivation.formalVertexAxioms (0 : Derivation ℚ ℚ[X] ℚ[X])).IsConformalVector 0 0 := by
  refine ⟨?_, by simp, by simp, by simp, fun _ _ ↦ by simp⟩
  ext p
  simp

/-- On `Derivation.formalVertexAxioms (0 : Derivation ℚ ℚ[X] ℚ[X])` with conformal vector
$\omega = 0$, every polynomial $p \in \mathbb{Q}[X]$ is primary of conformal weight $0$. -/
theorem isPrimary_zero_derivation_polynomial_rat (p : ℚ[X]) :
    (Derivation.formalVertexAxioms (0 : Derivation ℚ ℚ[X] ℚ[X])).IsPrimary 0 p 0 :=
  ⟨by simp [HasConformalWeight], fun _ _ ↦ by simp⟩

/-- Negative witness on `Derivation.formalVertexAxioms (0 : Derivation ℚ ℚ[X] ℚ[X])`: the
nonzero state $\omega = 1 \in \mathbb{Q}[X]$ is not a conformal vector for any central charge
$c \in \mathbb{Q}$, because $1_{(1)} 1 = 0 \ne 2 \cdot 1$. -/
theorem not_isConformalVector_one_zero_derivation_polynomial_rat (c : ℚ) :
    ¬ (Derivation.formalVertexAxioms (0 : Derivation ℚ ℚ[X] ℚ[X])).IsConformalVector 1 c := by
  intro h
  have h1 := h.ncoeff_one_apply_self
  rw [Derivation.ncoeff_formalVertexAxioms_field_of_nonneg _ _ (by omega : (0 : ℤ) ≤ 1),
    LinearMap.zero_apply] at h1
  have heval := congrArg (Polynomial.eval 0) h1
  norm_num at heval

/-- Negative separation witness on
`Derivation.formalVertexAxioms (Polynomial.derivative' : Derivation ℚ ℚ[X] ℚ[X])`: no polynomial
$\omega \in \mathbb{Q}[X]$ is a conformal vector for any central charge $c \in \mathbb{Q}$, because
every nonnegative mode $\omega_{(0)} = 0$ vanishes whereas $T = \mathrm{d}/\mathrm{d}X$ sends $X$
to $1 \ne 0$. -/
theorem not_isConformalVector_derivative_polynomial_rat (ω : ℚ[X]) (c : ℚ) :
    ¬ (Derivation.formalVertexAxioms
      (derivative' : Derivation ℚ ℚ[X] ℚ[X])).IsConformalVector ω c := by
  intro h
  have hX := LinearMap.congr_fun h.ncoeff_zero_eq_translation X
  rw [Derivation.ncoeff_formalVertexAxioms_field_of_nonneg _ _ (le_refl (0 : ℤ)),
    LinearMap.zero_apply, Derivation.formalVertexAxioms_translation, Derivation.coeFn_coe,
    derivative'_apply, derivative_X] at hX
  exact one_ne_zero hX.symm

end PolynomialWitnesses

end TauCeti.FormalVertexAxioms
