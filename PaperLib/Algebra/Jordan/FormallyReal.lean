module

public import PaperLib.Algebra.Jordan.Derivation
public import TauCeti.Algebra.Ring.IsFormallyReal

import Mathlib.Tactic.LinearCombination

/-!
# Formally Real and Euclidean Jordan Algebras

Formally real and Euclidean commutative Jordan algebras over commutative rings, Peirce $1/2$ cubic
laws and strict Peirce nondegeneracy, associative and Euclidean trace forms, operator adjointness,
Peirce trace orthogonality, orthogonal idempotents, and Euclidean spin-factor and matrix models:

1. **Peirce $1/2$ cubic law and strict formal-real nondegeneracy**: for an idempotent $e = e \circ
   e$ in a commutative Jordan `R`-algebra with `Invertible (2 : R)`, every $x \in J_{1/2}(e)$
   satisfies $U_x(e) = P_0(e)(x \circ x)$ and
   $2(P_0(e)(x \circ x) \circ x) = x \circ (x \circ x) = 2(P_1(e)(x \circ x) \circ x)$. When `J`
   is formally real (`IsFormallyReal J`), cubes satisfy $x \circ (x \circ x) = 0 \iff x = 0$, both
   Peirce components $P_1(e)(x \circ x)$ and $P_0(e)(x \circ x)$ are nonzero for every nonzero
   $x \in J_{1/2}(e)$, neither `0` nor `1` has a nonzero Peirce $1/2$-space, and finite sums of
   idempotents vanish if and only if each summand vanishes.
2. **Associative and Euclidean trace forms**: `CommJordan.IsAssocTraceForm` characterizes linear
   functionals $\tau \colon J \to R$ satisfying $\tau((x \circ y) \circ z) = \tau(x \circ (y \circ
   z))$, `CommJordan.traceBilinForm` constructs the symmetric bilinear pairing
   $\langle x, y \rangle_\tau = \tau(x \circ y)$, and `CommJordan.IsEuclideanTraceForm` equips
   ordered commutative rings with positive-definite associative trace functionals.
3. **Adjointness, Peirce orthogonality, formal reality, and orthogonal idempotents**: associative
   trace forms make $L_x$ and $U_x$ self-adjoint, annihilate inner derivations (`D ↦ 0` under
   $\tau$ and skew-adjointness on $\langle \cdot, \cdot \rangle_\tau$), pair $V_{x, w}$ with
   $V_{w, x}$, and render $J_1(e)$, $J_{1/2}(e)$, and $J_0(e)$ pairwise orthogonal with Pythagorean
   square-trace decomposition. Over strictly ordered commutative rings, any Euclidean trace form
   forces `IsFormallyReal J`, nondegeneracy of $\langle \cdot, \cdot \rangle_\tau$, strict trace
   positivity $\tau(e) > 0$ on nonzero idempotents, and `R`-linear independence of pairwise
   orthogonal nonzero idempotents.
4. **Euclidean spin-factor model and matrix separation witnesses**: the scalar projection
   `CommJordan.spinScalarTrace` on `SpinFactor B` is an associative trace form whenever `B` is
   symmetric, becomes a Euclidean trace form on `SpinFactor (dotBilin R)` over any strictly ordered
   commutative ring `R` (yielding `IsFormallyReal (SpinFactor (dotBilin R))`), whereas the
   symmetrized matrix Jordan algebra `(Matrix (Fin 2) (Fin 2) R)ˢʸᵐ` is never formally real over a
   nontrivial commutative ring with `Invertible (2 : R)`.

## Main declarations

- `CommJordan.quadOp_idempotent_of_mem_peirceHalf`,
  `CommJordan.two_smul_peirceProjZero_mul_self_mul_of_mem_peirceHalf`,
  `CommJordan.two_smul_peirceProjOne_mul_self_mul_of_mem_peirceHalf`,
  `CommJordan.peirceProjOne_mul_self_mul_eq_peirceProjZero_of_mem_peirceHalf`
- `CommJordan.mul_mul_self_eq_zero_iff`,
  `CommJordan.peirceProjOne_mul_self_eq_zero_iff_of_mem_peirceHalf`,
  `CommJordan.peirceProjZero_mul_self_eq_zero_iff_of_mem_peirceHalf`,
  `CommJordan.peirceProjOne_mul_self_ne_zero_of_mem_peirceHalf`,
  `CommJordan.peirceProjZero_mul_self_ne_zero_of_mem_peirceHalf`,
  `CommJordan.exists_ne_zero_smul_peirce_mul_self_of_mem_peirceHalf`,
  `CommJordan.eq_zero_and_eq_zero_of_isIdempotentElem_add_eq_zero`,
  `CommJordan.isIdempotentElem_add_of_mul_eq_zero`,
  `CommJordan.sum_isIdempotentElem_eq_zero_iff`
- `CommJordan.IsAssocTraceForm`, `CommJordan.traceBilinForm`, `CommJordan.IsEuclideanTraceForm`
- `CommJordan.IsAssocTraceForm.isAdjointPair_mulLeft`,
  `CommJordan.IsAssocTraceForm.isAdjointPair_quadOp`,
  `CommJordan.IsAssocTraceForm.isAdjointPair_tripleMulOp`,
  `CommJordan.IsAssocTraceForm.apply_eq_zero_of_mem_innerDerivationIdeal`,
  `CommJordan.IsAssocTraceForm.traceBilinForm_add_of_mem_innerDerivationIdeal`,
  `CommJordan.IsAssocTraceForm.apply_jordanInnerDerivation_eq_zero`,
  `CommJordan.IsAssocTraceForm.traceBilinForm_jordanInnerDerivation_add`,
  `CommJordan.IsAssocTraceForm.traceBilinForm_eq_zero_of_mem_peirceOne_of_mem_peirceZero`,
  `CommJordan.IsAssocTraceForm.traceBilinForm_eq_zero_of_mem_peirceOne_of_mem_peirceHalf`,
  `CommJordan.IsAssocTraceForm.traceBilinForm_eq_zero_of_mem_peirceZero_of_mem_peirceHalf`,
  `CommJordan.IsAssocTraceForm.trace_mul_self_eq_add_peirce`
- `CommJordan.IsEuclideanTraceForm.isFormallyReal`,
  `CommJordan.IsEuclideanTraceForm.separatingLeft`,
  `CommJordan.IsEuclideanTraceForm.separatingRight`,
  `CommJordan.IsEuclideanTraceForm.trace_pos_of_isIdempotentElem`,
  `CommJordan.IsEuclideanTraceForm.linearIndependent_of_pairwise_orthogonal_idempotents`
- `CommJordan.spinScalarTrace`, `CommJordan.isAssocTraceForm_spinScalarTrace`,
  `CommJordan.spinScalarTrace_dotBilin_mul_self`,
  `CommJordan.isEuclideanTraceForm_spinScalarTrace_dotBilin`,
  `CommJordan.instIsFormallyRealSpinFactorDotBilin`,
  `CommJordan.exists_not_isAssocTraceForm_spinFactor_dotBilin`,
  `CommJordan.exists_isEuclideanTraceForm_spinFactor_dotBilin`,
  `CommJordan.exists_not_isEuclideanTraceForm_spinFactor_dotBilin`,
  `CommJordan.not_isFormallyReal_symAlg_matrix_fin_two`
-/

public section

namespace CommJordan

open PaperLib.CommJordan
open scoped PaperLib.CommJordan

/-! ### 1. Peirce $1/2$ cubic law and strict formal-real nondegeneracy -/

section PeirceCubicLaw

private lemma mul_quadOp_eq_quadOp_mul {R J : Type*} [CommRing R] [NonUnitalNonAssocCommRing J]
    [Module R J] [SMulCommClass R J J] [IsCommJordan J] (x y : J) :
    x * quadOp R x y = quadOp R x (x * y) :=
  DFunLike.congr_fun (commute_mulLeft_quadOp R x).eq y

variable {R J : Type*} [CommRing R] [NonUnitalNonAssocCommRing J]
  [Module R J] [SMulCommClass R J J] [IsCommJordan J] [Invertible (2 : R)]

/-- Universal Peirce $1/2$ square identity: for an idempotent $e = e \circ e$ and any element
$x \in J_{1/2}(e)$, McCrimmon's quadratic operator satisfies $U_x(e) = P_0(e)(x \circ x)$. -/
theorem quadOp_idempotent_of_mem_peirceHalf {e x : J}
    (he : IsIdempotentElem e) (hx : x ∈ peirceHalf R e) :
    quadOp R x e = peirceProjZero R e (x * x) := by
  have hx' : e * x = ⅟(2 : R) • x := (mem_peirceHalf_iff R).mp hx
  have hmem := mul_mem_peirceOne_sup_peirceZero_of_mem_peirceHalf R he hx hx
  obtain ⟨y₁, hy₁, y₀, hy₀, hsq_sum⟩ := Submodule.mem_sup.mp hmem
  have hsq : x * x = y₁ + y₀ := hsq_sum.symm
  have huniq := peirce_decomp_unique R (x := x * x) hy₁ (peirceHalf R e).zero_mem hy₀
    (by rw [add_zero]; exact hsq)
  have hy₀_eq : y₀ = peirceProjZero R e (x * x) := huniq.2.2
  have he_sq : x * x * e = y₁ := by
    rw [mul_comm (x * x) e, hsq, mul_add, (mem_peirceOne_iff R).mp hy₁,
      (mem_peirceZero_iff R).mp hy₀, add_zero]
  rw [quadOp_apply, mul_comm x e, hx', mul_smul_comm, smul_smul, mul_invOf_self, one_smul,
    he_sq, ← hy₀_eq, hsq]
  abel

/-- Universal Peirce $1/2$ cubic law on $J_0(e)$: for an idempotent $e = e \circ e$ and any
$x \in J_{1/2}(e)$, $2\bigl(P_0(e)(x \circ x) \circ x\bigr) = x \circ (x \circ x)$. -/
theorem two_smul_peirceProjZero_mul_self_mul_of_mem_peirceHalf {e x : J}
    (he : IsIdempotentElem e) (hx : x ∈ peirceHalf R e) :
    (2 : R) • (peirceProjZero R e (x * x) * x) = x * (x * x) := by
  have hx' : e * x = ⅟(2 : R) • x := (mem_peirceHalf_iff R).mp hx
  calc
    (2 : R) • (peirceProjZero R e (x * x) * x)
      = (2 : R) • (x * quadOp R x e) := by
        rw [← quadOp_idempotent_of_mem_peirceHalf he hx, mul_comm]
    _ = (2 : R) • quadOp R x (x * e) := by rw [mul_quadOp_eq_quadOp_mul]
    _ = (2 : R) • quadOp R x (⅟(2 : R) • x) := by rw [mul_comm x e, hx']
    _ = quadOp R x x := by rw [map_smul, smul_smul, mul_invOf_self, one_smul]
    _ = x * (x * x) := quadOp_self R x

/-- Universal Peirce $1/2$ cubic law on $J_1(e)$: for an idempotent $e = e \circ e$ and any
$x \in J_{1/2}(e)$, $2\bigl(P_1(e)(x \circ x) \circ x\bigr) = x \circ (x \circ x)$. -/
theorem two_smul_peirceProjOne_mul_self_mul_of_mem_peirceHalf {e x : J}
    (he : IsIdempotentElem e) (hx : x ∈ peirceHalf R e) :
    (2 : R) • (peirceProjOne R e (x * x) * x) = x * (x * x) := by
  have hmem := mul_mem_peirceOne_sup_peirceZero_of_mem_peirceHalf R he hx hx
  obtain ⟨y₁, hy₁, y₀, hy₀, hsq_sum⟩ := Submodule.mem_sup.mp hmem
  have hsq : x * x = y₁ + y₀ := hsq_sum.symm
  have huniq := peirce_decomp_unique R (x := x * x) hy₁ (peirceHalf R e).zero_mem hy₀
    (by rw [add_zero]; exact hsq)
  have hdecomp : x * x = peirceProjOne R e (x * x) + peirceProjZero R e (x * x) := by
    rw [← huniq.1, ← huniq.2.2, hsq]
  have hsum : (2 : R) • (peirceProjOne R e (x * x) * x) +
      (2 : R) • (peirceProjZero R e (x * x) * x) = (2 : R) • (x * (x * x)) := by
    rw [← smul_add, ← add_mul, ← hdecomp, mul_comm (x * x) x]
  rw [two_smul_peirceProjZero_mul_self_mul_of_mem_peirceHalf he hx] at hsum
  linear_combination (norm := module) hsum

/-- For an idempotent $e = e \circ e$ and any $x \in J_{1/2}(e)$, the Peirce $1$- and $0$-components
of $x \circ x$ have equal products with $x$:
$P_1(e)(x \circ x) \circ x = P_0(e)(x \circ x) \circ x$. -/
theorem peirceProjOne_mul_self_mul_eq_peirceProjZero_of_mem_peirceHalf {e x : J}
    (he : IsIdempotentElem e) (hx : x ∈ peirceHalf R e) :
    peirceProjOne R e (x * x) * x = peirceProjZero R e (x * x) * x :=
  (isUnit_of_invertible (2 : R)).smul_left_cancel.mp <| by
    rw [two_smul_peirceProjOne_mul_self_mul_of_mem_peirceHalf he hx,
      two_smul_peirceProjZero_mul_self_mul_of_mem_peirceHalf he hx]

end PeirceCubicLaw

section FormallyRealPeirceAndIdempotents

/-- In a formally real commutative Jordan ring, $x \circ (x \circ x) = 0$ if and only if $x = 0$. -/
theorem mul_mul_self_eq_zero_iff {J : Type*} [NonUnitalNonAssocCommRing J] [IsCommJordan J]
    [IsFormallyReal J] (x : J) :
    x * (x * x) = 0 ↔ x = 0 := by
  refine ⟨fun h ↦ ?_, fun h ↦ by rw [h, zero_mul]⟩
  have h4 : (x * x) * (x * x) = 0 := by
    calc
      (x * x) * (x * x) = x * (x * (x * x)) := by
        simpa only [mul_comm] using (IsCommJordan.lmul_comm_rmul_rmul x x)
      _ = 0 := by rw [h, mul_zero]
  exact IsFormallyReal.eq_zero_of_mul_self_eq_zero
    (IsFormallyReal.eq_zero_of_mul_self_eq_zero h4)

section FormallyRealPeirce

variable {R J : Type*} [CommRing R] [NonUnitalNonAssocCommRing J]
  [Module R J] [SMulCommClass R J J] [IsCommJordan J] [Invertible (2 : R)] [IsFormallyReal J]

/-- Strict Peirce $1$-nondegeneracy in a formally real commutative Jordan `R`-algebra: for an
idempotent $e = e \circ e$ and $x \in J_{1/2}(e)$, $P_1(e)(x \circ x) = 0 \iff x = 0$. -/
theorem peirceProjOne_mul_self_eq_zero_iff_of_mem_peirceHalf {e x : J}
    (he : IsIdempotentElem e) (hx : x ∈ peirceHalf R e) :
    peirceProjOne R e (x * x) = 0 ↔ x = 0 := by
  refine ⟨fun h ↦ (mul_mul_self_eq_zero_iff x).mp ?_, fun h ↦ by rw [h, zero_mul, map_zero]⟩
  rw [← two_smul_peirceProjOne_mul_self_mul_of_mem_peirceHalf he hx, h, zero_mul, smul_zero]

/-- Strict Peirce $0$-nondegeneracy in a formally real commutative Jordan `R`-algebra: for an
idempotent $e = e \circ e$ and $x \in J_{1/2}(e)$, $P_0(e)(x \circ x) = 0 \iff x = 0$. -/
theorem peirceProjZero_mul_self_eq_zero_iff_of_mem_peirceHalf {e x : J}
    (he : IsIdempotentElem e) (hx : x ∈ peirceHalf R e) :
    peirceProjZero R e (x * x) = 0 ↔ x = 0 := by
  refine ⟨fun h ↦ (mul_mul_self_eq_zero_iff x).mp ?_, fun h ↦ by rw [h, zero_mul, map_zero]⟩
  rw [← two_smul_peirceProjZero_mul_self_mul_of_mem_peirceHalf he hx, h, zero_mul, smul_zero]

/-- For an idempotent $e = e \circ e$ in a formally real commutative Jordan `R`-algebra and any
nonzero $x \in J_{1/2}(e)$, the Peirce $1$-component $P_1(e)(x \circ x)$ is nonzero. -/
theorem peirceProjOne_mul_self_ne_zero_of_mem_peirceHalf {e x : J}
    (he : IsIdempotentElem e) (hx : x ∈ peirceHalf R e) (hne : x ≠ 0) :
    peirceProjOne R e (x * x) ≠ 0 :=
  mt (peirceProjOne_mul_self_eq_zero_iff_of_mem_peirceHalf he hx).mp hne

/-- For an idempotent $e = e \circ e$ in a formally real commutative Jordan `R`-algebra and any
nonzero $x \in J_{1/2}(e)$, the Peirce $0$-component $P_0(e)(x \circ x)$ is nonzero. -/
theorem peirceProjZero_mul_self_ne_zero_of_mem_peirceHalf {e x : J}
    (he : IsIdempotentElem e) (hx : x ∈ peirceHalf R e) (hne : x ≠ 0) :
    peirceProjZero R e (x * x) ≠ 0 :=
  mt (peirceProjZero_mul_self_eq_zero_iff_of_mem_peirceHalf he hx).mp hne

/-- In a formally real commutative Jordan `R`-algebra, if $J_1(e)$ is spanned over `R` by the
idempotent $e = e \circ e$ and $J_0(e)$ is spanned over `R` by $f$ (in particular, when
$J_1(e) = R \cdot e$ and $J_0(e) = R \cdot f$ for orthogonal nonzero idempotents $e, f$), then for
every nonzero $x \in J_{1/2}(e)$, the square $x \circ x$ decomposes as $x \circ x = r \cdot e +
s \cdot f$ with both scalar multiples $r \cdot e, s \cdot f$ and both scalars $r, s \in R$
strictly nonzero. -/
theorem exists_ne_zero_smul_peirce_mul_self_of_mem_peirceHalf {e f x : J}
    (he : IsIdempotentElem e)
    (he_span : peirceOne R e ≤ Submodule.span R {e})
    (hf_span : peirceZero R e ≤ Submodule.span R {f})
    (hx : x ∈ peirceHalf R e) (hne : x ≠ 0) :
    ∃ r s : R, r ≠ 0 ∧ s ≠ 0 ∧ r • e ≠ 0 ∧ s • f ≠ 0 ∧
      peirceProjOne R e (x * x) = r • e ∧ peirceProjZero R e (x * x) = s • f ∧
      x * x = r • e + s • f := by
  have hy₁_mem : peirceProjOne R e (x * x) ∈ Submodule.span R {e} :=
    he_span (peirceProjOne_mem_peirceOne R he (x * x))
  have hy₀_mem : peirceProjZero R e (x * x) ∈ Submodule.span R {f} :=
    hf_span (peirceProjZero_mem_peirceZero R he (x * x))
  obtain ⟨r, hr_eq⟩ := Submodule.mem_span_singleton.mp hy₁_mem
  obtain ⟨s, hs_eq⟩ := Submodule.mem_span_singleton.mp hy₀_mem
  have hy₁_ne : peirceProjOne R e (x * x) ≠ 0 :=
    peirceProjOne_mul_self_ne_zero_of_mem_peirceHalf he hx hne
  have hy₀_ne : peirceProjZero R e (x * x) ≠ 0 :=
    peirceProjZero_mul_self_ne_zero_of_mem_peirceHalf he hx hne
  have hre_ne : r • e ≠ 0 := hr_eq ▸ hy₁_ne
  have hsf_ne : s • f ≠ 0 := hs_eq ▸ hy₀_ne
  have hr_ne : r ≠ 0 := fun hr0 ↦ hre_ne (by rw [hr0, zero_smul])
  have hs_ne : s ≠ 0 := fun hs0 ↦ hsf_ne (by rw [hs0, zero_smul])
  have hmem := mul_mem_peirceOne_sup_peirceZero_of_mem_peirceHalf R he hx hx
  obtain ⟨u₁, hu₁, u₀, hu₀, hsq_sum⟩ := Submodule.mem_sup.mp hmem
  have huniq := peirce_decomp_unique R (x := x * x) hu₁ (peirceHalf R e).zero_mem hu₀
    (by rw [add_zero]; exact hsq_sum.symm)
  have hxx : x * x = r • e + s • f := by
    rw [← hsq_sum, huniq.1, huniq.2.2, ← hr_eq, ← hs_eq]
  exact ⟨r, s, hr_ne, hs_ne, hre_ne, hsf_ne, hr_eq.symm, hs_eq.symm, hxx⟩

end FormallyRealPeirce

/-- Over any commutative ring `R` with `Invertible (2 : R)`, the Peirce $1/2$-submodule of `0 : J`
is trivial. -/
@[simp]
theorem peirceHalf_zero (R : Type*) {J : Type*} [CommRing R] [NonUnitalNonAssocCommRing J]
    [Module R J] [SMulCommClass R J J] [Invertible (2 : R)] :
    peirceHalf R (0 : J) = ⊥ := by
  rw [eq_bot_iff]
  intro x hx
  rw [Submodule.mem_bot]
  have hx' := (mem_peirceHalf_iff R).mp hx
  rw [zero_mul] at hx'
  simpa only [smul_zero, smul_smul, mul_invOf_self, one_smul] using congrArg ((2 : R) • ·) hx'.symm

/-- Over any commutative ring `R` with `Invertible (2 : R)`, the Peirce $1/2$-submodule of `1 : J`
in a unital commutative nonassociative `R`-algebra is trivial. -/
@[simp]
theorem peirceHalf_one (R : Type*) {J : Type*} [CommRing R] [NonAssocCommRing J]
    [Module R J] [SMulCommClass R J J] [Invertible (2 : R)] :
    peirceHalf R (1 : J) = ⊥ := by
  rw [eq_bot_iff]
  intro x hx
  rw [Submodule.mem_bot]
  have hx' := (mem_peirceHalf_iff R).mp hx
  rw [one_mul] at hx'
  have h2x : (2 : R) • x = x := by
    simpa only [smul_smul, mul_invOf_self, one_smul] using congrArg ((2 : R) • ·) hx'
  linear_combination (norm := module) h2x

/-- In a formally real ring (not necessarily associative or unital), if two idempotents sum to
zero, then both idempotents are zero. -/
theorem eq_zero_and_eq_zero_of_isIdempotentElem_add_eq_zero {J : Type*}
    [NonUnitalNonAssocSemiring J] [IsFormallyReal J] {e f : J}
    (he : IsIdempotentElem e) (hf : IsIdempotentElem f) (h : e + f = 0) :
    e = 0 ∧ f = 0 := by
  have he_sq : IsSumSq e := he.eq ▸ IsSumSq.mul_self e
  have hf_sq : IsSumSq f := hf.eq ▸ IsSumSq.mul_self f
  exact ⟨IsFormallyReal.eq_zero_of_add_right he_sq hf_sq h,
    IsFormallyReal.eq_zero_of_add_left he_sq hf_sq h⟩

/-- In a commutative (not necessarily associative or unital) semiring, the sum of two orthogonal
idempotents ($e \circ f = 0$) is again an idempotent. -/
theorem isIdempotentElem_add_of_mul_eq_zero {J : Type*} [NonUnitalNonAssocCommSemiring J]
    {e f : J} (he : IsIdempotentElem e) (hf : IsIdempotentElem f) (horth : e * f = 0) :
    IsIdempotentElem (e + f) := by
  rw [IsIdempotentElem, add_mul, mul_add, mul_add, he.eq, hf.eq, horth, mul_comm f e, horth,
    add_zero, zero_add]

/-- In a formally real ring (not necessarily associative or unital), a finite sum of idempotents
equals zero if and only if every summand equals zero. -/
theorem sum_isIdempotentElem_eq_zero_iff {ι J : Type*} [NonUnitalNonAssocSemiring J]
    [IsFormallyReal J] {s : Finset ι} {e : ι → J}
    (he : ∀ i ∈ s, IsIdempotentElem (e i)) :
    ∑ i ∈ s, e i = 0 ↔ ∀ i ∈ s, e i = 0 := by
  classical
  refine ⟨fun hsum i hi ↦ ?_, fun hzero ↦ Finset.sum_eq_zero hzero⟩
  have herase : IsSumSq (∑ j ∈ s.erase i, e j * e j) := IsSumSq.sum_mul_self (s.erase i) e
  have hsum_sq : e i * e i + ∑ j ∈ s.erase i, e j * e j = 0 := by
    calc
      e i * e i + ∑ j ∈ s.erase i, e j * e j
        = e i + ∑ j ∈ s.erase i, e j := by
          rw [(he i hi).eq, Finset.sum_congr rfl fun j hj ↦ (he j (Finset.mem_of_mem_erase hj)).eq]
      _ = ∑ j ∈ s, e j := Finset.add_sum_erase s e hi
      _ = 0 := hsum
  have hsq0 : e i * e i = 0 :=
    IsFormallyReal.eq_zero_of_add_right (IsSumSq.mul_self (e i)) herase hsum_sq
  exact IsFormallyReal.eq_zero_of_mul_self_eq_zero hsq0

end FormallyRealPeirceAndIdempotents

/-! ### 2. Associative and Euclidean trace forms -/

section TraceFormsDefs

/-- An `R`-linear functional $\tau \colon J \to R$ on a nonassociative `R`-algebra is an
*associative trace form* if $\tau((x \circ y) \circ z) = \tau(x \circ (y \circ z))$ for all
`x y z : J`. -/
def IsAssocTraceForm {R J : Type*} [CommSemiring R] [NonUnitalNonAssocSemiring J] [Module R J]
    (τ : J →ₗ[R] R) : Prop :=
  ∀ x y z : J, τ (x * y * z) = τ (x * (y * z))

/-- Characterization of `CommJordan.IsAssocTraceForm` by associativity under $\tau$. -/
@[grind =]
theorem isAssocTraceForm_iff {R J : Type*} [CommSemiring R] [NonUnitalNonAssocSemiring J]
    [Module R J] {τ : J →ₗ[R] R} :
    IsAssocTraceForm τ ↔ ∀ x y z : J, τ (x * y * z) = τ (x * (y * z)) := by rfl

/-- The zero functional is an associative trace form. -/
theorem isAssocTraceForm_zero (R J : Type*) [CommSemiring R] [NonUnitalNonAssocSemiring J]
    [Module R J] :
    IsAssocTraceForm (0 : J →ₗ[R] R) := fun _ _ _ ↦ rfl

/-- Associative trace forms are closed under addition. -/
theorem IsAssocTraceForm.add {R J : Type*} [CommSemiring R] [NonUnitalNonAssocSemiring J]
    [Module R J] {τ₁ τ₂ : J →ₗ[R] R} (h₁ : IsAssocTraceForm τ₁) (h₂ : IsAssocTraceForm τ₂) :
    IsAssocTraceForm (τ₁ + τ₂) := fun x y z ↦ by
  simp only [LinearMap.add_apply, h₁ x y z, h₂ x y z]

/-- Associative trace forms are closed under scalar multiplication. -/
theorem IsAssocTraceForm.smul {R J : Type*} [CommSemiring R] [NonUnitalNonAssocSemiring J]
    [Module R J] (c : R) {τ : J →ₗ[R] R} (hτ : IsAssocTraceForm τ) :
    IsAssocTraceForm (c • τ) := fun x y z ↦ by
  simp only [LinearMap.smul_apply, hτ x y z]

/-- The trace bilinear form $\langle x, y \rangle_\tau \coloneqq \tau(x \circ y)$ associated to an
`R`-linear functional $\tau \colon J \to R$ on a commutative nonassociative `R`-algebra `J`. -/
def traceBilinForm {R J : Type*} [CommRing R] [NonUnitalNonAssocCommRing J]
    [Module R J] [SMulCommClass R J J] (τ : J →ₗ[R] R) : LinearMap.BilinForm R J :=
  LinearMap.mk₂ R (fun x y ↦ τ (x * y))
    (fun x₁ x₂ y ↦ by rw [add_mul, map_add])
    (fun c x y ↦ by rw [mul_comm, mul_smul_comm, mul_comm, map_smul, smul_eq_mul])
    (fun x y₁ y₂ ↦ by rw [mul_add, map_add])
    (fun c x y ↦ by rw [mul_smul_comm, map_smul, smul_eq_mul])

/-- Definitional unfolding of `CommJordan.traceBilinForm`. -/
theorem traceBilinForm_def {R J : Type*} [CommRing R] [NonUnitalNonAssocCommRing J]
    [Module R J] [SMulCommClass R J J] (τ : J →ₗ[R] R) :
    traceBilinForm τ = LinearMap.mk₂ R (fun x y ↦ τ (x * y))
      (fun x₁ x₂ y ↦ by rw [add_mul, map_add])
      (fun c x y ↦ by rw [mul_comm, mul_smul_comm, mul_comm, map_smul, smul_eq_mul])
      (fun x y₁ y₂ ↦ by rw [mul_add, map_add])
      (fun c x y ↦ by rw [mul_smul_comm, map_smul, smul_eq_mul]) := by rfl

/-- Evaluation of the trace bilinear form $\langle x, y \rangle_\tau = \tau(x \circ y)$. -/
@[simp, grind =]
theorem traceBilinForm_apply {R J : Type*} [CommRing R] [NonUnitalNonAssocCommRing J]
    [Module R J] [SMulCommClass R J J] (τ : J →ₗ[R] R) (x y : J) :
    traceBilinForm τ x y = τ (x * y) := by rfl

/-- For any `R`-linear functional $\tau \colon J \to R$ on a commutative nonassociative `R`-algebra
`J`, the associated trace bilinear form $\langle x, y \rangle_\tau = \tau(x \circ y)$ is
symmetric. -/
theorem traceBilinForm_isSymm {R J : Type*} [CommRing R] [NonUnitalNonAssocCommRing J]
    [Module R J] [SMulCommClass R J J] (τ : J →ₗ[R] R) :
    (traceBilinForm τ).IsSymm :=
  ⟨fun x y ↦ by rw [traceBilinForm_apply, traceBilinForm_apply, mul_comm]⟩

/-- An `R`-linear functional $\tau \colon J \to R$ on a commutative nonassociative `R`-algebra over
a linearly ordered commutative ring `R` is a *Euclidean trace form* if $\tau$ is an associative
trace form satisfying $\tau(x \circ x) \ge 0$ for all `x : J` and
$\tau(x \circ x) = 0 \implies x = 0$. -/
def IsEuclideanTraceForm {R J : Type*} [CommRing R] [LinearOrder R] [NonUnitalNonAssocCommRing J]
    [Module R J] (τ : J →ₗ[R] R) : Prop :=
  IsAssocTraceForm τ ∧ (∀ x : J, 0 ≤ τ (x * x)) ∧ ∀ x : J, τ (x * x) = 0 → x = 0

/-- Characterization of `CommJordan.IsEuclideanTraceForm` as an associative, positive-definite
trace functional on squares. -/
@[grind =]
theorem isEuclideanTraceForm_iff {R J : Type*} [CommRing R] [LinearOrder R]
    [NonUnitalNonAssocCommRing J] [Module R J] {τ : J →ₗ[R] R} :
    IsEuclideanTraceForm τ ↔
      IsAssocTraceForm τ ∧ (∀ x : J, 0 ≤ τ (x * x)) ∧ ∀ x : J, τ (x * x) = 0 → x = 0 := by rfl

namespace IsEuclideanTraceForm

variable {R J : Type*} [CommRing R] [LinearOrder R] [NonUnitalNonAssocCommRing J] [Module R J]
  {τ : J →ₗ[R] R}

/-- Every Euclidean trace form is an associative trace form. -/
theorem isAssocTraceForm (hτ : IsEuclideanTraceForm τ) : IsAssocTraceForm τ := hτ.1

/-- A Euclidean trace form is nonnegative on squares: $0 \le \tau(x \circ x)$. -/
theorem mul_self_nonneg (hτ : IsEuclideanTraceForm τ) (x : J) : 0 ≤ τ (x * x) := hτ.2.1 x

/-- Anisotropy of a Euclidean trace form on squares: $\tau(x \circ x) = 0 \implies x = 0$. -/
theorem eq_zero_of_mul_self_eq_zero (hτ : IsEuclideanTraceForm τ) {x : J} (hx : τ (x * x) = 0) :
    x = 0 := hτ.2.2 x hx

/-- For a Euclidean trace form $\tau$, $\tau(x \circ x) = 0$ if and only if $x = 0$. -/
theorem trace_mul_self_eq_zero_iff (hτ : IsEuclideanTraceForm τ) {x : J} :
    τ (x * x) = 0 ↔ x = 0 :=
  ⟨hτ.eq_zero_of_mul_self_eq_zero, fun hx ↦ by rw [hx, zero_mul, map_zero]⟩

/-- Over a linearly ordered commutative ring `R`, a Euclidean trace form satisfies
$0 < \tau(x \circ x) \iff x \ne 0$. -/
theorem trace_mul_self_pos_iff (hτ : IsEuclideanTraceForm τ) {x : J} :
    0 < τ (x * x) ↔ x ≠ 0 := by
  rw [lt_iff_le_and_ne]
  exact ⟨fun h hx ↦ h.2 (hτ.trace_mul_self_eq_zero_iff.mpr hx).symm,
    fun hx ↦ ⟨hτ.mul_self_nonneg x, Ne.symm (mt hτ.trace_mul_self_eq_zero_iff.mp hx)⟩⟩

/-- Every nonzero idempotent $e = e \circ e \ne 0$ has strictly positive trace $\tau(e) > 0$ under
a Euclidean trace form $\tau$. -/
theorem trace_pos_of_isIdempotentElem (hτ : IsEuclideanTraceForm τ) {e : J}
    (he : IsIdempotentElem e) (hne : e ≠ 0) :
    0 < τ e := by
  rw [← he.eq]
  exact hτ.trace_mul_self_pos_iff.mpr hne

end IsEuclideanTraceForm

end TraceFormsDefs

/-! ### 3. Adjointness, Peirce orthogonality, formal reality, and orthogonal idempotents -/

namespace IsAssocTraceForm

section CommutatorKernel

variable {R J : Type*} [CommRing R] [NonUnitalNonAssocCommRing J] [Module R J] {τ : J →ₗ[R] R}

/-- Every commutator $[L_x, L_w](z) = x \circ (w \circ z) - w \circ (x \circ z)$ lies in the kernel
of an associative trace form $\tau$. -/
theorem trace_mul_sub_mul_eq_zero (hτ : IsAssocTraceForm τ) (x w z : J) :
    τ (x * (w * z) - w * (x * z)) = 0 := by
  rw [map_sub, ← hτ x w z, ← hτ w x z, mul_comm x w, sub_self]

end CommutatorKernel

section Adjointness

variable {R J : Type*} [CommRing R] [NonUnitalNonAssocCommRing J]
  [Module R J] [SMulCommClass R J J] {τ : J →ₗ[R] R}

/-- Self-adjointness of left multiplication $L_x$ with respect to `traceBilinForm τ`:
$\langle x \circ y, z \rangle_\tau = \langle y, x \circ z \rangle_\tau$. -/
theorem traceBilinForm_mulLeft_left (hτ : IsAssocTraceForm τ) (x y z : J) :
    traceBilinForm τ (x * y) z = traceBilinForm τ y (x * z) := by
  rw [traceBilinForm_apply, traceBilinForm_apply, mul_comm x y, hτ y x z]

/-- Left multiplication `LinearMap.mulLeft R x` is self-adjoint with respect to
`traceBilinForm τ`. -/
theorem isAdjointPair_mulLeft (hτ : IsAssocTraceForm τ) (x : J) :
    LinearMap.IsAdjointPair (traceBilinForm τ) (traceBilinForm τ)
      (LinearMap.mulLeft R x) (LinearMap.mulLeft R x) :=
  fun y z ↦ hτ.traceBilinForm_mulLeft_left x y z

/-- Self-adjointness of McCrimmon's quadratic operator $U_x$ with respect to `traceBilinForm τ`:
$\langle U_x(y), z \rangle_\tau = \langle y, U_x(z) \rangle_\tau$. -/
theorem traceBilinForm_quadOp_left (hτ : IsAssocTraceForm τ) (x y z : J) :
    traceBilinForm τ (quadOp R x y) z = traceBilinForm τ y (quadOp R x z) := by
  have hquad : LinearMap.IsAdjointPair (traceBilinForm τ) (traceBilinForm τ)
      (quadOp R x) (quadOp R x) := by
    rw [quadOp_def]
    exact (((hτ.isAdjointPair_mulLeft x).mul (hτ.isAdjointPair_mulLeft x)).smul (2 : R)).sub
      (hτ.isAdjointPair_mulLeft (x * x))
  exact hquad y z

/-- McCrimmon's quadratic operator `CommJordan.quadOp R x` is self-adjoint with respect to
`traceBilinForm τ`. -/
theorem isAdjointPair_quadOp (hτ : IsAssocTraceForm τ) (x : J) :
    LinearMap.IsAdjointPair (traceBilinForm τ) (traceBilinForm τ) (quadOp R x) (quadOp R x) :=
  fun y z ↦ hτ.traceBilinForm_quadOp_left x y z

/-- Adjointness of the triple multiplication operators `CommJordan.tripleMulOp R x w` and
`CommJordan.tripleMulOp R w x` with respect to `traceBilinForm τ`:
$\langle V_{x, w}(y), z \rangle_\tau = \langle y, V_{w, x}(z) \rangle_\tau$. -/
theorem traceBilinForm_tripleMulOp_left (hτ : IsAssocTraceForm τ) (x w y z : J) :
    traceBilinForm τ (tripleMulOp R x w y) z = traceBilinForm τ y (tripleMulOp R w x z) := by
  simp only [tripleMulOp_apply, map_add, map_sub, LinearMap.add_apply, LinearMap.sub_apply]
  rw [hτ.traceBilinForm_mulLeft_left (x * w) y z, mul_comm x w,
    hτ.traceBilinForm_mulLeft_left x (w * y) z, hτ.traceBilinForm_mulLeft_left w y (x * z),
    hτ.traceBilinForm_mulLeft_left w (x * y) z, hτ.traceBilinForm_mulLeft_left x y (w * z)]

/-- The triple multiplication operators `CommJordan.tripleMulOp R x w` and
`CommJordan.tripleMulOp R w x` form an adjoint pair with respect to `traceBilinForm τ`. -/
theorem isAdjointPair_tripleMulOp (hτ : IsAssocTraceForm τ) (x w : J) :
    LinearMap.IsAdjointPair (traceBilinForm τ) (traceBilinForm τ)
      (tripleMulOp R x w) (tripleMulOp R w x) :=
  fun y z ↦ hτ.traceBilinForm_tripleMulOp_left x w y z

/-- Every inner derivation generator `TauCeti.jordanInnerDerivation R x w` is annihilated by an
associative trace form $\tau$. -/
theorem apply_jordanInnerDerivation_eq_zero [IsScalarTower R J J] [IsCommJordan J]
    [Invertible (2 : R)] (hτ : IsAssocTraceForm τ) (x w z : J) :
    τ ((TauCeti.jordanInnerDerivation R x w : Module.End R J) z) = 0 := by
  rw [TauCeti.jordanInnerDerivation_apply]
  exact hτ.trace_mul_sub_mul_eq_zero x w z

/-- Skew-adjointness of an inner derivation generator `TauCeti.jordanInnerDerivation R x w` with
respect to `traceBilinForm τ`:
$\langle D_{x, w}(y), z \rangle_\tau + \langle y, D_{x, w}(z) \rangle_\tau = 0$. -/
theorem traceBilinForm_jordanInnerDerivation_add [IsScalarTower R J J] [IsCommJordan J]
    [Invertible (2 : R)] (hτ : IsAssocTraceForm τ) (x w y z : J) :
    traceBilinForm τ ((TauCeti.jordanInnerDerivation R x w : Module.End R J) y) z +
      traceBilinForm τ y ((TauCeti.jordanInnerDerivation R x w : Module.End R J) z) = 0 := by
  simp only [TauCeti.jordanInnerDerivation_apply, map_sub, LinearMap.sub_apply]
  rw [hτ.traceBilinForm_mulLeft_left x (w * y) z, hτ.traceBilinForm_mulLeft_left w y (x * z),
    hτ.traceBilinForm_mulLeft_left w (x * y) z, hτ.traceBilinForm_mulLeft_left x y (w * z)]
  ring

/-- Every inner derivation $D \in \mathrm{IDer}_R(J)$ (`CommJordan.innerDerivationIdeal R J`) is
annihilated by an associative trace form $\tau$: $\tau(D(z)) = 0$. -/
theorem apply_eq_zero_of_mem_innerDerivationIdeal [IsScalarTower R J J] [IsCommJordan J]
    [Invertible (2 : R)] (hτ : IsAssocTraceForm τ) {D : TauCeti.derivationLieAlgebra R J}
    (hD : D ∈ innerDerivationIdeal R J) (z : J) :
    τ ((D : Module.End R J) z) = 0 := by
  induction hD using innerDerivationIdeal_induction with
  | inner x w => exact hτ.apply_jordanInnerDerivation_eq_zero x w z
  | zero => simp
  | add E₁ E₂ _ _ ih₁ ih₂ =>
    simp only [AddMemClass.coe_add, LinearMap.add_apply, map_add, ih₁, ih₂, add_zero]
  | smul r E _ ih =>
    simp only [SetLike.val_smul, LinearMap.smul_apply, map_smul, ih, smul_zero]

/-- Skew-adjointness of every inner derivation $D \in \mathrm{IDer}_R(J)$
(`CommJordan.innerDerivationIdeal R J`) with respect to `traceBilinForm τ`:
$\langle D(y), z \rangle_\tau + \langle y, D(z) \rangle_\tau = 0$. -/
theorem traceBilinForm_add_of_mem_innerDerivationIdeal [IsScalarTower R J J] [IsCommJordan J]
    [Invertible (2 : R)] (hτ : IsAssocTraceForm τ) {D : TauCeti.derivationLieAlgebra R J}
    (hD : D ∈ innerDerivationIdeal R J) (y z : J) :
    traceBilinForm τ ((D : Module.End R J) y) z +
      traceBilinForm τ y ((D : Module.End R J) z) = 0 := by
  induction hD using innerDerivationIdeal_induction with
  | inner x w => exact hτ.traceBilinForm_jordanInnerDerivation_add x w y z
  | zero => simp
  | add E₁ E₂ _ _ ih₁ ih₂ =>
    simp only [AddMemClass.coe_add, LinearMap.add_apply, map_add]
    linear_combination ih₁ + ih₂
  | smul r E _ ih =>
    simp only [SetLike.val_smul, LinearMap.smul_apply, map_smul, smul_eq_mul]
    linear_combination r * ih

end Adjointness

section PeirceHalfOrthogonality

variable {R J : Type*} [CommRing R] [NonUnitalNonAssocCommRing J]
  [Module R J] [SMulCommClass R J J] [Invertible (2 : R)] {τ : J →ₗ[R] R}

/-- Peirce subspaces $J_1(e)$ and $J_{1/2}(e)$ are orthogonal with respect to `traceBilinForm τ`. -/
theorem traceBilinForm_eq_zero_of_mem_peirceOne_of_mem_peirceHalf (hτ : IsAssocTraceForm τ)
    {e x y : J} (hx : x ∈ peirceOne R e) (hy : y ∈ peirceHalf R e) :
    traceBilinForm τ x y = 0 := by
  have h1 : traceBilinForm τ x y = ⅟(2 : R) • traceBilinForm τ x y := by
    calc
      traceBilinForm τ x y = traceBilinForm τ (e * x) y := by rw [(mem_peirceOne_iff R).mp hx]
      _ = traceBilinForm τ x (e * y) := hτ.traceBilinForm_mulLeft_left e x y
      _ = ⅟(2 : R) • traceBilinForm τ x y := by rw [(mem_peirceHalf_iff R).mp hy, map_smul]
  have h2 : (2 : R) • traceBilinForm τ x y = traceBilinForm τ x y := by
    simpa only [smul_smul, mul_invOf_self, one_smul] using congrArg ((2 : R) • ·) h1
  linear_combination (norm := module) h2

/-- Peirce subspaces $J_0(e)$ and $J_{1/2}(e)$ are orthogonal with respect to `traceBilinForm τ`. -/
theorem traceBilinForm_eq_zero_of_mem_peirceZero_of_mem_peirceHalf (hτ : IsAssocTraceForm τ)
    {e x y : J} (hx : x ∈ peirceZero R e) (hy : y ∈ peirceHalf R e) :
    traceBilinForm τ x y = 0 := by
  have h0 : (0 : R) = ⅟(2 : R) • traceBilinForm τ x y := by
    calc
      (0 : R) = traceBilinForm τ (e * x) y := by
        rw [(mem_peirceZero_iff R).mp hx, map_zero, LinearMap.zero_apply]
      _ = traceBilinForm τ x (e * y) := hτ.traceBilinForm_mulLeft_left e x y
      _ = ⅟(2 : R) • traceBilinForm τ x y := by rw [(mem_peirceHalf_iff R).mp hy, map_smul]
  simpa only [smul_zero, smul_smul, mul_invOf_self, one_smul] using congrArg ((2 : R) • ·) h0.symm

end PeirceHalfOrthogonality

section PeirceOneZeroOrthogonality

variable {R J : Type*} [CommRing R] [NonUnitalNonAssocCommRing J]
  [Module R J] [SMulCommClass R J J] {τ : J →ₗ[R] R}

/-- Peirce subspaces $J_1(e)$ and $J_0(e)$ are orthogonal with respect to `traceBilinForm τ`. -/
theorem traceBilinForm_eq_zero_of_mem_peirceOne_of_mem_peirceZero (hτ : IsAssocTraceForm τ)
    {e x y : J} (hx : x ∈ peirceOne R e) (hy : y ∈ peirceZero R e) :
    traceBilinForm τ x y = 0 := by
  calc
    traceBilinForm τ x y = traceBilinForm τ (e * x) y := by rw [(mem_peirceOne_iff R).mp hx]
    _ = traceBilinForm τ x (e * y) := hτ.traceBilinForm_mulLeft_left e x y
    _ = 0 := by rw [(mem_peirceZero_iff R).mp hy, map_zero]

end PeirceOneZeroOrthogonality

section PeirceOrthogonality

variable {R J : Type*} [CommRing R] [NonUnitalNonAssocCommRing J]
  [Module R J] [SMulCommClass R J J] [IsCommJordan J] [Invertible (2 : R)] {τ : J →ₗ[R] R}

/-- Pythagorean square-trace identity across the Albert Peirce decomposition: for an associative
trace form $\tau$ and an idempotent $e = e \circ e$,
$\tau(x \circ x) = \tau(P_1(e)(x)^2) + \tau(P_{1/2}(e)(x)^2) + \tau(P_0(e)(x)^2)$. -/
theorem trace_mul_self_eq_add_peirce (hτ : IsAssocTraceForm τ) {e : J} (he : IsIdempotentElem e)
    (x : J) :
    τ (x * x) = τ (peirceProjOne R e x * peirceProjOne R e x) +
      τ (peirceProjHalf R e x * peirceProjHalf R e x) +
      τ (peirceProjZero R e x * peirceProjZero R e x) := by
  set x₁ := peirceProjOne R e x
  set x₂ := peirceProjHalf R e x
  set x₀ := peirceProjZero R e x
  have hx₁ : x₁ ∈ peirceOne R e := peirceProjOne_mem_peirceOne R he x
  have hx₂ : x₂ ∈ peirceHalf R e := peirceProjHalf_mem_peirceHalf R he x
  have hx₀ : x₀ ∈ peirceZero R e := peirceProjZero_mem_peirceZero R he x
  have hsymm := (traceBilinForm_isSymm τ).eq
  have o12 : traceBilinForm τ x₁ x₂ = 0 :=
    hτ.traceBilinForm_eq_zero_of_mem_peirceOne_of_mem_peirceHalf hx₁ hx₂
  have o10 : traceBilinForm τ x₁ x₀ = 0 :=
    hτ.traceBilinForm_eq_zero_of_mem_peirceOne_of_mem_peirceZero hx₁ hx₀
  have o02 : traceBilinForm τ x₀ x₂ = 0 :=
    hτ.traceBilinForm_eq_zero_of_mem_peirceZero_of_mem_peirceHalf hx₀ hx₂
  have o21 : traceBilinForm τ x₂ x₁ = 0 := by rw [hsymm, o12]
  have o01 : traceBilinForm τ x₀ x₁ = 0 := by rw [hsymm, o10]
  have o20 : traceBilinForm τ x₂ x₀ = 0 := by rw [hsymm, o02]
  have hxx : τ (x * x) = traceBilinForm τ (x₁ + x₂ + x₀) (x₁ + x₂ + x₀) := by
    rw [← eq_peirceProjOne_add_peirceProjHalf_add_peirceProjZero R e x, traceBilinForm_apply]
  rw [hxx]
  simp only [map_add, LinearMap.add_apply, o12, o10, o02, o21, o01, o20, traceBilinForm_apply]
  ring

end PeirceOrthogonality

end IsAssocTraceForm

namespace IsEuclideanTraceForm

section Separating

variable {R J : Type*} [CommRing R] [LinearOrder R] [NonUnitalNonAssocCommRing J]
  [Module R J] [SMulCommClass R J J] {τ : J →ₗ[R] R}

/-- For a Euclidean trace form $\tau$, the trace bilinear form `traceBilinForm τ` is
left-separating. -/
theorem separatingLeft (hτ : IsEuclideanTraceForm τ) :
    (traceBilinForm τ).SeparatingLeft :=
  fun x hx ↦ hτ.eq_zero_of_mul_self_eq_zero (hx x)

/-- For a Euclidean trace form $\tau$, the trace bilinear form `traceBilinForm τ` is
right-separating. -/
theorem separatingRight (hτ : IsEuclideanTraceForm τ) :
    (traceBilinForm τ).SeparatingRight :=
  fun y hy ↦ hτ.eq_zero_of_mul_self_eq_zero (hy y)

/-- For a Euclidean trace form $\tau$, the trace bilinear form `traceBilinForm τ` is
nondegenerate (both left- and right-separating). -/
theorem nondegenerate (hτ : IsEuclideanTraceForm τ) :
    (traceBilinForm τ).Nondegenerate :=
  ⟨hτ.separatingLeft, hτ.separatingRight⟩

end Separating

section FormalRealityAndIdempotents

variable {R J : Type*} [CommRing R] [LinearOrder R] [IsStrictOrderedRing R]
  [NonUnitalNonAssocCommRing J] [Module R J] {τ : J →ₗ[R] R}

/-- Every sum of squares in `J` has nonnegative trace under a Euclidean trace form $\tau$. -/
theorem isSumSq_nonneg (hτ : IsEuclideanTraceForm τ) {s : J} (hs : IsSumSq s) : 0 ≤ τ s := by
  induction hs with
  | zero => rw [map_zero]
  | sq_add a _ ih => rw [map_add]; exact add_nonneg (hτ.mul_self_nonneg a) ih

/-- Any commutative nonassociative algebra admitting a Euclidean trace form over a strictly ordered
commutative ring is formally real (`IsFormallyReal J`). -/
theorem isFormallyReal (hτ : IsEuclideanTraceForm τ) : IsFormallyReal J :=
  IsFormallyReal.of_eq_zero_of_mul_self_add fun {s a} hs hsum ↦ by
    have h0 : τ (a * a) + τ s = 0 := by rw [← map_add, hsum, map_zero]
    have hsq0 : τ (a * a) = 0 :=
      ((add_eq_zero_iff_of_nonneg (hτ.mul_self_nonneg a) (hτ.isSumSq_nonneg hs)).mp h0).1
    exact hτ.eq_zero_of_mul_self_eq_zero hsq0

/-- Any indexed family of pairwise orthogonal nonzero idempotents ($e_i \circ e_i = e_i \ne 0$ and
$e_i \circ e_j = 0$ for $i \ne j$) is `R`-linearly independent in an algebra equipped with a
Euclidean trace form over a strictly ordered commutative ring `R`. -/
theorem linearIndependent_of_pairwise_orthogonal_idempotents [SMulCommClass R J J]
    (hτ : IsEuclideanTraceForm τ) {ι : Type*} {e : ι → J}
    (hidem : ∀ i, IsIdempotentElem (e i)) (hne : ∀ i, e i ≠ 0)
    (horth : Pairwise fun i j ↦ e i * e j = 0) :
    LinearIndependent R e := by
  classical
  refine linearIndependent_iff'.mpr fun s c hsum j hj ↦ ?_
  have hmul : (∑ i ∈ s, c i • e i) * e j = 0 := by rw [hsum, zero_mul]
  rw [Finset.sum_mul] at hmul
  have hterm : ∀ i ∈ s, c i • e i * e j = if i = j then c j • e j else 0 := by
    intro i _
    by_cases hij : i = j
    · subst hij
      rw [ite_eq_left_iff.mpr fun h ↦ (h rfl).elim, mul_comm (c i • e i), mul_smul_comm,
        (hidem i).eq]
    · rw [ite_eq_right_iff.mpr fun h ↦ (hij h).elim, mul_comm (c i • e i), mul_smul_comm,
        mul_comm (e j), horth hij, smul_zero]
  rw [Finset.sum_congr rfl hterm, Finset.sum_ite_eq' s j,
    ite_eq_left_iff.mpr fun h ↦ (h hj).elim] at hmul
  have htr : c j * τ (e j) = 0 := by
    simpa only [map_smul, smul_eq_mul, map_zero] using congrArg τ hmul
  have hpos : τ (e j) ≠ 0 := ne_of_gt (hτ.trace_pos_of_isIdempotentElem (hidem j) (hne j))
  exact (mul_eq_zero.mp htr).resolve_right hpos

end FormalRealityAndIdempotents

end IsEuclideanTraceForm

/-! ### 4. Concrete Euclidean spin-factor model and matrix separation witnesses -/

section SpinFactorAndMatrixModels

/-- Scalar trace functional $\tau(\alpha, u) = \alpha$ on the quadratic spin factor
`SpinFactor B`. -/
def spinScalarTrace (R : Type*) {V : Type*} [CommRing R] [AddCommGroup V] [Module R V]
    (B : LinearMap.BilinForm R V) : SpinFactor B →ₗ[R] R where
  toFun x := x.scalar
  map_add' x y := SpinFactor.add_scalar x y
  map_smul' r x := SpinFactor.smul_scalar r x

/-- Definitional unfolding of `CommJordan.spinScalarTrace`. -/
theorem spinScalarTrace_def (R : Type*) {V : Type*} [CommRing R] [AddCommGroup V] [Module R V]
    (B : LinearMap.BilinForm R V) :
    (spinScalarTrace R B : SpinFactor B → R) = SpinFactor.scalar := by rfl

/-- Evaluation of `CommJordan.spinScalarTrace` returns the scalar coordinate of a spin-factor
element. -/
@[simp, grind =]
theorem spinScalarTrace_apply {R V : Type*} [CommRing R] [AddCommGroup V] [Module R V]
    (B : LinearMap.BilinForm R V) (x : SpinFactor B) :
    spinScalarTrace R B x = x.scalar := by rfl

/-- Whenever `B` is symmetric, the scalar projection `spinScalarTrace R B` is an associative trace
form on `SpinFactor B`. -/
theorem isAssocTraceForm_spinScalarTrace (R : Type*) {V : Type*} [CommRing R] [AddCommGroup V]
    [Module R V] (B : LinearMap.BilinForm R V) [Fact B.IsSymm] :
    IsAssocTraceForm (spinScalarTrace R B) := by
  intro x y z
  simp only [spinScalarTrace_apply, SpinFactor.mul_scalar, SpinFactor.mul_vec, map_add, map_smul,
    LinearMap.add_apply, LinearMap.smul_apply, smul_eq_mul]
  ring

/-- Explicit sum-of-squares formula for `spinScalarTrace R (dotBilin R)` on Jordan squares in the
planar spin factor: $\tau((\alpha, u) \circ (\alpha, u)) = \alpha^2 + u_1^2 + u_2^2$. -/
theorem spinScalarTrace_dotBilin_mul_self {R : Type*} [CommRing R]
    (x : SpinFactor (dotBilin R)) :
    spinScalarTrace R (dotBilin R) (x * x) = x.scalar ^ 2 + x.vec.1 ^ 2 + x.vec.2 ^ 2 := by
  simp only [spinScalarTrace_apply, SpinFactor.mul_scalar, dotBilin_apply]
  ring

/-- Over any strictly ordered commutative ring `R`, the scalar projection on the planar spin factor
`SpinFactor (dotBilin R)` is a Euclidean trace form. -/
theorem isEuclideanTraceForm_spinScalarTrace_dotBilin (R : Type*) [CommRing R] [LinearOrder R]
    [IsStrictOrderedRing R] :
    IsEuclideanTraceForm (spinScalarTrace R (dotBilin R)) := by
  refine ⟨isAssocTraceForm_spinScalarTrace R (dotBilin R), fun x ↦ ?_, fun x hx ↦ ?_⟩
  · simp only [spinScalarTrace_apply, SpinFactor.mul_scalar, dotBilin_apply]
    exact add_nonneg (mul_self_nonneg x.scalar)
      (add_nonneg (mul_self_nonneg x.vec.1) (mul_self_nonneg x.vec.2))
  · simp only [spinScalarTrace_apply, SpinFactor.mul_scalar, dotBilin_apply] at hx
    have h12 : x.scalar * x.scalar = 0 ∧ x.vec.1 * x.vec.1 + x.vec.2 * x.vec.2 = 0 :=
      (add_eq_zero_iff_of_nonneg (mul_self_nonneg x.scalar)
        (add_nonneg (mul_self_nonneg x.vec.1) (mul_self_nonneg x.vec.2))).mp hx
    have h23 : x.vec.1 * x.vec.1 = 0 ∧ x.vec.2 * x.vec.2 = 0 :=
      (add_eq_zero_iff_of_nonneg (mul_self_nonneg x.vec.1) (mul_self_nonneg x.vec.2)).mp h12.2
    exact SpinFactor.ext (mul_self_eq_zero.mp h12.1)
      (Prod.ext (mul_self_eq_zero.mp h23.1) (mul_self_eq_zero.mp h23.2))

/-- Over any strictly ordered commutative ring `R`, the planar spin factor `SpinFactor (dotBilin R)`
is a formally real commutative Jordan algebra. -/
instance instIsFormallyRealSpinFactorDotBilin (R : Type*) [CommRing R] [LinearOrder R]
    [IsStrictOrderedRing R] :
    IsFormallyReal (SpinFactor (dotBilin R)) :=
  (isEuclideanTraceForm_spinScalarTrace_dotBilin R).isFormallyReal

/-- Positive witness: over any strictly ordered commutative ring `R`, `SpinFactor (dotBilin R)`
admits a Euclidean trace form. -/
theorem exists_isEuclideanTraceForm_spinFactor_dotBilin (R : Type*) [CommRing R] [LinearOrder R]
    [IsStrictOrderedRing R] :
    ∃ τ : SpinFactor (dotBilin R) →ₗ[R] R, IsEuclideanTraceForm τ :=
  ⟨spinScalarTrace R (dotBilin R), isEuclideanTraceForm_spinScalarTrace_dotBilin R⟩

/-- Negative witness: over any strictly ordered commutative ring `R`, the zero linear functional on
`SpinFactor (dotBilin R)` is an associative trace form that is not a Euclidean trace form. -/
theorem exists_not_isEuclideanTraceForm_spinFactor_dotBilin (R : Type*) [CommRing R] [LinearOrder R]
    [IsStrictOrderedRing R] :
    ∃ τ : SpinFactor (dotBilin R) →ₗ[R] R, IsAssocTraceForm τ ∧ ¬ IsEuclideanTraceForm τ := by
  refine ⟨0, isAssocTraceForm_zero R _, fun hτ ↦ ?_⟩
  have h1 : (1 : SpinFactor (dotBilin R)) = 0 := hτ.eq_zero_of_mul_self_eq_zero rfl
  exact one_ne_zero (congrArg SpinFactor.scalar h1)

/-- Negative witness: over any nontrivial commutative ring `R`, the first vector-coordinate
functional $(\alpha, (u_1, u_2)) \mapsto u_1$ on `SpinFactor (dotBilin R)` is not an associative
trace form (`¬ IsAssocTraceForm τ`). -/
theorem exists_not_isAssocTraceForm_spinFactor_dotBilin (R : Type*) [CommRing R] [Nontrivial R] :
    ∃ τ : SpinFactor (dotBilin R) →ₗ[R] R, ¬ IsAssocTraceForm τ := by
  let τ : SpinFactor (dotBilin R) →ₗ[R] R :=
    { toFun := fun x ↦ x.vec.1
      map_add' := fun _ _ ↦ rfl
      map_smul' := fun _ _ ↦ rfl }
  refine ⟨τ, fun hτ ↦ ?_⟩
  have h := hτ ⟨0, (0, 1)⟩ ⟨0, (0, 1)⟩ ⟨0, (1, 0)⟩
  simp only [τ, LinearMap.coe_mk, AddHom.coe_mk, SpinFactor.mul_vec, SpinFactor.mul_scalar,
    dotBilin_apply, mul_zero, mul_one, zero_add, add_zero, zero_smul, one_smul,
    Prod.fst_zero] at h
  exact one_ne_zero h

/-- Scalar diagonal invertibility of `(2 : Matrix n n R)` when `2` is invertible in `R`. -/
scoped instance instInvertibleTwoMatrix {R n : Type*} [CommRing R] [Invertible (2 : R)]
    [Fintype n] [DecidableEq n] :
    Invertible (2 : Matrix n n R) where
  invOf := ⅟(2 : R) • (1 : Matrix n n R)
  invOf_mul_self := by
    rw [show (2 : Matrix n n R) = (2 : R) • 1 by rw [← one_add_one_eq_two, two_smul],
      Matrix.smul_mul, Matrix.mul_smul, one_mul, smul_smul, invOf_mul_self, one_smul]
  mul_invOf_self := by
    rw [show (2 : Matrix n n R) = (2 : R) • 1 by rw [← one_add_one_eq_two, two_smul],
      Matrix.smul_mul, Matrix.mul_smul, one_mul, smul_smul, mul_invOf_self, one_smul]

/-- Over any nontrivial commutative ring `R` with `Invertible (2 : R)`, the symmetrized $2 \times 2$
matrix Jordan algebra `(Matrix (Fin 2) (Fin 2) R)ˢʸᵐ` is not formally real, witnessed by the
nilpotent elementary matrix $E_{0, 1}$ whose Jordan square vanishes. -/
theorem not_isFormallyReal_symAlg_matrix_fin_two (R : Type*) [CommRing R] [Nontrivial R]
    [Invertible (2 : R)] :
    ¬ IsFormallyReal (Matrix (Fin 2) (Fin 2) R)ˢʸᵐ := by
  intro hfr
  let E : Matrix (Fin 2) (Fin 2) R := Matrix.single 0 1 1
  have hE_ne : SymAlg.sym E ≠ 0 := by
    intro h0
    have hentry := congr_fun (congr_fun (SymAlg.sym_inj.mp h0) 0) 1
    simp [E] at hentry
  have hE_sq : SymAlg.sym E * SymAlg.sym E = 0 := by
    rw [← SymAlg.sym_mul_self]
    have hmul : E * E = 0 := by
      simp [E, Matrix.single_mul_single_of_ne]
    rw [hmul, SymAlg.sym_zero]
  exact hfr.not_isSumNonzeroSq_zero (hE_sq ▸ IsSumNonzeroSq.sq hE_ne)

end SpinFactorAndMatrixModels

end CommJordan
