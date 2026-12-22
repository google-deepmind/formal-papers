module

public import PaperLib.RepresentationTheory.BrauerConfiguration.Basis
public import PaperLib.RingTheory.Idempotents.CentralBoolean
public import PaperLib.RingTheory.QuasiFrobenius.Defs

/-!
# Symmetric Frobenius Structure, Primitive Vertex Idempotents, and Block Connectedness

This module establishes the symmetric Frobenius algebra structure, dual-basis coordinate formulas,
quasi-Frobenius property, polygon augmentation homomorphisms, complete orthogonal primitive vertex
idempotents, and combinatorial block-connectedness characterization of the pruned Brauer
configuration algebra $\Lambda_\Gamma(k) = k Q_\Gamma / I_\Gamma$ for any nondegenerate Brauer
configuration $\Gamma$ on a finite angle type $H$:

1. **Dual basis involution**: `BrauerConfiguration.BasisIndex.dual` implements the involution
   $(-)^* : \mathcal{B}_\Gamma \to \mathcal{B}_\Gamma$ swapping stationary idempotent and
   special-cycle indices and sending $\iota_{\mathrm{orb}}(h, m)$ to
   $\iota_{\mathrm{orb}}(\sigma^m(h), \ell(h) - m)$.
2. **Symmetric Frobenius structure and dual regular module**: over any commutative ring $k$, the
   canonical functional $\phi_\Gamma = \sum_{U \in \Gamma_1} \varphi_{\iota_{\mathrm{cyc}}(U)}$
   satisfies the operator-order Kronecker-delta pairing
   $\phi_\Gamma(b_{\beta'} b_\beta) = \delta_{\beta', \beta^*}$, symmetry
   $\phi_\Gamma(x y) = \phi_\Gamma(y x)$, dual-basis coordinate extraction and expansions,
   `LinearMap.IsSymmetricFrobeniusFunctional`, and an explicit left and right
   $\Lambda_\Gamma(k)$-equivariant linear isomorphism
   `BrauerConfiguration.frobeniusDualEquiv` (`Γ.BrauerAlgebra k ≃ₗ[k]
   Module.Dual k (Γ.BrauerAlgebra k)`).
   Over any field $K$, the Nakayama automorphism of $\phi_\Gamma$ is trivial (`AlgEquiv.refl`) and
   $\Lambda_\Gamma(K)$ is a quasi-Frobenius ring (`Ring.IsQuasiFrobenius`).
3. **Polygon augmentations and primitive vertex idempotents**: over any commutative ring $k$, each
   $\varepsilon_U$ upgrades to a unital $k$-algebra homomorphism
   `BrauerConfiguration.augAlgHom : Γ.BrauerAlgebra k →ₐ[k] k`, the vertex idempotents
   $\{\overline{e}_U\}_{U \in \Gamma_1}$ form a complete orthogonal family, and over any integral
   domain $k$ every $\overline{e}_U$ is primitive (`TauCeti.IsPrimitiveIdempotent`).
4. **Block connectedness equivalence**: over any field $K$, combinatorial connectedness of $\Gamma$
   (`BrauerConfiguration.IsConnected`), block-idempotency of $1 \in \Lambda_\Gamma(K)$
   (`Ring.IsBlockIdempotent`), and triviality of central idempotents
   (`TauCeti.centralIdempotents (Γ.BrauerAlgebra K) = {0, 1}`) are equivalent (`List.TFAE`).

## Main declarations

- `BrauerConfiguration.BasisIndex.dual`, `BrauerConfiguration.BasisIndex.dual_dual`,
  `BrauerConfiguration.BasisIndex.dualEquiv`: dual involution $(-)^*$ on $\mathcal{B}_\Gamma$.
- `BrauerConfiguration.frobeniusForm_toAlgebra_mul_toAlgebra`,
  `BrauerConfiguration.frobeniusForm_mul_comm`,
  `BrauerConfiguration.frobeniusForm_dual_mul_eq_coordLinear`,
  `BrauerConfiguration.sum_frobeniusForm_dual_mul_smul_toAlgebra`,
  `BrauerConfiguration.isFrobeniusFunctional_frobeniusForm`,
  `BrauerConfiguration.isSymmetricFrobeniusFunctional_frobeniusForm`,
  `BrauerConfiguration.frobeniusDualEquiv`,
  `BrauerConfiguration.nakayamaAut_frobeniusForm`,
  `BrauerConfiguration.instIsQuasiFrobeniusBrauerAlgebra`: symmetric Frobenius pairing, dual-basis
  expansions, regular-dual module isomorphism, trivial Nakayama automorphism, and quasi-Frobenius
  instance.
- `BrauerConfiguration.augAlgHom`,
  `BrauerConfiguration.completeOrthogonalIdempotents_vertexIdem`,
  `BrauerConfiguration.isPrimitiveIdempotent_vertexIdem`: unital $k$-algebra augmentations and
  complete orthogonal primitive vertex idempotents.
- `BrauerConfiguration.isConnected_tfae`,
  `BrauerConfiguration.isConnected_iff_isBlockIdempotent_one`,
  `BrauerConfiguration.isConnected_iff_centralIdempotents_eq_pair`,
  `BrauerConfiguration.centralIdempotents_loopBrauerGraph_rat`,
  `BrauerConfiguration.isBlockIdempotent_one_loopBrauerGraph_rat`,
  `BrauerConfiguration.not_isBlockIdempotent_one_disconnectedTwoLoopsBrauerConfig_rat`:
  three-way block connectedness equivalence and concrete `ℚ`-algebra witnesses.
-/

@[expose] public section

namespace BrauerConfiguration

open TauCeti TauCeti.PathAlgebra TauCeti.Quiver

section DualInvolution
variable {H : Type*} {Γ : BrauerConfiguration H}

namespace BasisIndex

/-- Dual involution $(-)^* : \mathcal{B}_\Gamma \to \mathcal{B}_\Gamma$ swapping stationary
idempotent and special-cycle indices and sending $\iota_{\mathrm{orb}}(h, m)$ to
$\iota_{\mathrm{orb}}(\sigma^m(h), \ell(h) - m)$. -/
noncomputable def dual : Γ.BasisIndex → Γ.BasisIndex
  | idem U => specialCycle U
  | specialCycle U => idem U
  | properOrbit h m hm₁ hm₂ =>
    properOrbit ((Γ.σ ^ m) h) (Γ.specialCycleLength h - m) (by omega)
      (by rw [Γ.specialCycleLength_σ_pow]; omega)

/-- Definitional unfolding of `BrauerConfiguration.BasisIndex.dual`. -/
lemma dual_def (b : Γ.BasisIndex) :
    b.dual = match b with
      | idem U => specialCycle U
      | specialCycle U => idem U
      | properOrbit h m hm₁ hm₂ =>
        properOrbit ((Γ.σ ^ m) h) (Γ.specialCycleLength h - m) (by omega)
          (by rw [Γ.specialCycleLength_σ_pow]; omega) := by
  cases b <;> rfl

/-- The dual of an idempotent basis index `idem U` is `specialCycle U`. -/
@[simp, grind =] lemma dual_idem (U : Γ.Polygon) :
    (idem U : Γ.BasisIndex).dual = specialCycle U := rfl

/-- The dual of a special-cycle basis index `specialCycle U` is `idem U`. -/
@[simp, grind =] lemma dual_specialCycle (U : Γ.Polygon) :
    (specialCycle U : Γ.BasisIndex).dual = idem U := rfl

/-- The dual of `properOrbit h m` is `properOrbit ((Γ.σ ^ m) h) (Γ.specialCycleLength h - m)`. -/
@[simp, grind =] lemma dual_properOrbit (h : H) (m : ℕ) (hm₁ : 0 < m)
    (hm₂ : m < Γ.specialCycleLength h) :
    (properOrbit h m hm₁ hm₂ : Γ.BasisIndex).dual =
      properOrbit ((Γ.σ ^ m) h) (Γ.specialCycleLength h - m) (by omega)
        (by rw [Γ.specialCycleLength_σ_pow]; omega) := rfl

private lemma properOrbit_congr {h₁ h₂ : H} {m₁ m₂ : ℕ} (hh : h₁ = h₂) (hm : m₁ = m₂)
    (hp₁ : 0 < m₁) (hl₁ : m₁ < Γ.specialCycleLength h₁)
    (hp₂ : 0 < m₂) (hl₂ : m₂ < Γ.specialCycleLength h₂) :
    (properOrbit h₁ m₁ hp₁ hl₁ : Γ.BasisIndex) = properOrbit h₂ m₂ hp₂ hl₂ := by
  subst hh; subst hm; rfl

/-- `BrauerConfiguration.BasisIndex.dual` is an involution ($\beta^{**} = \beta$). -/
@[simp, grind =]
theorem dual_dual (b : Γ.BasisIndex) : b.dual.dual = b := by
  cases b with
  | idem _ => rfl
  | specialCycle _ => rfl
  | properOrbit h m hm₁ hm₂ =>
    rw [dual_properOrbit, dual_properOrbit]
    refine properOrbit_congr ?_ ?_ _ _ _ _
    · rw [← Equiv.Perm.mul_apply, ← pow_add, Nat.sub_add_cancel hm₂.le,
        Γ.σ_pow_specialCycleLength_apply]
    · rw [Γ.specialCycleLength_σ_pow]; omega

/-- `BrauerConfiguration.BasisIndex.dual` is involutive on `BrauerConfiguration.BasisIndex`. -/
theorem dual_involutive : Function.Involutive (dual (Γ := Γ)) := dual_dual

/-- Self-equivalence on `BrauerConfiguration.BasisIndex` induced by
`BrauerConfiguration.BasisIndex.dual`. -/
noncomputable def dualEquiv (Γ : BrauerConfiguration H) : Γ.BasisIndex ≃ Γ.BasisIndex :=
  dual_involutive.toPerm

/-- Definitional unfolding of `BrauerConfiguration.BasisIndex.dualEquiv`. -/
lemma dualEquiv_def (Γ : BrauerConfiguration H) :
    dualEquiv Γ = (dual_involutive (Γ := Γ)).toPerm := rfl

/-- Applying `BrauerConfiguration.BasisIndex.dualEquiv` evaluates `BasisIndex.dual`. -/
@[simp, grind =] lemma dualEquiv_apply (Γ : BrauerConfiguration H) (b : Γ.BasisIndex) :
    dualEquiv Γ b = b.dual := rfl

/-- The inverse of `BrauerConfiguration.BasisIndex.dualEquiv` is itself. -/
@[simp, grind =] lemma dualEquiv_symm (Γ : BrauerConfiguration H) :
    (dualEquiv Γ).symm = dualEquiv Γ := by
  ext b; exact (dualEquiv Γ).symm_apply_eq.mpr (dual_dual b).symm

/-- The source polygon of `b.dual` equals the target polygon of `b`. -/
@[simp, grind =] lemma sourcePolygon_dual (b : Γ.BasisIndex) :
    b.dual.sourcePolygon = b.targetPolygon := by cases b <;> rfl

/-- The target polygon of `b.dual` equals the source polygon of `b`. -/
@[simp, grind =] lemma targetPolygon_dual (b : Γ.BasisIndex) :
    b.dual.targetPolygon = b.sourcePolygon := by rw [← sourcePolygon_dual, dual_dual]

/-- Equivalence `b₁.dual = b₂ ↔ b₁ = b₂.dual` for the involution `BasisIndex.dual`. -/
lemma dual_eq_iff {b₁ b₂ : Γ.BasisIndex} : b₁.dual = b₂ ↔ b₁ = b₂.dual :=
  ⟨fun h ↦ by rw [← h, dual_dual], fun h ↦ by rw [h, dual_dual]⟩

end BasisIndex
end DualInvolution

section SymmetricFrobeniusStructure
section CommRing
variable (k : Type*) [CommRing k] {H : Type*} [Finite H] (Γ : BrauerConfiguration H)
  [Γ.IsNondegenerate]

/-- **Operator-order Kronecker-delta Frobenius pairing**: for any $\beta, \beta' \in
\mathcal{B}_\Gamma$, $\phi_\Gamma(b_{\beta'} b_\beta) = \delta_{\beta', \beta^*}$. -/
theorem frobeniusForm_toAlgebra_mul_toAlgebra (b' b : Γ.BasisIndex)
    [inst : Decidable (b' = b.dual)] :
    Γ.frobeniusForm k (b'.toAlgebra k * b.toAlgebra k) = if b' = b.dual then 1 else 0 := by
  rw [Subsingleton.elim inst (Classical.propDecidable (b' = b.dual))]
  classical
  cases b' with
  | idem U' =>
    rw [BasisIndex.toAlgebra_idem, Γ.vertexIdem_mul_toAlgebra k U' b]
    cases b with
    | idem U =>
      rw [BasisIndex.dual_idem,
        ite_eq_right (fun h : BasisIndex.idem U' = .specialCycle U ↦ by cases h)]
      by_cases hU : U' = (BasisIndex.idem U).targetPolygon
      · rw [ite_eq_left hU]; exact Γ.frobeniusForm_toAlgebra_idem k U
      · rw [ite_eq_right hU, map_zero]
    | properOrbit h m hm₁ hm₂ =>
      rw [BasisIndex.dual_properOrbit,
        ite_eq_right (fun h' : BasisIndex.idem U' = .properOrbit _ _ _ _ ↦ by cases h')]
      by_cases hU : U' = (BasisIndex.properOrbit h m hm₁ hm₂).targetPolygon
      · rw [ite_eq_left hU]; exact Γ.frobeniusForm_toAlgebra_properOrbit k h m hm₁ hm₂
      · rw [ite_eq_right hU, map_zero]
    | specialCycle U =>
      rw [BasisIndex.dual_specialCycle, BasisIndex.targetPolygon_specialCycle]
      by_cases hU : U' = U
      · subst hU
        rw [ite_eq_left rfl, ite_eq_left rfl, Γ.frobeniusForm_toAlgebra_specialCycle k]
      · rw [ite_eq_right hU, ite_eq_right (fun he ↦ hU (BasisIndex.idem.inj he)), map_zero]
  | specialCycle U' =>
    rw [BasisIndex.toAlgebra_specialCycle]
    cases b with
    | idem U =>
      rw [BasisIndex.dual_idem, BasisIndex.toAlgebra_idem, ← BasisIndex.toAlgebra_specialCycle,
        Γ.toAlgebra_mul_vertexIdem k (.specialCycle U') U, BasisIndex.sourcePolygon_specialCycle,
        BasisIndex.toAlgebra_specialCycle]
      by_cases hU : U = U'
      · subst hU
        rw [ite_eq_left rfl, ite_eq_left rfl, Γ.frobeniusForm_polygonSpecialCycle k]
      · rw [ite_eq_right hU,
          ite_eq_right (fun he ↦ hU (BasisIndex.specialCycle.inj he).symm), map_zero]
    | properOrbit h m hm₁ hm₂ =>
      rw [BasisIndex.dual_properOrbit, ite_eq_right (fun he ↦ by cases he),
        Γ.polygonSpecialCycle_mul_toAlgebra_of_ne_idem k U' (fun _ he ↦ by cases he), map_zero]
    | specialCycle U =>
      rw [BasisIndex.dual_specialCycle, ite_eq_right (fun he ↦ by cases he),
        Γ.polygonSpecialCycle_mul_toAlgebra_of_ne_idem k U' (fun _ he ↦ by cases he), map_zero]
  | properOrbit h' m' hm'₁ hm'₂ =>
    cases b with
    | idem U =>
      rw [BasisIndex.dual_idem, ite_eq_right (fun he ↦ by cases he), BasisIndex.toAlgebra_idem,
        Γ.toAlgebra_mul_vertexIdem k (.properOrbit h' m' hm'₁ hm'₂) U]
      by_cases hU : U = (BasisIndex.properOrbit h' m' hm'₁ hm'₂).sourcePolygon
      · rw [ite_eq_left hU]; exact Γ.frobeniusForm_toAlgebra_properOrbit k h' m' hm'₁ hm'₂
      · rw [ite_eq_right hU, map_zero]
    | specialCycle U =>
      rw [BasisIndex.dual_specialCycle, ite_eq_right (fun he ↦ by cases he),
        BasisIndex.toAlgebra_specialCycle,
        Γ.toAlgebra_mul_polygonSpecialCycle_of_ne_idem k (fun _ he ↦ by cases he) U, map_zero]
    | properOrbit h m hm₁ hm₂ =>
      rw [BasisIndex.dual_properOrbit,
        Γ.properOrbit_mul_properOrbit k h m hm₁ hm₂ h' m' hm'₁ hm'₂]
      by_cases hh : h' = (Γ.σ ^ m) h
      · subst hh
        rw [ite_eq_left rfl]
        by_cases hsum : m + m' < Γ.specialCycleLength h
        · have hne : (BasisIndex.properOrbit ((Γ.σ ^ m) h) m' hm'₁ hm'₂ : Γ.BasisIndex) ≠
              BasisIndex.properOrbit ((Γ.σ ^ m) h) (Γ.specialCycleLength h - m) (by omega)
                (by rw [Γ.specialCycleLength_σ_pow]; omega) := by
            rintro ⟨⟩; omega
          rw [dite_eq_left hsum, ite_eq_right hne, Γ.frobeniusForm_toAlgebra_properOrbit k]
        · rw [dite_eq_right hsum]
          by_cases heq : m + m' = Γ.specialCycleLength h
          · have hm'_eq : m' = Γ.specialCycleLength h - m := by omega
            have hbe : (BasisIndex.properOrbit ((Γ.σ ^ m) h) m' hm'₁ hm'₂ : Γ.BasisIndex) =
                BasisIndex.properOrbit ((Γ.σ ^ m) h) (Γ.specialCycleLength h - m) (by omega)
                  (by rw [Γ.specialCycleLength_σ_pow]; omega) :=
              BasisIndex.properOrbit_congr rfl hm'_eq _ _ _ _
            rw [ite_eq_left heq, ite_eq_left hbe, Γ.frobeniusForm_polygonSpecialCycle k]
          · have hne : (BasisIndex.properOrbit ((Γ.σ ^ m) h) m' hm'₁ hm'₂ : Γ.BasisIndex) ≠
                BasisIndex.properOrbit ((Γ.σ ^ m) h) (Γ.specialCycleLength h - m) (by omega)
                  (by rw [Γ.specialCycleLength_σ_pow]; omega) := by
              rintro ⟨⟩; omega
            rw [ite_eq_right heq, ite_eq_right hne, map_zero]
      · have hne : (BasisIndex.properOrbit h' m' hm'₁ hm'₂ : Γ.BasisIndex) ≠
            BasisIndex.properOrbit ((Γ.σ ^ m) h) (Γ.specialCycleLength h - m) (by omega)
              (by rw [Γ.specialCycleLength_σ_pow]; omega) := by
          rintro ⟨⟩; exact hh rfl
        rw [ite_eq_right hh, ite_eq_right hne, map_zero]

/-- Diagonal pairing $\phi_\Gamma(b_{\beta^*} b_\beta) = 1$ in operator multiplication order. -/
@[simp, grind =] theorem frobeniusForm_toAlgebra_mul_dual (b : Γ.BasisIndex) :
    Γ.frobeniusForm k (b.dual.toAlgebra k * b.toAlgebra k) = 1 := by
  classical rw [Γ.frobeniusForm_toAlgebra_mul_toAlgebra k, ite_eq_left rfl]

/-- Off-diagonal vanishing $\phi_\Gamma(b_{\beta'} b_\beta) = 0$ when $\beta' \neq \beta^*$. -/
theorem frobeniusForm_toAlgebra_mul_of_ne_dual {b' b : Γ.BasisIndex} (hne : b' ≠ b.dual) :
    Γ.frobeniusForm k (b'.toAlgebra k * b.toAlgebra k) = 0 := by
  classical rw [Γ.frobeniusForm_toAlgebra_mul_toAlgebra k, ite_eq_right hne]

/-- **Symmetry of the Frobenius functional**: $\phi_\Gamma(x y) = \phi_\Gamma(y x)$ for all
$x, y \in \Lambda_\Gamma(k)$ over any commutative ring $k$. -/
theorem frobeniusForm_mul_comm (x y : Γ.BrauerAlgebra k) :
    Γ.frobeniusForm k (x * y) = Γ.frobeniusForm k (y * x) := by
  classical
  have hbasis : ∀ b₁ b₂ : Γ.BasisIndex,
      Γ.frobeniusForm k (b₁.toAlgebra k * b₂.toAlgebra k) =
        Γ.frobeniusForm k (b₂.toAlgebra k * b₁.toAlgebra k) := fun b₁ b₂ ↦ by
    rw [Γ.frobeniusForm_toAlgebra_mul_toAlgebra k b₁ b₂,
      Γ.frobeniusForm_toAlgebra_mul_toAlgebra k b₂ b₁]
    by_cases h : b₁ = b₂.dual
    · rw [ite_eq_left h, ite_eq_left (BasisIndex.dual_eq_iff.mp h.symm)]
    · rw [ite_eq_right h,
        ite_eq_right fun h' : b₂ = b₁.dual ↦ h (BasisIndex.dual_eq_iff.mp h'.symm)]
  conv_lhs =>
    rw [← (Γ.brauerBasis k).linearCombination_repr x, ← (Γ.brauerBasis k).linearCombination_repr y]
  conv_rhs =>
    rw [← (Γ.brauerBasis k).linearCombination_repr y, ← (Γ.brauerBasis k).linearCombination_repr x]
  simp only [Finsupp.linearCombination_apply, Finsupp.sum, Finset.sum_mul, Finset.mul_sum,
    smul_mul_assoc, mul_smul_comm, map_sum, map_smul, coe_brauerBasis, smul_eq_mul]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun b₁ _ ↦ Finset.sum_congr rfl fun b₂ _ ↦ ?_
  rw [hbasis b₁ b₂]; ring

/-- Left dual-basis coordinate extraction $\phi_\Gamma(b_{\beta^*} x) = \varphi_\beta(x)$. -/
theorem frobeniusForm_dual_mul_eq_coordLinear (b : Γ.BasisIndex) (x : Γ.BrauerAlgebra k) :
    Γ.frobeniusForm k (b.dual.toAlgebra k * x) = Γ.coordLinear k b x := by
  classical
  cases nonempty_fintype H
  conv_lhs => rw [← Γ.sum_coordLinear_smul_toAlgebra k x]
  rw [Finset.mul_sum, map_sum, Finset.sum_eq_single b]
  · rw [mul_smul_comm, map_smul, Γ.frobeniusForm_toAlgebra_mul_dual k b, smul_eq_mul, mul_one]
  · intro b' _ hb'
    have hne : b.dual ≠ b'.dual := fun h ↦ hb' ((BasisIndex.dualEquiv Γ).injective h).symm
    rw [mul_smul_comm, map_smul, Γ.frobeniusForm_toAlgebra_mul_of_ne_dual k hne, smul_eq_mul,
      mul_zero]
  · intro hnot; exact absurd (Finset.mem_univ b) hnot

/-- Right dual-basis coordinate extraction $\phi_\Gamma(x b_{\beta^*}) = \varphi_\beta(x)$. -/
theorem frobeniusForm_mul_dual_eq_coordLinear (x : Γ.BrauerAlgebra k) (b : Γ.BasisIndex) :
    Γ.frobeniusForm k (x * b.dual.toAlgebra k) = Γ.coordLinear k b x := by
  rw [Γ.frobeniusForm_mul_comm k, Γ.frobeniusForm_dual_mul_eq_coordLinear k]

end CommRing
section DualBasisSum
variable (k : Type*) [CommRing k] {H : Type*} [Fintype H] (Γ : BrauerConfiguration H)
  [Γ.IsNondegenerate] [DecidableRel Γ.ψ.r]

/-- Left dual-basis Frobenius expansion $x = \sum_{\beta \in \mathcal{B}_\Gamma}
\phi_\Gamma(b_{\beta^*} x)\, b_\beta$. -/
theorem sum_frobeniusForm_dual_mul_smul_toAlgebra (x : Γ.BrauerAlgebra k) :
    ∑ b : Γ.BasisIndex, Γ.frobeniusForm k (b.dual.toAlgebra k * x) • b.toAlgebra k = x := by
  simp_rw [Γ.frobeniusForm_dual_mul_eq_coordLinear k]
  exact Γ.sum_coordLinear_smul_toAlgebra k x

/-- Right dual-basis Frobenius expansion $x = \sum_{\beta \in \mathcal{B}_\Gamma}
\phi_\Gamma(x b_\beta)\, b_{\beta^*}$. -/
theorem sum_frobeniusForm_mul_smul_dual_toAlgebra (x : Γ.BrauerAlgebra k) :
    ∑ b : Γ.BasisIndex, Γ.frobeniusForm k (x * b.toAlgebra k) • b.dual.toAlgebra k = x := by
  rw [← (BasisIndex.dualEquiv Γ).sum_comp]
  simp only [BasisIndex.dualEquiv_apply, BasisIndex.dual_dual, Γ.frobeniusForm_mul_comm k x]
  exact Γ.sum_frobeniusForm_dual_mul_smul_toAlgebra k x

end DualBasisSum
section FrobeniusDualEquiv
variable (k : Type*) [CommRing k] {H : Type*} [Finite H] (Γ : BrauerConfiguration H)
  [Γ.IsNondegenerate]

/-- **Frobenius nondegeneracy over any commutative ring**: for any nondegenerate Brauer
configuration $\Gamma$ on a finite angle type $H$ and any commutative ring $k$,
`BrauerConfiguration.frobeniusForm` is a `LinearMap.IsFrobeniusFunctional`. -/
theorem isFrobeniusFunctional_frobeniusForm :
    (Γ.frobeniusForm k).IsFrobeniusFunctional := by
  classical
  cases nonempty_fintype H
  refine LinearMap.isFrobeniusFunctional_iff.mpr ⟨fun x hx ↦ ?_, fun y hy ↦ ?_⟩
  · rw [← Γ.sum_frobeniusForm_mul_smul_dual_toAlgebra k x]
    exact Finset.sum_eq_zero fun b _ ↦ by rw [hx (b.toAlgebra k), zero_smul]
  · rw [← Γ.sum_frobeniusForm_dual_mul_smul_toAlgebra k y]
    exact Finset.sum_eq_zero fun b _ ↦ by rw [hy (b.dual.toAlgebra k), zero_smul]

/-- **Symmetric Frobenius functional over any commutative ring**:
`BrauerConfiguration.frobeniusForm` satisfies `LinearMap.IsSymmetricFrobeniusFunctional`. -/
theorem isSymmetricFrobeniusFunctional_frobeniusForm :
    (Γ.frobeniusForm k).IsSymmetricFrobeniusFunctional where
  isFrobeniusFunctional := Γ.isFrobeniusFunctional_frobeniusForm k
  apply_mul_comm := Γ.frobeniusForm_mul_comm k

/-- Explicit $k$-linear isomorphism $\Lambda_\Gamma(k) \xrightarrow{\sim}
\mathrm{Hom}_k(\Lambda_\Gamma(k), k)$ sending $x \mapsto (y \mapsto \phi_\Gamma(y x))$ with inverse
$\lambda \mapsto \sum_{\beta \in \mathcal{B}_\Gamma} \lambda(b_{\beta^*})\, b_\beta$. -/
noncomputable def frobeniusDualEquiv :
    Γ.BrauerAlgebra k ≃ₗ[k] Module.Dual k (Γ.BrauerAlgebra k) where
  toLinearMap := ((LinearMap.mul k (Γ.BrauerAlgebra k)).flip).compr₂ (Γ.frobeniusForm k)
  invFun f :=
    let _ := Fintype.ofFinite Γ.BasisIndex
    ∑ b : Γ.BasisIndex, f (b.dual.toAlgebra k) • b.toAlgebra k
  left_inv x := by
    classical
    cases nonempty_fintype H
    have hsum : (let _ := Fintype.ofFinite Γ.BasisIndex
        ∑ b : Γ.BasisIndex, Γ.frobeniusForm k (b.dual.toAlgebra k * x) • b.toAlgebra k) =
        ∑ b : Γ.BasisIndex, Γ.frobeniusForm k (b.dual.toAlgebra k * x) • b.toAlgebra k :=
      Finset.sum_congr (congrArg (@Finset.univ Γ.BasisIndex) (Subsingleton.elim _ _)) fun _ _ ↦ rfl
    exact hsum.trans (Γ.sum_frobeniusForm_dual_mul_smul_toAlgebra k x)
  right_inv f := LinearMap.ext fun y ↦ by
    classical
    cases nonempty_fintype H
    let _ := Fintype.ofFinite Γ.BasisIndex
    change Γ.frobeniusForm k (y * ∑ b : Γ.BasisIndex, f (b.dual.toAlgebra k) • b.toAlgebra k) = f y
    rw [Finset.mul_sum, map_sum]
    have hsum : ∑ b : Γ.BasisIndex,
        Γ.frobeniusForm k (y * (f (b.dual.toAlgebra k) • b.toAlgebra k)) =
        ∑ b : Γ.BasisIndex, f (Γ.coordLinear k b.dual y • b.dual.toAlgebra k) :=
      Finset.sum_congr rfl fun b _ ↦ by
        rw [mul_smul_comm, map_smul, smul_eq_mul, mul_comm, ← smul_eq_mul, ← f.map_smul,
          ← b.dual_dual, Γ.frobeniusForm_mul_dual_eq_coordLinear k y b.dual, b.dual_dual]
    rw [hsum, ← map_sum]
    congr 1
    have hdual : ∑ b : Γ.BasisIndex, Γ.coordLinear k b.dual y • b.dual.toAlgebra k =
        ∑ b : Γ.BasisIndex, Γ.coordLinear k b y • b.toAlgebra k :=
      Equiv.sum_comp (BasisIndex.dualEquiv Γ) fun b ↦ Γ.coordLinear k b y • b.toAlgebra k
    rw [hdual]
    exact (Finset.sum_congr (congrArg (@Finset.univ Γ.BasisIndex) (Subsingleton.elim _ _))
      fun _ _ ↦ rfl).trans (Γ.sum_coordLinear_smul_toAlgebra k y)

/-- Underlying $k$-linear map of `BrauerConfiguration.frobeniusDualEquiv`. -/
lemma toLinearMap_frobeniusDualEquiv :
    (Γ.frobeniusDualEquiv k).toLinearMap =
      ((LinearMap.mul k (Γ.BrauerAlgebra k)).flip).compr₂ (Γ.frobeniusForm k) := rfl

/-- Pointwise evaluation of `BrauerConfiguration.frobeniusDualEquiv`:
`frobeniusDualEquiv k x y = φ_Γ (y * x)`. -/
@[simp, grind =] theorem frobeniusDualEquiv_apply_apply (x y : Γ.BrauerAlgebra k) :
    Γ.frobeniusDualEquiv k x y = Γ.frobeniusForm k (y * x) := rfl

/-- Evaluating `BrauerConfiguration.frobeniusDualEquiv` at `1` recovers
`BrauerConfiguration.frobeniusForm`. -/
@[simp, grind =] theorem frobeniusDualEquiv_one : Γ.frobeniusDualEquiv k 1 = Γ.frobeniusForm k :=
  LinearMap.ext fun y ↦ by simp

/-- Left $\Lambda_\Gamma(k)$-module equivariance of `BrauerConfiguration.frobeniusDualEquiv`:
`frobeniusDualEquiv k (a * x) y = frobeniusDualEquiv k x (y * a)`. -/
theorem frobeniusDualEquiv_mul_left (a x y : Γ.BrauerAlgebra k) :
    Γ.frobeniusDualEquiv k (a * x) y = Γ.frobeniusDualEquiv k x (y * a) := by
  simp only [frobeniusDualEquiv_apply_apply, mul_assoc]

/-- Right $\Lambda_\Gamma(k)$-module equivariance of `BrauerConfiguration.frobeniusDualEquiv` via
symmetry of $\phi_\Gamma$: `frobeniusDualEquiv k (x * a) y = frobeniusDualEquiv k x (a * y)`. -/
theorem frobeniusDualEquiv_mul_right (x a y : Γ.BrauerAlgebra k) :
    Γ.frobeniusDualEquiv k (x * a) y = Γ.frobeniusDualEquiv k x (a * y) := by
  rw [frobeniusDualEquiv_apply_apply, frobeniusDualEquiv_apply_apply, ← mul_assoc,
    Γ.frobeniusForm_mul_comm k (y * x) a, mul_assoc]

end FrobeniusDualEquiv
section FrobeniusDualEquivSymm
variable (k : Type*) [CommRing k] {H : Type*} [Fintype H] (Γ : BrauerConfiguration H)
  [Γ.IsNondegenerate] [DecidableRel Γ.ψ.r]

/-- Explicit inverse formula of `BrauerConfiguration.frobeniusDualEquiv`:
$\lambda \mapsto \sum_{\beta \in \mathcal{B}_\Gamma} \lambda(b_{\beta^*})\, b_\beta$. -/
@[simp, grind =] theorem frobeniusDualEquiv_symm_apply
    (f : Module.Dual k (Γ.BrauerAlgebra k)) :
    (Γ.frobeniusDualEquiv k).symm f =
      ∑ b : Γ.BasisIndex, f (b.dual.toAlgebra k) • b.toAlgebra k :=
  Finset.sum_congr (congrArg (@Finset.univ Γ.BasisIndex) (Subsingleton.elim _ _)) fun _ _ ↦ rfl

end FrobeniusDualEquivSymm
section Field
variable (K : Type*) [Field K] {H : Type*} [Finite H] (Γ : BrauerConfiguration H)
  [Γ.IsNondegenerate]

/-- Over any field $K$, the Nakayama automorphism of `BrauerConfiguration.frobeniusForm` is the
identity `AlgEquiv.refl`. -/
@[simp, grind =] theorem nakayamaAut_frobeniusForm :
    (Γ.isFrobeniusFunctional_frobeniusForm K).nakayamaAut = AlgEquiv.refl :=
  (Γ.isSymmetricFrobeniusFunctional_frobeniusForm K).nakayamaAut_eq_refl

/-- **Quasi-Frobenius ring structure on $\Lambda_\Gamma(K)$**: over any field $K$ and finite angle
type $H$, the Brauer configuration algebra of a nondegenerate Brauer configuration is a
quasi-Frobenius ring (`Ring.IsQuasiFrobenius`). -/
instance instIsQuasiFrobeniusBrauerAlgebra : Ring.IsQuasiFrobenius (Γ.BrauerAlgebra K) :=
  (Γ.isFrobeniusFunctional_frobeniusForm K).isQuasiFrobenius

end Field
end SymmetricFrobeniusStructure

section AugmentationsAndPrimitiveIdempotents
section AugmentationPathHelper

private lemma coordPathLinear_idem_eq_repr_nil (k : Type*) [CommRing k] {H : Type*}
    (Γ : BrauerConfiguration H) (U : Γ.Polygon) (f : pathAlgebra k Γ.QuiverVertex) :
    Γ.coordPathLinear k (.idem U) f =
      (pathAlgebraBasis k Γ.QuiverVertex).repr f ⟨⟨U⟩, ⟨U⟩, Quiver.Path.nil⟩ := by
  induction f using PathAlgebra.induction_linear with
  | zero => simp
  | add f₁ f₂ ih₁ ih₂ => rw [map_add, ih₁, ih₂, map_add, add_apply]
  | single w c =>
    rw [single_eq_smul_ofPath, map_smul, coordPathLinear_ofPath, smul_eq_mul,
      ← single_eq_smul_ofPath, pathAlgebraBasis_repr_single]
    by_cases hw : w = TotalPath.nil ⟨U⟩
    · subst hw
      rw [Γ.coordOnPath_idem_self k U, mul_one, TotalPath.nil_def, Finsupp.single_eq_same]
    · rw [Γ.coordOnPath_idem_of_ne k hw, mul_zero, Finsupp.single_eq_of_ne'
        (fun he ↦ hw (he.trans (TotalPath.nil_def (⟨U⟩ : Γ.QuiverVertex)).symm))]

end AugmentationPathHelper

section AugmentationHom

variable (k : Type*) [CommRing k] {H : Type*} [Finite H] (Γ : BrauerConfiguration H)

/-- The polygon augmentation `BrauerConfiguration.augLinear` maps $1$ to $1$. -/
lemma augLinear_one (U : Γ.Polygon) : Γ.augLinear k U 1 = 1 := by
  rw [← map_one (Γ.mkQBrauerAlgebra k), augLinear_apply, coordLinear_mkQBrauerAlgebra,
    coordPathLinear_idem_eq_repr_nil k Γ U]
  simpa only [trivialCoeff_apply, Pi.one_apply] using
    congrFun (map_one (trivialCoeff k Γ.QuiverVertex)) ⟨U⟩

/-- The polygon augmentation `BrauerConfiguration.augLinear` is multiplicative. -/
lemma augLinear_mul (U : Γ.Polygon) (x y : Γ.BrauerAlgebra k) :
    Γ.augLinear k U (x * y) = Γ.augLinear k U x * Γ.augLinear k U y := by
  obtain ⟨fx, rfl⟩ := Γ.mkQBrauerAlgebra_surjective k x
  obtain ⟨fy, rfl⟩ := Γ.mkQBrauerAlgebra_surjective k y
  rw [← map_mul, augLinear_apply, augLinear_apply, augLinear_apply, coordLinear_mkQBrauerAlgebra,
    coordLinear_mkQBrauerAlgebra, coordLinear_mkQBrauerAlgebra,
    coordPathLinear_idem_eq_repr_nil k Γ U, coordPathLinear_idem_eq_repr_nil k Γ U,
    coordPathLinear_idem_eq_repr_nil k Γ U, pathAlgebraBasis_repr_mul_nil]

/-- Unital $k$-algebra augmentation homomorphism
$\varepsilon_U : \Lambda_\Gamma(k) \to_{\mathrm{Alg}_k} k$ attached to a polygon
$U \in \Gamma_1$. -/
noncomputable def augAlgHom (U : Γ.Polygon) : Γ.BrauerAlgebra k →ₐ[k] k :=
  AlgHom.ofLinearMap (Γ.augLinear k U) (Γ.augLinear_one k U) (Γ.augLinear_mul k U)

/-- Definitional unfolding of `BrauerConfiguration.augAlgHom`. -/
lemma augAlgHom_def (U : Γ.Polygon) :
    Γ.augAlgHom k U =
      AlgHom.ofLinearMap (Γ.augLinear k U) (Γ.augLinear_one k U) (Γ.augLinear_mul k U) := rfl

/-- Underlying $k$-linear map of `BrauerConfiguration.augAlgHom` is
`BrauerConfiguration.augLinear`. -/
@[simp, grind =] theorem coe_augAlgHom (U : Γ.Polygon) :
    (Γ.augAlgHom k U : Γ.BrauerAlgebra k →ₗ[k] k) = Γ.augLinear k U := rfl

/-- Evaluating `BrauerConfiguration.augAlgHom` at $x$ returns the `idem U` coordinate of $x$. -/
@[grind =] lemma augAlgHom_apply (U : Γ.Polygon) (x : Γ.BrauerAlgebra k) :
    Γ.augAlgHom k U x = Γ.coordLinear k (.idem U) x := rfl

/-- Evaluating $\varepsilon_U$ on any positive-length orbit coset $\overline{C(h, m)}$ ($m > 0$)
gives $0$. -/
theorem augAlgHom_orbitElem_of_pos (U : Γ.Polygon) (h : H) (ht : ¬ Γ.IsTruncated (Γ.s h)) {m : ℕ}
    (hm : 0 < m) : Γ.augAlgHom k U (Γ.orbitElem k h ht m) = 0 := by
  rw [augAlgHom_apply, orbitElem_def, coordLinear_mkQBrauerAlgebra, coordPathLinear_ofPath]
  refine Γ.coordOnPath_idem_of_ne k fun he ↦ ?_
  have hlen := congrArg (fun w : TotalPath Γ.QuiverVertex ↦ w.2.2.length) he
  simp only [length_orbitTotalPath, TotalPath.length_nil] at hlen; omega

/-- Evaluating $\varepsilon_U$ on $\overline{e}_U$ gives $1$. -/
@[simp, grind =] theorem augAlgHom_vertexIdem_self (U : Γ.Polygon) :
    Γ.augAlgHom k U (Γ.vertexIdem k U) = 1 := by
  rw [augAlgHom_apply, vertexIdem_def, coordLinear_mkQBrauerAlgebra, vertexIdempotent_eq_ofPath,
    ← TotalPath.nil_def, coordPathLinear_ofPath, Γ.coordOnPath_idem_self k U]

/-- Evaluating $\varepsilon_U$ on $\overline{e}_V$ for $U \neq V$ gives $0$. -/
theorem augAlgHom_vertexIdem_of_ne {U V : Γ.Polygon} (hne : U ≠ V) :
    Γ.augAlgHom k U (Γ.vertexIdem k V) = 0 := by
  rw [augAlgHom_apply, vertexIdem_def, coordLinear_mkQBrauerAlgebra, vertexIdempotent_eq_ofPath,
    ← TotalPath.nil_def, coordPathLinear_ofPath]
  refine Γ.coordOnPath_idem_of_ne k fun he ↦ ?_
  have h1 := congrArg Sigma.fst he
  rw [TotalPath.nil_fst, TotalPath.nil_fst] at h1
  exact hne (congrArg QuiverVertex.polygon h1).symm

/-- Kronecker-delta evaluation $\varepsilon_U(\overline{e}_V) = \delta_{U, V}$. -/
theorem augAlgHom_vertexIdem (U V : Γ.Polygon) [Decidable (U = V)] :
    Γ.augAlgHom k U (Γ.vertexIdem k V) = if U = V then 1 else 0 := by
  by_cases h : U = V
  · subst h; rw [ite_eq_left rfl, Γ.augAlgHom_vertexIdem_self k U]
  · rw [ite_eq_right h, Γ.augAlgHom_vertexIdem_of_ne k h]

end AugmentationHom

section AugmentationEval

variable (k : Type*) [CommRing k] {H : Type*} [Finite H] (Γ : BrauerConfiguration H)
  [Γ.IsNondegenerate]

/-- Evaluating $\varepsilon_U$ on any polygon special cycle $\overline{C}_V$ gives $0$. -/
@[simp, grind =] theorem augAlgHom_polygonSpecialCycle (U V : Γ.Polygon) :
    Γ.augAlgHom k U (Γ.polygonSpecialCycle k V) = 0 := by
  rw [augAlgHom_apply, ← BasisIndex.toAlgebra_specialCycle]
  exact Γ.coordLinear_toAlgebra_of_ne k fun he ↦ by cases he

end AugmentationEval

section CompleteOrthogonal

/-- Over any commutative ring $k$, the stationary polygon idempotents
$\{\overline{e}_U\}_{U \in \Gamma_1}$ form a complete orthogonal family of idempotents in
$\Lambda_\Gamma(k)$. -/
theorem completeOrthogonalIdempotents_vertexIdem (k : Type*) [CommRing k] {H : Type*} [Fintype H]
    (Γ : BrauerConfiguration H) [DecidableRel Γ.ψ.r] :
    CompleteOrthogonalIdempotents (Γ.vertexIdem k) where
  idem U := Γ.vertexIdem_mul_self k U
  ortho _ _ hne := Γ.vertexIdem_mul_of_ne k hne
  complete := Γ.sum_vertexIdem k

end CompleteOrthogonal

section Domain

variable (k : Type*) [CommRing k] [IsDomain k] {H : Type*} [Finite H]
  (Γ : BrauerConfiguration H) [Γ.IsNondegenerate]

private lemma eq_zero_of_isIdempotentElem_of_forall_idem_coord_zero {e : Γ.BrauerAlgebra k}
    (he : IsIdempotentElem e) (hcoord : ∀ V : Γ.Polygon, Γ.coordLinear k (.idem V) e = 0) :
    e = 0 := by
  classical
  cases nonempty_fintype H
  let z : pathAlgebra k Γ.QuiverVertex :=
    ∑ b : Γ.BasisIndex, Γ.coordLinear k b e • ofPath b.toTotalPath
  have hmk : Ideal.Quotient.mk (Γ.brauerIdeal k) z = e := by
    rw [← Γ.mkQBrauerAlgebra_eq_mk k, map_sum]
    simp_rw [map_smul, ← BasisIndex.toAlgebra_def]
    exact Γ.sum_coordLinear_smul_toAlgebra k e
  have hz_mem : z ∈ arrowIdeal k Γ.QuiverVertex := by
    refine Submodule.sum_mem _ fun b _ ↦ ?_
    cases b with
    | idem V => rw [hcoord V, zero_smul]; exact Submodule.zero_mem _
    | properOrbit h m hm₁ hm₂ =>
      have hlen : 0 < (BasisIndex.properOrbit h m hm₁ hm₂).toTotalPath.2.2.length := by
        rw [BasisIndex.toTotalPath_properOrbit, length_orbitTotalPath]; exact hm₁
      rw [Algebra.smul_def]; exact Ideal.mul_mem_left _ _ (ofPath_mem_arrowIdeal hlen)
    | specialCycle V =>
      have hl := (Γ.two_le_specialCycleLength_iff_not_isTruncated _).mpr
        (Γ.not_isTruncated_repAngle V)
      have hlen : 0 < (BasisIndex.specialCycle V).toTotalPath.2.2.length := by
        rw [BasisIndex.toTotalPath_specialCycle, length_specialCycleTotalPath]; omega
      rw [Algebra.smul_def]; exact Ideal.mul_mem_left _ _ (ofPath_mem_arrowIdeal hlen)
  obtain ⟨N, hN⟩ := (Γ.isAdmissibleIdeal_brauerIdeal k).isNilpotent_mk_of_mem_arrowIdeal hz_mem
  rw [hmk] at hN
  rcases N with _ | n
  · rw [pow_zero] at hN; exact absurd hN.symm zero_ne_one
  · rwa [he.pow_succ_eq n] at hN

/-- **Primitivity of vertex idempotents over an integral domain**: for any nondegenerate Brauer
configuration $\Gamma$ on a finite angle type $H$ and any integral domain $k$, every vertex
idempotent $\overline{e}_U \in \Lambda_\Gamma(k)$ is primitive
(`TauCeti.IsPrimitiveIdempotent`). -/
theorem isPrimitiveIdempotent_vertexIdem (U : Γ.Polygon) :
    IsPrimitiveIdempotent (Γ.vertexIdem k U) := by
  refine isPrimitiveIdempotent_of_eq_zero_or_eq (Γ.vertexIdem_mul_self k U)
    (Γ.vertexIdem_ne_zero k U) fun f hf hUf hfU ↦ ?_
  have hIdem : IsIdempotentElem (Γ.augAlgHom k U f) := hf.map (Γ.augAlgHom k U)
  have hprod : Γ.augAlgHom k U f * (Γ.augAlgHom k U f - 1) = 0 := by
    rw [mul_sub, mul_one, hIdem.eq, sub_self]
  have hother : ∀ V : Γ.Polygon, V ≠ U → Γ.coordLinear k (.idem V) f = 0 := fun V hVU ↦ by
    rw [← augAlgHom_apply, ← hUf, map_mul, Γ.augAlgHom_vertexIdem_of_ne k hVU, zero_mul]
  rcases mul_eq_zero.mp hprod with h0 | h1
  · left
    refine eq_zero_of_isIdempotentElem_of_forall_idem_coord_zero k Γ hf fun V ↦ ?_
    by_cases hVU : V = U
    · subst hVU; exact h0
    · exact hother V hVU
  · right
    have he1 : Γ.augAlgHom k U f = 1 := sub_eq_zero.mp h1
    have hdiff_idem : IsIdempotentElem (Γ.vertexIdem k U - f) :=
      hf.sub (Γ.vertexIdem_mul_self k U) hfU hUf
    have hdiff_zero : Γ.vertexIdem k U - f = 0 :=
      eq_zero_of_isIdempotentElem_of_forall_idem_coord_zero k Γ hdiff_idem fun V ↦ by
        rw [← augAlgHom_apply, map_sub]
        by_cases hVU : V = U
        · subst hVU; rw [Γ.augAlgHom_vertexIdem_self k V, he1, sub_self]
        · rw [Γ.augAlgHom_vertexIdem_of_ne k hVU, augAlgHom_apply, hother V hVU, sub_self]
    exact (sub_eq_zero.mp hdiff_zero).symm

end Domain
end AugmentationsAndPrimitiveIdempotents

section BlockConnectedness

section BlockIdempotentOne

variable (K : Type*) [Field K] {H : Type*} [Finite H] (Γ : BrauerConfiguration H)

/-- In $\Lambda_\Gamma(K)$ over a field $K$, the identity $1$ is a block idempotent if and only if
the set of central idempotents of $\Lambda_\Gamma(K)$ is $\{0, 1\}$. -/
theorem isBlockIdempotent_one_iff_centralIdempotents_eq_pair :
    Ring.IsBlockIdempotent (1 : Γ.BrauerAlgebra K) ↔
      centralIdempotents (Γ.BrauerAlgebra K) = {0, 1} := by
  refine ⟨fun h1 ↦ Set.eq_of_subset_of_subset (fun e he ↦ ?_) ?_, fun hpair ↦ ?_⟩
  · rw [Set.mem_insert_iff, Set.mem_singleton_iff]
    simpa only [mul_one] using h1.mul_eq_zero_or_eq he
  · rintro e (rfl | rfl)
    · exact zero_mem_centralIdempotents
    · exact one_mem_centralIdempotents
  · refine ⟨one_mem_centralIdempotents, one_ne_zero, fun c₁ c₂ hc₁ _ _ hsum ↦ ?_⟩
    rw [hpair, Set.mem_insert_iff, Set.mem_singleton_iff] at hc₁
    exact hc₁.imp id fun hc1 ↦ add_left_cancel ((hc1 ▸ hsum).trans (add_zero 1).symm)

end BlockIdempotentOne

section Field

variable (K : Type*) [Field K] {H : Type*} [Finite H] (Γ : BrauerConfiguration H)
  [Γ.IsNondegenerate]

private lemma mul_vertexIdem_eq_zero_or_eq_of_mem_centralIdempotents {e : Γ.BrauerAlgebra K}
    (he : e ∈ centralIdempotents (Γ.BrauerAlgebra K)) (U : Γ.Polygon) :
    e * Γ.vertexIdem K U = 0 ∨ e * Γ.vertexIdem K U = Γ.vertexIdem K U := by
  have he_idem := isIdempotentElem_of_mem_centralIdempotents he
  have h1e := one_sub_mem_centralIdempotents he
  have h1e_idem := isIdempotentElem_of_mem_centralIdempotents h1e
  have heU : IsIdempotentElem (Γ.vertexIdem K U) := Γ.vertexIdem_mul_self K U
  have ha : IsIdempotentElem (e * Γ.vertexIdem K U) :=
    he_idem.mul_of_commute (mul_comm_of_mem_centralIdempotents he _) heU
  have hb : IsIdempotentElem ((1 - e) * Γ.vertexIdem K U) :=
    h1e_idem.mul_of_commute (mul_comm_of_mem_centralIdempotents h1e _) heU
  have hab : (e * Γ.vertexIdem K U) * ((1 - e) * Γ.vertexIdem K U) = 0 := by
    calc (e * Γ.vertexIdem K U) * ((1 - e) * Γ.vertexIdem K U)
        = e * (Γ.vertexIdem K U * (1 - e)) * Γ.vertexIdem K U := by simp only [mul_assoc]
      _ = (e * (1 - e)) * Γ.vertexIdem K U * Γ.vertexIdem K U := by
          rw [← mul_comm_of_mem_centralIdempotents h1e]; simp only [mul_assoc]
      _ = 0 := by rw [he_idem.mul_one_sub_self, zero_mul, zero_mul]
  have hba : ((1 - e) * Γ.vertexIdem K U) * (e * Γ.vertexIdem K U) = 0 := by
    calc ((1 - e) * Γ.vertexIdem K U) * (e * Γ.vertexIdem K U)
        = (1 - e) * (Γ.vertexIdem K U * e) * Γ.vertexIdem K U := by simp only [mul_assoc]
      _ = ((1 - e) * e) * Γ.vertexIdem K U * Γ.vertexIdem K U := by
          rw [← mul_comm_of_mem_centralIdempotents he]; simp only [mul_assoc]
      _ = 0 := by rw [he_idem.one_sub_mul_self, zero_mul, zero_mul]
  have hsum : e * Γ.vertexIdem K U + (1 - e) * Γ.vertexIdem K U = Γ.vertexIdem K U := by
    rw [← add_mul, add_sub_cancel, one_mul]
  refine ((Γ.isPrimitiveIdempotent_vertexIdem K U).eq_zero_or_eq_zero_of_add ha hb hab hba
    hsum).imp id fun h2 ↦ ?_
  rw [sub_mul, one_mul, sub_eq_zero] at h2; exact h2.symm

private lemma mul_vertexIdem_eq_zero_iff_σ_of_not_isTruncated {e : Γ.BrauerAlgebra K}
    (he : e ∈ centralIdempotents (Γ.BrauerAlgebra K)) {h : H} (ht : ¬ Γ.IsTruncated (Γ.s h)) :
    e * Γ.vertexIdem K (Γ.polygonOf h) = 0 ↔ e * Γ.vertexIdem K (Γ.polygonOf (Γ.σ h)) = 0 := by
  have hl := (Γ.two_le_specialCycleLength_iff_not_isTruncated h).mpr ht
  let b : Γ.BasisIndex := .properOrbit h 1 Nat.zero_lt_one hl
  have hb_eq : b.toAlgebra K = Γ.arrowElem K h ht :=
    (BasisIndex.toAlgebra_properOrbit K h 1 Nat.zero_lt_one hl (ht := ht)).trans
      (Γ.orbitElem_one K h ht)
  have hb_ne : b.toAlgebra K ≠ 0 := hb_eq ▸ Γ.arrowElem_ne_zero K h ht
  have hleft : Γ.vertexIdem K (Γ.polygonOf (Γ.σ h)) * b.toAlgebra K = b.toAlgebra K := by
    classical
    rw [Γ.vertexIdem_mul_toAlgebra K, ite_eq_left]
    change Γ.polygonOf (Γ.σ h) = Γ.polygonOf ((Γ.σ ^ 1) h); rw [pow_one]
  have hright : b.toAlgebra K * Γ.vertexIdem K (Γ.polygonOf h) = b.toAlgebra K := by
    classical
    rw [Γ.toAlgebra_mul_vertexIdem K, ite_eq_left]; rfl
  have hmid : (e * Γ.vertexIdem K (Γ.polygonOf (Γ.σ h))) * b.toAlgebra K =
      b.toAlgebra K * (e * Γ.vertexIdem K (Γ.polygonOf h)) := by
    calc (e * Γ.vertexIdem K (Γ.polygonOf (Γ.σ h))) * b.toAlgebra K
        = e * (Γ.vertexIdem K (Γ.polygonOf (Γ.σ h)) * b.toAlgebra K) := mul_assoc _ _ _
      _ = e * b.toAlgebra K := by rw [hleft]
      _ = b.toAlgebra K * e := mul_comm_of_mem_centralIdempotents he _
      _ = (b.toAlgebra K * Γ.vertexIdem K (Γ.polygonOf h)) * e := by rw [hright]
      _ = b.toAlgebra K * (Γ.vertexIdem K (Γ.polygonOf h) * e) := mul_assoc _ _ _
      _ = b.toAlgebra K * (e * Γ.vertexIdem K (Γ.polygonOf h)) := by
          rw [mul_comm_of_mem_centralIdempotents he]
  refine ⟨fun h0 ↦ ?_, fun h0' ↦ ?_⟩
  · rcases mul_vertexIdem_eq_zero_or_eq_of_mem_centralIdempotents K Γ he
      (Γ.polygonOf (Γ.σ h)) with h0' | hself'
    · exact h0'
    · rw [h0, mul_zero, hself', hleft] at hmid; exact absurd hmid hb_ne
  · rcases mul_vertexIdem_eq_zero_or_eq_of_mem_centralIdempotents K Γ he
      (Γ.polygonOf h) with h0 | hself
    · exact h0
    · rw [h0', zero_mul, hself, hright] at hmid; exact absurd hmid.symm hb_ne

private lemma mul_vertexIdem_eq_zero_iff_of_angleStep {e : Γ.BrauerAlgebra K}
    (he : e ∈ centralIdempotents (Γ.BrauerAlgebra K)) {h₁ h₂ : H} (hst : Γ.AngleStep h₁ h₂) :
    e * Γ.vertexIdem K (Γ.polygonOf h₁) = 0 ↔ e * Γ.vertexIdem K (Γ.polygonOf h₂) = 0 := by
  rcases hst with hs | hp
  · by_cases ht : Γ.IsTruncated (Γ.s h₁)
    · obtain rfl := (Γ.s_eq_iff_eq_of_isTruncated ht).mp hs; rfl
    · cases nonempty_fintype H
      obtain ⟨z, rfl⟩ := Γ.s_eq_iff.mp hs
      let v := Γ.valency (Γ.s h₁)
      have hv_pos : 0 < v := Γ.valency_pos (Γ.s h₁)
      have hper : (Γ.σ ^ (v : ℤ)) h₁ = h₁ := by rw [zpow_natCast, Γ.σ_pow_valency_apply]
      let r : ℤ := z % (v : ℤ)
      have hr_nn : 0 ≤ r := Int.emod_nonneg z (by omega)
      have hz_eq : (Γ.σ ^ z) h₁ = (Γ.σ ^ r.toNat) h₁ := by
        symm; change (Γ.σ ^ (r.toNat : ℤ)) h₁ = (Γ.σ ^ z) h₁
        rw [Int.toNat_of_nonneg hr_nn]
        conv_rhs => rw [← Int.emod_add_mul_ediv z (v : ℤ), zpow_add, Equiv.Perm.mul_apply,
          zpow_mul, Equiv.Perm.zpow_apply_eq_self_of_apply_eq_self hper]
      rw [hz_eq]
      generalize r.toNat = n
      induction n with
      | zero => simp
      | succ d ih =>
        rw [pow_succ', Equiv.Perm.mul_apply]
        exact ih.trans (mul_vertexIdem_eq_zero_iff_σ_of_not_isTruncated K Γ he
          (Γ.not_isTruncated_σ_pow ht d))
  · rw [hp]

private lemma centralIdempotents_eq_pair_of_isConnected (hconn : Γ.IsConnected) :
    centralIdempotents (Γ.BrauerAlgebra K) = {0, 1} := by
  classical
  cases nonempty_fintype H
  obtain ⟨h₀⟩ := Γ.nonempty
  refine Set.eq_of_subset_of_subset (fun e he ↦ ?_) fun e he ↦ ?_
  · have hchain : ∀ {x y : H}, Relation.ReflTransGen Γ.AngleStep x y →
        (e * Γ.vertexIdem K (Γ.polygonOf x) = 0 ↔ e * Γ.vertexIdem K (Γ.polygonOf y) = 0) := by
      intro x y hxy
      induction hxy with
      | refl => exact Iff.rfl
      | tail _ hst ih => exact ih.trans (mul_vertexIdem_eq_zero_iff_of_angleStep K Γ he hst)
    rw [Set.mem_insert_iff, Set.mem_singleton_iff]
    rcases mul_vertexIdem_eq_zero_or_eq_of_mem_centralIdempotents K Γ he (Γ.polygonOf h₀) with
      h0 | hself
    · left
      calc e = e * 1 := (mul_one e).symm
        _ = ∑ U : Γ.Polygon, e * Γ.vertexIdem K U := by rw [← Γ.sum_vertexIdem K, Finset.mul_sum]
        _ = 0 := Finset.sum_eq_zero fun U _ ↦ by
            obtain ⟨h, rfl⟩ := Γ.exists_polygonOf_eq U
            exact (hchain (hconn.angleStep_reflTransGen h₀ h)).mp h0
    · right
      have hne₀ : e * Γ.vertexIdem K (Γ.polygonOf h₀) ≠ 0 :=
        hself.symm ▸ Γ.vertexIdem_ne_zero K (Γ.polygonOf h₀)
      calc e = e * 1 := (mul_one e).symm
        _ = ∑ U : Γ.Polygon, e * Γ.vertexIdem K U := by rw [← Γ.sum_vertexIdem K, Finset.mul_sum]
        _ = ∑ U : Γ.Polygon, Γ.vertexIdem K U := Finset.sum_congr rfl fun U _ ↦ by
            obtain ⟨h, rfl⟩ := Γ.exists_polygonOf_eq U
            exact (mul_vertexIdem_eq_zero_or_eq_of_mem_centralIdempotents K Γ he
              (Γ.polygonOf h)).resolve_left
              (fun hc ↦ hne₀ ((hchain (hconn.angleStep_reflTransGen h₀ h)).mpr hc))
        _ = 1 := Γ.sum_vertexIdem K
  · rcases he with rfl | rfl
    · exact zero_mem_centralIdempotents
    · exact one_mem_centralIdempotents

private lemma isConnected_of_centralIdempotents_eq_pair
    (hpair : centralIdempotents (Γ.BrauerAlgebra K) = {0, 1}) : Γ.IsConnected := by
  classical
  cases nonempty_fintype H
  obtain ⟨h₀⟩ := Γ.nonempty
  have hsymm : ∀ {x y : H}, Relation.ReflTransGen Γ.AngleStep x y →
      Relation.ReflTransGen Γ.AngleStep y x := fun hxy ↦ by
    induction hxy with
    | refl => exact .refl
    | tail _ hst ih => exact Relation.ReflTransGen.head hst.symm ih
  suffices hall : ∀ h₁ : H, Relation.ReflTransGen Γ.AngleStep h₀ h₁ from
    ⟨fun ha hb ↦ (hsymm (hall ha)).trans (hall hb)⟩
  intro h₁
  by_contra hnot
  let Reach (U : Γ.Polygon) : Prop :=
    ∃ h : H, Γ.polygonOf h = U ∧ Relation.ReflTransGen Γ.AngleStep h₀ h
  have hreach_of_pol : ∀ {h' : H}, Reach (Γ.polygonOf h') →
      Relation.ReflTransGen Γ.AngleStep h₀ h' := fun ⟨h, hp, hr⟩ ↦ hr.tail (Or.inr hp)
  have hreach_σ : ∀ h : H, Reach (Γ.polygonOf h) ↔ Reach (Γ.polygonOf (Γ.σ h)) := fun h ↦
    ⟨fun hr ↦ ⟨Γ.σ h, rfl, (hreach_of_pol hr).tail (Or.inl (Γ.s_σ h).symm)⟩,
      fun hr ↦ ⟨h, rfl, (hreach_of_pol hr).tail (Or.inl (Γ.s_σ h))⟩⟩
  let S : Finset Γ.Polygon := Finset.univ.filter Reach
  let e : Γ.BrauerAlgebra K := ∑ U ∈ S, Γ.vertexIdem K U
  have hcoi := Γ.completeOrthogonalIdempotents_vertexIdem K
  have he_idem : IsIdempotentElem e := hcoi.toOrthogonalIdempotents.isIdempotentElem_sum
  have hreach_pow : ∀ (h : H) (m : ℕ),
      Reach (Γ.polygonOf h) ↔ Reach (Γ.polygonOf ((Γ.σ ^ m) h)) := fun h m ↦ by
    induction m with
    | zero => simp
    | succ d ih => rw [pow_succ', Equiv.Perm.mul_apply]; exact ih.trans (hreach_σ ((Γ.σ ^ d) h))
  have hS_end : ∀ b : Γ.BasisIndex, b.sourcePolygon ∈ S ↔ b.targetPolygon ∈ S := fun b ↦ by
    cases b with
    | idem _ => rfl
    | specialCycle _ => rfl
    | properOrbit h m _ _ =>
      simpa only [S, Finset.mem_filter, Finset.mem_univ, true_and,
        BasisIndex.sourcePolygon_properOrbit, BasisIndex.targetPolygon_properOrbit] using
        hreach_pow h m
  have he_comm : ∀ b : Γ.BasisIndex, b.toAlgebra K * e = e * b.toAlgebra K := fun b ↦ by
    dsimp only [e]
    rw [Finset.mul_sum, Finset.sum_mul]
    have hlhs : ∑ U ∈ S, b.toAlgebra K * Γ.vertexIdem K U =
        if b.sourcePolygon ∈ S then b.toAlgebra K else 0 := by
      by_cases hs : b.sourcePolygon ∈ S
      · rw [ite_eq_left hs, Finset.sum_eq_single b.sourcePolygon]
        · rw [Γ.toAlgebra_mul_vertexIdem K, ite_eq_left rfl]
        · intro U _ hne; rw [Γ.toAlgebra_mul_vertexIdem K, ite_eq_right hne]
        · intro habs; exact absurd hs habs
      · rw [ite_eq_right hs]
        refine Finset.sum_eq_zero fun U hU ↦ ?_
        rw [Γ.toAlgebra_mul_vertexIdem K]
        exact ite_eq_right fun heq : U = b.sourcePolygon ↦ hs (heq ▸ hU)
    have hrhs : ∑ U ∈ S, Γ.vertexIdem K U * b.toAlgebra K =
        if b.targetPolygon ∈ S then b.toAlgebra K else 0 := by
      by_cases ht : b.targetPolygon ∈ S
      · rw [ite_eq_left ht, Finset.sum_eq_single b.targetPolygon]
        · rw [Γ.vertexIdem_mul_toAlgebra K, ite_eq_left rfl]
        · intro U _ hne; rw [Γ.vertexIdem_mul_toAlgebra K, ite_eq_right hne]
        · intro habs; exact absurd ht habs
      · rw [ite_eq_right ht]
        refine Finset.sum_eq_zero fun U hU ↦ ?_
        rw [Γ.vertexIdem_mul_toAlgebra K]
        exact ite_eq_right fun heq : U = b.targetPolygon ↦ ht (heq ▸ hU)
    rw [hlhs, hrhs]
    by_cases hs : b.sourcePolygon ∈ S
    · rw [ite_eq_left hs, ite_eq_left ((hS_end b).mp hs)]
    · rw [ite_eq_right hs, ite_eq_right fun ht ↦ hs ((hS_end b).mpr ht)]
  have he_cent : e ∈ centralIdempotents (Γ.BrauerAlgebra K) := by
    refine mem_centralIdempotents.mpr ⟨he_idem, Subring.mem_center_iff.mpr fun x ↦ ?_⟩
    conv_lhs => rw [← Γ.sum_coordLinear_smul_toAlgebra K x]
    conv_rhs => rw [← Γ.sum_coordLinear_smul_toAlgebra K x]
    rw [Finset.sum_mul, Finset.mul_sum]
    exact Finset.sum_congr rfl fun b _ ↦ by rw [smul_mul_assoc, mul_smul_comm, he_comm b]
  rw [hpair, Set.mem_insert_iff, Set.mem_singleton_iff] at he_cent
  rcases he_cent with he0 | he1
  · have hmem₀ : Γ.polygonOf h₀ ∈ S :=
      Finset.mem_filter.mpr ⟨Finset.mem_univ _, h₀, rfl, .refl⟩
    have hmul₀ : e * Γ.vertexIdem K (Γ.polygonOf h₀) = Γ.vertexIdem K (Γ.polygonOf h₀) := by
      dsimp only [e]
      rw [Finset.sum_mul, Finset.sum_eq_single (Γ.polygonOf h₀)]
      · exact Γ.vertexIdem_mul_self K _
      · intro U _ hne; exact Γ.vertexIdem_mul_of_ne K hne
      · intro habs; exact absurd hmem₀ habs
    rw [he0, zero_mul] at hmul₀
    exact Γ.vertexIdem_ne_zero K (Γ.polygonOf h₀) hmul₀.symm
  · have hnot₁ : Γ.polygonOf h₁ ∉ S :=
      fun hm ↦ hnot (hreach_of_pol (Finset.mem_filter.mp hm).2)
    have hmul₁ : e * Γ.vertexIdem K (Γ.polygonOf h₁) = 0 := by
      dsimp only [e]
      rw [Finset.sum_mul]
      exact Finset.sum_eq_zero fun U hU ↦
        Γ.vertexIdem_mul_of_ne K (fun heq ↦ hnot₁ (heq ▸ hU))
    rw [he1, one_mul] at hmul₁
    exact Γ.vertexIdem_ne_zero K (Γ.polygonOf h₁) hmul₁

/-- Combinatorial connectedness of $\Gamma$ is equivalent to triviality of the central idempotents
of $\Lambda_\Gamma(K)$ over any field $K$. -/
theorem isConnected_iff_centralIdempotents_eq_pair :
    Γ.IsConnected ↔ centralIdempotents (Γ.BrauerAlgebra K) = {0, 1} :=
  ⟨centralIdempotents_eq_pair_of_isConnected K Γ, isConnected_of_centralIdempotents_eq_pair K Γ⟩

/-- Combinatorial connectedness of $\Gamma$ is equivalent to $1 \in \Lambda_\Gamma(K)$ being a
block idempotent over any field $K$. -/
theorem isConnected_iff_isBlockIdempotent_one :
    Γ.IsConnected ↔ Ring.IsBlockIdempotent (1 : Γ.BrauerAlgebra K) :=
  (Γ.isConnected_iff_centralIdempotents_eq_pair K).trans
    (Γ.isBlockIdempotent_one_iff_centralIdempotents_eq_pair K).symm

/-- **Three-way block connectedness characterization for Brauer configuration algebras**: over any
field $K$ and finite angle type $H$, for any nondegenerate Brauer configuration $\Gamma$,
combinatorial connectedness `Γ.IsConnected`, block-idempotency of `1 : Γ.BrauerAlgebra K`, and
`TauCeti.centralIdempotents (Γ.BrauerAlgebra K) = {0, 1}` are equivalent. -/
theorem isConnected_tfae :
    List.TFAE
      [Γ.IsConnected,
       Ring.IsBlockIdempotent (1 : Γ.BrauerAlgebra K),
       centralIdempotents (Γ.BrauerAlgebra K) = {0, 1}] := by
  tfae_have 1 ↔ 3 := Γ.isConnected_iff_centralIdempotents_eq_pair K
  tfae_have 2 ↔ 3 := Γ.isBlockIdempotent_one_iff_centralIdempotents_eq_pair K
  tfae_finish

end Field

section ConcreteWitnesses

/-- Concrete witness on `loopBrauerGraph` over `ℚ`: the set of central idempotents of the
$4$-dimensional loop Brauer graph algebra is `{0, 1}`. -/
theorem centralIdempotents_loopBrauerGraph_rat :
    centralIdempotents (loopBrauerGraph.BrauerAlgebra ℚ) = {0, 1} :=
  (loopBrauerGraph.isConnected_iff_centralIdempotents_eq_pair ℚ).mp inferInstance

/-- Concrete witness on `loopBrauerGraph` over `ℚ`: the identity element $1$ is a block idempotent
of `loopBrauerGraph.BrauerAlgebra ℚ`. -/
theorem isBlockIdempotent_one_loopBrauerGraph_rat :
    Ring.IsBlockIdempotent (1 : loopBrauerGraph.BrauerAlgebra ℚ) :=
  (loopBrauerGraph.isConnected_iff_isBlockIdempotent_one ℚ).mp inferInstance

/-- Concrete negative witness on `disconnectedTwoLoopsBrauerConfig` over `ℚ`: the identity element
$1$ is not a block idempotent of `disconnectedTwoLoopsBrauerConfig.BrauerAlgebra ℚ`. -/
theorem not_isBlockIdempotent_one_disconnectedTwoLoopsBrauerConfig_rat :
    ¬ Ring.IsBlockIdempotent (1 : disconnectedTwoLoopsBrauerConfig.BrauerAlgebra ℚ) :=
  fun h ↦ not_isConnected_disconnectedTwoLoopsBrauerConfig
    ((disconnectedTwoLoopsBrauerConfig.isConnected_iff_isBlockIdempotent_one ℚ).mpr h)

end ConcreteWitnesses

end BlockConnectedness

end BrauerConfiguration
