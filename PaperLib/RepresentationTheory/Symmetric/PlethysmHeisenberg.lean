module

public import PaperLib.RepresentationTheory.HallAlgebra.FockHeisenberg
public import TauCeti.RepresentationTheory.Symmetric.Stable.HallInner
public import TauCeti.RingTheory.MvPolynomial.Symmetric.Stable.MultiplicativeBasis
public import Mathlib.Algebra.Lie.OfAssociative

/-!
# Power-Sum Plethysm, Deformed Heisenberg Operators, and Cyclic Exterior Traces

This module complements `TauCeti.RingTheory.MvPolynomial.Symmetric.Stable.{PowerSum,Skew.Basic}`
and `TauCeti.RepresentationTheory.Symmetric.Stable.HallInner` with:

- weighted-degree characterizations of `TauCeti.SymmetricFunction.psumAlgHom` and
  `TauCeti.SymmetricFunction.psumAlgEquiv`;
- $(q_1, q_2)$-deformed Heisenberg operators `deformedPsumAdjOp`, the origin-pushforward
  intertwiner `originPushforwardAlgHom`, and the deformed Hall inner product `deformedHallInner`,
  together with their commutation relations, intertwining identity, orthogonality, and adjointness;
- additive plethystic shifts `plethysticShiftAlgHom` and the divided-power exponential vertex
  identity `plethysticShiftAlgHom_eq_plethysticExpPoly`;
- the rational vertex kernel $\zeta(x)$ and the $d$-dimensional cyclic-shift exterior-power trace
  theorem `cycleShiftExteriorTrace_eq_prod`.

## Main declarations

- `TauCeti.SymmetricFunction.psumAlgHom_of_isWeightedHomogeneous`,
  `TauCeti.SymmetricFunction.psumAlgEquiv_symm_of_stablePsumPart`,
  `TauCeti.SymmetricFunction.weightedTotalDegree_psumAlgEquiv_symm_le_iff`: weighted-degree
  properties of `TauCeti.SymmetricFunction.psumAlgEquiv`.
- `TauCeti.SymmetricFunction.deformedPsumAdjOp`,
  `TauCeti.SymmetricFunction.originPushforwardAlgHom`,
  `TauCeti.SymmetricFunction.deformedHallInner`: $(q_1, q_2)$-deformed Heisenberg operators,
  origin pushforward, deformed Hall inner product, commutation relations, and Hall adjointness.
- `TauCeti.SymmetricFunction.plethysticShiftAlgHom`, `TauCeti.SymmetricFunction.psumShiftDerivSeq`,
  `TauCeti.SymmetricFunction.plethysticExpCoeff`, `TauCeti.SymmetricFunction.plethysticExpPoly`,
  `TauCeti.SymmetricFunction.plethysticShiftAlgHom_eq_plethysticExpPoly`: additive plethystic
  shifts and the plethystic exponential vertex identity.
- `TauCeti.SymmetricFunction.zetaKernel`, `TauCeti.SymmetricFunction.zetaKernel_inv_mul`,
  `TauCeti.SymmetricFunction.zetaLogCoeff`, `TauCeti.SymmetricFunction.cycleShiftPerm`,
  `TauCeti.SymmetricFunction.cycleShiftSign`, `TauCeti.SymmetricFunction.cycleShiftExteriorTrace`,
  `TauCeti.SymmetricFunction.cycleShiftExteriorTrace_eq_prod`: rational kernel $\zeta(x)$ and
  $d$-dimensional cyclic-shift exterior-power trace theorem.
-/

@[expose] public section

open DirectSum Finset MvPolynomial

attribute [local instance 100] LieRing.ofAssociativeRing

namespace TauCeti.SymmetricFunction

/-! ### Weighted-degree properties of the power-sum presentation -/

section PsumGrading

/-- A weighted-homogeneous polynomial of weight $n$ (for `X r ↦ r + 1`) maps into degree $n$. -/
theorem psumAlgHom_of_isWeightedHomogeneous (R : Type*) [CommSemiring R] {p : MvPolynomial ℕ R}
    {n : ℕ} (hp : p.IsWeightedHomogeneous (· + 1) n) :
    psumAlgHom R p = DirectSum.of _ n (psumAlgHom R p n) := by
  conv_lhs => rw [← MvPolynomial.weightedHomogeneousComponent_eq_self hp]
  exact psumAlgHom_weightedHomogeneousComponent R n p

variable (R : Type*) [CommRing R] [Algebra ℚ R]

/-- `(psumAlgEquiv R).symm` sends the power-sum product $p_\mu$ to the multiplicity monomial. -/
@[simp, grind =] theorem psumAlgEquiv_symm_of_stablePsumPart {n : ℕ} (μ : n.Partition) :
    (psumAlgEquiv R).symm (DirectSum.of _ n (stablePsumPart R μ)) =
      MvPolynomial.monomial (sigmaPartitionEquivFinsupp ⟨n, μ⟩) 1 := by
  rw [AlgEquiv.symm_apply_eq, psumAlgEquiv_apply, psumAlgHom_monomial_sigmaPartitionEquivFinsupp]

/-- An element $f \in \Lambda_R$ vanishes above degree $N$ iff `(psumAlgEquiv R).symm f` has
weighted total degree at most $N$ for the weight `X r ↦ r + 1`. -/
theorem weightedTotalDegree_psumAlgEquiv_symm_le_iff (f : SymmetricFunction R) (N : ℕ) :
    ((psumAlgEquiv R).symm f).weightedTotalDegree (· + 1) ≤ N ↔ ∀ n, N < n → f n = 0 := by
  classical
  refine ⟨fun hdeg n hn ↦ ?_, fun hvan ↦ ?_⟩
  · have h0 :
        MvPolynomial.weightedHomogeneousComponent (· + 1) n ((psumAlgEquiv R).symm f) = 0 :=
      MvPolynomial.ext _ _ fun s ↦ by
        rw [MvPolynomial.coeff_weightedHomogeneousComponent]
        split_ifs with hs
        · by_contra hne
          have := MvPolynomial.le_weightedTotalDegree (· + 1)
            (MvPolynomial.mem_support_iff.mpr hne)
          omega
        · rfl
    have hof := psumAlgHom_weightedHomogeneousComponent R n ((psumAlgEquiv R).symm f)
    rw [h0, map_zero, psumAlgHom_psumAlgEquiv_symm] at hof
    simpa [DirectSum.of_eq_same] using congrArg (fun x : SymmetricFunction R ↦ x n) hof.symm
  · rw [MvPolynomial.weightedTotalDegree, Finset.sup_le_iff]
    intro s hs; by_contra hgt; push Not at hgt
    have hcomp := psumAlgHom_weightedHomogeneousComponent R
      (Finsupp.weight (· + 1) s) ((psumAlgEquiv R).symm f)
    rw [psumAlgHom_psumAlgEquiv_symm, hvan _ hgt, map_zero] at hcomp
    have hcs := congrArg (fun q : MvPolynomial ℕ R ↦ q.coeff s)
      (psumAlgHom_injective R (hcomp.trans (map_zero _).symm))
    rw [MvPolynomial.coeff_weightedHomogeneousComponent, ite_eq_left rfl] at hcs
    exact (MvPolynomial.mem_support_iff.mp hs) hcs

end PsumGrading

/-! ### $(q_1, q_2)$-deformed Heisenberg operators and Hall inner product -/

section HeisenbergOperators

section CommRing

variable {R : Type*} [CommRing R]

/-- Skewing `1` by a positive power sum vanishes: $p_n^\perp(1) = 0$. -/
@[simp] theorem skew_of_stablePsum_apply_one {n : ℕ} (hn : n ≠ 0) :
    skew R (DirectSum.of _ n (stablePsum R hn)) 1 = 0 := by
  simpa using skew_of_stablePsum_apply_mul (R := R) hn 1 1

/-- Skewing a positive power sum by another: $p_m^\perp(p_n) = \delta_{m,n} m \cdot 1$. -/
theorem skew_of_stablePsum_apply_of_stablePsum {m n : ℕ} (hm : m ≠ 0) (hn : n ≠ 0) :
    skew R (DirectSum.of _ m (stablePsum R hm)) (DirectSum.of _ n (stablePsum R hn)) =
      if m = n then (m : R) • 1 else 0 := by
  rw [skew_apply_of_isPrimitiveElem _ (isPrimitiveElem_of_stablePsum R hn),
    (isPrimitiveElem_of_stablePsum R hm).counit_eq_zero, zero_smul, zero_add,
    hallInner_of_stablePsum_of_stablePsum hm hn]
  split_ifs with h <;> simp [h]

/-- The $(q_1, q_2)$-deformed affine-plane adjoint derivation
$p_{k,q_1,q_2}^\dagger = (1 - q_1^k)(1 - q_2^k) p_k^\perp$ on $\Lambda_R$. -/
noncomputable def deformedPsumAdjOp (q₁ q₂ : R) (k : ℕ+) :
    Module.End R (SymmetricFunction R) :=
  ((1 - q₁ ^ (k : ℕ)) * (1 - q₂ ^ (k : ℕ))) •
    skew R (DirectSum.of _ (k : ℕ) (stablePsum R k.ne_zero))

/-- Definitional expansion of `TauCeti.SymmetricFunction.deformedPsumAdjOp`. -/
theorem deformedPsumAdjOp_def (q₁ q₂ : R) (k : ℕ+) :
    deformedPsumAdjOp q₁ q₂ k =
      ((1 - q₁ ^ (k : ℕ)) * (1 - q₂ ^ (k : ℕ))) •
        skew R (DirectSum.of _ (k : ℕ) (stablePsum R k.ne_zero)) := rfl

@[simp, grind =] theorem deformedPsumAdjOp_apply (q₁ q₂ : R) (k : ℕ+) (f : SymmetricFunction R) :
    deformedPsumAdjOp q₁ q₂ k f =
      ((1 - q₁ ^ (k : ℕ)) * (1 - q₂ ^ (k : ℕ))) •
        skew R (DirectSum.of _ (k : ℕ) (stablePsum R k.ne_zero)) f := rfl

/-- `deformedPsumAdjOp q₁ q₂ k` satisfies the Leibniz rule on $\Lambda_R$. -/
theorem deformedPsumAdjOp_mul (q₁ q₂ : R) (k : ℕ+) (f g : SymmetricFunction R) :
    deformedPsumAdjOp q₁ q₂ k (f * g) =
      deformedPsumAdjOp q₁ q₂ k f * g + f * deformedPsumAdjOp q₁ q₂ k g := by
  simp only [deformedPsumAdjOp_apply, skew_of_stablePsum_apply_mul, smul_add, smul_mul_assoc,
    mul_smul_comm]

/-- $(q_1, q_2)$-deformed adjoint derivations commute pairwise. -/
theorem lie_deformedPsumAdjOp_deformedPsumAdjOp (q₁ q₂ : R) (k l : ℕ+) :
    ⁅deformedPsumAdjOp q₁ q₂ k, deformedPsumAdjOp q₁ q₂ l⁆ = 0 := by
  have h : skew R (DirectSum.of _ (k : ℕ) (stablePsum R k.ne_zero)) *
      skew R (DirectSum.of _ (l : ℕ) (stablePsum R l.ne_zero)) =
      skew R (DirectSum.of _ (l : ℕ) (stablePsum R l.ne_zero)) *
        skew R (DirectSum.of _ (k : ℕ) (stablePsum R k.ne_zero)) :=
    commute_skew _ _
  rw [deformedPsumAdjOp_def, deformedPsumAdjOp_def, Ring.lie_def, smul_mul_assoc, mul_smul_comm,
    smul_mul_assoc, mul_smul_comm, smul_smul, smul_smul, mul_comm ((1 - q₁ ^ (k : ℕ)) * _), h,
    sub_self]

/-- **$(q_1, q_2)$-deformed Heisenberg commutation relation**:
$[p_{k,q_1,q_2}^\dagger, p_l] = \delta_{k,l} k (1 - q_1^k)(1 - q_2^k) \cdot \mathrm{id}$. -/
theorem lie_deformedPsumAdjOp_mulLeft_of_stablePsum (q₁ q₂ : R) (k l : ℕ+) :
    ⁅deformedPsumAdjOp q₁ q₂ k,
      LinearMap.mulLeft R
        (DirectSum.of _ (l : ℕ) (stablePsum R l.ne_zero) : SymmetricFunction R)⁆ =
      if k = l then ((k : R) * (1 - q₁ ^ (k : ℕ)) * (1 - q₂ ^ (k : ℕ))) • 1 else 0 := by
  rw [deformedPsumAdjOp_def, Ring.lie_def, smul_mul_assoc, mul_smul_comm, ← smul_sub]
  change ((1 - q₁ ^ (k : ℕ)) * (1 - q₂ ^ (k : ℕ))) •
      (skew R (DirectSum.of _ (k : ℕ) (stablePsum R k.ne_zero)) ∘ₗ
          LinearMap.mulLeft R
            (DirectSum.of _ (l : ℕ) (stablePsum R l.ne_zero) : SymmetricFunction R) -
        LinearMap.mulLeft R
            (DirectSum.of _ (l : ℕ) (stablePsum R l.ne_zero) : SymmetricFunction R) ∘ₗ
          skew R (DirectSum.of _ (k : ℕ) (stablePsum R k.ne_zero))) = _
  rw [skew_of_stablePsum_comp_mulLeft_sub_mulLeft_comp_skew k.ne_zero l.ne_zero]
  by_cases hkl : k = l
  · subst hkl
    rw [ite_eq_left rfl, ite_eq_left rfl]
    change ((1 - q₁ ^ (k : ℕ)) * (1 - q₂ ^ (k : ℕ))) • ((k : R) • (1 : Module.End R _)) = _
    rw [smul_smul]; congr 1; ring
  · rw [ite_eq_right fun h ↦ hkl (PNat.coe_injective h), ite_eq_right hkl, zero_smul, smul_zero]

end CommRing

section Rat

variable {R : Type*} [CommRing R] [Algebra ℚ R]

/-- The **origin-pushforward algebra endomorphism** $\Phi_{q_1, q_2} : \Lambda_R \to \Lambda_R$
sending $p_k \mapsto (1 - q_1^k)(1 - q_2^k) p_k$. -/
noncomputable def originPushforwardAlgHom (q₁ q₂ : R) :
    SymmetricFunction R →ₐ[R] SymmetricFunction R :=
  (MvPolynomial.aeval fun r : ℕ ↦
    ((1 - q₁ ^ (r + 1)) * (1 - q₂ ^ (r + 1))) •
      DirectSum.of _ (r + 1) (stablePsum R r.succ_ne_zero)).comp
    (psumAlgEquiv R).symm.toAlgHom

/-- Definitional expansion of `TauCeti.SymmetricFunction.originPushforwardAlgHom`. -/
theorem originPushforwardAlgHom_def (q₁ q₂ : R) :
    originPushforwardAlgHom q₁ q₂ =
      (MvPolynomial.aeval fun r : ℕ ↦
        ((1 - q₁ ^ (r + 1)) * (1 - q₂ ^ (r + 1))) •
          DirectSum.of _ (r + 1) (stablePsum R r.succ_ne_zero)).comp
        (psumAlgEquiv R).symm.toAlgHom := rfl

@[simp, grind =] theorem originPushforwardAlgHom_of_stablePsum (q₁ q₂ : R) {n : ℕ} (hn : n ≠ 0) :
    originPushforwardAlgHom q₁ q₂ (DirectSum.of _ n (stablePsum R hn)) =
      ((1 - q₁ ^ n) * (1 - q₂ ^ n)) • DirectSum.of _ n (stablePsum R hn) := by
  obtain ⟨r, rfl⟩ := Nat.exists_eq_add_one_of_ne_zero hn
  simp [originPushforwardAlgHom_def]

/-- Action of `originPushforwardAlgHom` on power-sum partition products $p_\lambda$. -/
theorem originPushforwardAlgHom_of_stablePsumPart (q₁ q₂ : R) {n : ℕ} (lam : n.Partition) :
    originPushforwardAlgHom q₁ q₂ (DirectSum.of _ n (stablePsumPart R lam)) =
      (lam.parts.map fun i ↦ (1 - q₁ ^ i) * (1 - q₂ ^ i)).prod •
        DirectSum.of _ n (stablePsumPart R lam) := by
  have hmon (s : ℕ →₀ ℕ) :
      psumAlgHom R (MvPolynomial.monomial s 1) =
        s.prod fun r m ↦
          (DirectSum.of _ (r + 1) (stablePsum R r.succ_ne_zero) : SymmetricFunction R) ^ m := by
    rw [MvPolynomial.monomial_eq, map_mul, map_one, map_one, one_mul, map_finsuppProd]
    exact Finsupp.prod_congr fun r _ ↦ by rw [map_pow, psumAlgHom_X]
  rw [← psumAlgHom_monomial_sigmaPartitionEquivFinsupp R ⟨n, lam⟩, originPushforwardAlgHom_def,
    AlgHom.comp_apply, AlgEquiv.coe_toAlgHom, psumAlgEquiv_symm_psumAlgHom,
    MvPolynomial.aeval_monomial, map_one, one_mul, hmon, Algebra.smul_def,
    ← prod_sigmaPartitionEquivFinsupp (fun i ↦ (1 - q₁ ^ i) * (1 - q₂ ^ i)) ⟨n, lam⟩,
    map_finsuppProd, Finsupp.prod, Finsupp.prod, Finsupp.prod, ← Finset.prod_mul_distrib]
  exact Finset.prod_congr rfl fun r _ ↦ by rw [smul_pow, Algebra.smul_def]

/-- `originPushforwardAlgHom` intertwines `skew` by $p_k$ and `deformedPsumAdjOp`. -/
theorem skew_originPushforwardAlgHom (q₁ q₂ : R) (k : ℕ+) (f : SymmetricFunction R) :
    skew R (DirectSum.of _ (k : ℕ) (stablePsum R k.ne_zero)) (originPushforwardAlgHom q₁ q₂ f) =
      originPushforwardAlgHom q₁ q₂ (deformedPsumAdjOp q₁ q₂ k f) := by
  obtain ⟨p, rfl⟩ := (psumAlgEquiv R).surjective f
  induction p using MvPolynomial.induction_on with
  | C a =>
    have h1 : psumAlgEquiv R (MvPolynomial.C a) = a • (1 : SymmetricFunction R) := by
      rw [← MvPolynomial.algebraMap_eq, AlgEquiv.commutes, Algebra.algebraMap_eq_smul_one]
    simp [h1]
  | add _ _ hp hq => simp only [map_add, hp, hq]
  | mul_X p r ih =>
    rw [map_mul, show psumAlgEquiv R (MvPolynomial.X r) =
        DirectSum.of _ (r + 1) (stablePsum R r.succ_ne_zero) from
        (psumAlgEquiv_apply R (MvPolynomial.X r)).trans (psumAlgHom_X R r), map_mul,
      originPushforwardAlgHom_of_stablePsum, skew_of_stablePsum_apply_mul,
      deformedPsumAdjOp_mul, map_add, map_mul, map_mul, ih,
      originPushforwardAlgHom_of_stablePsum]
    simp only [deformedPsumAdjOp_apply, skew_of_stablePsum_apply_of_stablePsum, map_smul]
    split_ifs with hkl
    · congr 1; rw [map_smul, map_one, hkl]
    · simp

/-- Self-adjointness of `originPushforwardAlgHom` with respect to `hallInner R`. -/
theorem hallInner_originPushforwardAlgHom_comm (q₁ q₂ : R) (f g : SymmetricFunction R) :
    hallInner R (originPushforwardAlgHom q₁ q₂ f) g =
      hallInner R f (originPushforwardAlgHom q₁ q₂ g) := by
  have heq :
      (hallInner R).comp (originPushforwardAlgHom q₁ q₂).toLinearMap LinearMap.id =
        (hallInner R).comp LinearMap.id (originPushforwardAlgHom q₁ q₂).toLinearMap := by
    refine (psumPartBasis R).ext fun ⟨n, lam⟩ ↦ (psumPartBasis R).ext fun ⟨m, mu⟩ ↦ ?_
    change hallInner R (originPushforwardAlgHom q₁ q₂ (psumPartBasis R ⟨n, lam⟩))
        (psumPartBasis R ⟨m, mu⟩) =
      hallInner R (psumPartBasis R ⟨n, lam⟩)
        (originPushforwardAlgHom q₁ q₂ (psumPartBasis R ⟨m, mu⟩))
    simp only [psumPartBasis_apply, originPushforwardAlgHom_of_stablePsumPart, map_smul,
      LinearMap.smul_apply, smul_eq_mul]
    by_cases hnm : n = m
    · subst hnm
      simp only [hallInner_of_of, stableHallInner_stablePsumPart]
      split_ifs with hlm
      · subst hlm; rfl
      · simp
    · simp [hallInner_of_of_of_ne hnm]
  exact congrArg (fun B : LinearMap.BilinForm R (SymmetricFunction R) ↦ B f g) heq

/-- The **$(q_1, q_2)$-deformed Hall inner product** on $\Lambda_R$, defined by
$\langle f, g \rangle_{q_1, q_2} = \langle \Phi_{q_1, q_2}(f), g \rangle$. -/
noncomputable def deformedHallInner (q₁ q₂ : R) :
    LinearMap.BilinForm R (SymmetricFunction R) :=
  (hallInner R).comp (originPushforwardAlgHom q₁ q₂).toLinearMap LinearMap.id

/-- Definitional expansion of `TauCeti.SymmetricFunction.deformedHallInner`. -/
theorem deformedHallInner_def (q₁ q₂ : R) :
    deformedHallInner q₁ q₂ =
      (hallInner R).comp (originPushforwardAlgHom q₁ q₂).toLinearMap LinearMap.id := rfl

@[simp, grind =] theorem deformedHallInner_apply (q₁ q₂ : R) (f g : SymmetricFunction R) :
    deformedHallInner q₁ q₂ f g = hallInner R (originPushforwardAlgHom q₁ q₂ f) g := rfl

/-- `originPushforwardAlgHom` intertwines `deformedHallInner` with `hallInner` on the right. -/
theorem deformedHallInner_eq_hallInner_right (q₁ q₂ : R) (f g : SymmetricFunction R) :
    deformedHallInner q₁ q₂ f g = hallInner R f (originPushforwardAlgHom q₁ q₂ g) :=
  hallInner_originPushforwardAlgHom_comm q₁ q₂ f g

/-- Symmetry of the $(q_1, q_2)$-deformed Hall inner product. -/
theorem deformedHallInner_comm (q₁ q₂ : R) (f g : SymmetricFunction R) :
    deformedHallInner q₁ q₂ f g = deformedHallInner q₁ q₂ g f := by
  rw [deformedHallInner_apply, hallInner_comm, ← deformedHallInner_eq_hallInner_right]

/-- `deformedHallInner q₁ q₂` is a symmetric bilinear form on $\Lambda_R$. -/
theorem isSymm_deformedHallInner (q₁ q₂ : R) :
    (deformedHallInner q₁ q₂).IsSymm :=
  LinearMap.BilinForm.isSymm_def.mpr (deformedHallInner_comm q₁ q₂)

/-- Orthogonality of power-sum products under `deformedHallInner q₁ q₂`:
$\langle p_\lambda, p_\mu \rangle_{q_1, q_2} = \delta_{\lambda, \mu} z_\lambda
\prod_{i \in \lambda} (1 - q_1^i)(1 - q_2^i)$. -/
theorem deformedHallInner_of_stablePsumPart (q₁ q₂ : R) {n : ℕ} (lam mu : n.Partition) :
    deformedHallInner q₁ q₂ (DirectSum.of _ n (stablePsumPart R lam))
        (DirectSum.of _ n (stablePsumPart R mu)) =
      if lam = mu then
        (zPart lam : R) * (lam.parts.map fun i ↦ (1 - q₁ ^ i) * (1 - q₂ ^ i)).prod
      else 0 := by
  rw [deformedHallInner_apply, originPushforwardAlgHom_of_stablePsumPart, map_smul,
    LinearMap.smul_apply, hallInner_of_of, stableHallInner_stablePsumPart, smul_eq_mul]
  split_ifs
  · exact mul_comm _ _
  · exact mul_zero _

/-- **$(q_1, q_2)$-deformed Hall adjointness**: `deformedPsumAdjOp q₁ q₂ k` is adjoint to
multiplication by $p_k$ with respect to `deformedHallInner q₁ q₂`. -/
theorem deformedHallInner_mul_of_stablePsum (q₁ q₂ : R) (k : ℕ+) (f g : SymmetricFunction R) :
    deformedHallInner q₁ q₂ (DirectSum.of _ (k : ℕ) (stablePsum R k.ne_zero) * f) g =
      deformedHallInner q₁ q₂ f (deformedPsumAdjOp q₁ q₂ k g) := by
  rw [deformedHallInner_apply, map_mul, originPushforwardAlgHom_of_stablePsum, smul_mul_assoc,
    map_smul, LinearMap.smul_apply, hallInner_comm, ← hallInner_skew, hallInner_comm,
    ← map_smul, ← deformedPsumAdjOp_apply, ← deformedHallInner_apply]

end Rat

end HeisenbergOperators

/-! ### Plethystic shift substitution and exponential vertex identity -/

section PlethysticExponential

section DerivSeq

variable (R : Type*) [CommRing R]

/-- The $\mathbb{N}$-indexed sequence of scaled adjoint derivations $D_k = c_k p_k^\perp$ for
$k \ge 1$ and $D_0 = 0$. -/
noncomputable def psumShiftDerivSeq (c : ℕ+ → R) (k : ℕ) : Module.End R (SymmetricFunction R) :=
  if hk : k ≠ 0 then
    c ⟨k, Nat.pos_of_ne_zero hk⟩ • skew R (DirectSum.of _ k (stablePsum R hk))
  else 0

/-- Definitional expansion of `TauCeti.SymmetricFunction.psumShiftDerivSeq`. -/
theorem psumShiftDerivSeq_def (c : ℕ+ → R) (k : ℕ) :
    psumShiftDerivSeq R c k =
      if hk : k ≠ 0 then
        c ⟨k, Nat.pos_of_ne_zero hk⟩ • skew R (DirectSum.of _ k (stablePsum R hk))
      else 0 := rfl

@[simp, grind =] theorem psumShiftDerivSeq_zero (c : ℕ+ → R) :
    psumShiftDerivSeq R c 0 = 0 := by simp [psumShiftDerivSeq_def]

@[simp, grind =] theorem psumShiftDerivSeq_pnat (c : ℕ+ → R) (k : ℕ+) :
    psumShiftDerivSeq R c (k : ℕ) =
      c k • skew R (DirectSum.of _ (k : ℕ) (stablePsum R k.ne_zero)) := by
  rw [psumShiftDerivSeq_def, dite_eq_left k.ne_zero]; rfl

private theorem psumShiftDerivSeq_mul (c : ℕ+ → R) (m : ℕ) (f g : SymmetricFunction R) :
    psumShiftDerivSeq R c m (f * g) =
      psumShiftDerivSeq R c m f * g + f * psumShiftDerivSeq R c m g := by
  by_cases hm : m = 0
  · subst hm; simp
  · let km : ℕ+ := ⟨m, Nat.pos_of_ne_zero hm⟩
    rw [show m = (km : ℕ) from rfl, psumShiftDerivSeq_pnat, LinearMap.smul_apply,
      LinearMap.smul_apply, LinearMap.smul_apply, skew_of_stablePsum_apply_mul, smul_add,
      smul_mul_assoc, mul_smul_comm]

end DerivSeq

variable (R : Type*) [CommRing R] [Algebra ℚ R]

/-- The **additive plethystic shift homomorphism** $\Lambda_R \to \Lambda_R[z]$ sending
$p_k \mapsto p_k + c_k z^k$. -/
noncomputable def plethysticShiftAlgHom (c : ℕ+ → R) :
    SymmetricFunction R →ₐ[R] Polynomial (SymmetricFunction R) :=
  (MvPolynomial.aeval fun r : ℕ ↦
    Polynomial.C (DirectSum.of _ (r + 1) (stablePsum R r.succ_ne_zero)) +
      Polynomial.C (algebraMap R (SymmetricFunction R) (c ⟨r + 1, Nat.succ_pos r⟩)) *
        Polynomial.X ^ (r + 1)).comp (psumAlgEquiv R).symm.toAlgHom

/-- Definitional expansion of `TauCeti.SymmetricFunction.plethysticShiftAlgHom`. -/
theorem plethysticShiftAlgHom_def (c : ℕ+ → R) :
    plethysticShiftAlgHom R c =
      (MvPolynomial.aeval fun r : ℕ ↦
        Polynomial.C (DirectSum.of _ (r + 1) (stablePsum R r.succ_ne_zero)) +
          Polynomial.C (algebraMap R (SymmetricFunction R) (c ⟨r + 1, Nat.succ_pos r⟩)) *
            Polynomial.X ^ (r + 1)).comp (psumAlgEquiv R).symm.toAlgHom := rfl

@[simp, grind =] theorem plethysticShiftAlgHom_of_stablePsum (c : ℕ+ → R) (k : ℕ+) :
    plethysticShiftAlgHom R c (DirectSum.of _ (k : ℕ) (stablePsum R k.ne_zero)) =
      Polynomial.C (DirectSum.of _ (k : ℕ) (stablePsum R k.ne_zero)) +
        Polynomial.C (algebraMap R (SymmetricFunction R) (c k)) * Polynomial.X ^ (k : ℕ) := by
  rw [plethysticShiftAlgHom_def, AlgHom.comp_apply, AlgEquiv.coe_toAlgHom,
    psumAlgEquiv_symm_of_stablePsum, MvPolynomial.aeval_X]
  exact congrArg (fun x : ℕ+ ↦
    Polynomial.C (DirectSum.of _ (x : ℕ) (stablePsum R x.ne_zero)) +
      Polynomial.C (algebraMap R (SymmetricFunction R) (c x)) * Polynomial.X ^ (x : ℕ))
    (PNat.eq (show ((⟨(k : ℕ) - 1 + 1, Nat.succ_pos _⟩ : ℕ+) : ℕ) = k from
      Nat.sub_add_cancel k.pos))

/-- Fuel-bounded recursion for the divided-power exponential endomorphism. -/
noncomputable def plethysticExpCoeffAux (c : ℕ+ → R) :
    ℕ → ℕ → Module.End R (SymmetricFunction R)
  | _, 0 => 1
  | 0, _ + 1 => 0
  | fuel + 1, d + 1 =>
    algebraMap ℚ R ((d + 1 : ℕ) : ℚ)⁻¹ •
      ∑ m ∈ Finset.Icc 1 (d + 1),
        psumShiftDerivSeq R c m * plethysticExpCoeffAux c fuel (d + 1 - m)

private theorem plethysticExpCoeffAux_eq_of_le (c : ℕ+ → R) :
    ∀ d f₁ f₂, d ≤ f₁ → d ≤ f₂ →
      plethysticExpCoeffAux R c f₁ d = plethysticExpCoeffAux R c f₂ d
  | 0, f₁, f₂, _, _ => by cases f₁ <;> cases f₂ <;> rfl
  | d + 1, 0, _, h₁, _ => absurd h₁ (Nat.not_succ_le_zero d)
  | d + 1, _ + 1, 0, _, h₂ => absurd h₂ (Nat.not_succ_le_zero d)
  | d + 1, f₁ + 1, f₂ + 1, h₁, h₂ =>
    congrArg (algebraMap ℚ R ((d + 1 : ℕ) : ℚ)⁻¹ • ·)
      (Finset.sum_congr rfl fun m hm ↦ by
        rw [Finset.mem_Icc] at hm
        exact congrArg (psumShiftDerivSeq R c m * ·)
          (plethysticExpCoeffAux_eq_of_le c (d + 1 - m) f₁ f₂ (by omega) (by omega)))

/-- The degree-$d$ divided-power exponential endomorphism $E_d(c) \in \mathrm{End}_R(\Lambda_R)$ of
$\exp\bigl(\sum_{k \ge 1} c_k p_k^\perp z^k / k\bigr)$. -/
noncomputable def plethysticExpCoeff (c : ℕ+ → R) (d : ℕ) :
    Module.End R (SymmetricFunction R) :=
  plethysticExpCoeffAux R c d d

/-- Definitional expansion of `TauCeti.SymmetricFunction.plethysticExpCoeff`. -/
theorem plethysticExpCoeff_def (c : ℕ+ → R) (d : ℕ) :
    plethysticExpCoeff R c d = plethysticExpCoeffAux R c d d := rfl

@[simp, grind =] theorem plethysticExpCoeff_zero (c : ℕ+ → R) :
    plethysticExpCoeff R c 0 = 1 := rfl

/-- Recursive formula for `plethysticExpCoeff` at degree $d + 1$. -/
theorem plethysticExpCoeff_succ (c : ℕ+ → R) (d : ℕ) :
    plethysticExpCoeff R c (d + 1) =
      algebraMap ℚ R ((d + 1 : ℕ) : ℚ)⁻¹ •
        ∑ m ∈ Finset.Icc 1 (d + 1),
          psumShiftDerivSeq R c m * plethysticExpCoeff R c (d + 1 - m) := by
  change plethysticExpCoeffAux R c (d + 1) (d + 1) = _
  rw [plethysticExpCoeffAux]
  exact congrArg (algebraMap ℚ R ((d + 1 : ℕ) : ℚ)⁻¹ • ·)
    (Finset.sum_congr rfl fun m hm ↦ by
      rw [Finset.mem_Icc] at hm
      exact congrArg (psumShiftDerivSeq R c m * ·)
        (plethysticExpCoeffAux_eq_of_le R c (d + 1 - m) d (d + 1 - m) (by omega) le_rfl))

/-- Agreement of `plethysticExpCoeff` with `FockSpaceHeisenberg.fockExp` for any compatible
$\mathbb{Q}$-algebra structure on $\mathrm{End}_R(\Lambda_R)$. -/
theorem plethysticExpCoeff_eq_fockExp [Algebra ℚ (Module.End R (SymmetricFunction R))]
    (hcomp : ∀ q : ℚ,
      algebraMap ℚ (Module.End R (SymmetricFunction R)) q = algebraMap ℚ R q • 1)
    (c : ℕ+ → R) (d : ℕ) :
    plethysticExpCoeff R c d = FockSpaceHeisenberg.fockExp (psumShiftDerivSeq R c) d := by
  induction d using Nat.strong_induction_on with
  | _ d ih =>
    rcases d with _ | d
    · rw [plethysticExpCoeff_zero, FockSpaceHeisenberg.fockExp_zero]
    · rw [plethysticExpCoeff_succ, FockSpaceHeisenberg.fockExp_succ]
      rw [Algebra.smul_def (R := ℚ), hcomp, smul_mul_assoc, one_mul]
      exact congrArg (algebraMap ℚ R ((d + 1 : ℕ) : ℚ)⁻¹ • ·)
        (Finset.sum_congr rfl fun m hm ↦ by
          rw [Finset.mem_Icc] at hm
          exact congrArg (psumShiftDerivSeq R c m * ·) (ih (d + 1 - m) (by omega)))

private theorem coeff_plethysticShiftAlgHom_zero (c : ℕ+ → R) (f : SymmetricFunction R) :
    (plethysticShiftAlgHom R c f).coeff 0 = f := by
  obtain ⟨p, rfl⟩ := (psumAlgEquiv R).surjective f
  induction p using MvPolynomial.induction_on with
  | C a =>
    rw [← MvPolynomial.algebraMap_eq, AlgEquiv.commutes, AlgHom.commutes]
    exact Polynomial.coeff_C_zero
  | add _ _ hp hq => rw [map_add, map_add, Polynomial.coeff_add, hp, hq]
  | mul_X p r ih =>
    let k : ℕ+ := ⟨r + 1, Nat.succ_pos r⟩
    rw [map_mul, map_mul, Polynomial.coeff_zero_eq_eval_zero, Polynomial.eval_mul,
      ← Polynomial.coeff_zero_eq_eval_zero, ih,
      show psumAlgEquiv R (MvPolynomial.X r) =
        DirectSum.of _ (k : ℕ) (stablePsum R k.ne_zero) from
        (psumAlgEquiv_apply R (MvPolynomial.X r)).trans (psumAlgHom_X R r),
      plethysticShiftAlgHom_of_stablePsum, Polynomial.eval_add, Polynomial.eval_C,
      Polynomial.eval_mul, Polynomial.eval_pow, Polynomial.eval_X, zero_pow k.ne_zero,
      mul_zero, add_zero]

private theorem coeff_plethysticShiftAlgHom_ode (c : ℕ+ → R) (f : SymmetricFunction R) (k : ℕ) :
    (k : R) • (plethysticShiftAlgHom R c f).coeff k =
      ∑ m ∈ Finset.Icc 1 k,
        psumShiftDerivSeq R c m ((plethysticShiftAlgHom R c f).coeff (k - m)) := by
  obtain ⟨p, rfl⟩ := (psumAlgEquiv R).surjective f
  induction p using MvPolynomial.induction_on generalizing k with
  | C a =>
    have h1 : psumAlgEquiv R (MvPolynomial.C a) = algebraMap R (SymmetricFunction R) a := by
      rw [← MvPolynomial.algebraMap_eq, AlgEquiv.commutes]
    have hC : algebraMap R (Polynomial (SymmetricFunction R)) a =
        Polynomial.C (algebraMap R (SymmetricFunction R) a) := rfl
    rw [h1, AlgHom.commutes, hC]
    rcases k with _ | k
    · simp
    · rw [Polynomial.coeff_C_succ, smul_zero]; symm
      refine Finset.sum_eq_zero fun m hm ↦ ?_
      rw [Finset.mem_Icc] at hm
      by_cases hmk : m = k + 1
      · subst hmk
        let kp : ℕ+ := ⟨k + 1, Nat.succ_pos k⟩
        rw [Nat.sub_self, Polynomial.coeff_C_zero, Algebra.algebraMap_eq_smul_one,
          show k + 1 = (kp : ℕ) from rfl, psumShiftDerivSeq_pnat, LinearMap.smul_apply, map_smul,
          skew_of_stablePsum_apply_one, smul_zero, smul_zero]
      · rw [show k + 1 - m = (k - m) + 1 by omega, Polynomial.coeff_C_succ, map_zero]
  | add _ _ hp hq =>
    simp only [map_add, Polynomial.coeff_add, smul_add, Finset.sum_add_distrib, hp, hq]
  | mul_X p r ih =>
    let l : ℕ+ := ⟨r + 1, Nat.succ_pos r⟩
    set g := psumAlgEquiv R p
    set x : SymmetricFunction R := DirectSum.of _ (l : ℕ) (stablePsum R l.ne_zero)
    have hcoeff : ∀ j : ℕ, (plethysticShiftAlgHom R c (g * x)).coeff j =
        (plethysticShiftAlgHom R c g).coeff j * x +
          if (l : ℕ) ≤ j then c l • (plethysticShiftAlgHom R c g).coeff (j - (l : ℕ)) else 0 :=
      fun j ↦ by
        rw [map_mul, plethysticShiftAlgHom_of_stablePsum, mul_add, Polynomial.coeff_add,
          Polynomial.coeff_mul_C, ← mul_assoc, Polynomial.coeff_mul_X_pow',
          Polynomial.coeff_mul_C, Algebra.algebraMap_eq_smul_one, mul_smul_comm, mul_one]
    have hterm : ∀ m ∈ Finset.Icc 1 k,
        psumShiftDerivSeq R c m ((plethysticShiftAlgHom R c (g * x)).coeff (k - m)) =
          psumShiftDerivSeq R c m ((plethysticShiftAlgHom R c g).coeff (k - m)) * x +
          ((if m = (l : ℕ) then (((l : ℕ) : R) * c l) •
            (plethysticShiftAlgHom R c g).coeff (k - (l : ℕ)) else 0) +
          (if (l : ℕ) ≤ k - m then
            c l • psumShiftDerivSeq R c m ((plethysticShiftAlgHom R c g).coeff (k - m - (l : ℕ)))
          else 0)) := fun m hm ↦ by
      rw [Finset.mem_Icc] at hm
      rw [hcoeff (k - m), map_add, psumShiftDerivSeq_mul, add_assoc]
      congr 1; congr 1
      · let km : ℕ+ := ⟨m, hm.1⟩
        rw [show m = (km : ℕ) from rfl, psumShiftDerivSeq_pnat, LinearMap.smul_apply,
          skew_of_stablePsum_apply_of_stablePsum]
        by_cases hkl : (km : ℕ) = (l : ℕ)
        · have hkl' : km = l := PNat.coe_injective hkl
          rw [ite_eq_left hkl, ite_eq_left hkl, hkl', smul_smul, mul_smul_comm, mul_one, mul_comm]
        · rw [ite_eq_right hkl, ite_eq_right hkl, smul_zero, mul_zero]
      · split_ifs
        · rw [map_smul]
        · rw [map_zero]
    rw [map_mul, show psumAlgEquiv R (MvPolynomial.X r) = x from
        (psumAlgEquiv_apply R (MvPolynomial.X r)).trans (psumAlgHom_X R r),
      hcoeff k, smul_add, Finset.sum_congr rfl hterm, Finset.sum_add_distrib,
      Finset.sum_add_distrib, ← Finset.sum_mul, ← ih k, smul_mul_assoc]
    congr 1
    by_cases hlk : (l : ℕ) ≤ k
    · have h1 : (∑ m ∈ Finset.Icc 1 k,
          if m = (l : ℕ) then (((l : ℕ) : R) * c l) •
            (plethysticShiftAlgHom R c g).coeff (k - (l : ℕ)) else 0) =
          (((l : ℕ) : R) * c l) • (plethysticShiftAlgHom R c g).coeff (k - (l : ℕ)) := by
        rw [Finset.sum_ite_eq', ite_eq_left (Finset.mem_Icc.mpr ⟨l.pos, hlk⟩)]
      have h2 : (∑ m ∈ Finset.Icc 1 k, if (l : ℕ) ≤ k - m then
          c l • psumShiftDerivSeq R c m ((plethysticShiftAlgHom R c g).coeff (k - m - (l : ℕ)))
          else 0) = c l • (((k - (l : ℕ) : ℕ) : R) •
            (plethysticShiftAlgHom R c g).coeff (k - (l : ℕ))) := by
        rw [ih (k - (l : ℕ)), Finset.smul_sum,
          ← Finset.sum_subset (Finset.Icc_subset_Icc_right (Nat.sub_le k (l : ℕ)))]
        · exact Finset.sum_congr rfl fun m hm ↦ by
            rw [Finset.mem_Icc] at hm
            rw [ite_eq_left (by omega : (l : ℕ) ≤ k - m), Nat.sub_right_comm]
        · intro m hm hnot; rw [Finset.mem_Icc] at hm hnot; exact ite_eq_right (by omega)
      rw [ite_eq_left hlk, h1, h2, smul_smul, smul_smul, ← add_smul]
      congr 1
      have hkl : ((l : ℕ) : R) + ((k - (l : ℕ) : ℕ) : R) = (k : R) := by
        rw [← Nat.cast_add, Nat.add_sub_of_le hlk]
      calc (k : R) * c l = (((l : ℕ) : R) + ((k - (l : ℕ) : ℕ) : R)) * c l := by rw [hkl]
        _ = ((l : ℕ) : R) * c l + c l * ((k - (l : ℕ) : ℕ) : R) := by ring
    · rw [ite_eq_right hlk, smul_zero, Finset.sum_eq_zero, Finset.sum_eq_zero, add_zero]
      · intro m hm; rw [Finset.mem_Icc] at hm; exact ite_eq_right (by omega)
      · intro m hm; rw [Finset.mem_Icc] at hm; exact ite_eq_right (by omega)

/-- The $d$-th polynomial coefficient of `plethysticShiftAlgHom R c f` equals
`plethysticExpCoeff R c d f`. -/
@[simp, grind =] theorem coeff_plethysticShiftAlgHom (c : ℕ+ → R) (f : SymmetricFunction R)
    (d : ℕ) :
    (plethysticShiftAlgHom R c f).coeff d = plethysticExpCoeff R c d f := by
  induction d using Nat.strong_induction_on with
  | _ d ih =>
    rcases d with _ | d
    · rw [plethysticExpCoeff_zero, one_apply_eq_self, coeff_plethysticShiftAlgHom_zero]
    · rw [plethysticExpCoeff_succ]
      simp only [LinearMap.smul_apply, LinearMap.sum_apply, mul_apply_eq_comp]
      have hsum : (∑ m ∈ Finset.Icc 1 (d + 1),
          psumShiftDerivSeq R c m (plethysticExpCoeff R c (d + 1 - m) f)) =
          ((d + 1 : ℕ) : R) • (plethysticShiftAlgHom R c f).coeff (d + 1) := by
        rw [coeff_plethysticShiftAlgHom_ode]
        exact Finset.sum_congr rfl fun m hm ↦ by
          rw [Finset.mem_Icc] at hm; rw [ih (d + 1 - m) (by omega)]
      rw [hsum, smul_smul, ← map_natCast (algebraMap ℚ R) (d + 1), ← map_mul,
        inv_mul_cancel₀ (by positivity : ((d + 1 : ℕ) : ℚ) ≠ 0), map_one, one_smul]

/-- **Leibniz convolution property** of the divided-power exponential operators:
$E_d(c)(f g) = \sum_{u = 0}^d E_u(c)(f) E_{d - u}(c)(g)$. -/
theorem plethysticExpCoeff_mul (c : ℕ+ → R) (d : ℕ) (f g : SymmetricFunction R) :
    plethysticExpCoeff R c d (f * g) =
      ∑ u ∈ Finset.range (d + 1),
        plethysticExpCoeff R c u f * plethysticExpCoeff R c (d - u) g := by
  rw [← coeff_plethysticShiftAlgHom, map_mul, Polynomial.coeff_mul,
    Finset.Nat.sum_antidiagonal_eq_sum_range_succ
      (fun u v ↦ (plethysticShiftAlgHom R c f).coeff u * (plethysticShiftAlgHom R c g).coeff v)]
  simp only [coeff_plethysticShiftAlgHom]

private theorem natDegree_plethysticShiftAlgHom_le (c : ℕ+ → R) (p : MvPolynomial ℕ R) :
    (plethysticShiftAlgHom R c (psumAlgEquiv R p)).natDegree ≤ p.weightedTotalDegree (· + 1) := by
  classical
  have hmon : ∀ (s : ℕ →₀ ℕ) (a : R),
      (plethysticShiftAlgHom R c (psumAlgEquiv R (MvPolynomial.monomial s a))).natDegree ≤
        Finsupp.weight (· + 1) s := fun s a ↦ by
    induction s using Finsupp.induction with
    | zero =>
      rw [MvPolynomial.monomial_zero', ← MvPolynomial.algebraMap_eq, AlgEquiv.commutes,
        AlgHom.commutes]
      exact (Polynomial.natDegree_C _).le
    | single_add r m s _ _ ih =>
      let k : ℕ+ := ⟨r + 1, Nat.succ_pos r⟩
      have hdegX : (plethysticShiftAlgHom R c
          (DirectSum.of _ (k : ℕ) (stablePsum R k.ne_zero))).natDegree ≤ (k : ℕ) := by
        rw [plethysticShiftAlgHom_of_stablePsum]
        refine (Polynomial.natDegree_add_le _ _).trans (max_le ?_ ?_)
        · rw [Polynomial.natDegree_C]; exact Nat.zero_le _
        · exact (Polynomial.natDegree_C_mul_le _ _).trans (Polynomial.natDegree_X_pow_le _)
      have hwt : Finsupp.weight (· + 1) (Finsupp.single r m + s) =
          m * (r + 1) + Finsupp.weight (· + 1) s := by
        rw [map_add, Finsupp.weight_apply, Finsupp.sum_single_index (by simp), smul_eq_mul]
      rw [show MvPolynomial.monomial (Finsupp.single r m + s) a =
          MvPolynomial.X r ^ m * MvPolynomial.monomial s a by
          rw [MvPolynomial.X_pow_eq_monomial, MvPolynomial.monomial_mul_monomial, one_mul],
        map_mul, map_pow,
        show psumAlgEquiv R (MvPolynomial.X r) =
          DirectSum.of _ (k : ℕ) (stablePsum R k.ne_zero) from
          (psumAlgEquiv_apply R (MvPolynomial.X r)).trans (psumAlgHom_X R r),
        map_mul, map_pow, hwt]
      exact Polynomial.natDegree_mul_le.trans (Nat.add_le_add
        (Polynomial.natDegree_pow_le.trans (Nat.mul_le_mul_left m hdegX)) ih)
  conv_lhs => rw [MvPolynomial.as_sum p, map_sum, map_sum]
  exact Polynomial.natDegree_sum_le_of_forall_le _ _ fun s hs ↦
    (hmon s (p.coeff s)).trans (MvPolynomial.le_weightedTotalDegree (· + 1) hs)

/-- The truncated divided-power exponential polynomial
$\sum_{d = 0}^N E_d(c)(f)\, z^d \in \Lambda_R[z]$. -/
noncomputable def plethysticExpPoly (c : ℕ+ → R) (N : ℕ) (f : SymmetricFunction R) :
    Polynomial (SymmetricFunction R) :=
  ∑ d ∈ Finset.range (N + 1), Polynomial.C (plethysticExpCoeff R c d f) * Polynomial.X ^ d

/-- Definitional expansion of `TauCeti.SymmetricFunction.plethysticExpPoly`. -/
theorem plethysticExpPoly_def (c : ℕ+ → R) (N : ℕ) (f : SymmetricFunction R) :
    plethysticExpPoly R c N f =
      ∑ d ∈ Finset.range (N + 1), Polynomial.C (plethysticExpCoeff R c d f) * Polynomial.X ^ d :=
  rfl

@[simp, grind =] theorem coeff_plethysticExpPoly (c : ℕ+ → R) (N : ℕ) (f : SymmetricFunction R)
    (d : ℕ) :
    (plethysticExpPoly R c N f).coeff d =
      if d ≤ N then plethysticExpCoeff R c d f else 0 := by
  rw [plethysticExpPoly_def, ← Polynomial.lcoeff_apply, map_sum]
  simp [Polynomial.lcoeff_apply, Polynomial.coeff_C_mul, Polynomial.coeff_X_pow]

/-- **Plethystic Exponential Identity** (weighted-degree form): whenever `(psumAlgEquiv R).symm f`
has weighted total degree $\le N$, the additive plethystic shift equals `plethysticExpPoly R c N f`.
-/
theorem plethysticShiftAlgHom_eq_plethysticExpPoly_of_weightedTotalDegree (c : ℕ+ → R) {N : ℕ}
    {f : SymmetricFunction R} (hf : ((psumAlgEquiv R).symm f).weightedTotalDegree (· + 1) ≤ N) :
    plethysticShiftAlgHom R c f = plethysticExpPoly R c N f :=
  AddMonoidAlgebra.ext <| DFunLike.ext _ _ fun d ↦ by
    rw [coeff_plethysticExpPoly]
    split_ifs with hd
    · exact coeff_plethysticShiftAlgHom R c f d
    · have hdeg := (natDegree_plethysticShiftAlgHom_le R c ((psumAlgEquiv R).symm f)).trans hf
      rw [AlgEquiv.apply_symm_apply] at hdeg
      exact Polynomial.coeff_eq_zero_of_natDegree_lt (lt_of_le_of_lt hdeg (Nat.lt_of_not_ge hd))

/-- **Plethystic Exponential Identity**: for every $f \in \Lambda_R$ vanishing above degree $N$,
the additive plethystic shift $f[X] \mapsto f[p_k + c_k z^k]$ coincides with the divided-power
exponential polynomial $\sum_{d = 0}^N E_d(c)(f)\, z^d$. -/
theorem plethysticShiftAlgHom_eq_plethysticExpPoly (c : ℕ+ → R) {N : ℕ}
    {f : SymmetricFunction R} (hf : ∀ n, N < n → f n = 0) :
    plethysticShiftAlgHom R c f = plethysticExpPoly R c N f :=
  plethysticShiftAlgHom_eq_plethysticExpPoly_of_weightedTotalDegree R c
    ((weightedTotalDegree_psumAlgEquiv_symm_le_iff R f N).mpr hf)

section

variable {R}

/-- Positive $(q_1, q_2)$-deformed plethystic exponential identity:
$f[X + (1 - q_1)(1 - q_2) z] = \exp\bigl(\sum_{k \ge 1} p_{k,q_1,q_2}^\dagger z^k / k\bigr) f[X]$.
-/
theorem plethysticShiftAlgHom_deformed_add (q₁ q₂ : R) {N : ℕ} {f : SymmetricFunction R}
    (hf : ∀ n, N < n → f n = 0) :
    plethysticShiftAlgHom R (fun k ↦ (1 - q₁ ^ (k : ℕ)) * (1 - q₂ ^ (k : ℕ))) f =
      plethysticExpPoly R (fun k ↦ (1 - q₁ ^ (k : ℕ)) * (1 - q₂ ^ (k : ℕ))) N f :=
  plethysticShiftAlgHom_eq_plethysticExpPoly R _ hf

/-- Negative $(q_1, q_2)$-deformed plethystic exponential identity:
$f[X - (1 - q_1)(1 - q_2) z] = \exp\bigl(-\sum_{k \ge 1} p_{k,q_1,q_2}^\dagger z^k / k\bigr) f[X]$.
-/
theorem plethysticShiftAlgHom_deformed_sub (q₁ q₂ : R) {N : ℕ} {f : SymmetricFunction R}
    (hf : ∀ n, N < n → f n = 0) :
    plethysticShiftAlgHom R (fun k ↦ -((1 - q₁ ^ (k : ℕ)) * (1 - q₂ ^ (k : ℕ)))) f =
      plethysticExpPoly R (fun k ↦ -((1 - q₁ ^ (k : ℕ)) * (1 - q₂ ^ (k : ℕ)))) N f :=
  plethysticShiftAlgHom_eq_plethysticExpPoly R _ hf

end

end PlethysticExponential

/-! ### Rational kernel $\zeta(x)$ and $d$-dimensional cyclic-shift exterior-power trace -/

section ZetaKernelAndCyclicTrace

/-- The $(q_1, q_2)$-deformed rational vertex kernel
$\zeta(x) = \frac{(1 - x q_1)(1 - x q_2)}{(1 - x)(1 - x q_1 q_2)}$. -/
def zetaKernel {F : Type*} [Field F] (q₁ q₂ x : F) : F :=
  (1 - x * q₁) * (1 - x * q₂) / ((1 - x) * (1 - x * q₁ * q₂))

/-- Definitional expansion of `TauCeti.SymmetricFunction.zetaKernel`. -/
theorem zetaKernel_def {F : Type*} [Field F] (q₁ q₂ x : F) :
    zetaKernel q₁ q₂ x = (1 - x * q₁) * (1 - x * q₂) / ((1 - x) * (1 - x * q₁ * q₂)) := rfl

/-- The logarithmic expansion coefficient $(1 - q_1^k)(1 - q_2^k)$ of $\zeta(x)$. -/
def zetaLogCoeff {R : Type*} [Ring R] (q₁ q₂ : R) (k : ℕ) : R :=
  (1 - q₁ ^ k) * (1 - q₂ ^ k)

/-- Definitional expansion of `TauCeti.SymmetricFunction.zetaLogCoeff`. -/
theorem zetaLogCoeff_def {R : Type*} [Ring R] (q₁ q₂ : R) (k : ℕ) :
    zetaLogCoeff q₁ q₂ k = (1 - q₁ ^ k) * (1 - q₂ ^ k) := rfl

@[simp, grind =] theorem zetaLogCoeff_zero {R : Type*} [Ring R] (q₁ q₂ : R) :
    zetaLogCoeff q₁ q₂ 0 = 0 := by simp [zetaLogCoeff_def]

/-- Symmetry of `zetaLogCoeff` in $q_1$ and $q_2$. -/
theorem zetaLogCoeff_comm {R : Type*} [CommRing R] (q₁ q₂ : R) (k : ℕ) :
    zetaLogCoeff q₁ q₂ k = zetaLogCoeff q₂ q₁ k := by simp only [zetaLogCoeff_def, mul_comm]

/-- Symmetry of `zetaKernel` in $q_1$ and $q_2$. -/
theorem zetaKernel_comm {F : Type*} [Field F] (q₁ q₂ x : F) :
    zetaKernel q₁ q₂ x = zetaKernel q₂ q₁ x := by simp only [zetaKernel_def]; ring

@[simp, grind =] theorem zetaKernel_zero {F : Type*} [Field F] (q₁ q₂ : F) :
    zetaKernel q₁ q₂ 0 = 1 := by simp [zetaKernel_def]

/-- Partial-fraction identity
$\zeta(x) - 1 = \frac{(1 - q_1)(1 - q_2) x}{(1 - x)(1 - x q_1 q_2)}$. -/
theorem zetaKernel_sub_one {F : Type*} [Field F] {q₁ q₂ x : F}
    (hx : 1 - x ≠ 0) (hxq : 1 - x * q₁ * q₂ ≠ 0) :
    zetaKernel q₁ q₂ x - 1 = (1 - q₁) * (1 - q₂) * x / ((1 - x) * (1 - x * q₁ * q₂)) := by
  rw [zetaKernel_def]; field_simp [hx, hxq]; ring

/-- **Inversion symmetry of $\zeta$**: $\zeta((x q_1 q_2)^{-1}) = \zeta(x)$ for nonzero
$q_1, q_2, x$. -/
theorem zetaKernel_inv_mul {F : Type*} [Field F] {q₁ q₂ x : F}
    (hq₁ : q₁ ≠ 0) (hq₂ : q₂ ≠ 0) (hx : x ≠ 0) :
    zetaKernel q₁ q₂ ((x * q₁ * q₂)⁻¹) = zetaKernel q₁ q₂ x := by
  rw [zetaKernel_def, zetaKernel_def]
  by_cases h1 : 1 - x = 0
  · obtain rfl : x = 1 := (sub_eq_zero.mp h1).symm
    have hden : 1 - (1 * q₁ * q₂)⁻¹ * q₁ * q₂ = 0 := by field_simp [hq₁, hq₂]; ring
    rw [h1, hden, zero_mul, mul_zero, div_zero, div_zero]
  · by_cases h2 : 1 - x * q₁ * q₂ = 0
    · rw [h2, inv_eq_one.mpr (sub_eq_zero.mp h2).symm, sub_self, zero_mul, mul_zero, div_zero,
        div_zero]
    · have h1' : 1 - (x * q₁ * q₂)⁻¹ * q₁ * q₂ ≠ 0 := fun h ↦ h1 (by
        have hq : (x * q₁ * q₂)⁻¹ * q₁ * q₂ = x⁻¹ := by field_simp [hx, hq₁, hq₂]
        rw [hq, sub_eq_zero] at h; simp [inv_eq_one.mp h.symm])
      have h2' : 1 - (x * q₁ * q₂)⁻¹ ≠ 0 := fun h ↦ h2 (by
        rw [sub_eq_zero] at h; simp [inv_eq_one.mp h.symm])
      rw [div_eq_div_iff (mul_ne_zero h2' h1') (mul_ne_zero h1 h2)]
      field_simp [hq₁, hq₂, hx]; ring

/-- Every shift-invariant subset $S \subseteq \mathbb{Z}/k\mathbb{Z}$ ($k \ne 0$) is either empty
or all of $\mathbb{Z}/k\mathbb{Z}$. -/
theorem eq_empty_or_univ_of_image_add_one {k : ℕ} [NeZero k] {S : Finset (ZMod k)}
    (hS : S = S.image (· + 1)) : S = ∅ ∨ S = Finset.univ := by
  by_cases hne : S.Nonempty
  · right; obtain ⟨x₀, hx₀⟩ := hne
    have hstep : ∀ n : ℕ, x₀ + (n : ZMod k) ∈ S := fun n ↦ by
      induction n with
      | zero => simpa using hx₀
      | succ n ih =>
        rw [hS, Nat.cast_add, Nat.cast_one, ← add_assoc]
        exact Finset.mem_image_of_mem (· + 1) ih
    refine Finset.eq_univ_iff_forall.mpr fun y ↦ ?_
    have h := hstep (y - x₀).val
    rwa [ZMod.natCast_zmod_val, add_sub_cancel] at h
  · exact Or.inl (Finset.not_nonempty_iff_eq_empty.mp hne)

/-- The cyclic-shift permutation $x \mapsto x + 1$ restricted to a shift-invariant subset
$S \subseteq \mathbb{Z}/k\mathbb{Z}$. -/
noncomputable def cycleShiftPerm {k : ℕ} {S : Finset (ZMod k)}
    (hS : S = S.image (· + 1)) : Equiv.Perm {x : ZMod k // x ∈ S} where
  toFun x := ⟨x.val + 1, (Finset.ext_iff.mp hS (x.val + 1)).mpr (Finset.mem_image_of_mem (· +
      1) x.property)⟩
  invFun x := ⟨x.val - 1, by
    obtain ⟨y, hy, hyx⟩ := Finset.mem_image.mp ((Finset.ext_iff.mp hS x.val).mp x.property)
    rwa [← hyx, add_sub_cancel_right]⟩
  left_inv x := Subtype.ext (add_sub_cancel_right x.val 1)
  right_inv x := Subtype.ext (sub_add_cancel x.val 1)

@[simp, grind =] theorem coe_cycleShiftPerm_apply {k : ℕ} {S : Finset (ZMod k)}
    (hS : S = S.image (· + 1)) (x : {x : ZMod k // x ∈ S}) :
    (cycleShiftPerm hS x : ZMod k) = x.val + 1 := rfl

@[simp, grind =] theorem coe_cycleShiftPerm_symm_apply {k : ℕ} {S : Finset (ZMod k)}
    (hS : S = S.image (· + 1)) (x : {x : ZMod k // x ∈ S}) :
    ((cycleShiftPerm hS).symm x : ZMod k) = x.val - 1 := rfl

/-- The sign of the cyclic shift $x \mapsto x + 1$ on $\mathbb{Z}/k\mathbb{Z}$ ($k \ne 0$) equals
$(-1)^{k - 1}$. -/
theorem sign_addRight_one_zmod (k : ℕ) [NeZero k] :
    (Equiv.Perm.sign (Equiv.addRight (1 : ZMod k)) : ℤ) = (-1 : ℤ) ^ (k - 1) := by
  cases k with
  | zero => exact absurd rfl (NeZero.ne 0)
  | succ m =>
    let e : Fin (m + 1) ≃ ZMod (m + 1) := (ZMod.finEquiv (m + 1)).toEquiv
    have hconj : Equiv.addRight (1 : ZMod (m + 1)) = e.permCongr (finRotate (m + 1)) := by
      ext x; obtain ⟨i, rfl⟩ := e.surjective x
      rw [Equiv.permCongr_apply, Equiv.symm_apply_apply]
      change (ZMod.finEquiv (m + 1)) i + 1 = (ZMod.finEquiv (m + 1)) (finRotate (m + 1) i)
      rw [show finRotate (m + 1) i = i + 1 from Fin.ext (by rw [coe_finRotate, Fin.val_add_one]),
        map_add, map_one]
    rw [hconj, Equiv.Perm.sign_permCongr, sign_finRotate]; norm_cast

/-- The exterior-basis sign of the cyclic shift on $S \subseteq \mathbb{Z}/k\mathbb{Z}$:
the sign of $x \mapsto x + 1$ on $S$ when $S$ is shift-invariant, and $0$ otherwise. -/
noncomputable def cycleShiftSign {k : ℕ} (S : Finset (ZMod k)) : ℤ :=
  if h : S = S.image (· + 1) then (Equiv.Perm.sign (cycleShiftPerm h) : ℤ) else 0

/-- Definitional expansion of `TauCeti.SymmetricFunction.cycleShiftSign`. -/
theorem cycleShiftSign_def {k : ℕ} (S : Finset (ZMod k)) :
    cycleShiftSign S =
      if h : S = S.image (· + 1) then (Equiv.Perm.sign (cycleShiftPerm h) : ℤ) else 0 := rfl

@[simp, grind =] theorem cycleShiftSign_empty (k : ℕ) :
    cycleShiftSign (∅ : Finset (ZMod k)) = 1 := by
  have hemp : (∅ : Finset (ZMod k)) = (∅ : Finset (ZMod k)).image (· + 1) := by simp
  rw [cycleShiftSign_def, dite_eq_left hemp,
    show cycleShiftPerm hemp = 1 from Subsingleton.elim _ _, map_one, Units.val_one]

@[simp, grind =] theorem cycleShiftSign_univ (k : ℕ) [NeZero k] :
    cycleShiftSign (Finset.univ : Finset (ZMod k)) = (-1 : ℤ) ^ (k - 1) := by
  have huniv : (Finset.univ : Finset (ZMod k)) = Finset.univ.image (· + 1) := by
    ext x; simp only [Finset.mem_univ, Finset.mem_image, true_and, true_iff]
    exact ⟨x - 1, sub_add_cancel x 1⟩
  let e : {x : ZMod k // x ∈ (Finset.univ : Finset (ZMod k))} ≃ ZMod k :=
    Equiv.subtypeUnivEquiv fun _ ↦ Finset.mem_univ _
  rw [cycleShiftSign_def, dite_eq_left huniv, ← Equiv.Perm.sign_permCongr e (cycleShiftPerm huniv),
    show e.permCongr (cycleShiftPerm huniv) = Equiv.addRight (1 : ZMod k) from
      Equiv.ext fun x ↦ by simp [e, Equiv.permCongr_apply],
    sign_addRight_one_zmod]

/-- The alternating trace of the cyclic shift $+1$ on the $2^{dk}$-element exterior basis
`Fin d → Finset (ZMod k)` weighted by torus characters `q : Fin d → R`. -/
noncomputable def cycleShiftExteriorTrace {R : Type*} [CommRing R] {d k : ℕ} [NeZero k]
    (q : Fin d → R) : R :=
  ∑ S ∈ Finset.univ.filter (fun S : Fin d → Finset (ZMod k) ↦ ∀ a, S a = (S a).image (· + 1)),
    ∏ a : Fin d, (-1 : R) ^ (S a).card * (cycleShiftSign (S a) : R) * q a ^ (S a).card

/-- Definitional expansion of `TauCeti.SymmetricFunction.cycleShiftExteriorTrace`. -/
theorem cycleShiftExteriorTrace_def {R : Type*} [CommRing R] {d k : ℕ} [NeZero k]
    (q : Fin d → R) :
    cycleShiftExteriorTrace (k := k) q =
      ∑ S ∈ Finset.univ.filter
        (fun S : Fin d → Finset (ZMod k) ↦ ∀ a, S a = (S a).image (· + 1)),
        ∏ a : Fin d, (-1 : R) ^ (S a).card * (cycleShiftSign (S a) : R) * q a ^ (S a).card := rfl

/-- The filtered trace over shift-invariant tuples equals the full sum over all $2^{dk}$ exterior
basis elements. -/
theorem cycleShiftExteriorTrace_eq_sum_univ {R : Type*} [CommRing R] {d k : ℕ} [NeZero k]
    (q : Fin d → R) :
    cycleShiftExteriorTrace (k := k) q =
      ∑ S : Fin d → Finset (ZMod k),
        ∏ a : Fin d, (-1 : R) ^ (S a).card * (cycleShiftSign (S a) : R) * q a ^ (S a).card := by
  rw [cycleShiftExteriorTrace_def, Finset.sum_filter]
  refine Finset.sum_congr rfl fun S _ ↦ ?_
  split_ifs with h
  · rfl
  · push Not at h; obtain ⟨a, ha⟩ := h; symm
    refine Finset.prod_eq_zero (Finset.mem_univ a) ?_
    rw [cycleShiftSign_def, dite_eq_right ha, Int.cast_zero, mul_zero, zero_mul]

/-- **$d$-dimensional cyclic-shift exterior-power trace theorem**: for any $d \in \mathbb{N}$,
$k \ne 0$, and weights $q : \mathrm{Fin}\, d \to R$, the alternating trace of the $k$-cycle $+1$
equals $\prod_{a = 0}^{d - 1} (1 - q_a^k)$. -/
theorem cycleShiftExteriorTrace_eq_prod {R : Type*} [CommRing R] {d k : ℕ} [NeZero k]
    (q : Fin d → R) :
    cycleShiftExteriorTrace (k := k) q = ∏ a : Fin d, (1 - q a ^ k) := by
  classical
  have hfilt : Finset.univ.filter
      (fun S : Fin d → Finset (ZMod k) ↦ ∀ a, S a = (S a).image (· + 1)) =
      Fintype.piFinset (fun _ : Fin d ↦ ({∅, Finset.univ} : Finset (Finset (ZMod k)))) := by
    ext S
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, Fintype.mem_piFinset,
      Finset.mem_insert, Finset.mem_singleton]
    refine forall_congr' fun a ↦ ⟨eq_empty_or_univ_of_image_add_one, ?_⟩
    rintro (h | h)
    · simp [h]
    · rw [h]; ext x; simp only [Finset.mem_univ, Finset.mem_image, true_and, true_iff]
      exact ⟨x - 1, sub_add_cancel x 1⟩
  rw [cycleShiftExteriorTrace_def, hfilt]; symm
  have hterm : ∀ a : Fin d, 1 - q a ^ k =
      ∑ T ∈ ({∅, Finset.univ} : Finset (Finset (ZMod k))),
        (-1 : R) ^ T.card * (cycleShiftSign T : R) * q a ^ T.card := fun a ↦ by
    have hne : (∅ : Finset (ZMod k)) ≠ Finset.univ := fun h ↦
      Finset.notMem_empty 0 (h ▸ Finset.mem_univ 0)
    have hkpos : 0 < k := Nat.pos_of_ne_zero (NeZero.ne k)
    rw [Finset.sum_pair hne, Finset.card_empty, pow_zero, cycleShiftSign_empty, Int.cast_one,
      mul_one, pow_zero, mul_one, Finset.card_univ, ZMod.card k, cycleShiftSign_univ,
      Int.cast_pow, Int.cast_neg, Int.cast_one, ← pow_add,
      show k + (k - 1) = 2 * (k - 1) + 1 by omega, pow_succ, pow_mul, neg_one_sq, one_pow,
      one_mul, neg_one_mul, ← sub_eq_add_neg]
  rw [Finset.prod_congr rfl fun a _ ↦ hterm a, Finset.prod_univ_sum]

/-- Surface ($d = 2$) cyclic-shift exterior trace: equals $(1 - q_1^k)(1 - q_2^k) = \zeta_k$. -/
theorem cycleShiftExteriorTrace_fin_two {R : Type*} [CommRing R] {k : ℕ} [NeZero k] (q₁ q₂ : R) :
    cycleShiftExteriorTrace (k := k) (![q₁, q₂] : Fin 2 → R) = (1 - q₁ ^ k) * (1 - q₂ ^ k) := by
  rw [cycleShiftExteriorTrace_eq_prod, Fin.prod_univ_two]; rfl

/-- Denominator-free conormal bundle factorization of the $d = 2$ cyclic-shift exterior trace. -/
theorem cycleShiftExteriorTrace_fin_two_conormal {R : Type*} [CommRing R] {k : ℕ} [NeZero k]
    (q₁ q₂ : R) :
    ((1 - q₁) * (1 - q₂)) *
        ((∑ i ∈ Finset.range k, q₁ ^ i) * (∑ j ∈ Finset.range k, q₂ ^ j)) =
      cycleShiftExteriorTrace (k := k) (![q₁, q₂] : Fin 2 → R) := by
  have hgeom : ∀ x : R, (1 - x) * ∑ i ∈ Finset.range k, x ^ i = 1 - x ^ k := fun x ↦ by
    simpa [mul_comm] using geom_sum_mul_neg x k
  rw [cycleShiftExteriorTrace_fin_two, ← hgeom q₁, ← hgeom q₂]; ring

/-- Field quotient form of the conormal cyclic-shift exterior trace:
$\mathrm{Tr}_{\bigwedge^\bullet(N^*_{S | S^k})}(\omega_k) = \frac{(1 - q_1^k)(1 - q_2^k)}
{(1 - q_1)(1 - q_2)}$. -/
theorem cycleShiftExteriorTrace_fin_two_div {F : Type*} [Field F] {k : ℕ} [NeZero k]
    {q₁ q₂ : F} (hq₁ : q₁ ≠ 1) (hq₂ : q₂ ≠ 1) :
    cycleShiftExteriorTrace (k := k) (![q₁, q₂] : Fin 2 → F) / ((1 - q₁) * (1 - q₂)) =
      (∑ i ∈ Finset.range k, q₁ ^ i) * (∑ j ∈ Finset.range k, q₂ ^ j) := by
  have h1 : (1 - q₁) * (1 - q₂) ≠ 0 :=
    mul_ne_zero (sub_ne_zero.mpr hq₁.symm) (sub_ne_zero.mpr hq₂.symm)
  rw [← cycleShiftExteriorTrace_fin_two_conormal q₁ q₂, mul_div_cancel_left₀ _ h1]

end ZetaKernelAndCyclicTrace

/-! ### Non-vacuity and non-tautology witnesses -/

section Witnesses

/-- Over any nontrivial commutative $\mathbb{Q}$-algebra $R$, the Heisenberg commutator
$[p_k^\perp, p_k]$ is nonzero for every $k \ne 0$. -/
theorem lie_skew_of_stablePsum_mulLeft_ne_zero (R : Type*) [CommRing R] [Algebra ℚ R]
    [Nontrivial R] {k : ℕ} (hk : k ≠ 0) :
    ⁅skew R (DirectSum.of _ k (stablePsum R hk)),
      LinearMap.mulLeft R (DirectSum.of _ k (stablePsum R hk) : SymmetricFunction R)⁆ ≠ 0 := by
  intro h
  have hcomm : (k : R) • (LinearMap.id : Module.End R (SymmetricFunction R)) = 0 := by
    simpa [Ring.lie_def] using
      (skew_of_stablePsum_comp_mulLeft_sub_mulLeft_comp_skew (R := R) hk hk).symm.trans h
  have h1 := congrArg (fun T : Module.End R (SymmetricFunction R) ↦ T 1) hcomm
  rw [LinearMap.smul_apply, LinearMap.id_apply, LinearMap.zero_apply] at h1
  have h0 : (k : R) = 0 := by
    simpa [map_smul, map_one, map_zero] using
      congrArg (fun x ↦ MvPolynomial.constantCoeff ((psumAlgEquiv R).symm x)) h1
  have hkQ : (k : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr hk
  exact one_ne_zero (calc (1 : R)
    _ = algebraMap ℚ R ((k : ℚ)⁻¹ * k) := by rw [inv_mul_cancel₀ hkQ, map_one]
    _ = algebraMap ℚ R (k : ℚ)⁻¹ * (k : R) := by rw [map_mul, map_natCast]
    _ = 0 := by rw [h0, mul_zero])

/-- Non-vacuity witness for `deformedHallInner`: over $\mathbb{Q}$ with $q_1 = 2, q_2 = 3$,
$\langle p_{(1)}, p_{(1)} \rangle_{2, 3} = 2 \ne 0$, while at $q_1 = 1$ the form degenerates on
$p_{(1)}$. -/
theorem deformedHallInner_witness :
    deformedHallInner (2 : ℚ) 3
        (DirectSum.of _ 1 (stablePsumPart ℚ (Nat.Partition.indiscrete 1)))
        (DirectSum.of _ 1 (stablePsumPart ℚ (Nat.Partition.indiscrete 1))) = 2 ∧
      deformedHallInner (1 : ℚ) 3
        (DirectSum.of _ 1 (stablePsumPart ℚ (Nat.Partition.indiscrete 1)))
        (DirectSum.of _ 1 (stablePsumPart ℚ (Nat.Partition.indiscrete 1))) = 0 := by
  rw [deformedHallInner_of_stablePsumPart, deformedHallInner_of_stablePsumPart,
    ite_eq_left rfl, ite_eq_left rfl]
  norm_num [Nat.Partition.indiscrete_parts]

/-- Non-vacuity witness for `zetaKernel` and its inversion symmetry at $(q_1, q_2, x) = (2, 3, 5)$
over $\mathbb{Q}$. -/
theorem zetaKernel_witness :
    zetaKernel (2 : ℚ) 3 5 ≠ 0 ∧ zetaKernel (2 : ℚ) 3 5 ≠ 1 ∧
      zetaKernel (2 : ℚ) 3 ((5 * 2 * 3 : ℚ)⁻¹) = zetaKernel (2 : ℚ) 3 5 :=
  ⟨by norm_num [zetaKernel_def], by norm_num [zetaKernel_def],
    zetaKernel_inv_mul (by norm_num) (by norm_num) (by norm_num)⟩

end Witnesses

end TauCeti.SymmetricFunction
