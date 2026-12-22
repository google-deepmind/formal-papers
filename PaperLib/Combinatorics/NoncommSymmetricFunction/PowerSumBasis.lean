module

public import PaperLib.Combinatorics.NoncommSymmetricFunction.PowerSum
public import PaperLib.Combinatorics.SymmetricFunction.PowerSumGenerators
public import Mathlib.Algebra.FreeAlgebra

/-!
# Power-Sum Basis ($\Psi_\alpha$), Free Presentation, and Triangular Generators in `NSym`

Over any commutative $\mathbb{Q}$-algebra $R$, this module constructs the $\Psi$-basis of
`NSym R`, proves free noncommutative generation, and characterizes triangular homogeneous
generating families:

1. **The $\Psi$-basis and free presentation (`NSym.psiAlgHom`, `NSym.psiAlgEquiv`,
   `NSym.basisPsi`, `NSym.coeffPsi`, `NSym.freeAlgebraEquivH`, `NSym.freeAlgebraEquivPsi`)**:
   Constructing the algebra automorphism `NSym R ≃ₐ[R] NSym R` sending $H_n \mapsto \Psi_n$,
   deriving the $R$-module basis $\{\Psi_\alpha\}_{\alpha \in \mathrm{Comp}}$ with coordinates
   `NSym.coeffPsi`, and establishing `FreeAlgebra R ℕ+ ≃ₐ[R] NSym R` via $\iota(n) \mapsto \Psi_n$.
2. **Weight homogeneity and triangular homogeneous generators (`NSym.IsHomogeneous`,
   `NSym.coeffPsi_singleton_eq_stablePsumBasis_repr`, `NSym.triangularGenAlgEquiv`)**:
   Proving that for any weight-$n$ homogeneous element $f \in \mathrm{NSym}(R)$,
   $[\Psi_{[n]}](f) = [p_{(n)}](\chi(f))$, and that any sequence $(x_n)_{n \in \mathbb{N}_+}$
   of weight-$n$ homogeneous elements with unit $\Psi_{[n]}$-coefficients freely generates
   `NSym R` (`NSym.freeAlgebra_lift_injective_of_triangularGen`,
   `NSym.adjoin_range_of_triangularGen`).
3. **Integral sharpness (`NSym.HBasis_two_notMem_adjoin_PsiGen_int`)**:
   Witnessing $H_{[2]} \notin \mathbb{Z}\langle \Psi_1, \Psi_2, \dots \rangle$.

## Main declarations

- `NSym.psiAlgHom`, `NSym.psiAlgEquiv`, `NSym.basisPsi`, `NSym.coeffPsi`,
  `NSym.ext_coeffPsi`, `NSym.eq_sum_coeffPsi_smul_PsiBasis`,
  `NSym.linearIndependent_PsiBasis`, `NSym.span_PsiBasis`,
  `NSym.freeAlgebraEquivH`, `NSym.freeAlgebraEquivPsi`
- `NSym.IsHomogeneous`, `NSym.isHomogeneous_HBasis`, `NSym.isHomogeneous_RBasis`,
  `NSym.isHomogeneous_PsiGen`, `NSym.isHomogeneous_PsiBasis`,
  `NSym.compWeight_eq_of_coeffPsi_ne_zero`, `NSym.eq_sum_compsOfWeight_coeffPsi_smul_PsiBasis`,
  `NSym.coeffPsi_singleton_eq_stablePsumBasis_repr`
- `NSym.triangularGenAlgEquiv`, `NSym.freeAlgebra_lift_injective_of_triangularGen`,
  `NSym.adjoin_range_of_triangularGen`, `NSym.HBasis_two_notMem_adjoin_PsiGen_int`

## References

* John M. Campbell, *A lift of chromatic symmetric functions to $\textsf{NSym}$*,
  arXiv:2410.04669 (2024) (source licensed under CC BY 4.0).
-/

public section

namespace NSym

open Finset TauCeti

/-! ### $\Psi$-Basis and Free Algebra Presentation -/

section PsiBasisSection

variable (R : Type*) [CommRing R]

/-- The $R$-algebra endomorphism of `NSym R` sending $H_n \mapsto \Psi_n$ and
$H_\alpha \mapsto \Psi_\alpha$. -/
noncomputable def psiAlgHom : NSym R →ₐ[R] NSym R :=
  lift (PsiGen (R := R))

/-- Definitional expansion of `NSym.psiAlgHom`. -/
theorem psiAlgHom_def : psiAlgHom R = lift (PsiGen (R := R)) := (rfl)

@[simp, grind =] theorem psiAlgHom_HBasis (α : List ℕ+) :
    psiAlgHom R (HBasis α : NSym R) = PsiBasis α := by
  rw [psiAlgHom_def, lift_HBasis, PsiBasis_def]

variable [Algebra ℚ R]

private noncomputable def invPsiGen : ℕ+ → NSym R
  | n =>
    algebraMap ℚ R ((n : ℕ) : ℚ)⁻¹ •
      ((HBasis [n] : NSym R) +
        ∑ i : Fin ((n : ℕ) - 1),
          invPsiGen (Nat.toPNat (i.val + 1) (Nat.succ_pos i.val)) *
            HBasis [Nat.toPNat ((n : ℕ) - (i.val + 1)) (by omega)])
termination_by n => (n : ℕ)
decreasing_by
  change i.val + 1 < (n : ℕ)
  have hi := i.isLt
  omega

private lemma invPsiGen_eq (n : ℕ+) :
    invPsiGen R n =
      algebraMap ℚ R ((n : ℕ) : ℚ)⁻¹ •
        ((HBasis [n] : NSym R) +
          ∑ i : Fin ((n : ℕ) - 1),
            invPsiGen R (Nat.toPNat (i.val + 1) (Nat.succ_pos i.val)) *
              HBasis [Nat.toPNat ((n : ℕ) - (i.val + 1)) (by omega)]) := by
  conv_lhs => rw [invPsiGen]

private lemma natCast_smul_invPsiGen (n : ℕ+) :
    ((n : ℕ) : R) • invPsiGen R n =
      (HBasis [n] : NSym R) +
        ∑ i : Fin ((n : ℕ) - 1),
          invPsiGen R (Nat.toPNat (i.val + 1) (Nat.succ_pos i.val)) *
            HBasis [Nat.toPNat ((n : ℕ) - (i.val + 1)) (by omega)] := by
  rw [invPsiGen_eq, smul_smul, show ((n : ℕ) : R) = algebraMap ℚ R ((n : ℕ) : ℚ) by simp,
    ← map_mul, mul_inv_cancel₀ (Nat.cast_ne_zero.mpr n.ne_zero), map_one, one_smul]

private lemma psiAlgHom_invPsiGen (n : ℕ+) : psiAlgHom R (invPsiGen R n) = HBasis [n] := by
  have hnat : ∀ (m : ℕ) (n' : ℕ+), (n' : ℕ) = m →
      psiAlgHom R (invPsiGen R n') = HBasis [n'] := by
    intro m
    induction m using Nat.strong_induction_on with
    | ind m ih =>
      intro n' hn'
      have hn_ne : ((n' : ℕ) : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr n'.ne_zero
      have hmul : algebraMap ℚ R ((n' : ℕ) : ℚ) • psiAlgHom R (invPsiGen R n') =
          algebraMap ℚ R ((n' : ℕ) : ℚ) • (HBasis [n'] : NSym R) := by
        rw [← map_smul, show algebraMap ℚ R ((n' : ℕ) : ℚ) = ((n' : ℕ) : R) by simp,
          natCast_smul_invPsiGen, map_add, psiAlgHom_HBasis, PsiBasis_singleton, map_sum]
        have htail : (∑ i : Fin ((n' : ℕ) - 1),
              psiAlgHom R (invPsiGen R (Nat.toPNat (i.val + 1) (Nat.succ_pos i.val)) *
                HBasis [Nat.toPNat ((n' : ℕ) - (i.val + 1)) (by omega)])) =
            ∑ i : Fin ((n' : ℕ) - 1),
              HBasis [Nat.toPNat (i.val + 1) (Nat.succ_pos i.val)] *
                PsiGen (Nat.toPNat ((n' : ℕ) - (i.val + 1)) (by omega)) := by
          refine Finset.sum_congr rfl fun i _ ↦ ?_
          rw [map_mul, ih (i.val + 1) (by have := n'.pos; omega)
            (Nat.toPNat (i.val + 1) (Nat.succ_pos i.val)) rfl, psiAlgHom_HBasis, PsiBasis_singleton]
        rw [htail, PsiGen_eq_natCast_mul_HBasis_sub (R := R) n', sub_add_cancel]
      have h2 := congrArg (algebraMap ℚ R ((n' : ℕ) : ℚ)⁻¹ • ·) hmul
      rwa [smul_smul, smul_smul, ← map_mul, inv_mul_cancel₀ hn_ne, map_one, one_smul,
        one_smul] at h2
  exact hnat (n : ℕ) n rfl

private lemma lift_invPsiGen_PsiGen (n : ℕ+) :
    lift (invPsiGen R) (PsiGen n : NSym R) = HBasis [n] := by
  have hnat : ∀ (m : ℕ) (n' : ℕ+), (n' : ℕ) = m →
      lift (invPsiGen R) (PsiGen n' : NSym R) = HBasis [n'] := by
    intro m
    induction m using Nat.strong_induction_on with
    | ind m ih =>
      intro n' hn'
      rw [PsiGen_eq_natCast_mul_HBasis_sub (R := R) n', map_sub, map_smul,
        lift_HBasis, List.map_singleton, List.prod_singleton, natCast_smul_invPsiGen, map_sum]
      have htail : (∑ i : Fin ((n' : ℕ) - 1),
            lift (invPsiGen R) ((HBasis [Nat.toPNat (i.val + 1) (Nat.succ_pos i.val)] : NSym R) *
              PsiGen (Nat.toPNat ((n' : ℕ) - (i.val + 1)) (by omega)))) =
          ∑ i : Fin ((n' : ℕ) - 1),
            invPsiGen R (Nat.toPNat (i.val + 1) (Nat.succ_pos i.val)) *
              HBasis [Nat.toPNat ((n' : ℕ) - (i.val + 1)) (by omega)] := by
        refine Finset.sum_congr rfl fun i _ ↦ ?_
        rw [map_mul, lift_HBasis, List.map_singleton, List.prod_singleton,
          ih ((n' : ℕ) - (i.val + 1)) (by have := n'.pos; omega)
            (Nat.toPNat ((n' : ℕ) - (i.val + 1)) (by omega)) rfl]
      rw [htail, add_sub_cancel_right]
  exact hnat (n : ℕ) n rfl

/-- Over a commutative $\mathbb{Q}$-algebra $R$, `NSym.psiAlgHom R` is an $R$-algebra
automorphism of `NSym R` sending $H_\alpha \mapsto \Psi_\alpha$. -/
noncomputable def psiAlgEquiv : NSym R ≃ₐ[R] NSym R :=
  AlgEquiv.ofAlgHom (psiAlgHom R) (lift (invPsiGen R))
    (algHom_ext fun n ↦ by
      simp only [AlgHom.comp_apply, AlgHom.id_apply, psiAlgHom_def, lift_HBasis,
        List.map_singleton, List.prod_singleton]
      exact psiAlgHom_invPsiGen R n)
    (algHom_ext fun n ↦ by
      simp only [AlgHom.comp_apply, AlgHom.id_apply, psiAlgHom_def, lift_HBasis,
        List.map_singleton, List.prod_singleton]
      exact lift_invPsiGen_PsiGen R n)

@[simp, grind =] theorem psiAlgEquiv_apply (f : NSym R) :
    psiAlgEquiv R f = psiAlgHom R f := by
  rw [psiAlgEquiv, AlgEquiv.ofAlgHom_apply]

theorem psiAlgEquiv_HBasis (α : List ℕ+) :
    psiAlgEquiv R (HBasis α : NSym R) = PsiBasis α := by
  rw [psiAlgEquiv_apply, psiAlgHom_HBasis]

@[simp, grind =] theorem psiAlgEquiv_symm_PsiBasis (α : List ℕ+) :
    (psiAlgEquiv R).symm (PsiBasis α : NSym R) = HBasis α := by
  rw [AlgEquiv.symm_apply_eq, psiAlgEquiv_HBasis]

@[simp, grind =] theorem psiAlgEquiv_symm_PsiGen (n : ℕ+) :
    (psiAlgEquiv R).symm (PsiGen n : NSym R) = HBasis [n] := by
  rw [← PsiBasis_singleton, psiAlgEquiv_symm_PsiBasis]

/-- Over a commutative $\mathbb{Q}$-algebra $R$, the power-sum basis
$\{\Psi_\alpha\}_{\alpha \in \mathrm{Comp}}$ as a free $R$-module basis of `NSym R`. -/
noncomputable def basisPsi : Module.Basis (List ℕ+) R (NSym R) :=
  (basisH R).map (psiAlgEquiv R).toLinearEquiv

@[simp, grind =] theorem basisPsi_apply (α : List ℕ+) :
    basisPsi R α = PsiBasis α := by
  simp [basisPsi]

/-- Over a commutative $\mathbb{Q}$-algebra $R$, the coordinate functional extracting the
coefficient of $\Psi_\alpha$. -/
noncomputable def coeffPsi (α : List ℕ+) : NSym R →ₗ[R] R := (basisPsi R).coord α

/-- Definitional expansion of `NSym.coeffPsi`. -/
theorem coeffPsi_def (α : List ℕ+) (f : NSym R) :
    coeffPsi R α f = (basisPsi R).repr f α := by
  rw [coeffPsi, Module.Basis.coord_apply]

@[simp, grind =] theorem coeffPsi_eq_coeffH_symm (α : List ℕ+) (f : NSym R) :
    coeffPsi R α f = coeffH α ((psiAlgEquiv R).symm f) := by
  rw [coeffPsi_def, basisPsi, Module.Basis.map_repr, LinearEquiv.trans_apply]
  exact basisH_repr_apply ((psiAlgEquiv R).symm f) α

theorem coeffPsi_PsiBasis (α β : List ℕ+) :
    coeffPsi R α (PsiBasis β : NSym R) = if β = α then 1 else 0 := by
  rw [coeffPsi_eq_coeffH_symm, psiAlgEquiv_symm_PsiBasis, coeffH_HBasis]

theorem coeffPsi_PsiGen (α : List ℕ+) (n : ℕ+) :
    coeffPsi R α (PsiGen n : NSym R) = if [n] = α then 1 else 0 := by
  rw [← PsiBasis_singleton, coeffPsi_PsiBasis]

variable {R} in
/-- Two elements of `NSym R` coincide iff all their `coeffPsi` coordinates match. -/
theorem ext_coeffPsi {f g : NSym R} (h : ∀ α : List ℕ+, coeffPsi R α f = coeffPsi R α g) :
    f = g :=
  (psiAlgEquiv R).symm.injective (ext_coeffH fun α ↦ by
    simpa only [coeffPsi_eq_coeffH_symm] using h α)

/-- Every element of `NSym R` expands finitely in the $\Psi$-basis with coefficients `coeffPsi`. -/
theorem eq_sum_coeffPsi_smul_PsiBasis (f : NSym R) :
    f = ∑ α ∈ ((basisPsi R).repr f).support, coeffPsi R α f • PsiBasis α := by
  conv_lhs => rw [← (basisPsi R).linearCombination_repr f]
  rw [Finsupp.linearCombination_apply, Finsupp.sum]
  refine Finset.sum_congr rfl fun α _ ↦ ?_
  rw [← coeffPsi_def, basisPsi_apply]

/-- The $\Psi_\alpha$ are $R$-linearly independent in `NSym R`. -/
theorem linearIndependent_PsiBasis : LinearIndependent R (PsiBasis (R := R)) := by
  have h : (PsiBasis (R := R)) = ⇑(basisPsi R) := funext fun α ↦ (basisPsi_apply R α).symm
  rw [h]
  exact (basisPsi R).linearIndependent

/-- The $\Psi_\alpha$ span `NSym R` as an $R$-module. -/
theorem span_PsiBasis : Submodule.span R (Set.range (PsiBasis (R := R))) = ⊤ := by
  have h : (PsiBasis (R := R)) = ⇑(basisPsi R) := funext fun α ↦ (basisPsi_apply R α).symm
  rw [h]
  exact (basisPsi R).span_eq

/-- Canonical $R$-algebra isomorphism `FreeAlgebra R ℕ+ ≃ₐ[R] NSym R` identifying the free
generators with $H_n$ ($n \in \mathbb{N}_+$). -/
noncomputable def freeAlgebraEquivH (S : Type*) [CommSemiring S] :
    FreeAlgebra S ℕ+ ≃ₐ[S] NSym S :=
  FreeAlgebra.equivMonoidAlgebraFreeMonoid

@[simp, grind =] theorem freeAlgebraEquivH_iota (S : Type*) [CommSemiring S] (n : ℕ+) :
    freeAlgebraEquivH S (FreeAlgebra.ι S n) = HBasis [n] := by
  rw [freeAlgebraEquivH, FreeAlgebra.equivMonoidAlgebraFreeMonoid]
  simp [HBasis_def, MonoidAlgebra.of_apply]

/-- Over a commutative $\mathbb{Q}$-algebra $R$, the canonical $R$-algebra isomorphism
`FreeAlgebra R ℕ+ ≃ₐ[R] NSym R` sending `FreeAlgebra.ι R n ↦ PsiGen n`. -/
noncomputable def freeAlgebraEquivPsi : FreeAlgebra R ℕ+ ≃ₐ[R] NSym R :=
  (freeAlgebraEquivH R).trans (psiAlgEquiv R)

@[simp, grind =] theorem freeAlgebraEquivPsi_iota (n : ℕ+) :
    freeAlgebraEquivPsi R (FreeAlgebra.ι R n) = PsiGen n := by
  rw [freeAlgebraEquivPsi, AlgEquiv.trans_apply, freeAlgebraEquivH_iota, psiAlgEquiv_HBasis,
    PsiBasis_singleton]

@[simp, grind =] theorem freeAlgebraEquivPsi_list_prod (α : List ℕ+) :
    freeAlgebraEquivPsi R (α.map (FreeAlgebra.ι R)).prod = PsiBasis α := by
  rw [map_list_prod, List.map_map, PsiBasis_def]
  simp only [Function.comp_def, freeAlgebraEquivPsi_iota]

@[simp, grind =] theorem freeAlgebraEquivPsi_symm_PsiBasis (α : List ℕ+) :
    (freeAlgebraEquivPsi R).symm (PsiBasis α : NSym R) = (α.map (FreeAlgebra.ι R)).prod := by
  rw [AlgEquiv.symm_apply_eq, freeAlgebraEquivPsi_list_prod]

end PsiBasisSection

/-! ### Weight Homogeneity and Triangular Homogeneous Free Generators -/

section TriangularGenerators

variable {R : Type*} [CommRing R]

private def partitionCast {m n : ℕ} (h : m = n) (μ : m.Partition) : n.Partition :=
  h ▸ μ

private lemma partitionCast_parts {m n : ℕ} (h : m = n) (μ : m.Partition) :
    (partitionCast h μ).parts = μ.parts := by
  subst h
  rfl

private lemma stablePsumPart_cast {S : Type*} [CommSemiring S] {m n : ℕ} (h : m = n)
    (μ : m.Partition) :
    (DirectSum.of (fun k ↦ ↥(stableSymmetricSubmodule S k)) m (stablePsumPart S μ) :
        SymmetricFunction S) =
      DirectSum.of _ n (stablePsumPart S (partitionCast h μ)) := by
  subst h
  rfl

private lemma partitionCast_eq_indiscrete_iff {n : ℕ+} {α : List ℕ+} (h : compWeight α = (n : ℕ)) :
    partitionCast h (partitionOfComp α) = Nat.Partition.indiscrete (n : ℕ) ↔ α = [n] := by
  rw [← partitionOfComp_parts_eq_singleton_iff (n := n) (α := α)]
  constructor
  · intro heq
    have hp := congrArg Nat.Partition.parts heq
    rw [Nat.Partition.indiscrete_parts n.ne_zero, partitionCast_parts] at hp
    exact hp
  · intro hp
    apply Nat.Partition.ext
    rw [Nat.Partition.indiscrete_parts n.ne_zero, partitionCast_parts]
    exact hp

/-- An element $f \in \mathrm{NSym}(R)$ is homogeneous of weight $n$ if every composition $\alpha$
with $[H_\alpha](f) \ne 0$ satisfies $|\alpha| = n$. -/
def IsHomogeneous (n : ℕ) (f : NSym R) : Prop :=
  ∀ α : List ℕ+, coeffH α f ≠ 0 → compWeight α = n

/-- Definitional expansion of `NSym.IsHomogeneous`. -/
theorem isHomogeneous_def (n : ℕ) (f : NSym R) :
    IsHomogeneous n f = ∀ α : List ℕ+, coeffH α f ≠ 0 → compWeight α = n := (rfl)

theorem isHomogeneous_zero (n : ℕ) : IsHomogeneous n (0 : NSym R) := by
  intro α h
  simp at h

theorem IsHomogeneous.add {n : ℕ} {f g : NSym R} (hf : IsHomogeneous n f)
    (hg : IsHomogeneous n g) : IsHomogeneous n (f + g) := by
  intro α h
  rw [map_add] at h
  by_contra hne
  have h1 : coeffH α f = 0 := by_contra fun hnz ↦ hne (hf α hnz)
  have h2 : coeffH α g = 0 := by_contra fun hnz ↦ hne (hg α hnz)
  exact h (by rw [h1, h2, add_zero])

theorem IsHomogeneous.sub {n : ℕ} {f g : NSym R} (hf : IsHomogeneous n f)
    (hg : IsHomogeneous n g) : IsHomogeneous n (f - g) := by
  intro α h
  rw [map_sub] at h
  by_contra hne
  have h1 : coeffH α f = 0 := by_contra fun hnz ↦ hne (hf α hnz)
  have h2 : coeffH α g = 0 := by_contra fun hnz ↦ hne (hg α hnz)
  exact h (by rw [h1, h2, sub_zero])

theorem IsHomogeneous.smul {n : ℕ} (c : R) {f : NSym R} (hf : IsHomogeneous n f) :
    IsHomogeneous n (c • f) := by
  intro α h
  rw [map_smul, smul_eq_mul] at h
  exact hf α (right_ne_zero_of_mul h)

theorem IsHomogeneous.sum {ι : Type*} (s : Finset ι) (n : ℕ) (f : ι → NSym R)
    (hf : ∀ i ∈ s, IsHomogeneous n (f i)) : IsHomogeneous n (∑ i ∈ s, f i) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp [isHomogeneous_zero]
  | insert a s ha ih =>
    rw [Finset.sum_insert ha]
    exact (hf a (Finset.mem_insert_self a s)).add
      (ih fun i hi ↦ hf i (Finset.mem_insert_of_mem hi))

theorem isHomogeneous_HBasis (α : List ℕ+) :
    IsHomogeneous (compWeight α) (HBasis α : NSym R) := by
  intro β h
  rw [coeffH_HBasis] at h
  split_ifs at h with hEq
  · subst hEq; rfl
  · exact absurd rfl h

theorem IsHomogeneous.mul {m n : ℕ} {f g : NSym R} (hf : IsHomogeneous m f)
    (hg : IsHomogeneous n g) : IsHomogeneous (m + n) (f * g) := by
  rw [eq_sum_coeffH_smul_HBasis f, eq_sum_coeffH_smul_HBasis g, Finset.sum_mul]
  refine IsHomogeneous.sum _ _ _ fun α hα ↦ ?_
  rw [Finset.mul_sum]
  refine IsHomogeneous.sum _ _ _ fun β hβ ↦ ?_
  rw [smul_mul_smul_comm, HBasis_mul]
  have hα' : coeffH α f ≠ 0 := by
    simpa [basisH_repr_apply] using Finsupp.mem_support_iff.mp hα
  have hβ' : coeffH β g ≠ 0 := by
    simpa [basisH_repr_apply] using Finsupp.mem_support_iff.mp hβ
  rw [← hf α hα', ← hg β hβ', ← compWeight_append]
  exact (isHomogeneous_HBasis (α ++ β)).smul _

theorem isHomogeneous_RBasis (α : List ℕ+) :
    IsHomogeneous (compWeight α) (RBasis α : NSym R) := by
  rw [RBasis_def]
  refine IsHomogeneous.sum _ _ _ fun S _ ↦ ?_
  rw [← compWeight_coarsenComp α S]
  exact (isHomogeneous_HBasis (coarsenComp α S)).smul _

theorem isHomogeneous_PsiGen (n : ℕ+) :
    IsHomogeneous (n : ℕ) (PsiGen n : NSym R) := by
  rw [PsiGen_def]
  refine IsHomogeneous.sum _ _ _ fun i _ ↦ ?_
  have hr : IsHomogeneous (compWeight (hookComp n i)) (RBasis (hookComp n i) : NSym R) :=
    isHomogeneous_RBasis (hookComp n i)
  rw [compWeight_hookComp n i] at hr
  exact hr.smul _

theorem isHomogeneous_PsiBasis (α : List ℕ+) :
    IsHomogeneous (compWeight α) (PsiBasis α : NSym R) := by
  induction α with
  | nil => simpa using isHomogeneous_HBasis ([] : List ℕ+)
  | cons a α ih =>
    rw [PsiBasis_cons, compWeight_cons]
    exact (isHomogeneous_PsiGen a).mul ih

private lemma freeAlgebra_lift_list_prod_congr {S : Type*} [Semiring S] [Algebra R S]
    (α : List ℕ+) (n : ℕ+) (hα : ∀ a ∈ α, a < n) (f g : ℕ+ → S)
    (hfg : ∀ k : ℕ+, k < n → f k = g k) :
    FreeAlgebra.lift R f (α.map (FreeAlgebra.ι R)).prod =
      FreeAlgebra.lift R g (α.map (FreeAlgebra.ι R)).prod := by
  rw [map_list_prod, map_list_prod, List.map_map, List.map_map]
  congr 1
  refine List.map_congr_left fun a ha ↦ ?_
  simp only [Function.comp_apply, FreeAlgebra.lift_ι_apply]
  exact hfg a (hα a ha)

private lemma freeAlgebra_lift_eq_of_comps {S : Type*} [Semiring S] [Algebra R S]
    (p : FreeAlgebra R ℕ+) (n : ℕ+)
    (hp : ∃ (s : Finset (List ℕ+)) (c : List ℕ+ → R),
      (∀ α ∈ s, ∀ a ∈ α, a < n) ∧
        p = ∑ α ∈ s, c α • (α.map (FreeAlgebra.ι R)).prod)
    (f g : ℕ+ → S) (hfg : ∀ k : ℕ+, k < n → f k = g k) :
    FreeAlgebra.lift R f p = FreeAlgebra.lift R g p := by
  rcases hp with ⟨s, c, hs, rfl⟩
  simp only [map_sum, map_smul]
  refine Finset.sum_congr rfl fun α hα ↦ ?_
  rw [freeAlgebra_lift_list_prod_congr α n (hs α hα) f g hfg]

private lemma lt_of_mem_erase_compsOfWeight {n : ℕ+} {α : List ℕ+}
    (hα : α ∈ (compsOfWeight (n : ℕ)).erase [n]) : ∀ a ∈ α, a < n := by
  intro a ha
  have hne : α ≠ [n] := (Finset.mem_erase.mp hα).1
  have hw : compWeight α = (n : ℕ) := mem_compsOfWeight_iff.mp (Finset.mem_erase.mp hα).2
  change (a : ℕ) < (n : ℕ)
  by_contra! hge
  obtain ⟨l₁, l₂, rfl⟩ := List.append_of_mem ha
  have hw' : compWeight l₁ + (a : ℕ) + compWeight l₂ = (n : ℕ) := by
    simpa [compWeight_append, compWeight_cons, add_assoc] using hw
  have ha_eq : a = n := PNat.eq (by omega)
  have h1 : compWeight l₁ = 0 := by omega
  have h2 : compWeight l₂ = 0 := by omega
  rw [compWeight_eq_zero_iff] at h1 h2
  subst h1 h2 ha_eq
  exact hne rfl

variable [Algebra ℚ R]

private lemma isHomogeneous_invPsiGen (n : ℕ+) :
    IsHomogeneous (n : ℕ) (invPsiGen R n) := by
  have hnat : ∀ (m : ℕ) (n' : ℕ+), (n' : ℕ) = m →
      IsHomogeneous (n' : ℕ) (invPsiGen R n') := by
    intro m
    induction m using Nat.strong_induction_on with
    | ind m ih =>
      intro n' hn'
      rw [invPsiGen_eq]
      refine IsHomogeneous.smul _ ?_
      have hh0 : IsHomogeneous (n' : ℕ) (HBasis [n'] : NSym R) := by
        simpa [compWeight_singleton] using isHomogeneous_HBasis (R := R) [n']
      refine hh0.add ?_
      refine IsHomogeneous.sum _ _ _ fun i _ ↦ ?_
      have h1 : IsHomogeneous (i.val + 1)
          (invPsiGen R (Nat.toPNat (i.val + 1) (Nat.succ_pos i.val))) :=
        ih (i.val + 1) (by have := n'.pos; omega)
          (Nat.toPNat (i.val + 1) (Nat.succ_pos i.val)) rfl
      have h2_raw : IsHomogeneous
          (compWeight [Nat.toPNat ((n' : ℕ) - (i.val + 1)) (by omega)])
          (HBasis [Nat.toPNat ((n' : ℕ) - (i.val + 1)) (by omega)] : NSym R) :=
        isHomogeneous_HBasis (R := R) [Nat.toPNat ((n' : ℕ) - (i.val + 1)) (by omega)]
      have h2 : IsHomogeneous ((n' : ℕ) - (i.val + 1))
          (HBasis [Nat.toPNat ((n' : ℕ) - (i.val + 1)) (by omega)] : NSym R) := by
        rwa [compWeight_singleton, Nat.toPNat, PNat.mk_coe] at h2_raw
      have hmul := h1.mul h2
      rwa [show (i.val + 1) + ((n' : ℕ) - (i.val + 1)) = (n' : ℕ) by
        have hi := i.isLt
        have := n'.pos
        omega] at hmul
  exact hnat (n : ℕ) n rfl

private lemma isHomogeneous_psiAlgEquiv_symm {n : ℕ} {f : NSym R} (hf : IsHomogeneous n f) :
    IsHomogeneous n ((psiAlgEquiv R).symm f) := by
  rw [eq_sum_coeffH_smul_HBasis f, map_sum]
  refine IsHomogeneous.sum _ _ _ fun α hα ↦ ?_
  rw [map_smul]
  have hα' : coeffH α f ≠ 0 := by
    simpa [basisH_repr_apply] using Finsupp.mem_support_iff.mp hα
  have hw : compWeight α = n := hf α hα'
  refine IsHomogeneous.smul _ ?_
  rw [← hw]
  change IsHomogeneous (compWeight α) (lift (invPsiGen R) (HBasis α : NSym R))
  rw [lift_HBasis]
  clear hα hα' hw
  induction α with
  | nil => simpa using isHomogeneous_HBasis ([] : List ℕ+)
  | cons a α ih =>
    rw [List.map_cons, List.prod_cons, compWeight_cons]
    exact (isHomogeneous_invPsiGen a).mul ih

/-- If $f \in \mathrm{NSym}(R)$ is homogeneous of weight $n$, every composition $\alpha$ with
$[\Psi_\alpha](f) \ne 0$ satisfies $|\alpha| = n$. -/
theorem compWeight_eq_of_coeffPsi_ne_zero {n : ℕ} {f : NSym R} (hf : IsHomogeneous n f)
    {α : List ℕ+} (hα : coeffPsi R α f ≠ 0) : compWeight α = n := by
  rw [coeffPsi_eq_coeffH_symm] at hα
  exact isHomogeneous_psiAlgEquiv_symm hf α hα

/-- Expanding a weight-$n$ homogeneous element $f \in \mathrm{NSym}(R)$ over `compsOfWeight n` in
the $\Psi$-basis. -/
theorem eq_sum_compsOfWeight_coeffPsi_smul_PsiBasis {n : ℕ} {f : NSym R}
    (hf : IsHomogeneous n f) :
    f = ∑ α ∈ compsOfWeight n, coeffPsi R α f • PsiBasis α := by
  conv_lhs => rw [eq_sum_coeffPsi_smul_PsiBasis R f]
  refine Finset.sum_subset ?_ ?_
  · intro α hα
    rw [mem_compsOfWeight_iff]
    refine compWeight_eq_of_coeffPsi_ne_zero hf ?_
    rw [coeffPsi_def]
    exact Finsupp.mem_support_iff.mp hα
  · intro α _ hnot
    have hz : coeffPsi R α f = 0 := by
      rw [coeffPsi_def]
      exact Finsupp.notMem_support_iff.mp hnot
    rw [hz, zero_smul]

/-- For a weight-$n$ homogeneous element $f \in \mathrm{NSym}(R)$ ($n \in \mathbb{N}_+$), the
coefficient of $\Psi_{[n]}$ in $f$ equals the coefficient of $p_{(n)}$ in $\chi(f)$. -/
theorem coeffPsi_singleton_eq_stablePsumBasis_repr {n : ℕ+} {f : NSym R}
    (hf : IsHomogeneous (n : ℕ) f) :
    coeffPsi R [n] f =
      (stablePsumBasis R (n : ℕ)).repr (forgetToSym R f (n : ℕ))
        (Nat.Partition.indiscrete (n : ℕ)) := by
  let φ : NSym R →ₗ[R] R :=
    ((stablePsumBasis R (n : ℕ)).coord (Nat.Partition.indiscrete (n : ℕ))).comp
      ((DirectSum.component R ℕ (fun m ↦ ↥(stableSymmetricSubmodule R m)) (n : ℕ)).comp
        (forgetToSym R).toLinearMap)
  change coeffPsi R [n] f = φ f
  conv_rhs => rw [eq_sum_compsOfWeight_coeffPsi_smul_PsiBasis hf]
  rw [map_sum]
  have hterm : ∀ α ∈ compsOfWeight (n : ℕ),
      φ (coeffPsi R α f • PsiBasis α) = if α = [n] then coeffPsi R [n] f else 0 := by
    intro α hα
    have hw : compWeight α = (n : ℕ) := mem_compsOfWeight_iff.mp hα
    rw [map_smul, smul_eq_mul]
    have hφ : φ (PsiBasis α : NSym R) = if α = [n] then 1 else 0 := by
      change (stablePsumBasis R (n : ℕ)).repr (forgetToSym R (PsiBasis α : NSym R) (n : ℕ))
        (Nat.Partition.indiscrete (n : ℕ)) = _
      rw [forgetToSym_PsiBasis, stablePsumPart_cast hw, DirectSum.of_eq_same,
        stablePsumBasis_repr_stablePsumPart, Finsupp.single_apply]
      exact if_congr (eq_comm.trans (partitionCast_eq_indiscrete_iff hw)) rfl rfl
    rw [hφ]
    split_ifs with heq
    · rw [heq, mul_one]
    · rw [mul_zero]
  rw [Finset.sum_congr rfl hterm, Finset.sum_ite_eq']
  have hmem : [n] ∈ compsOfWeight (n : ℕ) := by
    rw [mem_compsOfWeight_iff, compWeight_singleton]
  simp [hmem]

private noncomputable def triangularDecompNC (x : ℕ+ → NSym R) (n : ℕ+) :
    R × FreeAlgebra R ℕ+ :=
  let c : R := coeffPsi R [n] (x n)
  let r : FreeAlgebra R ℕ+ :=
    ∑ α ∈ (compsOfWeight (n : ℕ)).erase [n],
      coeffPsi R α (x n) • (α.map (FreeAlgebra.ι R)).prod
  (c, r)

private lemma triangularDecompNC_eq (x : ℕ+ → NSym R)
    (hx_hom : ∀ n : ℕ+, IsHomogeneous (n : ℕ) (x n)) (n : ℕ+) :
    (freeAlgebraEquivPsi R).symm (x n) =
      (triangularDecompNC x n).1 • FreeAlgebra.ι R n + (triangularDecompNC x n).2 := by
  have hx_exp : x n = ∑ α ∈ compsOfWeight (n : ℕ), coeffPsi R α (x n) • PsiBasis α :=
    eq_sum_compsOfWeight_coeffPsi_smul_PsiBasis (hx_hom n)
  have hsymm := congrArg (freeAlgebraEquivPsi R).symm hx_exp
  rw [map_sum] at hsymm
  simp only [map_smul, freeAlgebraEquivPsi_symm_PsiBasis] at hsymm
  have hmem : [n] ∈ compsOfWeight (n : ℕ) := by
    rw [mem_compsOfWeight_iff, compWeight_singleton]
  rw [hsymm, ← Finset.add_sum_erase _ _ hmem]
  simp [triangularDecompNC]

private noncomputable def triangularInvGenNC (x : ℕ+ → NSym R)
    (hx_unit : ∀ n : ℕ+, IsUnit (coeffPsi R [n] (x n))) : ℕ+ → FreeAlgebra R ℕ+
  | n =>
    ((hx_unit n).unit⁻¹ : Rˣ) •
      (FreeAlgebra.ι R n -
        FreeAlgebra.lift R (fun k : ℕ+ ↦ if k < n then triangularInvGenNC x hx_unit k else 0)
          (triangularDecompNC x n).2)
termination_by n => (n : ℕ)

private lemma triangularInvGenNC_eq (x : ℕ+ → NSym R)
    (hx_unit : ∀ n : ℕ+, IsUnit (coeffPsi R [n] (x n))) (n : ℕ+) :
    triangularInvGenNC x hx_unit n =
      (↑((hx_unit n).unit⁻¹) : R) •
        (FreeAlgebra.ι R n -
          FreeAlgebra.lift R (fun k : ℕ+ ↦ if k < n then triangularInvGenNC x hx_unit k else 0)
            (triangularDecompNC x n).2) := by
  conv_lhs => rw [triangularInvGenNC]
  rfl

private lemma triangularGenNC_comp_aux (x : ℕ+ → NSym R)
    (hx_hom : ∀ n : ℕ+, IsHomogeneous (n : ℕ) (x n))
    (hx_unit : ∀ n : ℕ+, IsUnit (coeffPsi R [n] (x n))) :
    let q : ℕ+ → FreeAlgebra R ℕ+ := fun n ↦ (freeAlgebraEquivPsi R).symm (x n)
    let f : FreeAlgebra R ℕ+ →ₐ[R] FreeAlgebra R ℕ+ := FreeAlgebra.lift R q
    let g : FreeAlgebra R ℕ+ →ₐ[R] FreeAlgebra R ℕ+ :=
      FreeAlgebra.lift R (triangularInvGenNC x hx_unit)
    f.comp g = AlgHom.id R (FreeAlgebra R ℕ+) ∧
      g.comp f = AlgHom.id R (FreeAlgebra R ℕ+) := by
  intro q f g
  have hdecomp_mem : ∀ n : ℕ+, ∃ (s : Finset (List ℕ+)) (c : List ℕ+ → R),
      (∀ α ∈ s, ∀ a ∈ α, a < n) ∧
        (triangularDecompNC x n).2 = ∑ α ∈ s, c α • (α.map (FreeAlgebra.ι R)).prod :=
    fun n ↦ ⟨(compsOfWeight (n : ℕ)).erase [n], fun α ↦ coeffPsi R α (x n),
      fun α hα ↦ lt_of_mem_erase_compsOfWeight hα, rfl⟩
  have hid_lift : FreeAlgebra.lift R (FreeAlgebra.ι R : ℕ+ → FreeAlgebra R ℕ+) =
      AlgHom.id R (FreeAlgebra R ℕ+) :=
    FreeAlgebra.hom_ext (funext fun k ↦ by simp)
  constructor
  · refine FreeAlgebra.hom_ext (funext fun n ↦ ?_)
    change (f.comp g) (FreeAlgebra.ι R n) = FreeAlgebra.ι R n
    have hnat : ∀ (m : ℕ) (n' : ℕ+), (n' : ℕ) = m →
        (f.comp g) (FreeAlgebra.ι R n') = FreeAlgebra.ι R n' := by
      intro m
      induction m using Nat.strong_induction_on with
      | ind m ih =>
        intro n' hn'
        simp only [AlgHom.comp_apply, f, g]
        rw [FreeAlgebra.lift_ι_apply, triangularInvGenNC_eq]
        set r := (triangularDecompNC x n').2
        simp only [map_smul, map_sub, FreeAlgebra.lift_ι_apply]
        have hcomp_lift : (FreeAlgebra.lift R q).comp
            (FreeAlgebra.lift R (fun k : ℕ+ ↦
              if k < n' then triangularInvGenNC x hx_unit k else 0)) =
            FreeAlgebra.lift R (fun k : ℕ+ ↦
              FreeAlgebra.lift R q (if k < n' then triangularInvGenNC x hx_unit k else 0)) :=
          FreeAlgebra.hom_ext (funext fun k ↦ by simp)
        have heval : FreeAlgebra.lift R q (FreeAlgebra.lift R (fun k : ℕ+ ↦
            if k < n' then triangularInvGenNC x hx_unit k else 0) r) = r := by
          change ((FreeAlgebra.lift R q).comp (FreeAlgebra.lift R _)) r = r
          rw [hcomp_lift]
          have heta : r = FreeAlgebra.lift R (FreeAlgebra.ι R) r := by
            rw [hid_lift]
            rfl
          conv_rhs => rw [heta]
          refine freeAlgebra_lift_eq_of_comps r n' (hdecomp_mem n') _ _ fun k hkn ↦ ?_
          rw [ite_eq_left hkn]
          simpa [f, g] using ih (k : ℕ) (hn' ▸ hkn) k rfl
        rw [heval]
        have hq : q n' = (triangularDecompNC x n').1 • FreeAlgebra.ι R n' + r :=
          triangularDecompNC_eq x hx_hom n'
        rw [hq, add_sub_cancel_right, smul_smul]
        have hmul : (↑((hx_unit n').unit⁻¹) : R) * (triangularDecompNC x n').1 = 1 := by
          change (↑((hx_unit n').unit⁻¹) : R) * ((hx_unit n').unit : R) = 1
          rw [← Units.val_mul, inv_mul_cancel, Units.val_one]
        rw [hmul, one_smul]
    exact hnat (n : ℕ) n rfl
  · refine FreeAlgebra.hom_ext (funext fun n ↦ ?_)
    change g (f (FreeAlgebra.ι R n)) = FreeAlgebra.ι R n
    simp only [f, g]
    rw [FreeAlgebra.lift_ι_apply]
    set r := (triangularDecompNC x n).2
    have hq : q n = (triangularDecompNC x n).1 • FreeAlgebra.ι R n + r :=
      triangularDecompNC_eq x hx_hom n
    rw [hq, map_add, map_smul, FreeAlgebra.lift_ι_apply]
    have heval : FreeAlgebra.lift R (triangularInvGenNC x hx_unit) r =
        FreeAlgebra.lift R (fun k : ℕ+ ↦
          if k < n then triangularInvGenNC x hx_unit k else 0) r :=
      freeAlgebra_lift_eq_of_comps r n (hdecomp_mem n) _ _ fun k hk ↦ (ite_eq_left hk).symm
    rw [heval, triangularInvGenNC_eq, smul_smul]
    have hmul : (triangularDecompNC x n).1 * (↑((hx_unit n).unit⁻¹) : R) = 1 := by
      change ((hx_unit n).unit : R) * (↑((hx_unit n).unit⁻¹) : R) = 1
      rw [← Units.val_mul, mul_inv_cancel, Units.val_one]
    rw [hmul, one_smul, sub_add_cancel]

/-- **Triangular homogeneous free generator equivalence in `NSym R`**: over a commutative
$\mathbb{Q}$-algebra $R$, any family $(x_n)_{n \in \mathbb{N}_+}$ with each $x_n$ homogeneous of
weight $n$ and unit $\Psi_{[n]}$-coefficient gives an $R$-algebra isomorphism
$\mathrm{FreeAlgebra}\,R\,\mathbb{N}_+ \xrightarrow{\sim} \mathrm{NSym}(R)$ sending
$\iota(n) \mapsto x_n$. -/
noncomputable def triangularGenAlgEquiv (x : ℕ+ → NSym R)
    (hx_hom : ∀ n : ℕ+, IsHomogeneous (n : ℕ) (x n))
    (hx_unit : ∀ n : ℕ+, IsUnit (coeffPsi R [n] (x n))) :
    FreeAlgebra R ℕ+ ≃ₐ[R] NSym R :=
  let h := triangularGenNC_comp_aux x hx_hom hx_unit
  (AlgEquiv.ofAlgHom (FreeAlgebra.lift R fun n ↦ (freeAlgebraEquivPsi R).symm (x n))
    (FreeAlgebra.lift R (triangularInvGenNC x hx_unit)) h.1 h.2).trans
    (freeAlgebraEquivPsi R)

@[simp, grind =] theorem triangularGenAlgEquiv_apply (x : ℕ+ → NSym R)
    (hx_hom : ∀ n : ℕ+, IsHomogeneous (n : ℕ) (x n))
    (hx_unit : ∀ n : ℕ+, IsUnit (coeffPsi R [n] (x n)))
    (p : FreeAlgebra R ℕ+) :
    triangularGenAlgEquiv x hx_hom hx_unit p = FreeAlgebra.lift R x p := by
  rw [triangularGenAlgEquiv, AlgEquiv.trans_apply, AlgEquiv.ofAlgHom_apply]
  change (freeAlgebraEquivPsi R).toAlgHom
    (FreeAlgebra.lift R (fun n ↦ (freeAlgebraEquivPsi R).symm (x n)) p) = _
  rw [← AlgHom.comp_apply]
  exact DFunLike.congr_fun (FreeAlgebra.hom_ext (funext fun n ↦ by simp)) p

/-- Any triangular homogeneous generator family in `NSym R` is noncommutatively algebraically
independent over $R$: the evaluation homomorphism `FreeAlgebra.lift R x` is injective. -/
theorem freeAlgebra_lift_injective_of_triangularGen (x : ℕ+ → NSym R)
    (hx_hom : ∀ n : ℕ+, IsHomogeneous (n : ℕ) (x n))
    (hx_unit : ∀ n : ℕ+, IsUnit (coeffPsi R [n] (x n))) :
    Function.Injective (FreeAlgebra.lift R x) := by
  have heq : FreeAlgebra.lift R x = (triangularGenAlgEquiv x hx_hom hx_unit).toAlgHom :=
    AlgHom.ext fun p ↦ (triangularGenAlgEquiv_apply x hx_hom hx_unit p).symm
  rw [heq]
  exact (triangularGenAlgEquiv x hx_hom hx_unit).injective

/-- Any triangular homogeneous generator family generates `NSym R` as an $R$-algebra. -/
theorem adjoin_range_of_triangularGen (x : ℕ+ → NSym R)
    (hx_hom : ∀ n : ℕ+, IsHomogeneous (n : ℕ) (x n))
    (hx_unit : ∀ n : ℕ+, IsUnit (coeffPsi R [n] (x n))) :
    Algebra.adjoin R (Set.range x) = ⊤ := by
  rw [Algebra.adjoin_range_eq_range_freeAlgebra_lift, eq_top_iff]
  intro y _
  obtain ⟨p, rfl⟩ := (triangularGenAlgEquiv x hx_hom hx_unit).surjective y
  exact ⟨p, (triangularGenAlgEquiv_apply x hx_hom hx_unit p).symm⟩

end TriangularGenerators

section Witnesses

/-- Sharpness over $\mathbb{Z}$: without inverting positive integers,
$\{\Psi_n\}_{n \in \mathbb{N}_+}$ does not generate `NSym ℤ`; specifically
$H_{[2]} \notin \mathbb{Z}\langle \Psi_1, \Psi_2, \dots \rangle$. -/
theorem HBasis_two_notMem_adjoin_PsiGen_int :
    (HBasis [(2 : ℕ+)] : NSym ℤ) ∉
      Algebra.adjoin ℤ (Set.range (PsiGen (R := ℤ))) := by
  intro hmem
  have himg : forgetToSym ℤ (HBasis [(2 : ℕ+)] : NSym ℤ) ∈
      Subalgebra.map (forgetToSym ℤ) (Algebra.adjoin ℤ (Set.range (PsiGen (R := ℤ)))) :=
    ⟨HBasis [(2 : ℕ+)], hmem, rfl⟩
  rw [forgetToSym_HBasis_singleton, AlgHom.map_adjoin, ← Set.range_comp] at himg
  have heq : (⇑(forgetToSym ℤ) ∘ PsiGen (R := ℤ)) =
      fun n : ℕ+ ↦ (DirectSum.of (fun m ↦ ↥(stableSymmetricSubmodule ℤ m))
        (n : ℕ) (stablePsum ℤ n.ne_zero) : SymmetricFunction ℤ) :=
    funext fun n ↦ forgetToSym_PsiGen n
  rw [heq] at himg
  exact SymPowerSum.stableHsymm_two_notMem_adjoin_psum_int himg

end Witnesses

end NSym
