module

public import Mathlib.LinearAlgebra.Determinant
public import TauCeti.LinearAlgebra.Basis.LatticeOfMatrix

/-!
# Basis Families, Coordinate Matrix Constructions, and Rota's Basis Conjecture

This module develops unbundled basis families `Module.IsBasisFamily`, coordinate matrix vector and
basis reconstructions `Module.Basis.vecOfMatrix` and `Module.Basis.basisOfIsUnitDet`, and the
module formulations of Rota's Basis Conjecture (`Module.RotaBasisConjectureOn`,
`Module.RotaBasisConjectureFor`, `Module.RotaBasisConjecture`), together with transport invariance,
column-lattice identifications, determinantal criteria, low-order unconditional cases ($|\alpha| \le
1$ over semirings and $n = 2$ over fields), and the integral counterexample on $\mathbb{Z}^2$:

1. **Basis families and transport** (
 ):
   over any semiring $R$ and left $R$-module $V$, `Module.IsBasisFamily R v` characterizes linearly
   independent spanning families $v: \alpha \to V$, reconstructs bundled bases via
   `Module.IsBasisFamily.toBasis`, identifies basis families with underlying families of bundled
   bases (`Module.isBasisFamily_iff_exists_basis`), and proves two-way invariance under linear
   equivalences (`Module.isBasisFamily_map_iff`) and index bijections
   (`Module.isBasisFamily_comp_equiv_iff`), together with nontrivial positive and negative
   witnesses (`Module.isBasisFamily_piBasisFun`, `Module.isBasisFamily_piBasisFun_fin_two_rat`,
   `Module.not_isBasisFamily_zero`).
2. **Coordinate column families and determinantal criteria** (
 ): relative to a finite reference basis $e$,
   `Module.Basis.vecOfMatrix e M` reconstructs the column vector family of $M$ with coordinate
   and expansion formulas `Module.Basis.repr_vecOfMatrix` and `Module.Basis.vecOfMatrix_eq_sum`;
   over a commutative semiring, its coordinate matrix is $M$ (`Module.Basis.toMatrix_vecOfMatrix`)
   and its span coincides with `e.latticeOfMatrix M`
   (`Module.Basis.span_range_vecOfMatrix_eq_latticeOfMatrix`); over a commutative ring, basis
   families are characterized by unit determinants (`Module.Basis.isBasisFamily_iff_isUnit_det`,
   `Module.Basis.isBasisFamily_vecOfMatrix_iff`), reconstructing bundled bases via
   `Module.Basis.basisOfIsUnitDet` with coordinate matrix and determinant formulas
   `Module.Basis.toMatrix_basisOfIsUnitDet`, `Module.Basis.det_vecOfMatrix`, and
   `Module.Basis.det_basisOfIsUnitDet`.
3. **Rota's Basis Conjecture: invariance, low orders, and integral failure**
: formulates Rota's
   Basis Conjecture on an index type (`Module.RotaBasisConjectureOn`), at finite order $n$
   (`Module.RotaBasisConjectureFor`), and across all finite orders over a field
   (`Module.RotaBasisConjecture`); proves equivalence invariance
   (`Module.rotaBasisConjectureOn_congr`), unconditional validity on subsingleton index types and
   orders $n = 0, 1$ over any semiring (`Module.rotaBasisConjectureOn_of_subsingleton`,
   `Module.rotaBasisConjectureFor_zero`, `Module.rotaBasisConjectureFor_one`), unconditional
   validity at order $n = 2$ over any field (`Module.rotaBasisConjectureFor_two`,
   `Module.rotaBasisConjectureFor_fin_two_rat`), and failure at order $n = 2$ on $\mathbb{Z}^2$
   (`Module.not_rotaBasisConjectureFor_int_two`).

## Main declarations

* `Module.IsBasisFamily`, `Module.IsBasisFamily.toBasis`,
  `Module.isBasisFamily_iff_exists_basis`, `Module.isBasisFamily_map_iff`,
  `Module.isBasisFamily_comp_equiv_iff`: unbundled basis families, bundled basis reconstruction,
  and equivalence invariance over semirings.
* `Module.Basis.vecOfMatrix`, `Module.Basis.repr_vecOfMatrix`,
  `Module.Basis.vecOfMatrix_eq_sum`, `Module.Basis.toMatrix_vecOfMatrix`,
  `Module.Basis.span_range_vecOfMatrix_eq_latticeOfMatrix`: column vector family of a matrix
  relative to a finite basis and identification of its span with `Module.Basis.latticeOfMatrix`.
* `Module.Basis.isBasisFamily_iff_isUnit_det`, `Module.Basis.isBasisFamily_vecOfMatrix_iff`,
  `Module.Basis.det_vecOfMatrix`, `Module.Basis.basisOfIsUnitDet`,
  `Module.Basis.toMatrix_basisOfIsUnitDet`, `Module.Basis.det_basisOfIsUnitDet`: determinantal
  characterizations and bundled basis reconstruction over commutative rings.
* `Module.RotaBasisConjectureOn`, `Module.RotaBasisConjectureFor`, `Module.RotaBasisConjecture`,
  `Module.rotaBasisConjectureOn_congr`, `Module.rotaBasisConjectureOn_of_subsingleton`,
  `Module.rotaBasisConjectureFor_zero`, `Module.rotaBasisConjectureFor_one`,
  `Module.rotaBasisConjectureFor_two`, `Module.rotaBasisConjectureFor_fin_two_rat`,
  `Module.not_rotaBasisConjectureFor_int_two`: Rota's Basis Conjecture, transport invariance,
  low-order theorems, and integral counterexample.
-/

@[expose] public section

namespace Module

/-! ### 1. Basis families, transport invariance, and column vector reconstructions -/

section SemiringBasisFamily

variable {R : Type*} [Semiring R] {V : Type*} [AddCommMonoid V] [Module R V] {α : Type*}

variable (R) in
/-- An $\alpha$-indexed family of vectors $v : \alpha \to V$ in a left $R$-module $V$ over a
semiring $R$ is an $R$-*basis family* if it is $R$-linearly independent and its $R$-span is the
entire module $V$. -/
def IsBasisFamily (v : α → V) : Prop :=
  LinearIndependent R v ∧ Submodule.span R (Set.range v) = ⊤

/-- Explicit propositional definition of `Module.IsBasisFamily`. -/
lemma isBasisFamily_def (v : α → V) :
    IsBasisFamily R v = (LinearIndependent R v ∧ Submodule.span R (Set.range v) = ⊤) :=
  rfl

/-- Logical characterization of `Module.IsBasisFamily` via linear independence and full span. -/
@[simp, grind =]
lemma isBasisFamily_iff (v : α → V) :
    IsBasisFamily R v ↔ LinearIndependent R v ∧ Submodule.span R (Set.range v) = ⊤ :=
  Iff.rfl

/-- Every $R$-basis family is $R$-linearly independent. -/
lemma IsBasisFamily.linearIndependent {v : α → V} (hv : IsBasisFamily R v) :
    LinearIndependent R v :=
  hv.1

/-- Every $R$-basis family spans the entire module $V$. -/
lemma IsBasisFamily.span_eq {v : α → V} (hv : IsBasisFamily R v) :
    Submodule.span R (Set.range v) = ⊤ :=
  hv.2

/-- Bundled `Module.Basis` reconstructed from a proof of `Module.IsBasisFamily`. -/
noncomputable def IsBasisFamily.toBasis {v : α → V} (hv : IsBasisFamily R v) :
    Basis α R V :=
  Basis.mk hv.1 hv.2.ge

/-- Explicit definition of `Module.IsBasisFamily.toBasis` in terms of `Module.Basis.mk`. -/
lemma IsBasisFamily.toBasis_def {v : α → V} (hv : IsBasisFamily R v) :
    hv.toBasis = Basis.mk hv.1 hv.2.ge :=
  rfl

/-- Coercing `Module.IsBasisFamily.toBasis` to a function recovers the underlying family $v$. -/
@[simp, grind =]
lemma IsBasisFamily.coe_toBasis {v : α → V} (hv : IsBasisFamily R v) :
    (hv.toBasis : α → V) = v :=
  Basis.coe_mk hv.1 hv.2.ge

/-- Evaluating `Module.IsBasisFamily.toBasis` at $i \in \alpha$ yields $v(i)$. -/
@[simp, grind =]
lemma IsBasisFamily.toBasis_apply {v : α → V} (hv : IsBasisFamily R v) (i : α) :
    hv.toBasis i = v i :=
  Basis.mk_apply hv.1 hv.2.ge i

/-- Every bundled `Module.Basis` forms an $R$-basis family. -/
lemma Basis.isBasisFamily (b : Basis α R V) :
    IsBasisFamily R b :=
  ⟨b.linearIndependent, b.span_eq⟩

/-- A family $v : \alpha \to V$ is an $R$-basis family if and only if it is the underlying vector
family of some bundled `Module.Basis` of $V$. -/
lemma isBasisFamily_iff_exists_basis (v : α → V) :
    IsBasisFamily R v ↔ ∃ b : Basis α R V, (b : α → V) = v :=
  ⟨fun hv ↦ ⟨hv.toBasis, hv.coe_toBasis⟩, fun ⟨b, hb⟩ ↦ hb ▸ b.isBasisFamily⟩

/-- Transporting an $R$-basis family along an $R$-linear equivalence $\psi : V \simeq_R W$ yields
an $R$-basis family of $W$. -/
lemma IsBasisFamily.map {W : Type*} [AddCommMonoid W] [Module R W]
    {v : α → V} (hv : IsBasisFamily R v) (ψ : V ≃ₗ[R] W) :
    IsBasisFamily R (ψ ∘ v) := by
  have hcoe : (hv.toBasis.map ψ : α → W) = ψ ∘ v := by
    rw [Basis.coe_map, hv.coe_toBasis]
  exact hcoe ▸ (hv.toBasis.map ψ).isBasisFamily

/-- For any $R$-linear equivalence $\psi : V \simeq_R W$, the postcomposed family $\psi \circ v$ is
an $R$-basis family of $W$ if and only if $v$ is an $R$-basis family of $V$. -/
@[grind =]
lemma isBasisFamily_map_iff {W : Type*} [AddCommMonoid W] [Module R W]
    (ψ : V ≃ₗ[R] W) (v : α → V) :
    IsBasisFamily R (ψ ∘ v) ↔ IsBasisFamily R v :=
  ⟨fun h ↦ by
    have h' := h.map ψ.symm
    have hcomp : (ψ.symm : W → V) ∘ ((ψ : V → W) ∘ v) = v := by
      ext i
      exact ψ.symm_apply_apply (v i)
    rwa [hcomp] at h',
   fun h ↦ h.map ψ⟩

/-- Precomposing an $R$-basis family $v : \alpha \to V$ with an index bijection $\tau : \beta
\simeq \alpha$ yields an $R$-basis family of $V$ indexed by $\beta$. -/
lemma IsBasisFamily.comp_equiv {β : Type*} {v : α → V} (hv : IsBasisFamily R v) (τ : β ≃ α) :
    IsBasisFamily R (v ∘ τ) := by
  have hcoe : (hv.toBasis.reindex τ.symm : β → V) = v ∘ τ := by
    rw [Basis.coe_reindex, Equiv.symm_symm, hv.coe_toBasis]
  exact hcoe ▸ (hv.toBasis.reindex τ.symm).isBasisFamily

/-- For any index bijection $\tau : \beta \simeq \alpha$, the reindexed family $v \circ \tau$ is an
$R$-basis family of $V$ if and only if $v$ is an $R$-basis family of $V$. -/
@[grind =]
lemma isBasisFamily_comp_equiv_iff {β : Type*} (τ : β ≃ α) (v : α → V) :
    IsBasisFamily R (v ∘ τ) ↔ IsBasisFamily R v :=
  ⟨fun h ↦ by
    have h' := h.comp_equiv τ.symm
    rwa [Function.comp_assoc, τ.self_comp_symm, Function.comp_id] at h',
   fun h ↦ h.comp_equiv τ⟩

/-- Over any semiring $R$ and finite index type $\alpha$, the standard coordinate basis
`Pi.basisFun R α` of $\alpha \to R$ is an $R$-basis family. -/
lemma isBasisFamily_piBasisFun [Finite α] :
    IsBasisFamily R (Pi.basisFun R α) :=
  (Pi.basisFun R α).isBasisFamily

/-- Concrete nontrivial positive witness for `Module.IsBasisFamily` on the two-dimensional rational
vector space $\mathbb{Q}^2$. -/
lemma isBasisFamily_piBasisFun_fin_two_rat :
    IsBasisFamily ℚ (Pi.basisFun ℚ (Fin 2)) :=
  isBasisFamily_piBasisFun

/-- Whenever $R$ is nontrivial and $\alpha$ is nonempty, the zero family $0 : \alpha \to V$ is not
linearly independent and therefore is not an $R$-basis family of $V$. -/
lemma not_isBasisFamily_zero [Nontrivial R] [Nonempty α] :
    ¬ IsBasisFamily R (0 : α → V) := by
  obtain ⟨i⟩ := ‹Nonempty α›
  exact fun h ↦ h.1.ne_zero i rfl

end SemiringBasisFamily

section SemiringVecOfMatrix

variable {R : Type*} [Semiring R] {V : Type*} [AddCommMonoid V] [Module R V]
  {α : Type*} [Fintype α]

/-- Given a finite reference $R$-basis $e$ of $V$ indexed by $\alpha$ and a matrix
$M \in \mathrm{Mat}_{\alpha \times \alpha}(R)$, `Module.Basis.vecOfMatrix e M` is the column vector
family sending $j \in \alpha$ to $e.\mathrm{equivFun}^{-1}(r \mapsto M_{r,j})$. -/
noncomputable def Basis.vecOfMatrix (e : Basis α R V) (M : Matrix α α R) (j : α) : V :=
  e.equivFun.symm (fun r ↦ M r j)

/-- Explicit function-level definition of `Module.Basis.vecOfMatrix`. -/
lemma Basis.vecOfMatrix_def (e : Basis α R V) (M : Matrix α α R) :
    e.vecOfMatrix M = fun j ↦ e.equivFun.symm (fun r ↦ M r j) :=
  rfl

/-- Evaluating `Module.Basis.vecOfMatrix` at $j \in \alpha$ reconstructs the vector with
$e$-coordinates $r \mapsto M_{r,j}$. -/
@[simp, grind =]
lemma Basis.vecOfMatrix_apply (e : Basis α R V) (M : Matrix α α R) (j : α) :
    e.vecOfMatrix M j = e.equivFun.symm (fun r ↦ M r j) :=
  rfl

/-- The $r$-th $e$-coordinate of `e.vecOfMatrix M j` equals $M_{r,j}$. -/
@[grind =]
lemma Basis.repr_vecOfMatrix (e : Basis α R V) (M : Matrix α α R) (j r : α) :
    e.repr (e.vecOfMatrix M j) r = M r j := by
  rw [Basis.vecOfMatrix_apply, ← Basis.equivFun_apply, LinearEquiv.apply_symm_apply]

/-- Expanding `e.vecOfMatrix M j` along the finite reference basis $e$ gives
$\sum_{r \in \alpha} M_{r,j} \cdot e(r)$. -/
lemma Basis.vecOfMatrix_eq_sum (e : Basis α R V) (M : Matrix α α R) (j : α) :
    e.vecOfMatrix M j = ∑ r, M r j • e r :=
  e.equivFun_symm_apply (fun r ↦ M r j)

end SemiringVecOfMatrix

section CommSemiringVecOfMatrix

variable {R : Type*} [CommSemiring R] {V : Type*} [AddCommMonoid V] [Module R V]
  {α : Type*} [Fintype α]

/-- Over a commutative semiring $R$, the coordinate matrix of `e.vecOfMatrix M` relative to $e$ is
$M$. -/
@[simp, grind =]
lemma Basis.toMatrix_vecOfMatrix (e : Basis α R V) (M : Matrix α α R) :
    e.toMatrix (e.vecOfMatrix M) = M := by
  ext r j
  rw [Basis.toMatrix_apply, e.repr_vecOfMatrix]

/-- Over a commutative semiring $R$, the $R$-submodule spanned by the column family
`e.vecOfMatrix M` equals the column lattice `e.latticeOfMatrix M`. -/
lemma Basis.span_range_vecOfMatrix_eq_latticeOfMatrix (e : Basis α R V) (M : Matrix α α R) :
    Submodule.span R (Set.range (e.vecOfMatrix M)) = e.latticeOfMatrix M := by
  rw [e.latticeOfMatrix_eq_span]
  congr 2
  ext j
  exact e.vecOfMatrix_eq_sum M j

end CommSemiringVecOfMatrix

/-! ### 2. Determinantal criteria and bundled basis reconstruction over commutative rings -/

section CommRingDet

variable {R : Type*} [CommRing R] {V : Type*} [AddCommGroup V] [Module R V]
  {α : Type*} [Fintype α] [DecidableEq α]

/-- Relative to a finite reference basis $e$ over a commutative ring $R$, a family
$v : \alpha \to V$ is an $R$-basis family if and only if its determinant $e.\det(v)$ is a unit in
$R$. -/
lemma Basis.isBasisFamily_iff_isUnit_det (e : Basis α R V) (v : α → V) :
    IsBasisFamily R v ↔ IsUnit (e.det v) :=
  e.is_basis_iff_det

/-- Relative to a finite reference basis $e$ over a commutative ring $R$, a family
$v : \alpha \to V$ is an $R$-basis family if and only if $\det(e.\mathrm{toMatrix}(v))$ is a unit
in $R$. -/
lemma Basis.isBasisFamily_iff_isUnit_toMatrix_det (e : Basis α R V) (v : α → V) :
    IsBasisFamily R v ↔ IsUnit (e.toMatrix v).det :=
  e.is_basis_iff_det

/-- Over a commutative ring $R$, the determinant of `e.vecOfMatrix M` relative to $e$ equals
$\det(M)$. -/
@[simp, grind =]
lemma Basis.det_vecOfMatrix (e : Basis α R V) (M : Matrix α α R) :
    e.det (e.vecOfMatrix M) = M.det := by
  rw [Basis.det_apply, e.toMatrix_vecOfMatrix]

/-- Over a commutative ring $R$, the column vector family `e.vecOfMatrix M` is an $R$-basis family
of $V$ if and only if $\det(M)$ is a unit in $R$. -/
lemma Basis.isBasisFamily_vecOfMatrix_iff (e : Basis α R V) (M : Matrix α α R) :
    IsBasisFamily R (e.vecOfMatrix M) ↔ IsUnit M.det := by
  rw [e.isBasisFamily_iff_isUnit_det, e.det_vecOfMatrix]

/-- When $\det(M)$ is a unit in a commutative ring $R$, the column vector family `e.vecOfMatrix M`
forms an $R$-basis family of $V$. -/
lemma Basis.isBasisFamily_vecOfMatrix (e : Basis α R V) {M : Matrix α α R} (hM : IsUnit M.det) :
    IsBasisFamily R (e.vecOfMatrix M) :=
  (e.isBasisFamily_vecOfMatrix_iff M).mpr hM

/-- Bundled `Module.Basis` of $V$ whose coordinate matrix relative to $e$ is $M$, reconstructed
from a proof that $\det(M)$ is a unit in the commutative ring $R$. -/
noncomputable def Basis.basisOfIsUnitDet (e : Basis α R V) {M : Matrix α α R} (hM : IsUnit M.det) :
    Basis α R V :=
  (e.isBasisFamily_vecOfMatrix hM).toBasis

/-- Explicit definition of `Module.Basis.basisOfIsUnitDet` via `Module.IsBasisFamily.toBasis`. -/
lemma Basis.basisOfIsUnitDet_def (e : Basis α R V) {M : Matrix α α R} (hM : IsUnit M.det) :
    e.basisOfIsUnitDet hM = (e.isBasisFamily_vecOfMatrix hM).toBasis :=
  rfl

/-- Coercing `Module.Basis.basisOfIsUnitDet` to a function recovers `e.vecOfMatrix M`. -/
@[simp, grind =]
lemma Basis.coe_basisOfIsUnitDet (e : Basis α R V) {M : Matrix α α R} (hM : IsUnit M.det) :
    (e.basisOfIsUnitDet hM : α → V) = e.vecOfMatrix M :=
  (e.isBasisFamily_vecOfMatrix hM).coe_toBasis

/-- Evaluating `Module.Basis.basisOfIsUnitDet` at $j \in \alpha$ gives the $j$-th column vector
`e.vecOfMatrix M j`. -/
@[simp, grind =]
lemma Basis.basisOfIsUnitDet_apply (e : Basis α R V) {M : Matrix α α R} (hM : IsUnit M.det)
    (j : α) :
    e.basisOfIsUnitDet hM j = e.vecOfMatrix M j :=
  (e.isBasisFamily_vecOfMatrix hM).toBasis_apply j

/-- The coordinate matrix of `e.basisOfIsUnitDet hM` relative to $e$ is $M$. -/
@[grind =]
lemma Basis.toMatrix_basisOfIsUnitDet (e : Basis α R V) {M : Matrix α α R} (hM : IsUnit M.det) :
    e.toMatrix (e.basisOfIsUnitDet hM) = M := by
  rw [Basis.coe_basisOfIsUnitDet, e.toMatrix_vecOfMatrix]

/-- The determinant of `e.basisOfIsUnitDet hM` relative to $e$ equals $\det(M)$. -/
@[grind =]
lemma Basis.det_basisOfIsUnitDet (e : Basis α R V) {M : Matrix α α R} (hM : IsUnit M.det) :
    e.det (e.basisOfIsUnitDet hM) = M.det := by
  rw [Basis.coe_basisOfIsUnitDet, e.det_vecOfMatrix]

end CommRingDet

/-! ### 3. Rota's Basis Conjecture: invariance, low orders, and integral counterexample -/

section RotaSemiring

variable {R : Type*} [Semiring R] {V : Type*} [AddCommMonoid V] [Module R V] {α : Type*}

variable (R V α) in
/-- **Rota's Basis Conjecture** on an index type $\alpha$ for a left $R$-module $V$ over a semiring
$R$: for every $\alpha$-indexed tuple of $R$-bases $B : \alpha \to \mathrm{Basis}\, \alpha\, R\, V$,
there exists a family of permutations $\sigma : \alpha \to \mathrm{Perm}(\alpha)$ such that for
every $j \in \alpha$, the transversal family $i \mapsto B_i(\sigma_i(j))$ is an $R$-basis family of
$V$. -/
def RotaBasisConjectureOn : Prop :=
  ∀ B : α → Basis α R V,
    ∃ σ : α → Equiv.Perm α,
      ∀ j : α, IsBasisFamily R (fun i : α ↦ B i (σ i j))

variable (R V α) in
/-- Explicit propositional definition of `Module.RotaBasisConjectureOn`. -/
lemma rotaBasisConjectureOn_def :
    RotaBasisConjectureOn R V α =
      (∀ B : α → Basis α R V,
        ∃ σ : α → Equiv.Perm α,
          ∀ j : α, IsBasisFamily R (fun i : α ↦ B i (σ i j))) :=
  rfl

/-- Logical characterization of `Module.RotaBasisConjectureOn`. -/
@[grind =]
lemma rotaBasisConjectureOn_iff :
    RotaBasisConjectureOn R V α ↔
      ∀ B : α → Basis α R V,
        ∃ σ : α → Equiv.Perm α,
          ∀ j : α, IsBasisFamily R (fun i : α ↦ B i (σ i j)) :=
  Iff.rfl

variable (R V) in
/-- **Rota's Basis Conjecture** at finite order $n \in \mathbb{N}$ for a left $R$-module $V$ over a
semiring $R$, defined as `Module.RotaBasisConjectureOn` on $\mathrm{Fin}\, n$. -/
def RotaBasisConjectureFor (n : ℕ) : Prop :=
  RotaBasisConjectureOn R V (Fin n)

variable (R V) in
/-- Explicit propositional definition of `Module.RotaBasisConjectureFor` via
`Module.RotaBasisConjectureOn` on `Fin n`. -/
lemma rotaBasisConjectureFor_def (n : ℕ) :
    RotaBasisConjectureFor R V n = RotaBasisConjectureOn R V (Fin n) :=
  rfl

/-- Logical characterization of `Module.RotaBasisConjectureFor` at order $n \in \mathbb{N}$. -/
@[grind =]
lemma rotaBasisConjectureFor_iff (n : ℕ) :
    RotaBasisConjectureFor R V n ↔
      ∀ B : Fin n → Basis (Fin n) R V,
        ∃ σ : Fin n → Equiv.Perm (Fin n),
          ∀ j : Fin n, IsBasisFamily R (fun i : Fin n ↦ B i (σ i j)) :=
  Iff.rfl

private lemma rotaBasisConjectureOn_imp {W β : Type*} [AddCommMonoid W] [Module R W]
    (ψ : V ≃ₗ[R] W) (τ : α ≃ β) (h : RotaBasisConjectureOn R V α) :
    RotaBasisConjectureOn R W β := by
  intro B
  obtain ⟨σ, hσ⟩ := h (fun i ↦ ((B (τ i)).map ψ.symm).reindex τ.symm)
  refine ⟨fun k ↦ Equiv.permCongr τ (σ (τ.symm k)), fun j ↦ ?_⟩
  have hj := ((hσ (τ.symm j)).map ψ).comp_equiv τ.symm
  convert hj using 1
  ext k
  simp [Equiv.permCongr_apply]

/-- Transport invariance of `Module.RotaBasisConjectureOn` across an $R$-linear equivalence
$\psi : V \simeq_R W$ and an index bijection $\tau : \alpha \simeq \beta$. -/
theorem rotaBasisConjectureOn_congr {W β : Type*} [AddCommMonoid W] [Module R W]
    (ψ : V ≃ₗ[R] W) (τ : α ≃ β) :
    RotaBasisConjectureOn R V α ↔ RotaBasisConjectureOn R W β :=
  ⟨rotaBasisConjectureOn_imp ψ τ, rotaBasisConjectureOn_imp ψ.symm τ.symm⟩

/-- Invariance of `Module.RotaBasisConjectureOn` under an $R$-linear equivalence
$\psi : V \simeq_R W$. -/
theorem rotaBasisConjectureOn_congr_linearEquiv {W : Type*} [AddCommMonoid W] [Module R W]
    (ψ : V ≃ₗ[R] W) :
    RotaBasisConjectureOn R V α ↔ RotaBasisConjectureOn R W α :=
  rotaBasisConjectureOn_congr ψ (Equiv.refl α)

/-- Invariance of `Module.RotaBasisConjectureOn` under an index bijection
$\tau : \alpha \simeq \beta$. -/
theorem rotaBasisConjectureOn_congr_equiv {β : Type*} (τ : α ≃ β) :
    RotaBasisConjectureOn R V α ↔ RotaBasisConjectureOn R V β :=
  rotaBasisConjectureOn_congr (LinearEquiv.refl R V) τ

/-- On any subsingleton index type $\alpha$, `Module.RotaBasisConjectureOn` holds unconditionally
for every semiring $R$ and left $R$-module $V$. -/
theorem rotaBasisConjectureOn_of_subsingleton [Subsingleton α] :
    RotaBasisConjectureOn R V α := by
  intro B
  refine ⟨fun _ ↦ 1, fun j ↦ ?_⟩
  have heq : (fun i : α ↦ B i ((1 : Equiv.Perm α) j)) = (B j : α → V) := by
    ext i
    rw [Subsingleton.elim i j, Equiv.Perm.one_apply, Subsingleton.elim j i]
  rw [heq]
  exact (B j).isBasisFamily

/-- At order $n = 0$, `Module.RotaBasisConjectureFor` holds unconditionally for every semiring $R$
and left $R$-module $V$. -/
theorem rotaBasisConjectureFor_zero :
    RotaBasisConjectureFor R V 0 :=
  rotaBasisConjectureOn_of_subsingleton

/-- At order $n = 1$, `Module.RotaBasisConjectureFor` holds unconditionally for every semiring $R$
and left $R$-module $V$. -/
theorem rotaBasisConjectureFor_one :
    RotaBasisConjectureFor R V 1 :=
  rotaBasisConjectureOn_of_subsingleton

end RotaSemiring

section RotaFieldAndOrderTwo

/-- **Rota's Basis Conjecture** over a field $F$ across all finite orders $n \in \mathbb{N}$ on
$F^n$. -/
def RotaBasisConjecture (F : Type*) [Field F] : Prop :=
  ∀ n : ℕ, RotaBasisConjectureFor F (Fin n → F) n

/-- Explicit propositional definition of `Module.RotaBasisConjecture`. -/
lemma rotaBasisConjecture_def (F : Type*) [Field F] :
    RotaBasisConjecture F = ∀ n : ℕ, RotaBasisConjectureFor F (Fin n → F) n :=
  rfl

/-- Logical characterization of `Module.RotaBasisConjecture`. -/
@[grind =]
lemma rotaBasisConjecture_iff (F : Type*) [Field F] :
    RotaBasisConjecture F ↔ ∀ n : ℕ, RotaBasisConjectureFor F (Fin n → F) n :=
  Iff.rfl

/-- `Module.RotaBasisConjecture` over a field $F$ specializes to `Module.RotaBasisConjectureFor` on
$F^n$ at every order $n \in \mathbb{N}$. -/
lemma RotaBasisConjecture.rotaBasisConjectureFor {F : Type*} [Field F]
    (h : RotaBasisConjecture F) (n : ℕ) :
    RotaBasisConjectureFor F (Fin n → F) n :=
  h n

/-- Over a commutative ring $R$, for two $\mathrm{Fin}\, 2$-indexed bases $B_0, B_1$ of $V$ and a
permutation $\sigma \in \mathrm{Perm}(\mathrm{Fin}\, 2)$, the $0$-th transversal family with
$\sigma_0 = 1$ and $\sigma_1 = \sigma$ has coordinate determinant
$(B_0.\mathrm{toMatrix}\, B_1)_{1, \sigma(0)}$ relative to $B_0$. -/
lemma det_transversal_fin_two_zero {R V : Type*} [CommRing R] [AddCommGroup V] [Module R V]
    (B : Fin 2 → Basis (Fin 2) R V) (σ : Equiv.Perm (Fin 2)) :
    ((B 0).toMatrix (fun i : Fin 2 ↦ B i ((if i = 0 then 1 else σ) 0))).det =
      (B 0).toMatrix (B 1) 1 (σ 0) := by
  rw [Matrix.det_fin_two]
  simp [Basis.toMatrix_apply, Basis.repr_self]

/-- Over a commutative ring $R$, for two $\mathrm{Fin}\, 2$-indexed bases $B_0, B_1$ of $V$ and a
permutation $\sigma \in \mathrm{Perm}(\mathrm{Fin}\, 2)$, the $1$-st transversal family with
$\sigma_0 = 1$ and $\sigma_1 = \sigma$ has coordinate determinant
$-(B_0.\mathrm{toMatrix}\, B_1)_{0, \sigma(1)}$ relative to $B_0$. -/
lemma det_transversal_fin_two_one {R V : Type*} [CommRing R] [AddCommGroup V] [Module R V]
    (B : Fin 2 → Basis (Fin 2) R V) (σ : Equiv.Perm (Fin 2)) :
    ((B 0).toMatrix (fun i : Fin 2 ↦ B i ((if i = 0 then 1 else σ) 1))).det =
      -(B 0).toMatrix (B 1) 0 (σ 1) := by
  rw [Matrix.det_fin_two]
  simp [Basis.toMatrix_apply, Basis.repr_self]

/-- At order $n = 2$, `Module.RotaBasisConjectureFor` holds unconditionally for every field $F$ and
every $F$-vector space $W$. -/
theorem rotaBasisConjectureFor_two {F W : Type*} [Field F] [AddCommGroup W] [Module F W] :
    RotaBasisConjectureFor F W 2 := by
  intro B
  have hdet : ((B 0).toMatrix (B 1)).det ≠ 0 :=
    isUnit_iff_ne_zero.mp
      (((B 0).isBasisFamily_iff_isUnit_toMatrix_det (B 1)).mp (B 1).isBasisFamily)
  rw [Matrix.det_fin_two] at hdet
  by_cases h0 : (B 0).toMatrix (B 1) 0 0 * (B 0).toMatrix (B 1) 1 1 ≠ 0
  · refine ⟨fun i ↦ if i = 0 then 1 else Equiv.swap 0 1, fun j ↦ ?_⟩
    fin_cases j <;> dsimp only
    · rw [Fin.zero_eta, (B 0).isBasisFamily_iff_isUnit_toMatrix_det, isUnit_iff_ne_zero,
        det_transversal_fin_two_zero, Equiv.swap_apply_left]
      exact right_ne_zero_of_mul h0
    · rw [Fin.mk_one, (B 0).isBasisFamily_iff_isUnit_toMatrix_det, isUnit_iff_ne_zero,
        det_transversal_fin_two_one, Equiv.swap_apply_right, neg_ne_zero]
      exact left_ne_zero_of_mul h0
  · push Not at h0
    have h1 : (B 0).toMatrix (B 1) 0 1 * (B 0).toMatrix (B 1) 1 0 ≠ 0 := by
      intro h1
      apply hdet
      rw [h0, h1, sub_self]
    refine ⟨fun i ↦ if i = 0 then 1 else 1, fun j ↦ ?_⟩
    fin_cases j <;> dsimp only
    · rw [Fin.zero_eta, (B 0).isBasisFamily_iff_isUnit_toMatrix_det, isUnit_iff_ne_zero,
        det_transversal_fin_two_zero, Equiv.Perm.one_apply]
      exact right_ne_zero_of_mul h1
    · rw [Fin.mk_one, (B 0).isBasisFamily_iff_isUnit_toMatrix_det, isUnit_iff_ne_zero,
        det_transversal_fin_two_one, Equiv.Perm.one_apply, neg_ne_zero]
      exact left_ne_zero_of_mul h1

/-- Concrete nontrivial positive witness for `Module.RotaBasisConjectureFor` at order $n = 2$ on
the rational plane $\mathbb{Q}^2$. -/
theorem rotaBasisConjectureFor_fin_two_rat :
    RotaBasisConjectureFor ℚ (Fin 2 → ℚ) 2 :=
  rotaBasisConjectureFor_two

/-- Over $\mathbb{Z}$ at order $n = 2$, `Module.RotaBasisConjectureFor` fails on $\mathbb{Z}^2$, as
witnessed by the standard basis of $\mathbb{Z}^2$ and the unimodular basis with coordinate matrix
$\begin{pmatrix} 2 & 3 \\ 3 & 5 \end{pmatrix}$. -/
theorem not_rotaBasisConjectureFor_int_two :
    ¬ RotaBasisConjectureFor ℤ (Fin 2 → ℤ) 2 := by
  intro h
  let e : Basis (Fin 2) ℤ (Fin 2 → ℤ) := Pi.basisFun ℤ (Fin 2)
  let M : Matrix (Fin 2) (Fin 2) ℤ :=
    Matrix.of fun | 0, 0 => 2 | 0, 1 => 3 | 1, 0 => 3 | 1, 1 => 5
  have hM : IsUnit M.det := by
    rw [Matrix.det_fin_two]
    decide
  obtain ⟨σ, hσ⟩ := h ![e, e.basisOfIsUnitDet hM]
  let j : Fin 2 := (σ 0).symm 0
  have hj := (e.isBasisFamily_iff_isUnit_toMatrix_det _).mp (hσ j)
  have hdet : (e.toMatrix (fun i : Fin 2 ↦ (![e, e.basisOfIsUnitDet hM] i) (σ i j))).det =
      M 1 (σ 1 j) := by
    rw [Matrix.det_fin_two]
    have h00 : e.toMatrix (fun i : Fin 2 ↦ (![e, e.basisOfIsUnitDet hM] i) (σ i j)) 0 0 = 1 := by
      rw [Basis.toMatrix_apply, Matrix.cons_val_zero, Equiv.apply_symm_apply,
        Basis.repr_self, Finsupp.single_eq_same]
    have h10 : e.toMatrix (fun i : Fin 2 ↦ (![e, e.basisOfIsUnitDet hM] i) (σ i j)) 1 0 = 0 := by
      rw [Basis.toMatrix_apply, Matrix.cons_val_zero, Equiv.apply_symm_apply,
        Basis.repr_self, Finsupp.single_eq_of_ne (by decide)]
    have h11 : e.toMatrix (fun i : Fin 2 ↦ (![e, e.basisOfIsUnitDet hM] i) (σ i j)) 1 1 =
        M 1 (σ 1 j) := by
      have hcol : (![e, e.basisOfIsUnitDet hM] 1) (σ 1 j) = e.basisOfIsUnitDet hM (σ 1 j) := rfl
      rw [Basis.toMatrix_apply, hcol, ← Basis.toMatrix_apply, e.toMatrix_basisOfIsUnitDet]
    rw [h00, h10, h11, one_mul, mul_zero, sub_zero]
  rw [hdet, Int.isUnit_iff] at hj
  generalize hk : σ 1 j = k at hj
  fin_cases k <;> revert hj <;> decide

end RotaFieldAndOrderTwo

end Module
