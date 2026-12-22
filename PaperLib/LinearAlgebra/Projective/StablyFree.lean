module

public import Mathlib.Algebra.Module.StablyFree.Basic
public import Mathlib.LinearAlgebra.Matrix.SpecialLinearGroup
public import Mathlib.RingTheory.Spectrum.Prime.FreeLocus

import PaperLib.LinearAlgebra.Projective.TraceIdeal
import Mathlib.LinearAlgebra.TensorProduct.Prod
import Mathlib.RingTheory.Finiteness.Prod
import Mathlib.RingTheory.TensorProduct.Free
import TauCeti.Algebra.Module.Projective.FreeComplement
import TauCeti.RingTheory.Idempotents.Conjugate
import TauCeti.RingTheory.Idempotents.Projective

/-!
# Eilenberg's Swindle, Stably Free Modules, and Unimodular Functional Kernels

While a projective module over a general ring need not admit a finitely generated free complement
making the direct sum free, adding a countably infinite free module always absorbs the obstruction.
This module develops three structural pillars around stable freeness inside `namespace Module`:

1. **Eilenberg's swindle and countable free absorption**:
   the explicit index-shift isomorphism
   `Module.eilenbergShiftEquiv : (M × (ℕ →₀ M)) ≃ₗ[R] (ℕ →₀ M)` over an arbitrary semiring $R$,
   the coordinatewise product splitting
   `Module.finsuppProdEquiv : (ι →₀ (P × Q)) ≃ₗ[R] (ι →₀ P) × (ι →₀ Q)`,
   the telescoping absorption isomorphism
   `Module.eilenbergSwindleEquiv : (P × (ℕ →₀ F)) ≃ₗ[R] (ℕ →₀ F)` attached to any decomposition
   $\alpha : P \times Q \simeq_R F$, and the Bass–Eilenberg countable absorption theorem showing
   that every finitely generated projective left module $P$ over a ring $R$ satisfies
   $P \times R^{(\mathbb{N})} \simeq_R R^{(\mathbb{N})}$
   (`Module.nonempty_prod_nat_finsupp_linearEquiv`, `Module.free_prod_nat_finsupp`).
2. **Permanence and stalk-rank constancy of stably free modules**:
   closure of `Module.IsStablyFree` under binary products (`Module.IsStablyFree.prod`), finite
   dependent products (`Module.IsStablyFree.pi`), finite direct sums
   (`Module.IsStablyFree.dfinsupp`, `Module.IsStablyFree.directSum`), and scalar extension along
   algebras over commutative rings (`Module.IsStablyFree.tensorProduct`); the finite stably free
   criterion $M \times R^m \simeq_R R^n$ (`Module.finite_and_isStablyFree_iff`); constancy of
   `Module.rankAtStalk` across $\mathrm{Spec}(R)$
   (`Module.exists_rankAtStalk_eq_of_finite_of_isStablyFree`); and the separating
   $(\mathbb{Q} \times \mathbb{Q})$-witness $P = (\mathbb{Q} \times \mathbb{Q}) \cdot (1, 0)$,
   which is nontrivial, finitely generated, projective, and absorbed by
   $(\mathbb{Q} \times \mathbb{Q})^{(\mathbb{N})}$, yet not stably free
   (`Module.not_isStablyFree_span_one_zero_ratProd`).
3. **Unimodular functional kernels, Dedekind-finite rigidity, and length-two completion**:
   splitting $\ker(\varphi) \times R \simeq_R R^n$ and stable freeness of $\ker(\varphi)$ for any
   surjective left $R$-linear functional $\varphi : R^n \to R$; automatic bijectivity and trivial
   kernel when $n = 1$ over Dedekind-finite semirings (`Module.bijective_of_surjective_fin_one`),
   contrasted with the unilateral shift endomorphisms `Module.finsuppRightShift` and
   `Module.finsuppLeftShift` on $\mathbb{Q}^{(\mathbb{N})}$ whose endomorphism ring violates
   Dedekind-finiteness and admits a surjective rank-one functional with nontrivial kernel; and, over
   commutative rings when $n = 2$, the explicit rank-one kernel isomorphism
   `Module.kerFinTwoEquiv` and unimodular $\mathrm{SL}_2(R)$ matrix completion
   `Module.unimodularCompletionSL2`, witnessed concretely on $(2, 3) \in \mathbb{Z}^2$.

## Main declarations

- `Module.eilenbergShiftEquiv`, `Module.finsuppProdEquiv`, `Module.eilenbergSwindleEquiv`,
  `Module.nonempty_prod_nat_finsupp_linearEquiv`, `Module.free_prod_nat_finsupp`.
- `Module.IsStablyFree.prod`, `Module.IsStablyFree.dfinsupp`, `Module.IsStablyFree.directSum`,
  `Module.IsStablyFree.pi`, `Module.IsStablyFree.tensorProduct`,
  `Module.finite_and_isStablyFree_iff`.
- `Module.rankAtStalk_add_eq_of_prod_fin_linearEquiv`,
  `Module.rankAtStalk_eq_sub_of_prod_fin_linearEquiv`, `Module.le_of_prod_fin_linearEquiv`,
  `Module.exists_rankAtStalk_eq_of_finite_of_isStablyFree`,
  `Module.nonempty_span_one_zero_ratProd_prod_nat_finsupp_linearEquiv`,
  `Module.not_isStablyFree_span_one_zero_ratProd`.
- `Module.nonempty_ker_prod_self_linearEquiv`, `Module.finite_ker_of_surjective`,
  `Module.isStablyFree_ker_of_surjective`, `Module.bijective_of_surjective_self`,
  `Module.ker_eq_bot_of_surjective_self`, `Module.bijective_of_surjective_fin_one`,
  `Module.ker_eq_bot_of_surjective_fin_one`, `Module.subsingleton_ker_of_surjective_fin_one`.
- `Module.finsuppRightShift`, `Module.finsuppLeftShift`,
  `Module.not_isDedekindFiniteMonoid_end_nat_finsupp`,
  `Module.not_isDedekindFiniteMonoid_end_nat_finsupp_rat`, `Module.finsuppRightShiftFinOneMap`,
  `Module.surjective_finsuppRightShiftFinOneMap`,
  `Module.nontrivial_ker_finsuppRightShiftFinOneMap`,
  `Module.ker_finsuppRightShiftFinOneMap_ne_bot`,
  `Module.nontrivial_ker_finsuppRightShiftFinOneMap_rat`.
- `Module.kerFinTwoEquiv`, `Module.nonempty_self_linearEquiv_ker_fin_two`,
  `Module.free_ker_fin_two`, `Module.unimodularCompletionFinTwo`,
  `Module.det_unimodularCompletionFinTwo`, `Module.unimodularCompletionSL2`,
  `Module.twoThreeIntLinearMap`, `Module.nontrivial_and_isStablyFree_ker_twoThreeIntLinearMap`.
-/

public section

universe u v

open DirectSum TensorProduct

namespace Module

/-! ### Eilenberg's swindle and countable free absorption -/

section EilenbergSwindle

private lemma embDomain_succ_zero {M : Type*} [Zero M] (f : ℕ →₀ M) :
    f.embDomain ⟨Nat.succ, Nat.succ_injective⟩ 0 = 0 :=
  Finsupp.embDomain_of_notMem_range ⟨Nat.succ, Nat.succ_injective⟩ f 0 (by rintro ⟨n, ⟨⟩⟩)

private lemma embDomain_succ_apply {M : Type*} [Zero M] (f : ℕ →₀ M) (n : ℕ) :
    f.embDomain ⟨Nat.succ, Nat.succ_injective⟩ (n + 1) = f n :=
  Finsupp.embDomain_apply_self ⟨Nat.succ, Nat.succ_injective⟩ f n

/-- Eilenberg's index-shift $R$-linear isomorphism
$\Sigma_M : M \times M^{(\mathbb{N})} \xrightarrow{\sim} M^{(\mathbb{N})}$, sending $(m, f)$ to the
finitely supported sequence with $0$-th coordinate $m$ and $(n + 1)$-st coordinate $f(n)$. -/
noncomputable def eilenbergShiftEquiv (R M : Type*) [Semiring R] [AddCommMonoid M] [Module R M] :
    (M × (ℕ →₀ M)) ≃ₗ[R] (ℕ →₀ M) where
  toFun x := Finsupp.single 0 x.1 + x.2.embDomain ⟨Nat.succ, Nat.succ_injective⟩
  map_add' x y := by
    ext k
    cases k with
    | zero => simp [embDomain_succ_zero]
    | succ n => simp [embDomain_succ_apply]
  map_smul' r x := by
    ext k
    cases k with
    | zero => simp [embDomain_succ_zero]
    | succ n => simp [embDomain_succ_apply]
  invFun g := (g 0, g.comapDomain Nat.succ Nat.succ_injective.injOn)
  left_inv := fun ⟨m, f⟩ ↦ by
    refine Prod.ext ?_ ?_
    · simp [embDomain_succ_zero]
    · ext n
      simp [embDomain_succ_apply]
  right_inv g := by
    ext k
    cases k with
    | zero => simp [embDomain_succ_zero]
    | succ n => simp [embDomain_succ_apply]

section ShiftAPI

variable {R M : Type*} [Semiring R] [AddCommMonoid M] [Module R M]

/-- Definitional unfolding of `eilenbergShiftEquiv R M`. -/
theorem eilenbergShiftEquiv_def (x : M × (ℕ →₀ M)) :
    eilenbergShiftEquiv R M x =
      Finsupp.single 0 x.1 + x.2.embDomain ⟨Nat.succ, Nat.succ_injective⟩ := by rfl

/-- The `0`-th coordinate of `eilenbergShiftEquiv R M (m, f)` is `m`. -/
@[simp, grind =]
theorem eilenbergShiftEquiv_apply_zero (m : M) (f : ℕ →₀ M) :
    eilenbergShiftEquiv R M (m, f) 0 = m := by
  simp [eilenbergShiftEquiv_def, embDomain_succ_zero]

/-- The `(n + 1)`-st coordinate of `eilenbergShiftEquiv R M (m, f)` is `f n`. -/
@[simp, grind =]
theorem eilenbergShiftEquiv_apply_succ (m : M) (f : ℕ →₀ M) (n : ℕ) :
    eilenbergShiftEquiv R M (m, f) (n + 1) = f n := by
  simp [eilenbergShiftEquiv_def, embDomain_succ_apply]

/-- The first component of `(eilenbergShiftEquiv R M).symm g` is `g 0`. -/
@[simp, grind =]
theorem eilenbergShiftEquiv_symm_apply_fst (g : ℕ →₀ M) :
    ((eilenbergShiftEquiv R M).symm g).1 = g 0 := by rfl

/-- The `n`-th coordinate of the second component of `(eilenbergShiftEquiv R M).symm g` is
`g (n + 1)`. -/
@[simp, grind =]
theorem eilenbergShiftEquiv_symm_apply_snd (g : ℕ →₀ M) (n : ℕ) :
    ((eilenbergShiftEquiv R M).symm g).2 n = g (n + 1) := by rfl

end ShiftAPI

/-- Coordinatewise $R$-linear splitting
$(\iota \to_0 (P \times Q)) \xrightarrow{\sim} (\iota \to_0 P) \times (\iota \to_0 Q)$ of finitely
supported functions with product codomain. -/
noncomputable def finsuppProdEquiv (R ι P Q : Type*) [Semiring R]
    [AddCommMonoid P] [Module R P] [AddCommMonoid Q] [Module R Q] :
    (ι →₀ (P × Q)) ≃ₗ[R] (ι →₀ P) × (ι →₀ Q) where
  toFun h := (Finsupp.mapRange.linearMap (LinearMap.fst R P Q) h,
    Finsupp.mapRange.linearMap (LinearMap.snd R P Q) h)
  map_add' x y := by ext <;> simp
  map_smul' r x := by ext <;> simp
  invFun fg := Finsupp.mapRange.linearMap (LinearMap.inl R P Q) fg.1 +
    Finsupp.mapRange.linearMap (LinearMap.inr R P Q) fg.2
  left_inv h := by ext i <;> simp
  right_inv := fun ⟨f, g⟩ ↦ by
    refine Prod.ext ?_ ?_ <;> · ext i; simp

section FinsuppProdAPI

variable {R ι P Q : Type*} [Semiring R] [AddCommMonoid P] [Module R P]
  [AddCommMonoid Q] [Module R Q]

/-- Definitional unfolding of `finsuppProdEquiv R ι P Q`. -/
theorem finsuppProdEquiv_def (h : ι →₀ (P × Q)) :
    finsuppProdEquiv R ι P Q h =
      (Finsupp.mapRange.linearMap (LinearMap.fst R P Q) h,
        Finsupp.mapRange.linearMap (LinearMap.snd R P Q) h) := by rfl

/-- Evaluating the first component of `finsuppProdEquiv R ι P Q h` at `i` gives `(h i).1`. -/
@[simp, grind =]
theorem finsuppProdEquiv_apply_fst (h : ι →₀ (P × Q)) (i : ι) :
    (finsuppProdEquiv R ι P Q h).1 i = (h i).1 := by rfl

/-- Evaluating the second component of `finsuppProdEquiv R ι P Q h` at `i` gives `(h i).2`. -/
@[simp, grind =]
theorem finsuppProdEquiv_apply_snd (h : ι →₀ (P × Q)) (i : ι) :
    (finsuppProdEquiv R ι P Q h).2 i = (h i).2 := by rfl

/-- Evaluating `(finsuppProdEquiv R ι P Q).symm fg` at `i` gives `(fg.1 i, fg.2 i)`. -/
@[simp, grind =]
theorem finsuppProdEquiv_symm_apply (fg : (ι →₀ P) × (ι →₀ Q)) (i : ι) :
    (finsuppProdEquiv R ι P Q).symm fg i = (fg.1 i, fg.2 i) := by
  simp [finsuppProdEquiv]

end FinsuppProdAPI

/-- **Eilenberg's Swindle**: given an $R$-linear isomorphism $\alpha : P \times Q \xrightarrow{\sim}
F$ of left modules over a semiring $R$, absorbing $P$ into the first factor of
$F^{(\mathbb{N})} \simeq_R P^{(\mathbb{N})} \times Q^{(\mathbb{N})}$ via `eilenbergShiftEquiv`
yields an explicit $R$-linear isomorphism $P \times F^{(\mathbb{N})} \xrightarrow{\sim}
F^{(\mathbb{N})}$. -/
noncomputable def eilenbergSwindleEquiv {R P Q F : Type*} [Semiring R]
    [AddCommMonoid P] [Module R P] [AddCommMonoid Q] [Module R Q] [AddCommMonoid F] [Module R F]
    (α : (P × Q) ≃ₗ[R] F) : (P × (ℕ →₀ F)) ≃ₗ[R] (ℕ →₀ F) :=
  let splitF : (ℕ →₀ F) ≃ₗ[R] (ℕ →₀ P) × (ℕ →₀ Q) :=
    (Finsupp.mapRange.linearEquiv α.symm).trans (finsuppProdEquiv R ℕ P Q)
  (((LinearEquiv.refl R P).prodCongr splitF).trans
    (LinearEquiv.prodAssoc R P (ℕ →₀ P) (ℕ →₀ Q)).symm).trans
    (((eilenbergShiftEquiv R P).prodCongr (LinearEquiv.refl R (ℕ →₀ Q))).trans splitF.symm)

section SwindleAPI

variable {R P Q F : Type*} [Semiring R] [AddCommMonoid P] [Module R P]
  [AddCommMonoid Q] [Module R Q] [AddCommMonoid F] [Module R F]

/-- Definitional unfolding of `eilenbergSwindleEquiv α`. -/
theorem eilenbergSwindleEquiv_def (α : (P × Q) ≃ₗ[R] F) :
    eilenbergSwindleEquiv α =
      (((LinearEquiv.refl R P).prodCongr
          ((Finsupp.mapRange.linearEquiv α.symm).trans (finsuppProdEquiv R ℕ P Q))).trans
        (LinearEquiv.prodAssoc R P (ℕ →₀ P) (ℕ →₀ Q)).symm).trans
        (((eilenbergShiftEquiv R P).prodCongr (LinearEquiv.refl R (ℕ →₀ Q))).trans
          ((Finsupp.mapRange.linearEquiv α.symm).trans
            (finsuppProdEquiv R ℕ P Q)).symm) := by rfl

/-- The `0`-th coordinate of `eilenbergSwindleEquiv α (p, h)` pairs `p` with `(α.symm (h 0)).2`. -/
@[simp, grind =]
theorem eilenbergSwindleEquiv_apply_zero (α : (P × Q) ≃ₗ[R] F) (p : P) (h : ℕ →₀ F) :
    eilenbergSwindleEquiv α (p, h) 0 = α (p, (α.symm (h 0)).2) := by
  simp [eilenbergSwindleEquiv_def, LinearEquiv.prodAssoc]

/-- The `(n + 1)`-st coordinate of `eilenbergSwindleEquiv α (p, h)` pairs `(α.symm (h n)).1` with
`(α.symm (h (n + 1))).2`. -/
@[simp, grind =]
theorem eilenbergSwindleEquiv_apply_succ (α : (P × Q) ≃ₗ[R] F) (p : P) (h : ℕ →₀ F) (n : ℕ) :
    eilenbergSwindleEquiv α (p, h) (n + 1) = α ((α.symm (h n)).1, (α.symm (h (n + 1))).2) := by
  simp [eilenbergSwindleEquiv_def, LinearEquiv.prodAssoc]

/-- The first component of `(eilenbergSwindleEquiv α).symm g` is `(α.symm (g 0)).1`. -/
@[simp, grind =]
theorem eilenbergSwindleEquiv_symm_apply_fst (α : (P × Q) ≃ₗ[R] F) (g : ℕ →₀ F) :
    ((eilenbergSwindleEquiv α).symm g).1 = (α.symm (g 0)).1 := by
  simp [eilenbergSwindleEquiv_def]

/-- The `n`-th coordinate of the second component of `(eilenbergSwindleEquiv α).symm g` pairs
`(α.symm (g (n + 1))).1` with `(α.symm (g n)).2`. -/
@[simp, grind =]
theorem eilenbergSwindleEquiv_symm_apply_snd (α : (P × Q) ≃ₗ[R] F) (g : ℕ →₀ F) (n : ℕ) :
    ((eilenbergSwindleEquiv α).symm g).2 n = α ((α.symm (g (n + 1))).1, (α.symm (g n)).2) := by
  simp [eilenbergSwindleEquiv_def]

end SwindleAPI

/-- **Countable Free Absorption (Eilenberg's Swindle for Finite Projectives)**: for any finitely
generated projective left module $P$ over a ring $R$, the direct sum $P \times R^{(\mathbb{N})}$ is
$R$-linearly isomorphic to $R^{(\mathbb{N})}$. -/
theorem nonempty_prod_nat_finsupp_linearEquiv (R : Type*) [Ring R] (P : Type*) [AddCommGroup P]
    [Module R P] [Module.Finite R P] [Module.Projective R P] :
    Nonempty ((P × (ℕ →₀ R)) ≃ₗ[R] (ℕ →₀ R)) := by
  obtain ⟨Q, _, _, _, _, n, ⟨α⟩⟩ := Module.Projective.exists_prod_linearEquiv_fin R P
  cases n with
  | zero =>
    have hPQ : Subsingleton (P × Q) := α.toEquiv.subsingleton
    have hP : Subsingleton P :=
      ⟨fun x y ↦ congrArg Prod.fst (@Subsingleton.elim (P × Q) hPQ (x, 0) (y, 0))⟩
    exact ⟨{
      toLinearMap := LinearMap.snd R P (ℕ →₀ R)
      invFun g := (0, g)
      left_inv := fun ⟨p, g⟩ ↦ Prod.ext (hP.elim 0 p) rfl
      right_inv := fun _ ↦ rfl }⟩
  | succ k =>
    let eFin : (Fin (k + 1) → R) ≃ₗ[R] (Fin (k + 1) →₀ R) :=
      (Finsupp.linearEquivFunOnFinite R R (Fin (k + 1))).symm
    let eCount : (ℕ →₀ (Fin (k + 1) → R)) ≃ₗ[R] (ℕ →₀ R) :=
      (Finsupp.mapRange.linearEquiv eFin).trans <|
        (Finsupp.curryLinearEquiv R).symm.trans <|
          Finsupp.domLCongr (Nat.divModEquiv (k + 1)).symm
    exact ⟨(((LinearEquiv.refl R P).prodCongr eCount.symm).trans
      (eilenbergSwindleEquiv α)).trans eCount⟩

/-- Every finitely generated projective left module $P$ over a ring $R$ becomes free after taking
the direct sum with a countably infinite free module $R^{(\mathbb{N})}$. -/
theorem free_prod_nat_finsupp (R : Type*) [Ring R] (P : Type*) [AddCommGroup P]
    [Module R P] [Module.Finite R P] [Module.Projective R P] :
    Module.Free R (P × (ℕ →₀ R)) := by
  obtain ⟨e⟩ := nonempty_prod_nat_finsupp_linearEquiv R P
  exact Module.Free.of_equiv e.symm

end EilenbergSwindle

/-! ### Permanence and finite characterization of stably free modules -/

section Permanence

/-- Coordinatewise splitting $(\Pi_0 i, (A_i \times B_i)) \simeq_R (\Pi_0 i, A_i) \times
(\Pi_0 i, B_i)$ over a finite index type. -/
private noncomputable def dfinsuppProdCodomainEquiv (R : Type*) [Semiring R] {ι : Type*}
    [Finite ι] (A B : ι → Type*) [∀ i, AddCommMonoid (A i)] [∀ i, Module R (A i)]
    [∀ i, AddCommMonoid (B i)] [∀ i, Module R (B i)] :
    (Π₀ i, A i × B i) ≃ₗ[R] (Π₀ i, A i) × (Π₀ i, B i) := by
  classical
  let _ : Fintype ι := Fintype.ofFinite ι
  let piSplit : (∀ i, A i × B i) ≃ₗ[R] (∀ i, A i) × (∀ i, B i) :=
    { toFun := fun f ↦ (fun i ↦ (f i).1, fun i ↦ (f i).2)
      map_add' := fun _ _ ↦ rfl
      map_smul' := fun _ _ ↦ rfl
      invFun := fun fg i ↦ (fg.1 i, fg.2 i)
      left_inv := fun _ ↦ rfl
      right_inv := fun _ ↦ rfl }
  exact (DFinsupp.linearEquivFunOnFintype (R := R)).trans <|
    piSplit.trans
      ((DFinsupp.linearEquivFunOnFintype (R := R)).symm.prodCongr
        (DFinsupp.linearEquivFunOnFintype (R := R)).symm)

namespace IsStablyFree

/-- Binary direct products of stably free modules over a ring $R$ are stably free. -/
instance prod {R : Type*} [Ring R] (M₁ : Type*) [AddCommGroup M₁] [Module R M₁]
    (M₂ : Type*) [AddCommGroup M₂] [Module R M₂] [IsStablyFree R M₁] [IsStablyFree R M₂] :
    IsStablyFree R (M₁ × M₂) := by
  obtain ⟨N₁, _, _, _, _, _⟩ := IsStablyFree.exist_free_prod R M₁
  obtain ⟨N₂, _, _, _, _, _⟩ := IsStablyFree.exist_free_prod R M₂
  have : Module.Free R ((M₁ × M₂) × (N₁ × N₂)) :=
    Module.Free.of_equiv (LinearEquiv.prodProdProdComm R M₁ M₂ N₁ N₂).symm
  exact IsStablyFree.of_free_prod R (M₁ × M₂) (N₁ × N₂)

/-- Finite `DFinsupp` direct sums of stably free modules over a ring $R$ are stably free. -/
instance dfinsupp {R : Type u} [Ring R] {ι : Type*} [Finite ι] (A : ι → Type*)
    [∀ i, AddCommGroup (A i)] [∀ i, Module R (A i)] [∀ i, IsStablyFree R (A i)] :
    IsStablyFree R (Π₀ i, A i) := by
  have hN := fun i ↦ IsStablyFree.exist_free_prod R (A i)
  let N : ι → Type u := fun i ↦ (hN i).choose
  let instAdd : ∀ i, AddCommGroup (N i) := fun i ↦ (hN i).choose_spec.choose
  let instMod : ∀ i, Module R (N i) := fun i ↦ (hN i).choose_spec.choose_spec.choose
  have instFin : ∀ i, Module.Finite R (N i) :=
    fun i ↦ (hN i).choose_spec.choose_spec.choose_spec.choose
  have instFreeN : ∀ i, Module.Free R (N i) :=
    fun i ↦ (hN i).choose_spec.choose_spec.choose_spec.choose_spec.choose
  have instFreeAN : ∀ i, Module.Free R (A i × N i) :=
    fun i ↦ (hN i).choose_spec.choose_spec.choose_spec.choose_spec.choose_spec
  let bN : Module.Basis (Σ i, Module.Free.ChooseBasisIndex R (N i)) R (Π₀ i, N i) :=
    DFinsupp.basis fun i ↦ Module.Free.chooseBasis R (N i)
  have : Module.Finite R (Π₀ i, N i) := Module.Finite.of_basis bN
  have : Module.Free R ((Π₀ i, A i) × (Π₀ i, N i)) :=
    Module.Free.of_equiv (dfinsuppProdCodomainEquiv R A N)
  exact IsStablyFree.of_free_prod R (Π₀ i, A i) (Π₀ i, N i)

/-- Finite direct sums $\bigoplus_{i \in \iota} A_i$ of stably free modules over a ring $R$ are
stably free. -/
instance directSum {R : Type*} [Ring R] {ι : Type*} [Finite ι] (A : ι → Type*)
    [∀ i, AddCommGroup (A i)] [∀ i, Module R (A i)] [∀ i, IsStablyFree R (A i)] :
    IsStablyFree R (⨁ i, A i) :=
  IsStablyFree.dfinsupp A

/-- Finite dependent products $\prod_{i \in \iota} A_i$ of stably free modules over a ring $R$ are
stably free. -/
instance pi {R : Type*} [Ring R] {ι : Type*} [Finite ι] (A : ι → Type*)
    [∀ i, AddCommGroup (A i)] [∀ i, Module R (A i)] [∀ i, IsStablyFree R (A i)] :
    IsStablyFree R (∀ i, A i) := by
  classical
  let _ : Fintype ι := Fintype.ofFinite ι
  exact IsStablyFree.equiv (DFinsupp.linearEquivFunOnFintype (R := R) (M := A))

/-- Scalar extension of a stably free $R$-module along any $R$-algebra $S$ over a commutative ring
$R$ yields a stably free left $S$-module $S \otimes_R M$. -/
instance tensorProduct {R : Type*} [CommRing R] (S : Type*) [Ring S] [Algebra R S]
    (M : Type*) [AddCommGroup M] [Module R M] [IsStablyFree R M] :
    IsStablyFree S (S ⊗[R] M) := by
  obtain ⟨N, _, _, _, _, _⟩ := IsStablyFree.exist_free_prod R M
  let bSN := Algebra.TensorProduct.basis S (Module.Free.chooseBasis R N)
  have : Module.Free S (S ⊗[R] N) := Module.Free.of_basis bSN
  have : Module.Finite S (S ⊗[R] N) := Module.Finite.of_basis bSN
  have : Module.Free S (S ⊗[R] (M × N)) :=
    Module.Free.of_basis (Algebra.TensorProduct.basis S (Module.Free.chooseBasis R (M × N)))
  have : Module.Free S ((S ⊗[R] M) × (S ⊗[R] N)) :=
    Module.Free.of_equiv (TensorProduct.prodRight R S S M N)
  exact IsStablyFree.of_free_prod S (S ⊗[R] M) (S ⊗[R] N)

end IsStablyFree

/-- A left $R$-module $M$ over a ring $R$ is both finitely generated and stably free if and only if
there exist $m, n \in \mathbb{N}$ and an $R$-linear isomorphism $M \times R^m \simeq_R R^n$. -/
theorem finite_and_isStablyFree_iff (R : Type u) [Ring R] (M : Type v) [AddCommGroup M]
    [Module R M] :
    (Module.Finite R M ∧ Module.IsStablyFree R M) ↔
      ∃ m n : ℕ, Nonempty ((M × (Fin m → R)) ≃ₗ[R] (Fin n → R)) := by
  constructor
  · rintro ⟨hMfin, hMsf⟩
    obtain ⟨N, _, _, _, _, _⟩ := IsStablyFree.exist_free_prod R M
    classical
    let bN := Module.Free.chooseBasis R N
    let bMN := Module.Free.chooseBasis R (M × N)
    let _ : Fintype (Module.Free.ChooseBasisIndex R N) := Fintype.ofFinite _
    let _ : Fintype (Module.Free.ChooseBasisIndex R (M × N)) := Fintype.ofFinite _
    let eN : N ≃ₗ[R] (Fin (Fintype.card (Module.Free.ChooseBasisIndex R N)) → R) :=
      bN.equivFun.trans (LinearEquiv.funCongrLeft R R (Fintype.equivFin _).symm)
    let eMN : (M × N) ≃ₗ[R] (Fin (Fintype.card (Module.Free.ChooseBasisIndex R (M × N))) → R) :=
      bMN.equivFun.trans (LinearEquiv.funCongrLeft R R (Fintype.equivFin _).symm)
    exact ⟨_, _, ⟨((LinearEquiv.refl R M).prodCongr eN.symm).trans eMN⟩⟩
  · rintro ⟨m, n, ⟨e⟩⟩
    have : Module.Finite R (M × (Fin m → R)) := Module.Finite.equiv e.symm
    have hfin : Module.Finite R M :=
      Module.Finite.of_surjective (LinearMap.fst R M (Fin m → R)) LinearMap.fst_surjective
    have : Module.Free R (M × (Fin m → R)) := Module.Free.of_equiv e.symm
    exact ⟨hfin, IsStablyFree.of_free_prod R M (Fin m → R)⟩

end Permanence

/-! ### Stalk-rank constancy and separating $(\mathbb{Q} \times \mathbb{Q})$-witness -/

section StalkRank

/-- If $M \times R^m \simeq_R R^n$ over a commutative ring $R$, then at every prime ideal
$\mathfrak{p} \in \mathrm{Spec}(R)$ the localized stalk rank satisfies
$\mathrm{rank}_{\mathfrak{p}}(M) + m = n$. -/
theorem rankAtStalk_add_eq_of_prod_fin_linearEquiv {R M : Type*} [CommRing R] [AddCommGroup M]
    [Module R M] {m n : ℕ} (e : (M × (Fin m → R)) ≃ₗ[R] (Fin n → R)) (p : PrimeSpectrum R) :
    Module.rankAtStalk M p + m = n := by
  rcases subsingleton_or_nontrivial R with hsub | hnon
  · exact False.elim (p.isPrime.ne_top (Subsingleton.elim p.asIdeal ⊤))
  · obtain ⟨hfin, hsf⟩ := (finite_and_isStablyFree_iff R M).mpr ⟨m, n, ⟨e⟩⟩
    have hprod := congr_fun (Module.rankAtStalk_prod (R := R) M (Fin m → R)) p
    have heq := congr_fun (Module.rankAtStalk_eq_of_equiv e) p
    rw [hprod] at heq
    simpa [Module.rankAtStalk_eq_finrank_of_free] using heq

/-- If $M \times R^m \simeq_R R^n$ over a commutative ring $R$, then at every prime ideal
$\mathfrak{p} \in \mathrm{Spec}(R)$ one has $\mathrm{rank}_{\mathfrak{p}}(M) = n - m$. -/
theorem rankAtStalk_eq_sub_of_prod_fin_linearEquiv {R M : Type*} [CommRing R] [AddCommGroup M]
    [Module R M] {m n : ℕ} (e : (M × (Fin m → R)) ≃ₗ[R] (Fin n → R)) (p : PrimeSpectrum R) :
    Module.rankAtStalk M p = n - m := by
  have h := rankAtStalk_add_eq_of_prod_fin_linearEquiv e p
  omega

/-- Over a nontrivial commutative ring $R$, any $R$-linear isomorphism
$M \times R^m \simeq_R R^n$ forces $m \le n$. -/
theorem le_of_prod_fin_linearEquiv {R M : Type*} [CommRing R] [Nontrivial R] [AddCommGroup M]
    [Module R M] {m n : ℕ} (e : (M × (Fin m → R)) ≃ₗ[R] (Fin n → R)) : m ≤ n := by
  let p : PrimeSpectrum R := Classical.arbitrary (PrimeSpectrum R)
  have h := rankAtStalk_add_eq_of_prod_fin_linearEquiv e p
  omega

/-- Every finitely generated stably free module $M$ over a commutative ring $R$ has constant stalk
rank across $\mathrm{Spec}(R)$. -/
theorem exists_rankAtStalk_eq_of_finite_of_isStablyFree (R M : Type*) [CommRing R] [AddCommGroup M]
    [Module R M] [Module.Finite R M] [Module.IsStablyFree R M] :
    ∃ d : ℕ, ∀ p : PrimeSpectrum R, Module.rankAtStalk M p = d := by
  obtain ⟨m, n, ⟨e⟩⟩ := (finite_and_isStablyFree_iff R M).mp ⟨inferInstance, inferInstance⟩
  exact ⟨n - m, rankAtStalk_eq_sub_of_prod_fin_linearEquiv e⟩

/-- Despite not being stably free, $P = (\mathbb{Q} \times \mathbb{Q}) \cdot (1, 0)$ is absorbed by
the countably infinite free module $(\mathbb{Q} \times \mathbb{Q})^{(\mathbb{N})}$. -/
theorem nonempty_span_one_zero_ratProd_prod_nat_finsupp_linearEquiv :
    Nonempty ((Ideal.span {((1 : ℚ), (0 : ℚ))} × (ℕ →₀ (ℚ × ℚ))) ≃ₗ[ℚ × ℚ] (ℕ →₀ (ℚ × ℚ))) :=
  nonempty_prod_nat_finsupp_linearEquiv (ℚ × ℚ) ratProdFstIdeal

/-- Helper showing that `rankAtStalk` vanishes at any prime `p` when an element outside `p`
annihilates `M`. -/
private lemma rankAtStalk_eq_zero_of_smul_eq_zero {R M : Type*} [CommRing R] [AddCommGroup M]
    [Module R M] (p : PrimeSpectrum R) {s : R} (hs : s ∉ p.asIdeal) (hann : ∀ m : M, s • m = 0) :
    Module.rankAtStalk M p = 0 := by
  have : Subsingleton (LocalizedModule p.asIdeal.primeCompl M) :=
    LocalizedModule.subsingleton_iff.mpr fun m ↦ ⟨s, hs, hann m⟩
  exact Module.finrank_zero_of_subsingleton

/-- The finitely generated projective $(\mathbb{Q} \times \mathbb{Q})$-module
$P = (\mathbb{Q} \times \mathbb{Q}) \cdot (1, 0)$ has stalk ranks $1$ and $0$ at the two prime
ideals of $\mathbb{Q} \times \mathbb{Q}$ and is therefore not stably free. -/
theorem not_isStablyFree_span_one_zero_ratProd :
    ¬ Module.IsStablyFree (ℚ × ℚ) (Ideal.span {((1 : ℚ), (0 : ℚ))}) := by
  let e₁ : ℚ × ℚ := (1, 0)
  let P : Ideal (ℚ × ℚ) := Ideal.span {e₁}
  let Q : Ideal (ℚ × ℚ) := Ideal.span {1 - e₁}
  have he₁ : IsIdempotentElem e₁ := by ext <;> simp [e₁]
  intro hPsf
  obtain ⟨d, hd⟩ := exists_rankAtStalk_eq_of_finite_of_isStablyFree (ℚ × ℚ) P
  have hbot : (⊥ : Ideal ℚ).IsPrime := ⟨bot_ne_top, fun hab ↦ by simpa using hab⟩
  let p₁ : PrimeSpectrum (ℚ × ℚ) := PrimeSpectrum.comap (RingHom.fst ℚ ℚ) ⟨⊥, hbot⟩
  let p₂ : PrimeSpectrum (ℚ × ℚ) := PrimeSpectrum.comap (RingHom.snd ℚ ℚ) ⟨⊥, hbot⟩
  have hp₂ : Module.rankAtStalk P p₂ = 0 := by
    refine rankAtStalk_eq_zero_of_smul_eq_zero p₂ (s := 1 - e₁)
      (by simp [p₂, e₁, PrimeSpectrum.comap]) fun ⟨x, hx⟩ ↦ ?_
    obtain ⟨a, rfl⟩ := Ideal.mem_span_singleton'.mp hx
    ext <;> simp [e₁]
  have hQp₁ : Module.rankAtStalk Q p₁ = 0 := by
    refine rankAtStalk_eq_zero_of_smul_eq_zero p₁ (s := e₁)
      (by simp [p₁, e₁, PrimeSpectrum.comap]) fun ⟨y, hy⟩ ↦ ?_
    obtain ⟨b, rfl⟩ := Ideal.mem_span_singleton'.mp hy
    ext <;> simp [e₁]
  have hPproj : Module.Projective (ℚ × ℚ) P := instProjectiveRatProdFstIdeal
  have hQproj : Module.Projective (ℚ × ℚ) Q := he₁.one_sub.projective_span_singleton
  let ePQ : (P × Q) ≃ₗ[ℚ × ℚ] (ℚ × ℚ) :=
    Submodule.prodEquivOfIsCompl P Q he₁.isCompl_span_singleton_one_sub
  have hsum : Module.rankAtStalk P p₁ + Module.rankAtStalk Q p₁ = 1 := by
    have heq := congr_fun (Module.rankAtStalk_eq_of_equiv ePQ) p₁
    have hprod := congr_fun (Module.rankAtStalk_prod (R := ℚ × ℚ) P Q) p₁
    rw [hprod] at heq
    simpa [Module.rankAtStalk_self] using heq
  have hp₁ : Module.rankAtStalk P p₁ = 1 := by omega
  have h1 := hd p₁
  have h2 := hd p₂
  omega

end StalkRank

/-! ### Unimodular functional kernels, Dedekind-finite rigidity, and length-two completion -/

section UnimodularKernel

/-- For any surjective left $R$-linear functional $\varphi : R^n \to R$ over a ring $R$, choosing a
preimage of $1$ splits the short exact sequence $0 \to \ker(\varphi) \to R^n \to R \to 0$ as an
$R$-linear isomorphism $\ker(\varphi) \times R \simeq_R R^n$. -/
theorem nonempty_ker_prod_self_linearEquiv {R : Type*} [Ring R] {n : ℕ}
    {φ : (Fin n → R) →ₗ[R] R} (hφ : Function.Surjective φ) :
    Nonempty ((LinearMap.ker φ × R) ≃ₗ[R] (Fin n → R)) := by
  obtain ⟨v, hv⟩ := hφ 1
  exact ⟨((LinearMap.exact_subtype_ker_map φ).splitSurjectiveEquiv Subtype.val_injective
    ⟨LinearMap.toSpanSingleton R (Fin n → R) v, LinearMap.ext fun r ↦ by simp [hv]⟩).val.symm⟩

/-- The kernel of any surjective left $R$-linear functional $\varphi : R^n \to R$ over a ring $R$
is finitely generated. -/
theorem finite_ker_of_surjective {R : Type*} [Ring R] {n : ℕ}
    {φ : (Fin n → R) →ₗ[R] R} (hφ : Function.Surjective φ) :
    Module.Finite R (LinearMap.ker φ) := by
  obtain ⟨e⟩ := nonempty_ker_prod_self_linearEquiv hφ
  have : Module.Finite R (LinearMap.ker φ × R) := Module.Finite.equiv e.symm
  exact Module.Finite.of_surjective (LinearMap.fst R (LinearMap.ker φ) R) LinearMap.fst_surjective

/-- The kernel of any surjective left $R$-linear functional $\varphi : R^n \to R$ over a ring $R$
is stably free. -/
theorem isStablyFree_ker_of_surjective {R : Type*} [Ring R] {n : ℕ}
    {φ : (Fin n → R) →ₗ[R] R} (hφ : Function.Surjective φ) :
    Module.IsStablyFree R (LinearMap.ker φ) := by
  obtain ⟨e⟩ := nonempty_ker_prod_self_linearEquiv hφ
  have : Module.Free R (LinearMap.ker φ × R) := Module.Free.of_equiv e.symm
  exact IsStablyFree.of_free_prod R (LinearMap.ker φ) R

/-- Over a Dedekind-finite semiring $R$ ($v u = 1 \Rightarrow u v = 1$), every surjective left
$R$-linear endomorphism $\varphi : R \to R$ is bijective. -/
theorem bijective_of_surjective_self {R : Type*} [Semiring R] [IsDedekindFiniteMonoid R]
    {φ : R →ₗ[R] R} (hφ : Function.Surjective φ) :
    Function.Bijective φ := by
  refine ⟨fun r₁ r₂ hr ↦ ?_, hφ⟩
  obtain ⟨v, hv⟩ := hφ 1
  have hmul (r : R) : φ r = r * φ 1 := by
    simpa using map_smul φ r (1 : R)
  have hvu : v * φ 1 = 1 := by
    rw [← hmul v]
    exact hv
  have huv : φ 1 * v = 1 := mul_eq_one_symm hvu
  have hr' : r₁ * φ 1 = r₂ * φ 1 := by
    rw [← hmul r₁, ← hmul r₂]
    exact hr
  calc
    r₁ = r₁ * (φ 1 * v) := by rw [huv, mul_one]
    _ = (r₁ * φ 1) * v := (mul_assoc r₁ (φ 1) v).symm
    _ = (r₂ * φ 1) * v := by rw [hr']
    _ = r₂ * (φ 1 * v) := mul_assoc r₂ (φ 1) v
    _ = r₂ := by rw [huv, mul_one]

/-- Over a Dedekind-finite semiring $R$, every surjective left $R$-linear endomorphism
$\varphi : R \to R$ has trivial kernel. -/
theorem ker_eq_bot_of_surjective_self {R : Type*} [Semiring R] [IsDedekindFiniteMonoid R]
    {φ : R →ₗ[R] R} (hφ : Function.Surjective φ) :
    LinearMap.ker φ = ⊥ := by
  ext x
  exact ⟨fun hx ↦ (bijective_of_surjective_self hφ).injective (by simpa using hx),
    fun hx ↦ by simp [(Submodule.mem_bot R).mp hx]⟩

/-- Over a Dedekind-finite semiring $R$, every surjective left $R$-linear functional
$\varphi : R^1 \to R$ is bijective. -/
theorem bijective_of_surjective_fin_one {R : Type*} [Semiring R] [IsDedekindFiniteMonoid R]
    {φ : (Fin 1 → R) →ₗ[R] R} (hφ : Function.Surjective φ) :
    Function.Bijective φ := by
  let e : R ≃ₗ[R] (Fin 1 → R) := (LinearEquiv.funUnique (Fin 1) R R).symm
  have hbij : Function.Bijective (φ ∘ₗ e.toLinearMap) :=
    bijective_of_surjective_self (hφ.comp e.surjective)
  refine ⟨fun u₁ u₂ hu ↦ ?_, hφ⟩
  have heq : (φ ∘ₗ e.toLinearMap) (e.symm u₁) = (φ ∘ₗ e.toLinearMap) (e.symm u₂) := by
    simp [hu]
  simpa using congrArg e (hbij.injective heq)

/-- Over a Dedekind-finite semiring $R$, every surjective left $R$-linear functional
$\varphi : R^1 \to R$ has trivial kernel $\ker(\varphi) = \bot$. -/
theorem ker_eq_bot_of_surjective_fin_one {R : Type*} [Semiring R] [IsDedekindFiniteMonoid R]
    {φ : (Fin 1 → R) →ₗ[R] R} (hφ : Function.Surjective φ) :
    LinearMap.ker φ = ⊥ := by
  ext x
  exact ⟨fun hx ↦ (bijective_of_surjective_fin_one hφ).injective (by simpa using hx),
    fun hx ↦ by simp [(Submodule.mem_bot R).mp hx]⟩

/-- Over a Dedekind-finite semiring $R$, the kernel of any surjective left $R$-linear functional
$\varphi : R^1 \to R$ is a subsingleton. -/
theorem subsingleton_ker_of_surjective_fin_one {R : Type*} [Semiring R] [IsDedekindFiniteMonoid R]
    {φ : (Fin 1 → R) →ₗ[R] R} (hφ : Function.Surjective φ) :
    Subsingleton (LinearMap.ker φ) := by
  rw [ker_eq_bot_of_surjective_fin_one hφ]
  infer_instance

end UnimodularKernel

/-! ### Unilateral shift endomorphisms and non-Dedekind-finite sharpness witness -/

section ShiftCounterexample

/-- The unilateral right-shift endomorphism $S \in \mathrm{End}_R(M^{(\mathbb{N})})$ defined by
$(S f)_0 = 0$ and $(S f)_{n+1} = f_n$. -/
noncomputable def finsuppRightShift (R M : Type*) [Semiring R] [AddCommMonoid M] [Module R M] :
    Module.End R (ℕ →₀ M) :=
  (eilenbergShiftEquiv R M).toLinearMap ∘ₗ LinearMap.inr R M (ℕ →₀ M)

/-- The unilateral left-shift endomorphism $L \in \mathrm{End}_R(M^{(\mathbb{N})})$ defined by
$(L g)_n = g_{n+1}$. -/
noncomputable def finsuppLeftShift (R M : Type*) [Semiring R] [AddCommMonoid M] [Module R M] :
    Module.End R (ℕ →₀ M) :=
  LinearMap.snd R M (ℕ →₀ M) ∘ₗ (eilenbergShiftEquiv R M).symm.toLinearMap

section ShiftEndAPI

variable {R M : Type*} [Semiring R] [AddCommMonoid M] [Module R M]

/-- Definitional unfolding of `finsuppRightShift R M`. -/
theorem finsuppRightShift_def :
    finsuppRightShift R M =
      (eilenbergShiftEquiv R M).toLinearMap ∘ₗ LinearMap.inr R M (ℕ →₀ M) := by rfl

/-- Definitional unfolding of `finsuppLeftShift R M`. -/
theorem finsuppLeftShift_def :
    finsuppLeftShift R M =
      LinearMap.snd R M (ℕ →₀ M) ∘ₗ (eilenbergShiftEquiv R M).symm.toLinearMap := by rfl

/-- The `0`-th coordinate of `finsuppRightShift R M f` is `0`. -/
@[simp, grind =]
theorem finsuppRightShift_apply_zero (f : ℕ →₀ M) :
    finsuppRightShift R M f 0 = 0 := by
  simp [finsuppRightShift_def]

/-- The `(n + 1)`-st coordinate of `finsuppRightShift R M f` is `f n`. -/
@[simp, grind =]
theorem finsuppRightShift_apply_succ (f : ℕ →₀ M) (n : ℕ) :
    finsuppRightShift R M f (n + 1) = f n := by
  simp [finsuppRightShift_def]

/-- The `n`-th coordinate of `finsuppLeftShift R M g` is `g (n + 1)`. -/
@[simp, grind =]
theorem finsuppLeftShift_apply (g : ℕ →₀ M) (n : ℕ) :
    finsuppLeftShift R M g n = g (n + 1) := by
  simp [finsuppLeftShift_def]

/-- The left shift is a left inverse to the right shift in `Module.End R (ℕ →₀ M)`. -/
@[simp, grind =]
theorem finsuppLeftShift_mul_finsuppRightShift :
    finsuppLeftShift R M * finsuppRightShift R M = 1 := by
  ext f n
  simp

end ShiftEndAPI

/-- Whenever $M$ is a nontrivial module over a semiring $R$, the endomorphism ring
$\mathrm{End}_R(M^{(\mathbb{N})})$ is not Dedekind-finite because $L \circ S = \mathrm{id}$ whereas
$(S \circ L)(e_0 \cdot m)_0 = 0 \ne m$. -/
theorem not_isDedekindFiniteMonoid_end_nat_finsupp (R M : Type*) [Semiring R] [AddCommMonoid M]
    [Module R M] [Nontrivial M] :
    ¬ IsDedekindFiniteMonoid (Module.End R (ℕ →₀ M)) := by
  intro hDed
  obtain ⟨m, hm⟩ := exists_ne (0 : M)
  have hSR : finsuppRightShift R M * finsuppLeftShift R M = 1 :=
    mul_eq_one_symm (finsuppLeftShift_mul_finsuppRightShift (R := R) (M := M))
  have hev := congr_arg (fun T : Module.End R (ℕ →₀ M) ↦ T (Finsupp.single 0 m) 0) hSR
  simp at hev
  exact hm hev.symm

/-- Concrete sharpness witness: $\mathrm{End}_{\mathbb{Q}}(\mathbb{Q}^{(\mathbb{N})})$ is not
Dedekind-finite. -/
theorem not_isDedekindFiniteMonoid_end_nat_finsupp_rat :
    ¬ IsDedekindFiniteMonoid (Module.End ℚ (ℕ →₀ ℚ)) :=
  not_isDedekindFiniteMonoid_end_nat_finsupp ℚ ℚ

/-- Right multiplication by `finsuppRightShift R M` as a left
$\mathrm{End}_R(M^{(\mathbb{N})})$-linear functional on
$(\mathrm{End}_R(M^{(\mathbb{N})}))^1$. -/
noncomputable def finsuppRightShiftFinOneMap (R M : Type*) [Semiring R] [AddCommMonoid M]
    [Module R M] :
    (Fin 1 → Module.End R (ℕ →₀ M)) →ₗ[Module.End R (ℕ →₀ M)] Module.End R (ℕ →₀ M) where
  toFun A := A 0 * finsuppRightShift R M
  map_add' A B := add_mul (A 0) (B 0) (finsuppRightShift R M)
  map_smul' C A := by simp [smul_eq_mul, mul_assoc]

/-- Evaluating `finsuppRightShiftFinOneMap R M` on `A` gives `A 0 * finsuppRightShift R M`. -/
@[simp, grind =]
theorem finsuppRightShiftFinOneMap_apply {R M : Type*} [Semiring R] [AddCommMonoid M]
    [Module R M] (A : Fin 1 → Module.End R (ℕ →₀ M)) :
    finsuppRightShiftFinOneMap R M A = A 0 * finsuppRightShift R M := by rfl

/-- Right multiplication by the right shift $S$ on $\mathrm{End}_R(M^{(\mathbb{N})})^1$ is
surjective, since $(B \circ L) \circ S = B \circ (L \circ S) = B$. -/
theorem surjective_finsuppRightShiftFinOneMap (R M : Type*) [Semiring R] [AddCommMonoid M]
    [Module R M] :
    Function.Surjective (finsuppRightShiftFinOneMap R M) := fun B ↦
  ⟨fun _ ↦ B * finsuppLeftShift R M, by simp [mul_assoc]⟩

/-- When $M$ is a nontrivial module over a ring $R$, the surjective rank-one functional
`finsuppRightShiftFinOneMap R M` has nontrivial kernel containing $1 - S \circ L$. -/
theorem nontrivial_ker_finsuppRightShiftFinOneMap (R M : Type*) [Ring R] [AddCommGroup M]
    [Module R M] [Nontrivial M] :
    Nontrivial (LinearMap.ker (finsuppRightShiftFinOneMap R M)) := by
  obtain ⟨m, hm⟩ := exists_ne (0 : M)
  let P₀ : Module.End R (ℕ →₀ M) := 1 - finsuppRightShift R M * finsuppLeftShift R M
  have hmem : (fun _ : Fin 1 ↦ P₀) ∈ LinearMap.ker (finsuppRightShiftFinOneMap R M) := by
    simp [LinearMap.mem_ker, P₀, sub_mul, mul_assoc]
  have hne : (fun _ : Fin 1 ↦ P₀) ≠ 0 := by
    intro h0
    have hev := congr_arg (fun A : Fin 1 → Module.End R (ℕ →₀ M) ↦
      A 0 (Finsupp.single 0 m) 0) h0
    exact hm (by simpa [P₀] using hev)
  exact ⟨⟨⟨fun _ ↦ P₀, hmem⟩, 0, Subtype.coe_ne_coe.mp hne⟩⟩

/-- When $M$ is a nontrivial module over a ring $R$, the kernel of
`finsuppRightShiftFinOneMap R M` is nonzero. -/
theorem ker_finsuppRightShiftFinOneMap_ne_bot (R M : Type*) [Ring R] [AddCommGroup M]
    [Module R M] [Nontrivial M] :
    LinearMap.ker (finsuppRightShiftFinOneMap R M) ≠ ⊥ := by
  have hnon := nontrivial_ker_finsuppRightShiftFinOneMap R M
  intro hbot
  rw [hbot] at hnon
  exact not_subsingleton (⊥ : Submodule (Module.End R (ℕ →₀ M)) (Fin 1 → Module.End R (ℕ →₀ M)))
    inferInstance

/-- Concrete sharpness witness over $E = \mathrm{End}_{\mathbb{Q}}(\mathbb{Q}^{(\mathbb{N})})$:
`finsuppRightShiftFinOneMap ℚ ℚ : (Fin 1 → E) →ₗ[E] E` is surjective with nontrivial kernel. -/
theorem nontrivial_ker_finsuppRightShiftFinOneMap_rat :
    Function.Surjective (finsuppRightShiftFinOneMap ℚ ℚ) ∧
      Nontrivial (LinearMap.ker (finsuppRightShiftFinOneMap ℚ ℚ)) ∧
      LinearMap.ker (finsuppRightShiftFinOneMap ℚ ℚ) ≠ ⊥ :=
  ⟨surjective_finsuppRightShiftFinOneMap ℚ ℚ,
    nontrivial_ker_finsuppRightShiftFinOneMap ℚ ℚ,
    ker_finsuppRightShiftFinOneMap_ne_bot ℚ ℚ⟩

end ShiftCounterexample

/-! ### Explicit length-two unimodular kernel isomorphism and $\mathrm{SL}_2$ completion -/

section LengthTwoCompletion

private lemma apply_fin_two_eq {R : Type*} [Semiring R] (φ : (Fin 2 → R) →ₗ[R] R)
    (u : Fin 2 → R) :
    φ u = u 0 * φ ![1, 0] + u 1 * φ ![0, 1] := by
  have hu : u = u 0 • ![1, 0] + u 1 • ![0, 1] := by
    ext i
    fin_cases i <;> simp
  conv_lhs => rw [hu]
  rw [map_add, map_smul, map_smul, smul_eq_mul, smul_eq_mul]

/-- Explicit rank-one $R$-linear isomorphism $R \xrightarrow{\sim} \ker(\varphi)$ for a linear
functional $\varphi : R^2 \to R$ over a commutative ring $R$ equipped with Bézout coefficients
$\varphi(1, 0) x + \varphi(0, 1) y = 1$, sending $c \mapsto (-c \varphi(0, 1), c \varphi(1, 0))$
with inverse $(u_0, u_1) \mapsto u_1 x - u_0 y$. -/
def kerFinTwoEquiv {R : Type*} [CommRing R] (φ : (Fin 2 → R) →ₗ[R] R) (x y : R)
    (hxy : φ ![1, 0] * x + φ ![0, 1] * y = 1) :
    R ≃ₗ[R] LinearMap.ker φ where
  toFun c := ⟨![-c * φ ![0, 1], c * φ ![1, 0]], by
    rw [LinearMap.mem_ker, apply_fin_two_eq]
    simp only [Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_fin_one]
    ring⟩
  map_add' c₁ c₂ := by
    apply Subtype.ext
    ext i
    fin_cases i <;> simp <;> ring
  map_smul' r c := by
    apply Subtype.ext
    ext i
    fin_cases i <;> simp [smul_eq_mul] <;> ring
  invFun u := u.val 1 * x - u.val 0 * y
  left_inv c := by
    simp only [Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_fin_one]
    calc
      c * φ ![1, 0] * x - -c * φ ![0, 1] * y = c * (φ ![1, 0] * x + φ ![0, 1] * y) := by ring
      _ = c := by rw [hxy, mul_one]
  right_inv := fun ⟨u, hu⟩ ↦ by
    have hu' : u 0 * φ ![1, 0] + u 1 * φ ![0, 1] = 0 := by
      rwa [LinearMap.mem_ker, apply_fin_two_eq] at hu
    apply Subtype.ext
    ext i
    fin_cases i
    · simp only [Fin.zero_eta, Matrix.cons_val_zero]
      calc
        -(u 1 * x - u 0 * y) * φ ![0, 1] =
            u 0 * (φ ![1, 0] * x + φ ![0, 1] * y) - (u 0 * φ ![1, 0] + u 1 * φ ![0, 1]) * x := by
          ring
        _ = u 0 := by rw [hxy, hu']; ring
    · simp only [Fin.mk_one, Matrix.cons_val_one, Matrix.cons_val_fin_one]
      calc
        (u 1 * x - u 0 * y) * φ ![1, 0] =
            u 1 * (φ ![1, 0] * x + φ ![0, 1] * y) - (u 0 * φ ![1, 0] + u 1 * φ ![0, 1]) * y := by
          ring
        _ = u 1 := by rw [hxy, hu']; ring

section KerFinTwoAPI

variable {R : Type*} [CommRing R]

/-- Coercing `kerFinTwoEquiv φ x y hxy c` to `Fin 2 → R` yields
`![-c * φ ![0, 1], c * φ ![1, 0]]`. -/
@[simp, grind =]
theorem coe_kerFinTwoEquiv_apply (φ : (Fin 2 → R) →ₗ[R] R) (x y : R)
    (hxy : φ ![1, 0] * x + φ ![0, 1] * y = 1) (c : R) :
    (kerFinTwoEquiv φ x y hxy c : Fin 2 → R) = ![-c * φ ![0, 1], c * φ ![1, 0]] := by rfl

/-- Evaluating `(kerFinTwoEquiv φ x y hxy).symm` on `u ∈ ker φ` yields `u.1 1 * x - u.1 0 * y`. -/
@[simp, grind =]
theorem kerFinTwoEquiv_symm_apply (φ : (Fin 2 → R) →ₗ[R] R) (x y : R)
    (hxy : φ ![1, 0] * x + φ ![0, 1] * y = 1) (u : LinearMap.ker φ) :
    (kerFinTwoEquiv φ x y hxy).symm u = u.val 1 * x - u.val 0 * y := by rfl

/-- Over a commutative ring $R$, the kernel of any surjective linear functional
$\varphi : R^2 \to R$ is $R$-linearly isomorphic to $R$. -/
theorem nonempty_self_linearEquiv_ker_fin_two {φ : (Fin 2 → R) →ₗ[R] R}
    (hφ : Function.Surjective φ) :
    Nonempty (R ≃ₗ[R] LinearMap.ker φ) := by
  obtain ⟨w, hw⟩ := hφ 1
  have hxy : φ ![1, 0] * w 0 + φ ![0, 1] * w 1 = 1 := by
    rw [apply_fin_two_eq] at hw
    linear_combination hw
  exact ⟨kerFinTwoEquiv φ (w 0) (w 1) hxy⟩

/-- Over a commutative ring $R$, the kernel of any surjective linear functional
$\varphi : R^2 \to R$ is a free $R$-module. -/
theorem free_ker_fin_two {φ : (Fin 2 → R) →ₗ[R] R} (hφ : Function.Surjective φ) :
    Module.Free R (LinearMap.ker φ) := by
  obtain ⟨e⟩ := nonempty_self_linearEquiv_ker_fin_two hφ
  exact Module.Free.of_equiv e

end KerFinTwoAPI

/-- Explicit $2 \times 2$ completion matrix $\begin{pmatrix} a & b \\ -y & x \end{pmatrix}$
associated to a length-two row $(a, b)$ and auxiliary scalars $(x, y)$. -/
def unimodularCompletionFinTwo {R : Type*} [Neg R] (a b x y : R) : Matrix (Fin 2) (Fin 2) R :=
  Matrix.of ![![a, b], ![-y, x]]

/-- Definitional unfolding of `unimodularCompletionFinTwo`. -/
theorem unimodularCompletionFinTwo_def {R : Type*} [Neg R] (a b x y : R) :
    unimodularCompletionFinTwo a b x y = Matrix.of ![![a, b], ![-y, x]] := by rfl

/-- The `(0, 0)` entry of `unimodularCompletionFinTwo a b x y` is `a`. -/
@[simp, grind =]
theorem unimodularCompletionFinTwo_zero_zero {R : Type*} [Neg R] (a b x y : R) :
    unimodularCompletionFinTwo a b x y 0 0 = a := by rfl

/-- The `(0, 1)` entry of `unimodularCompletionFinTwo a b x y` is `b`. -/
@[simp, grind =]
theorem unimodularCompletionFinTwo_zero_one {R : Type*} [Neg R] (a b x y : R) :
    unimodularCompletionFinTwo a b x y 0 1 = b := by rfl

/-- The `(1, 0)` entry of `unimodularCompletionFinTwo a b x y` is `-y`. -/
@[simp, grind =]
theorem unimodularCompletionFinTwo_one_zero {R : Type*} [Neg R] (a b x y : R) :
    unimodularCompletionFinTwo a b x y 1 0 = -y := by rfl

/-- The `(1, 1)` entry of `unimodularCompletionFinTwo a b x y` is `x`. -/
@[simp, grind =]
theorem unimodularCompletionFinTwo_one_one {R : Type*} [Neg R] (a b x y : R) :
    unimodularCompletionFinTwo a b x y 1 1 = x := by rfl

/-- The determinant of `unimodularCompletionFinTwo a b x y` over a commutative ring is
`a * x + b * y`. -/
theorem det_unimodularCompletionFinTwo_eq {R : Type*} [CommRing R] (a b x y : R) :
    (unimodularCompletionFinTwo a b x y).det = a * x + b * y := by
  rw [Matrix.det_fin_two]
  simp [sub_neg_eq_add]

/-- When `a * x + b * y = 1` over a commutative ring, `unimodularCompletionFinTwo a b x y` has
determinant `1`. -/
@[simp]
theorem det_unimodularCompletionFinTwo {R : Type*} [CommRing R] {a b x y : R}
    (hxy : a * x + b * y = 1) :
    (unimodularCompletionFinTwo a b x y).det = 1 := by
  rw [det_unimodularCompletionFinTwo_eq, hxy]

/-- Completion of a unimodular row $(a, b)$ satisfying $a x + b y = 1$ over a commutative ring $R$
to an explicit element $\begin{pmatrix} a & b \\ -y & x \end{pmatrix} \in \mathrm{SL}_2(R)$. -/
def unimodularCompletionSL2 {R : Type*} [CommRing R] (a b x y : R)
    (hxy : a * x + b * y = 1) : Matrix.SpecialLinearGroup (Fin 2) R :=
  ⟨unimodularCompletionFinTwo a b x y, det_unimodularCompletionFinTwo hxy⟩

/-- Definitional unfolding of `unimodularCompletionSL2`. -/
theorem unimodularCompletionSL2_def {R : Type*} [CommRing R] (a b x y : R)
    (hxy : a * x + b * y = 1) :
    unimodularCompletionSL2 a b x y hxy =
      ⟨unimodularCompletionFinTwo a b x y, det_unimodularCompletionFinTwo hxy⟩ := by rfl

/-- Coercing `unimodularCompletionSL2 a b x y hxy` to a `2 × 2` matrix gives
`unimodularCompletionFinTwo a b x y`. -/
@[simp, grind =]
theorem coe_unimodularCompletionSL2 {R : Type*} [CommRing R] (a b x y : R)
    (hxy : a * x + b * y = 1) :
    (unimodularCompletionSL2 a b x y hxy : Matrix (Fin 2) (Fin 2) R) =
      unimodularCompletionFinTwo a b x y := by rfl

/-- Concrete unimodular functional $\mathbb{Z}^2 \to \mathbb{Z}$ sending $(u_0, u_1) \mapsto
2 u_0 + 3 u_1$, used as a nontrivial positive witness for unimodular stably free kernels. -/
def twoThreeIntLinearMap : (Fin 2 → ℤ) →ₗ[ℤ] ℤ where
  toFun u := 2 * u 0 + 3 * u 1
  map_add' u v := by simp; ring
  map_smul' r u := by simp; ring

/-- Evaluating `twoThreeIntLinearMap` on `u : Fin 2 → ℤ` gives `2 * u 0 + 3 * u 1`. -/
@[simp, grind =]
theorem twoThreeIntLinearMap_apply (u : Fin 2 → ℤ) :
    twoThreeIntLinearMap u = 2 * u 0 + 3 * u 1 := by rfl

/-- The unimodular functional `twoThreeIntLinearMap` on $\mathbb{Z}^2$ is surjective and its kernel
is nontrivial, finitely generated, stably free, and free over $\mathbb{Z}$. -/
theorem nontrivial_and_isStablyFree_ker_twoThreeIntLinearMap :
    Function.Surjective twoThreeIntLinearMap ∧
      Nontrivial (LinearMap.ker twoThreeIntLinearMap) ∧
      Module.Finite ℤ (LinearMap.ker twoThreeIntLinearMap) ∧
      Module.IsStablyFree ℤ (LinearMap.ker twoThreeIntLinearMap) ∧
      Module.Free ℤ (LinearMap.ker twoThreeIntLinearMap) := by
  have hsurj : Function.Surjective twoThreeIntLinearMap := fun z ↦
    ⟨![-z, z], by simp; ring⟩
  let e := kerFinTwoEquiv twoThreeIntLinearMap (-1) 1 (by simp)
  have hnon : Nontrivial (LinearMap.ker twoThreeIntLinearMap) := e.toEquiv.symm.nontrivial
  exact ⟨hsurj, hnon, finite_ker_of_surjective hsurj,
    isStablyFree_ker_of_surjective hsurj, free_ker_fin_two hsurj⟩

end LengthTwoCompletion

end Module
