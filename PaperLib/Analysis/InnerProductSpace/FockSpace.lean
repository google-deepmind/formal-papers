module

public import Mathlib.Analysis.InnerProductSpace.ProdL2
public import Mathlib.Analysis.InnerProductSpace.Symmetric
public import Mathlib.Analysis.InnerProductSpace.TensorProduct
public import Mathlib.LinearAlgebra.DirectSum.TensorProduct

import Mathlib.Analysis.InnerProductSpace.Basic

/-!
# Boolean and Algebraic Full Fock Spaces

Boolean and algebraic full Fock spaces over a complex inner product space $H$, together with
their vacuum vectors, vacuum state functionals, creation, annihilation, gauge, and field
operators, symmetry properties, Boolean vacuum moment recursion, and the canonical linear
isometric decomposition $\mathbb{C} \oplus_2 (\mathcal{F}(H) \otimes H) \simeq \mathcal{F}(H)$
intertwining Boolean and free field operators.

All constructions work on an arbitrary complex pre-Hilbert space $H$ without assuming
completeness, since algebraic direct sums suffice for polynomial vacuum moments and algebraic
operator identities.

## Main declarations

* `InnerProductSpace.BooleanFock`, `InnerProductSpace.boolVacuum`,
  `InnerProductSpace.boolVacuumProj`, `InnerProductSpace.boolVacuumState`: the Boolean Fock space
  `WithLp 2 (ℂ × H)`, its unit vacuum vector, vacuum projection, and vacuum state functional.
* `InnerProductSpace.boolCreate`, `InnerProductSpace.boolAnnih`, `InnerProductSpace.boolGauge`,
  `InnerProductSpace.boolScalar`, `InnerProductSpace.boolFieldOp`: creation, annihilation, gauge,
  vacuum-scalar, and combined field operators on `BooleanFock H`.
* `InnerProductSpace.inner_boolCreate_eq_inner_boolAnnih`,
  `InnerProductSpace.isSymmetric_boolFieldOp`: adjoint pairing and symmetry on `BooleanFock H`.
* `InnerProductSpace.boolCumulantWeight`,
  `InnerProductSpace.boolFieldOp_listProd_apply_vacuum_snd`,
  `InnerProductSpace.boolVacuumState_listProd_cons`: recursive vacuum action and Boolean
  moment-cumulant expansion for products of Boolean field operators.
* `InnerProductSpace.TensorPower`, `InnerProductSpace.FullFock`,
  `InnerProductSpace.FullFock.instNormedAddCommGroup`,
  `InnerProductSpace.FullFock.instInnerProductSpace`: left-associated tensor powers and the
  algebraic full Fock space $\bigoplus_{n \ge 0} H^{\otimes n}$ equipped with its orthogonal
  direct-sum inner product.
* `InnerProductSpace.fullVacuum`, `InnerProductSpace.fullVacuumProj`,
  `InnerProductSpace.fullVacuumState`, `InnerProductSpace.fullCreate`,
  `InnerProductSpace.fullAnnih`, `InnerProductSpace.fullGauge`, `InnerProductSpace.fullFieldOp`:
  vacuum vector, vacuum projection, vacuum state, left creation/annihilation/gauge operators, and
  free field operators on `FullFock H`.
* `InnerProductSpace.inner_fullCreate_eq_inner_fullAnnih`,
  `InnerProductSpace.isSymmetric_fullFieldOp`: adjoint pairing and symmetry on `FullFock H`.
* `InnerProductSpace.boolFockEquivFullFock`,
  `InnerProductSpace.boolFockEquivFullFock_intertwines_fieldOp`,
  `InnerProductSpace.fullVacuumState_listProd_eq_boolVacuumState`: canonical linear isometric
  equivalence $\mathrm{BooleanFock}(\mathrm{FullFock}(H) \otimes H) \simeq \mathrm{FullFock}(H)$
  and its intertwining identity for field operators.
* `InnerProductSpace.exists_boolVacuumState_nontrivial`,
  `InnerProductSpace.exists_fullVacuumState_nontrivial`: explicit non-vacuity witnesses on `ℂ`.
-/

@[expose] public section
noncomputable section

open scoped DirectSum InnerProductSpace TensorProduct

namespace InnerProductSpace

/-! ### Part 1: Boolean Fock Space -/

section BooleanFockBasic

variable (H : Type*)

/-- The Boolean Fock space $\mathbb{C}\Omega \oplus_2 H$ over a complex inner product space $H$,
realized as the $\ell^2$ direct sum `WithLp 2 (ℂ × H)`. -/
abbrev BooleanFock := WithLp 2 (ℂ × H)

lemma boolFock_ext {H : Type*} {x y : BooleanFock H} (h1 : x.fst = y.fst) (h2 : x.snd = y.snd) :
    x = y :=
  WithLp.ofLp_injective 2 (Prod.ext h1 h2)

end BooleanFockBasic

section BooleanFockZero

variable {H : Type*} [Zero H]

/-- The unit vacuum vector $\Omega = (1, 0)$ in the Boolean Fock space `BooleanFock H`. -/
def boolVacuum : BooleanFock H := WithLp.toLp 2 ((1 : ℂ), (0 : H))

lemma boolVacuum_def : (boolVacuum : BooleanFock H) = WithLp.toLp 2 ((1 : ℂ), (0 : H)) := rfl

@[simp] lemma boolVacuum_fst : (boolVacuum : BooleanFock H).fst = 1 := rfl

@[simp] lemma boolVacuum_snd : (boolVacuum : BooleanFock H).snd = 0 := rfl

end BooleanFockZero

section BooleanFockAlgebra

variable {H : Type*} [AddCommGroup H] [Module ℂ H]

/-- The orthogonal projection $P_\Omega : (c, v) \mapsto (c, 0)$ onto the vacuum line in
`BooleanFock H`. -/
def boolVacuumProj : BooleanFock H →ₗ[ℂ] BooleanFock H where
  toFun x := WithLp.toLp 2 (x.fst, (0 : H))
  map_add' _ _ := boolFock_ext rfl (add_zero 0).symm
  map_smul' c _ := boolFock_ext rfl (smul_zero c).symm

lemma boolVacuumProj_def (x : BooleanFock H) :
    boolVacuumProj x = WithLp.toLp 2 (x.fst, (0 : H)) := rfl

@[simp] lemma boolVacuumProj_fst (x : BooleanFock H) : (boolVacuumProj x).fst = x.fst := rfl

@[simp] lemma boolVacuumProj_snd (x : BooleanFock H) : (boolVacuumProj x).snd = 0 := rfl

@[simp]
lemma boolVacuumProj_vacuum : boolVacuumProj (boolVacuum : BooleanFock H) = boolVacuum := rfl

/-- The Boolean creation operator $a_\zeta^{b,+} : (c, v) \mapsto (0, c \zeta)$ on
`BooleanFock H`. -/
def boolCreate (ζ : H) : BooleanFock H →ₗ[ℂ] BooleanFock H where
  toFun x := WithLp.toLp 2 ((0 : ℂ), x.fst • ζ)
  map_add' x y := boolFock_ext (add_zero 0).symm (add_smul x.fst y.fst ζ)
  map_smul' c x := boolFock_ext (mul_zero c).symm (mul_smul c x.fst ζ)

lemma boolCreate_def (ζ : H) (x : BooleanFock H) :
    boolCreate ζ x = WithLp.toLp 2 ((0 : ℂ), x.fst • ζ) := rfl

@[simp] lemma boolCreate_fst (ζ : H) (x : BooleanFock H) : (boolCreate ζ x).fst = 0 := rfl

@[simp] lemma boolCreate_snd (ζ : H) (x : BooleanFock H) : (boolCreate ζ x).snd = x.fst • ζ := rfl

/-- The Boolean gauge (second-component) operator $(c, v) \mapsto (0, T v)$ induced by a linear
operator $T : H \to H$ on `BooleanFock H`. -/
def boolGauge (T : H →ₗ[ℂ] H) : BooleanFock H →ₗ[ℂ] BooleanFock H where
  toFun x := WithLp.toLp 2 ((0 : ℂ), T x.snd)
  map_add' x y := boolFock_ext (add_zero 0).symm (map_add T x.snd y.snd)
  map_smul' c x := boolFock_ext (mul_zero c).symm (map_smul T c x.snd)

lemma boolGauge_def (T : H →ₗ[ℂ] H) (x : BooleanFock H) :
    boolGauge T x = WithLp.toLp 2 ((0 : ℂ), T x.snd) := rfl

@[simp] lemma boolGauge_fst (T : H →ₗ[ℂ] H) (x : BooleanFock H) : (boolGauge T x).fst = 0 := rfl

@[simp] lemma boolGauge_snd (T : H →ₗ[ℂ] H) (x : BooleanFock H) :
    (boolGauge T x).snd = T x.snd := rfl

/-- The Boolean vacuum scalar operator $\lambda P_\Omega : (c, v) \mapsto (\lambda c, 0)$ on
`BooleanFock H`. -/
def boolScalar (lam : ℂ) : BooleanFock H →ₗ[ℂ] BooleanFock H :=
  lam • boolVacuumProj

lemma boolScalar_def (lam : ℂ) : boolScalar (H := H) lam = lam • boolVacuumProj := rfl

@[simp] lemma boolScalar_fst (lam : ℂ) (x : BooleanFock H) :
    (boolScalar lam x).fst = lam * x.fst := rfl

@[simp] lemma boolScalar_snd (lam : ℂ) (x : BooleanFock H) :
    (boolScalar lam x).snd = 0 := by
  simp [boolScalar]

end BooleanFockAlgebra

section BooleanFockInner

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H]

lemma inner_boolVacuum_self : ⟪(boolVacuum : BooleanFock H), boolVacuum⟫_ℂ = 1 := by
  rw [WithLp.prod_inner_apply]
  simp

@[simp]
lemma norm_boolVacuum : ‖(boolVacuum : BooleanFock H)‖ = 1 := by
  rw [← sq_eq_sq₀ (norm_nonneg _) zero_le_one, one_pow, ← inner_self_eq_norm_sq (𝕜 := ℂ),
    inner_boolVacuum_self, RCLike.one_re]

lemma inner_boolVacuum_left (x : BooleanFock H) :
    ⟪(boolVacuum : BooleanFock H), x⟫_ℂ = x.fst := by
  simp

lemma inner_boolVacuum_right (x : BooleanFock H) :
    ⟪x, (boolVacuum : BooleanFock H)⟫_ℂ = starRingEnd ℂ x.fst := by
  simp

/-- The vacuum projection `boolVacuumProj` is symmetric on `BooleanFock H`. -/
theorem isSymmetric_boolVacuumProj : (boolVacuumProj (H := H)).IsSymmetric := by
  intro x y
  simp [WithLp.prod_inner_apply]

/-- The vacuum state functional $T \mapsto \langle \Omega, T \Omega \rangle$ on linear operators
acting on `BooleanFock H`. -/
def boolVacuumState : (BooleanFock H →ₗ[ℂ] BooleanFock H) →ₗ[ℂ] ℂ where
  toFun T := ⟪(boolVacuum : BooleanFock H), T boolVacuum⟫_ℂ
  map_add' S T := by simp
  map_smul' c T := by simp

lemma boolVacuumState_def (T : BooleanFock H →ₗ[ℂ] BooleanFock H) :
    boolVacuumState T = ⟪(boolVacuum : BooleanFock H), T boolVacuum⟫_ℂ := rfl

@[simp]
lemma boolVacuumState_apply (T : BooleanFock H →ₗ[ℂ] BooleanFock H) :
    boolVacuumState T = (T boolVacuum).fst := by
  simp [boolVacuumState]

lemma boolVacuumState_id :
    boolVacuumState (LinearMap.id : BooleanFock H →ₗ[ℂ] BooleanFock H) = 1 := by
  simp

lemma boolVacuumState_one : boolVacuumState (1 : BooleanFock H →ₗ[ℂ] BooleanFock H) = 1 := by
  simp

/-- The Boolean annihilation operator $a_\zeta^{b,-} : (c, v) \mapsto (\langle \zeta, v \rangle, 0)$
on `BooleanFock H`. -/
def boolAnnih (ζ : H) : BooleanFock H →ₗ[ℂ] BooleanFock H where
  toFun x := WithLp.toLp 2 (⟪ζ, x.snd⟫_ℂ, (0 : H))
  map_add' x y := boolFock_ext (inner_add_right ζ x.snd y.snd) (add_zero 0).symm
  map_smul' c x := boolFock_ext (inner_smul_right ζ x.snd c) (smul_zero c).symm

lemma boolAnnih_def (ζ : H) (x : BooleanFock H) :
    boolAnnih ζ x = WithLp.toLp 2 (⟪ζ, x.snd⟫_ℂ, (0 : H)) := rfl

@[simp] lemma boolAnnih_fst (ζ : H) (x : BooleanFock H) :
    (boolAnnih ζ x).fst = ⟪ζ, x.snd⟫_ℂ := rfl

@[simp] lemma boolAnnih_snd (ζ : H) (x : BooleanFock H) :
    (boolAnnih ζ x).snd = 0 := rfl

/-- The Boolean field operator $a_\zeta^{b,+} + a_\zeta^{b,-} + T + \lambda P_\Omega$ on
`BooleanFock H`. -/
def boolFieldOp (ζ : H) (T : H →ₗ[ℂ] H) (lam : ℂ) : BooleanFock H →ₗ[ℂ] BooleanFock H :=
  boolCreate ζ + boolAnnih ζ + boolGauge T + boolScalar lam

lemma boolFieldOp_def (ζ : H) (T : H →ₗ[ℂ] H) (lam : ℂ) :
    boolFieldOp ζ T lam = boolCreate ζ + boolAnnih ζ + boolGauge T + boolScalar lam := rfl

@[simp]
lemma boolFieldOp_fst (ζ : H) (T : H →ₗ[ℂ] H) (lam : ℂ) (x : BooleanFock H) :
    (boolFieldOp ζ T lam x).fst = lam * x.fst + ⟪ζ, x.snd⟫_ℂ := by
  simp [boolFieldOp, add_comm]

@[simp]
lemma boolFieldOp_snd (ζ : H) (T : H →ₗ[ℂ] H) (lam : ℂ) (x : BooleanFock H) :
    (boolFieldOp ζ T lam x).snd = x.fst • ζ + T x.snd := by
  simp [boolFieldOp]

/-- The Boolean creation and annihilation operators are formal adjoints on `BooleanFock H`. -/
theorem inner_boolCreate_eq_inner_boolAnnih (ζ : H) (x y : BooleanFock H) :
    ⟪boolCreate ζ x, y⟫_ℂ = ⟪x, boolAnnih ζ y⟫_ℂ := by
  simp [WithLp.prod_inner_apply, inner_smul_left, mul_comm]

/-- The Boolean annihilation and creation operators are formal adjoints on `BooleanFock H`. -/
theorem inner_boolAnnih_eq_inner_boolCreate (ζ : H) (x y : BooleanFock H) :
    ⟪boolAnnih ζ x, y⟫_ℂ = ⟪x, boolCreate ζ y⟫_ℂ := by
  rw [← inner_conj_symm, ← inner_boolCreate_eq_inner_boolAnnih, inner_conj_symm]

/-- The sum `boolCreate ζ + boolAnnih ζ` is symmetric on `BooleanFock H`. -/
theorem isSymmetric_boolCreate_add_boolAnnih (ζ : H) :
    (boolCreate ζ + boolAnnih ζ).IsSymmetric := fun x y ↦ by
  simp only [LinearMap.add_apply, inner_add_left, inner_add_right,
    inner_boolCreate_eq_inner_boolAnnih, inner_boolAnnih_eq_inner_boolCreate, add_comm]

/-- If $T$ is symmetric on $H$, then `boolGauge T` is symmetric on `BooleanFock H`. -/
theorem isSymmetric_boolGauge {T : H →ₗ[ℂ] H} (hT : T.IsSymmetric) :
    (boolGauge T).IsSymmetric := fun x y ↦ by
  simp [WithLp.prod_inner_apply, hT x.snd y.snd]

/-- If $\lambda \in \mathbb{R}$, then `boolScalar λ` is symmetric on `BooleanFock H`. -/
theorem isSymmetric_boolScalar {lam : ℂ} (hlam : lam.im = 0) :
    (boolScalar (H := H) lam).IsSymmetric :=
  isSymmetric_boolVacuumProj.smul (Complex.conj_eq_iff_im.mpr hlam)

/-- If $T$ is symmetric on $H$ and $\lambda$ is real, then `boolFieldOp ζ T λ` is symmetric on
`BooleanFock H`. -/
theorem isSymmetric_boolFieldOp (ζ : H) {T : H →ₗ[ℂ] H} (hT : T.IsSymmetric)
    {lam : ℂ} (hlam : lam.im = 0) :
    (boolFieldOp ζ T lam).IsSymmetric := by
  rw [boolFieldOp_def]
  exact ((isSymmetric_boolCreate_add_boolAnnih ζ).add (isSymmetric_boolGauge hT)).add
    (isSymmetric_boolScalar hlam)

lemma boolVacuumState_boolFieldOp (ζ : H) (T : H →ₗ[ℂ] H) (lam : ℂ) :
    boolVacuumState (boolFieldOp ζ T lam) = lam := by
  simp

/-- The Boolean cumulant weight $\beta(i_1, \dots, i_k)$ associated with a family of Boolean
field-operator data $(\zeta_i, T_i, \lambda_i)$: it equals $\lambda_{i_1}$ for length $1$ and
$\langle \zeta_{i_1}, T_{i_2} \cdots T_{i_{k-1}} \zeta_{i_k} \rangle$ for length $k \ge 2$. -/
def boolCumulantWeight {ι : Type*} (ζ : ι → H) (T : ι → H →ₗ[ℂ] H) (lam : ι → ℂ) :
    List ι → ℂ
  | [] => 0
  | [i] => lam i
  | i :: j :: rest =>
      ⟪ζ i, ((j :: rest).dropLast.map T).prod
        (ζ ((j :: rest).getLast (List.cons_ne_nil j rest)))⟫_ℂ

lemma boolCumulantWeight_nil {ι : Type*} (ζ : ι → H) (T : ι → H →ₗ[ℂ] H) (lam : ι → ℂ) :
    boolCumulantWeight ζ T lam [] = 0 := rfl

@[simp]
lemma boolCumulantWeight_singleton {ι : Type*} (ζ : ι → H) (T : ι → H →ₗ[ℂ] H) (lam : ι → ℂ)
    (i : ι) :
    boolCumulantWeight ζ T lam [i] = lam i := rfl

@[simp]
lemma boolCumulantWeight_pair {ι : Type*} (ζ : ι → H) (T : ι → H →ₗ[ℂ] H) (lam : ι → ℂ)
    (i j : ι) :
    boolCumulantWeight ζ T lam [i, j] = ⟪ζ i, ζ j⟫_ℂ := by
  simp [boolCumulantWeight]

lemma boolCumulantWeight_cons_cons {ι : Type*} (ζ : ι → H) (T : ι → H →ₗ[ℂ] H) (lam : ι → ℂ)
    (i j : ι) (rest : List ι) :
    boolCumulantWeight ζ T lam (i :: j :: rest) =
      ⟪ζ i, ((j :: rest).dropLast.map T).prod
        (ζ ((j :: rest).getLast (List.cons_ne_nil j rest)))⟫_ℂ := rfl

/-- Auxiliary decomposition of the $H$-component of a product of Boolean field operators applied
to the vacuum vector: the $H$-component is the sum over all nonempty prefixes of
`(T_{i_1} ⋯ T_{i_{k-1}} ζ_{i_k})` scaled by the remaining vacuum moment. -/
theorem boolFieldOp_listProd_apply_vacuum_snd {ι : Type*}
    (ζ : ι → H) (T : ι → H →ₗ[ℂ] H) (lam : ι → ℂ) (w : List ι) :
    ((w.map fun i ↦ boolFieldOp (ζ i) (T i) (lam i)).prod boolVacuum).snd =
      ∑ k : Fin w.length,
        boolVacuumState (((w.drop (k.val + 1)).map fun i ↦ boolFieldOp (ζ i) (T i) (lam i)).prod) •
          (((w.take k.val).map T).prod (ζ (w.get k))) := by
  induction w with
  | nil => simp
  | cons a rest ih =>
    let f : Fin (rest.length + 1) → H := fun k ↦
      boolVacuumState
        ((((a :: rest).drop (k.val + 1)).map fun i ↦ boolFieldOp (ζ i) (T i) (lam i)).prod) •
        ((((a :: rest).take k.val).map T).prod (ζ ((a :: rest).get k)))
    have hrhs : (∑ k : Fin (a :: rest).length, f k) =
        boolVacuumState ((rest.map fun i ↦ boolFieldOp (ζ i) (T i) (lam i)).prod) • ζ a +
          ∑ k : Fin rest.length,
            boolVacuumState
              (((rest.drop (k.val + 1)).map fun i ↦ boolFieldOp (ζ i) (T i) (lam i)).prod) •
              (T a (((rest.take k.val).map T).prod (ζ (rest.get k)))) := by
      change (∑ k : Fin (rest.length + 1), f k) = _
      rw [Fin.sum_univ_succ]
      refine congrArg₂ (· + ·) rfl (Finset.sum_congr rfl fun k _ ↦ ?_)
      simp [f, mul_apply_eq_comp]
    simp only [List.map_cons, List.prod_cons, mul_apply_eq_comp, boolFieldOp_snd]
    rw [ih, map_sum, ← boolVacuumState_apply]
    symm
    rw [hrhs]
    congr 1
    exact Finset.sum_congr rfl fun k _ ↦ (map_smul (T a) _ _).symm

/-- Recursive Boolean moment-cumulant identity for products of Boolean field operators on
`BooleanFock H`: peeling off the first interval block $[0, k]$ yields
$\varphi(X_{a} X_{w_1} \cdots X_{w_m}) = \sum_{k=0}^m \beta(a, w_1, \dots, w_k)\,
\varphi(X_{w_{k+1}} \cdots X_{w_m})$. -/
theorem boolVacuumState_listProd_cons {ι : Type*}
    (ζ : ι → H) (T : ι → H →ₗ[ℂ] H) (lam : ι → ℂ) (a : ι) (rest : List ι) :
    boolVacuumState (((a :: rest).map fun i ↦ boolFieldOp (ζ i) (T i) (lam i)).prod) =
      lam a * boolVacuumState ((rest.map fun i ↦ boolFieldOp (ζ i) (T i) (lam i)).prod) +
        ∑ k : Fin rest.length,
          boolCumulantWeight ζ T lam (a :: rest.take (k.val + 1)) *
            boolVacuumState
              (((rest.drop (k.val + 1)).map fun i ↦ boolFieldOp (ζ i) (T i) (lam i)).prod) := by
  simp only [boolVacuumState_apply, List.map_cons, List.prod_cons, mul_apply_eq_comp,
    boolFieldOp_fst]
  rw [boolFieldOp_listProd_apply_vacuum_snd, inner_sum]
  congr 1
  refine Finset.sum_congr rfl fun k _ ↦ ?_
  rw [inner_smul_right, mul_comm, boolVacuumState_apply]
  congr 1
  have htake : rest.take (k.val + 1) = rest.take k.val ++ [rest.get k] := by
    simp [List.get_eq_getElem]
  cases h : rest.take (k.val + 1) with
  | nil =>
    have hlen := congrArg List.length h
    simp at hlen
  | cons b tail =>
    rw [boolCumulantWeight_cons_cons]
    have hlast : (b :: tail).getLast (List.cons_ne_nil b tail) = rest.get k := by
      have := congrArg (fun l ↦ l.getLast?) h
      rw [htake, List.getLast?_append_of_ne_nil _ (List.cons_ne_nil _ _)] at this
      simpa [List.getLast?_eq_some_getLast] using this.symm
    have hdrop : (b :: tail).dropLast = rest.take k.val := by
      have := congrArg List.dropLast h
      rw [htake, List.dropLast_append_of_ne_nil (List.cons_ne_nil _ _)] at this
      simpa using this.symm
    rw [hlast, hdrop]

end BooleanFockInner

/-! ### Part 2: Algebraic Full Fock Space -/

section TensorPowerDef

universe u

/-- Complex inner product space structure on `ULift.{u} ℂ`, lifting the standard inner product
on `ℂ` across universes. -/
scoped instance instULiftComplexInnerProductSpace : InnerProductSpace ℂ (ULift.{u} ℂ) where
  inner x y := ⟪x.down, y.down⟫_ℂ
  norm_sq_eq_re_inner x := (inner_self_eq_norm_sq (𝕜 := ℂ) x.down).symm
  conj_inner_symm x y := inner_conj_symm x.down y.down
  add_left x y z := inner_add_left x.down y.down z.down
  smul_left x y c := inner_smul_left x.down y.down c

@[simp]
lemma ulift_complex_inner (x y : ULift.{u} ℂ) :
    ⟪x, y⟫_ℂ = starRingEnd ℂ x.down * y.down := by
  change ⟪x.down, y.down⟫_ℂ = starRingEnd ℂ x.down * y.down
  simp [mul_comm]

@[simp]
lemma ulift_complex_smul (c : ℂ) (x : ULift.{u} ℂ) :
    c • x = ULift.up (c * x.down) := rfl

/-- Bundled complex inner product space in universe `u`, used to define left-associated tensor
powers by structural recursion on `ℕ`. -/
structure TensorPowerSpace : Type (u + 1) where
  /-- The underlying carrier type of the tensor power. -/
  carrier : Type u
  /-- The normed additive commutative group structure on `carrier`. -/
  instNACG : NormedAddCommGroup carrier
  /-- The complex inner product space structure on `carrier`. -/
  instIPS : @InnerProductSpace ℂ carrier _ instNACG.toSeminormedAddCommGroup

/-- Recursive construction of left-associated tensor-power inner product spaces. -/
@[reducible]
def tensorPowerBundle (H : Type u) [NormedAddCommGroup H] [InnerProductSpace ℂ H] :
    ℕ → TensorPowerSpace.{u}
  | 0 => ⟨ULift.{u} ℂ, inferInstance, inferInstance⟩
  | n + 1 =>
    let P := tensorPowerBundle H n
    let _ : NormedAddCommGroup P.carrier := P.instNACG
    let _ : InnerProductSpace ℂ P.carrier := P.instIPS
    ⟨P.carrier ⊗[ℂ] H, TensorProduct.instNormedAddCommGroup,
      TensorProduct.instInnerProductSpace⟩

/-- Left-associated tensor powers of a complex inner product space $H$:
`TensorPower H 0 = ULift ℂ` and `TensorPower H (n + 1) = TensorPower H n ⊗[ℂ] H`. -/
abbrev TensorPower (H : Type u) [NormedAddCommGroup H] [InnerProductSpace ℂ H] (n : ℕ) : Type u :=
  (tensorPowerBundle H n).carrier

/-- The normed additive group structure on `TensorPower H n`. -/
@[reducible]
instance instNormedAddCommGroupTensorPower (H : Type u) [NormedAddCommGroup H]
    [InnerProductSpace ℂ H] (n : ℕ) : NormedAddCommGroup (TensorPower H n) :=
  (tensorPowerBundle H n).instNACG

/-- The complex inner product space structure on `TensorPower H n`. -/
@[reducible]
instance instInnerProductSpaceTensorPower (H : Type u) [NormedAddCommGroup H]
    [InnerProductSpace ℂ H] (n : ℕ) : InnerProductSpace ℂ (TensorPower H n) :=
  (tensorPowerBundle H n).instIPS

@[simp]
lemma tensorPower_inner_tmul {H : Type u} [NormedAddCommGroup H] [InnerProductSpace ℂ H]
    (n : ℕ) (v₁ v₂ : TensorPower H n) (u₁ u₂ : H) :
    ⟪(v₁ ⊗ₜ[ℂ] u₁ : TensorPower H (n + 1)), (v₂ ⊗ₜ[ℂ] u₂ : TensorPower H (n + 1))⟫_ℂ =
      ⟪v₁, v₂⟫_ℂ * ⟪u₁, u₂⟫_ℂ := rfl

end TensorPowerDef

section FullFock

universe u

variable (H : Type u) [NormedAddCommGroup H] [InnerProductSpace ℂ H]

/-- The algebraic full Fock space
$\mathcal{F}_{\mathrm{alg}}(H) = \bigoplus_{n=0}^\infty H^{\otimes n}$ over a complex inner
product space $H$, realized as the algebraic direct sum of `TensorPower H n`. -/
abbrev FullFock := ⨁ n : ℕ, TensorPower H n

variable {H}

/-- The orthogonal direct-sum inner product on `FullFock H`, defined by summing the inner
products in each tensor-power degree over the union of supports. -/
def fullFockInner (x y : FullFock H) : ℂ := by
  classical
  exact ∑ n ∈ x.support ∪ y.support, ⟪x n, y n⟫_ℂ

lemma fullFockInner_eq_sum (x y : FullFock H) {s : Finset ℕ}
    (hx : ∀ n, x n ≠ 0 → n ∈ s) :
    fullFockInner x y = ∑ n ∈ s, ⟪x n, y n⟫_ℂ := by
  classical
  dsimp [fullFockInner]
  have hzero : ∀ (t : Finset ℕ) (n : ℕ), n ∉ t → (∀ m, x m ≠ 0 → m ∈ t) → ⟪x n, y n⟫_ℂ = 0 := by
    intro t n hnt ht
    have hxn : x n = 0 := by by_contra hne; exact hnt (ht n hne)
    simp [hxn]
  have h1 : ∑ n ∈ x.support ∪ y.support, ⟪x n, y n⟫_ℂ = ∑ n ∈ x.support, ⟪x n, y n⟫_ℂ :=
    (Finset.sum_subset Finset.subset_union_left fun n _ hn ↦
      hzero _ n hn fun _ hm ↦ DFinsupp.mem_support_iff.mpr hm).symm
  have h2 : ∑ n ∈ x.support, ⟪x n, y n⟫_ℂ = ∑ n ∈ s, ⟪x n, y n⟫_ℂ :=
    Finset.sum_subset (fun n hn ↦ hx n (DFinsupp.mem_support_iff.mp hn)) fun n _ hn ↦
      hzero _ n hn fun _ hm ↦ DFinsupp.mem_support_iff.mpr hm
  exact h1.trans h2

lemma fullFockInner_conj_symm (x y : FullFock H) :
    starRingEnd ℂ (fullFockInner y x) = fullFockInner x y := by
  classical
  let s := x.support ∪ y.support
  rw [fullFockInner_eq_sum y x (s := s)
      (fun n h ↦ Finset.mem_union_right _ (DFinsupp.mem_support_iff.mpr h)),
    fullFockInner_eq_sum x y (s := s)
      (fun n h ↦ Finset.mem_union_left _ (DFinsupp.mem_support_iff.mpr h)), map_sum]
  exact Finset.sum_congr rfl fun n _ ↦ inner_conj_symm (x n) (y n)

lemma fullFockInner_add_left (x y z : FullFock H) :
    fullFockInner (x + y) z = fullFockInner x z + fullFockInner y z := by
  classical
  let s := x.support ∪ y.support
  have hx : ∀ n, x n ≠ 0 → n ∈ s :=
    fun n h ↦ Finset.mem_union_left _ (DFinsupp.mem_support_iff.mpr h)
  have hy : ∀ n, y n ≠ 0 → n ∈ s :=
    fun n h ↦ Finset.mem_union_right _ (DFinsupp.mem_support_iff.mpr h)
  have hxy : ∀ n, (x + y) n ≠ 0 → n ∈ s := fun n h ↦ by
    by_contra hns
    have h1 : x n = 0 := by by_contra h1; exact hns (hx n h1)
    have h2 : y n = 0 := by by_contra h2; exact hns (hy n h2)
    exact h (by simp [h1, h2])
  rw [fullFockInner_eq_sum (x + y) z hxy, fullFockInner_eq_sum x z hx,
    fullFockInner_eq_sum y z hy, ← Finset.sum_add_distrib]
  exact Finset.sum_congr rfl fun n _ ↦ by simp [inner_add_left]

lemma fullFockInner_smul_left (x y : FullFock H) (c : ℂ) :
    fullFockInner (c • x) y = starRingEnd ℂ c * fullFockInner x y := by
  classical
  have hx : ∀ n, x n ≠ 0 → n ∈ x.support := fun _ h ↦ DFinsupp.mem_support_iff.mpr h
  have hcx : ∀ n, (c • x) n ≠ 0 → n ∈ x.support := fun n h ↦
    hx n fun h0 ↦ h (by rw [DirectSum.smul_apply, h0, smul_zero])
  rw [fullFockInner_eq_sum (c • x) y hcx, fullFockInner_eq_sum x y hx, Finset.mul_sum]
  exact Finset.sum_congr rfl fun n _ ↦ by rw [DirectSum.smul_apply, inner_smul_left]

lemma fullFockInner_re_nonneg (x : FullFock H) :
    0 ≤ (fullFockInner x x).re := by
  classical
  rw [fullFockInner_eq_sum x x (s := x.support) (fun _ h ↦ DFinsupp.mem_support_iff.mpr h),
    Complex.re_sum]
  exact Finset.sum_nonneg fun n _ ↦ inner_self_nonneg (𝕜 := ℂ) (x := x n)

lemma fullFockInner_definite (x : FullFock H) (hx : fullFockInner x x = 0) : x = 0 := by
  classical
  have hre : ∑ n ∈ x.support, RCLike.re ⟪x n, x n⟫_ℂ = 0 := by
    have h0 := congrArg Complex.re hx
    rw [fullFockInner_eq_sum x x (s := x.support) (fun _ h ↦ DFinsupp.mem_support_iff.mpr h),
      Complex.re_sum, Complex.zero_re] at h0
    exact h0
  ext n
  by_cases hn : n ∈ x.support
  · have hterm := (Finset.sum_eq_zero_iff_of_nonneg
      (fun m _ ↦ inner_self_nonneg (𝕜 := ℂ) (x := x m))).mp hre n hn
    rw [inner_self_eq_norm_sq] at hterm
    exact norm_eq_zero.mp (sq_eq_zero_iff.mp hterm)
  · by_contra hne
    exact hn (DFinsupp.mem_support_iff.mpr hne)

/-- The inner product core on `FullFock H`. -/
@[instance_reducible]
def fullFockCore : InnerProductSpace.Core ℂ (FullFock H) where
  inner := fullFockInner
  conj_inner_symm := fullFockInner_conj_symm
  re_inner_nonneg := fullFockInner_re_nonneg
  definite := fullFockInner_definite
  add_left := fullFockInner_add_left
  smul_left := fullFockInner_smul_left

namespace FullFock

variable (H)

/-- Local instance of `InnerProductSpace.Core` on `FullFock H` for constructing the normed group
and inner product space instances. -/
local instance instCore : InnerProductSpace.Core ℂ (FullFock H) :=
  fullFockCore (H := H)

/-- The normed additive group structure on `FullFock H` induced by the orthogonal direct-sum inner
product. -/
instance instNormedAddCommGroup : NormedAddCommGroup (FullFock H) :=
  InnerProductSpace.Core.toNormedAddCommGroup (𝕜 := ℂ)

/-- The complex inner product space structure on `FullFock H` given by the orthogonal direct sum
of the tensor powers `TensorPower H n`. -/
instance instInnerProductSpace : InnerProductSpace ℂ (FullFock H) :=
  InnerProductSpace.ofCore _

end FullFock

lemma inner_fullFock_eq_sum (x y : FullFock H) {s : Finset ℕ}
    (hx : ∀ n, x n ≠ 0 → n ∈ s) :
    ⟪x, y⟫_ℂ = ∑ n ∈ s, ⟪x n, y n⟫_ℂ :=
  fullFockInner_eq_sum x y hx

@[simp]
lemma inner_fullFock_lof_right (n : ℕ) (x : FullFock H) (v : TensorPower H n) :
    ⟪x, DirectSum.lof ℂ ℕ (TensorPower H) n v⟫_ℂ = ⟪x n, v⟫_ℂ := by
  classical
  have hx : ∀ m, x m ≠ 0 → m ∈ insert n x.support :=
    fun m hm ↦ Finset.mem_insert_of_mem (DFinsupp.mem_support_iff.mpr hm)
  rw [inner_fullFock_eq_sum x _ hx, Finset.sum_eq_single n]
  · rw [DirectSum.lof_eq_of, DirectSum.of_eq_same]
  · intro m _ hmn
    rw [DirectSum.lof_eq_of, DirectSum.of_eq_of_ne n m v hmn, inner_zero_right]
  · intro hn; exact (hn (Finset.mem_insert_self n _)).elim

@[simp]
lemma inner_fullFock_lof_left (n : ℕ) (v : TensorPower H n) (y : FullFock H) :
    ⟪DirectSum.lof ℂ ℕ (TensorPower H) n v, y⟫_ℂ = ⟪v, y n⟫_ℂ := by
  rw [← inner_conj_symm, inner_fullFock_lof_right, inner_conj_symm]

lemma inner_fullFock_lof_lof (m n : ℕ) (u : TensorPower H m) (v : TensorPower H n) :
    ⟪DirectSum.lof ℂ ℕ (TensorPower H) m u, DirectSum.lof ℂ ℕ (TensorPower H) n v⟫_ℂ =
      if h : m = n then ⟪h ▸ u, v⟫_ℂ else 0 := by
  rw [inner_fullFock_lof_right]
  split_ifs with h
  · subst h
    rw [DirectSum.lof_eq_of, DirectSum.of_eq_same]
  · rw [DirectSum.lof_eq_of, DirectSum.of_eq_of_ne m n u (Ne.symm h), inner_zero_left]

/-- The unit vacuum vector $\Omega$ in `FullFock H`, placed in degree $0$. -/
def fullVacuum : FullFock H :=
  DirectSum.lof ℂ ℕ (TensorPower H) 0 (ULift.up (1 : ℂ))

lemma fullVacuum_def :
    (fullVacuum : FullFock H) = DirectSum.lof ℂ ℕ (TensorPower H) 0 (ULift.up (1 : ℂ)) := rfl

@[simp] lemma fullVacuum_apply_zero : (fullVacuum : FullFock H) 0 = ULift.up (1 : ℂ) := by
  rw [fullVacuum_def, DirectSum.lof_eq_of, DirectSum.of_eq_same]

@[simp] lemma fullVacuum_apply_succ (n : ℕ) : (fullVacuum : FullFock H) (n + 1) = 0 := by
  rw [fullVacuum_def, DirectSum.lof_eq_of]
  exact DirectSum.of_eq_of_ne 0 (n + 1) _ (Nat.succ_ne_zero n)

@[simp] lemma inner_fullVacuum_left (x : FullFock H) :
    ⟪(fullVacuum : FullFock H), x⟫_ℂ = (x 0).down := by
  rw [fullVacuum_def, inner_fullFock_lof_left, ulift_complex_inner]; simp

@[simp] lemma inner_fullVacuum_right (x : FullFock H) :
    ⟪x, (fullVacuum : FullFock H)⟫_ℂ = starRingEnd ℂ (x 0).down := by
  rw [← inner_conj_symm, inner_fullVacuum_left]

lemma inner_fullVacuum_self : ⟪(fullVacuum : FullFock H), fullVacuum⟫_ℂ = 1 := by
  rw [inner_fullVacuum_left, fullVacuum_apply_zero]

@[simp] lemma norm_fullVacuum : ‖(fullVacuum : FullFock H)‖ = 1 := by
  rw [← sq_eq_sq₀ (norm_nonneg _) zero_le_one, one_pow, ← inner_self_eq_norm_sq (𝕜 := ℂ),
    inner_fullVacuum_self, RCLike.one_re]

/-- The orthogonal projection $P_\Omega$ onto the degree-$0$ vacuum line in `FullFock H`. -/
def fullVacuumProj : FullFock H →ₗ[ℂ] FullFock H :=
  DirectSum.lof ℂ ℕ (TensorPower H) 0 ∘ₗ DirectSum.component ℂ ℕ (TensorPower H) 0

lemma fullVacuumProj_def :
    (fullVacuumProj : FullFock H →ₗ[ℂ] FullFock H) =
      DirectSum.lof ℂ ℕ (TensorPower H) 0 ∘ₗ DirectSum.component ℂ ℕ (TensorPower H) 0 := rfl

lemma fullVacuumProj_lof_zero (c : TensorPower H 0) :
    fullVacuumProj (DirectSum.lof ℂ ℕ (TensorPower H) 0 c) =
      DirectSum.lof ℂ ℕ (TensorPower H) 0 c := by
  rw [fullVacuumProj_def, LinearMap.comp_apply, DirectSum.component.lof_self]

lemma fullVacuumProj_lof_succ (n : ℕ) (v : TensorPower H (n + 1)) :
    fullVacuumProj (DirectSum.lof ℂ ℕ (TensorPower H) (n + 1) v) = 0 := by
  rw [fullVacuumProj_def, LinearMap.comp_apply, DirectSum.component.of]; simp

@[simp] lemma fullVacuumProj_vacuum : fullVacuumProj (fullVacuum : FullFock H) = fullVacuum := by
  rw [fullVacuum_def, fullVacuumProj_lof_zero]

/-- The vacuum projection `fullVacuumProj` is symmetric on `FullFock H`. -/
theorem isSymmetric_fullVacuumProj : (fullVacuumProj (H := H)).IsSymmetric := fun x y ↦ by
  rw [fullVacuumProj_def, LinearMap.comp_apply, LinearMap.comp_apply,
    inner_fullFock_lof_left, inner_fullFock_lof_right]; rfl

/-- The vacuum state functional $T \mapsto \langle \Omega, T \Omega \rangle$ on linear operators
acting on `FullFock H`. -/
def fullVacuumState : (FullFock H →ₗ[ℂ] FullFock H) →ₗ[ℂ] ℂ where
  toFun T := ⟪(fullVacuum : FullFock H), T fullVacuum⟫_ℂ
  map_add' S T := by rw [LinearMap.add_apply, inner_add_right]
  map_smul' c T := by rw [LinearMap.smul_apply, inner_smul_right, RingHom.id_apply, smul_eq_mul]

lemma fullVacuumState_def (T : FullFock H →ₗ[ℂ] FullFock H) :
    fullVacuumState T = ⟪(fullVacuum : FullFock H), T fullVacuum⟫_ℂ := rfl

@[simp] lemma fullVacuumState_apply (T : FullFock H →ₗ[ℂ] FullFock H) :
    fullVacuumState T = (T fullVacuum 0).down := by simp [fullVacuumState]

lemma fullVacuumState_id :
    fullVacuumState (LinearMap.id : FullFock H →ₗ[ℂ] FullFock H) = 1 := by simp

lemma fullVacuumState_one :
    fullVacuumState (1 : FullFock H →ₗ[ℂ] FullFock H) = 1 := by simp

/-! #### Graded Creation, Annihilation, and Gauge Operators on `TensorPower H` -/

/-- Degree-$n$ left creation map $H^{\otimes n} \to H^{\otimes (n+1)}$ prepending $\zeta \in H$
on the left of a left-associated tensor power. -/
def tensorPowerCreate (ζ : H) : ∀ n : ℕ, TensorPower H n →ₗ[ℂ] TensorPower H (n + 1)
  | 0 => (TensorProduct.mk ℂ (ULift.{u} ℂ) H).flip ζ
  | n + 1 => TensorProduct.map (tensorPowerCreate ζ n) LinearMap.id

lemma tensorPowerCreate_zero (ζ : H) (c : TensorPower H 0) :
    tensorPowerCreate ζ 0 c = c ⊗ₜ[ℂ] ζ := rfl

lemma tensorPowerCreate_succ_tmul (ζ : H) (n : ℕ) (v : TensorPower H n) (u : H) :
    tensorPowerCreate ζ (n + 1) (v ⊗ₜ[ℂ] u) = tensorPowerCreate ζ n v ⊗ₜ[ℂ] u := rfl

/-- Degree-$0$ left annihilation helper `ULift ℂ →ₗ[ℂ] H →ₗ[ℂ] ULift ℂ`. -/
def tensorPowerAnnihZeroAux (ζ : H) : ULift.{u} ℂ →ₗ[ℂ] H →ₗ[ℂ] ULift.{u} ℂ where
  toFun c :=
    { toFun := fun u ↦ ULift.up (c.down * ⟪ζ, u⟫_ℂ)
      map_add' := fun u₁ u₂ ↦ by apply ULift.ext; simp [inner_add_right, mul_add]
      map_smul' := fun a u ↦ by apply ULift.ext; simp [inner_smul_right, mul_left_comm] }
  map_add' c₁ c₂ := by ext u : 1; apply ULift.ext; simp [add_mul]
  map_smul' a c := by ext u : 1; apply ULift.ext; simp [mul_assoc]

/-- Degree-$(n+1)$ left annihilation map $H^{\otimes (n+1)} \to H^{\otimes n}$ contracting the
leftmost $H$-factor against $\zeta \in H$. -/
def tensorPowerAnnih (ζ : H) : ∀ n : ℕ, TensorPower H (n + 1) →ₗ[ℂ] TensorPower H n
  | 0 => TensorProduct.lift (tensorPowerAnnihZeroAux ζ)
  | n + 1 => TensorProduct.map (tensorPowerAnnih ζ n) LinearMap.id

@[simp] lemma tensorPowerAnnih_zero_tmul (ζ : H) (c : TensorPower H 0) (u : H) :
    tensorPowerAnnih ζ 0 (c ⊗ₜ[ℂ] u) = ULift.up (c.down * ⟪ζ, u⟫_ℂ) := rfl

@[simp] lemma tensorPowerAnnih_succ_tmul (ζ : H) (n : ℕ) (v : TensorPower H (n + 1)) (u : H) :
    tensorPowerAnnih ζ (n + 1) (v ⊗ₜ[ℂ] u) = tensorPowerAnnih ζ n v ⊗ₜ[ℂ] u := rfl

/-- Degree-$(n+1)$ left gauge map $H^{\otimes (n+1)} \to H^{\otimes (n+1)}$ applying
$T : H \to H$ to the leftmost $H$-factor. -/
def tensorPowerGauge (T : H →ₗ[ℂ] H) : ∀ n : ℕ, TensorPower H (n + 1) →ₗ[ℂ] TensorPower H (n + 1)
  | 0 => TensorProduct.map LinearMap.id T
  | n + 1 => TensorProduct.map (tensorPowerGauge T n) LinearMap.id

@[simp] lemma tensorPowerGauge_zero_tmul (T : H →ₗ[ℂ] H) (c : TensorPower H 0) (u : H) :
    tensorPowerGauge T 0 (c ⊗ₜ[ℂ] u) = c ⊗ₜ[ℂ] T u := rfl

@[simp] lemma tensorPowerGauge_succ_tmul (T : H →ₗ[ℂ] H) (n : ℕ) (v : TensorPower H (n + 1))
    (u : H) :
    tensorPowerGauge T (n + 1) (v ⊗ₜ[ℂ] u) = tensorPowerGauge T n v ⊗ₜ[ℂ] u := rfl

private lemma inner_eq_of_tmul {M₁ M₂ N₁ N₂ : Type*}
    [NormedAddCommGroup M₁] [InnerProductSpace ℂ M₁]
    [NormedAddCommGroup M₂] [InnerProductSpace ℂ M₂]
    [NormedAddCommGroup N₁] [InnerProductSpace ℂ N₁]
    [NormedAddCommGroup N₂] [InnerProductSpace ℂ N₂]
    (A : M₁ ⊗[ℂ] M₂ →ₗ[ℂ] N₁ ⊗[ℂ] N₂) (B : N₁ ⊗[ℂ] N₂ →ₗ[ℂ] M₁ ⊗[ℂ] M₂)
    (h : ∀ m₁ m₂ n₁ n₂, ⟪A (m₁ ⊗ₜ[ℂ] m₂), n₁ ⊗ₜ[ℂ] n₂⟫_ℂ = ⟪m₁ ⊗ₜ[ℂ] m₂, B (n₁ ⊗ₜ[ℂ] n₂)⟫_ℂ)
    (x : M₁ ⊗[ℂ] M₂) (y : N₁ ⊗[ℂ] N₂) : ⟪A x, y⟫_ℂ = ⟪x, B y⟫_ℂ := by
  refine TensorProduct.inductionOn x (fun m₁ m₂ ↦ ?_) fun x₁ x₂ ih₁ ih₂ ↦ by
    rw [map_add, inner_add_left, inner_add_left, ih₁, ih₂]
  refine TensorProduct.inductionOn y (h m₁ m₂) fun y₁ y₂ ih₁ ih₂ ↦ by
    rw [map_add, inner_add_right, inner_add_right, ih₁, ih₂]

/-- Degreewise adjoint pairing between `tensorPowerCreate` and `tensorPowerAnnih`. -/
theorem inner_tensorPowerCreate_eq_inner_tensorPowerAnnih (ζ : H) :
    ∀ (n : ℕ) (x : TensorPower H n) (y : TensorPower H (n + 1)),
      ⟪tensorPowerCreate ζ n x, y⟫_ℂ = ⟪x, tensorPowerAnnih ζ n y⟫_ℂ
  | 0, c, y => by
    refine TensorProduct.inductionOn y (fun d u ↦ ?_) fun y₁ y₂ ih₁ ih₂ ↦ by
      rw [map_add, inner_add_right, inner_add_right, ih₁, ih₂]
    rw [tensorPowerCreate_zero, tensorPowerAnnih_zero_tmul, tensorPower_inner_tmul 0,
      ulift_complex_inner, ulift_complex_inner]; simp [mul_assoc]
  | n + 1, x, y =>
    inner_eq_of_tmul (tensorPowerCreate ζ (n + 1)) (tensorPowerAnnih ζ (n + 1))
      (fun x₁ x₂ y₁ y₂ ↦ by
        rw [tensorPowerCreate_succ_tmul, tensorPowerAnnih_succ_tmul,
          tensorPower_inner_tmul (n + 1), tensorPower_inner_tmul n,
          inner_tensorPowerCreate_eq_inner_tensorPowerAnnih ζ n x₁ y₁]) x y

/-- Degreewise symmetry of `tensorPowerGauge T` for a symmetric operator $T$. -/
theorem isSymmetric_tensorPowerGauge {T : H →ₗ[ℂ] H} (hT : T.IsSymmetric) :
    ∀ n : ℕ, (tensorPowerGauge T n).IsSymmetric
  | 0 => fun x y ↦ inner_eq_of_tmul (tensorPowerGauge T 0) (tensorPowerGauge T 0)
      (fun c u d v ↦ by
        rw [tensorPowerGauge_zero_tmul, tensorPowerGauge_zero_tmul, tensorPower_inner_tmul 0,
          tensorPower_inner_tmul 0, hT u v]) x y
  | n + 1 => fun x y ↦ inner_eq_of_tmul (tensorPowerGauge T (n + 1)) (tensorPowerGauge T (n + 1))
      (fun x₁ x₂ y₁ y₂ ↦ by
        rw [tensorPowerGauge_succ_tmul, tensorPowerGauge_succ_tmul,
          tensorPower_inner_tmul (n + 1), tensorPower_inner_tmul (n + 1),
          isSymmetric_tensorPowerGauge hT n x₁ y₁]) x y

/-- The free left creation operator $a_\zeta^{f,+}$ on `FullFock H`, mapping degree $n$ into
degree $n + 1$ via `tensorPowerCreate ζ n`. -/
def fullCreate (ζ : H) : FullFock H →ₗ[ℂ] FullFock H :=
  DirectSum.toModule ℂ ℕ (FullFock H) fun n ↦
    DirectSum.lof ℂ ℕ (TensorPower H) (n + 1) ∘ₗ tensorPowerCreate ζ n

lemma fullCreate_def (ζ : H) :
    fullCreate ζ = DirectSum.toModule ℂ ℕ (FullFock H) fun n ↦
      DirectSum.lof ℂ ℕ (TensorPower H) (n + 1) ∘ₗ tensorPowerCreate ζ n := rfl

@[simp] lemma fullCreate_lof (ζ : H) (n : ℕ) (v : TensorPower H n) :
    fullCreate ζ (DirectSum.lof ℂ ℕ (TensorPower H) n v) =
      DirectSum.lof ℂ ℕ (TensorPower H) (n + 1) (tensorPowerCreate ζ n v) := by simp [fullCreate]

/-- Family of degreewise linear maps defining `fullAnnih`. -/
def fullAnnihFamily (ζ : H) : ∀ n : ℕ, TensorPower H n →ₗ[ℂ] FullFock H
  | 0 => 0
  | k + 1 => DirectSum.lof ℂ ℕ (TensorPower H) k ∘ₗ tensorPowerAnnih ζ k

/-- The free left annihilation operator $a_\zeta^{f,-}$ on `FullFock H`, annihilating degree $0$
and mapping degree $n + 1$ into degree $n$ via `tensorPowerAnnih ζ n`. -/
def fullAnnih (ζ : H) : FullFock H →ₗ[ℂ] FullFock H :=
  DirectSum.toModule ℂ ℕ (FullFock H) (fullAnnihFamily ζ)

lemma fullAnnih_def (ζ : H) :
    fullAnnih ζ = DirectSum.toModule ℂ ℕ (FullFock H) (fullAnnihFamily ζ) := rfl

lemma fullAnnih_lof_zero (ζ : H) (c : TensorPower H 0) :
    fullAnnih ζ (DirectSum.lof ℂ ℕ (TensorPower H) 0 c) = 0 := by simp [fullAnnih, fullAnnihFamily]

lemma fullAnnih_lof_succ (ζ : H) (n : ℕ) (v : TensorPower H (n + 1)) :
    fullAnnih ζ (DirectSum.lof ℂ ℕ (TensorPower H) (n + 1) v) =
      DirectSum.lof ℂ ℕ (TensorPower H) n (tensorPowerAnnih ζ n v) := by
  simp [fullAnnih, fullAnnihFamily]

/-- Family of degreewise linear maps defining `fullGauge`. -/
def fullGaugeFamily (T : H →ₗ[ℂ] H) : ∀ n : ℕ, TensorPower H n →ₗ[ℂ] FullFock H
  | 0 => 0
  | k + 1 => DirectSum.lof ℂ ℕ (TensorPower H) (k + 1) ∘ₗ tensorPowerGauge T k

/-- The free left gauge operator $p(T)$ on `FullFock H`, annihilating degree $0$ and acting on
degree $n + 1$ via `tensorPowerGauge T n`. -/
def fullGauge (T : H →ₗ[ℂ] H) : FullFock H →ₗ[ℂ] FullFock H :=
  DirectSum.toModule ℂ ℕ (FullFock H) (fullGaugeFamily T)

lemma fullGauge_def (T : H →ₗ[ℂ] H) :
    fullGauge T = DirectSum.toModule ℂ ℕ (FullFock H) (fullGaugeFamily T) := rfl

lemma fullGauge_lof_zero (T : H →ₗ[ℂ] H) (c : TensorPower H 0) :
    fullGauge T (DirectSum.lof ℂ ℕ (TensorPower H) 0 c) = 0 := by simp [fullGauge, fullGaugeFamily]

lemma fullGauge_lof_succ (T : H →ₗ[ℂ] H) (n : ℕ) (v : TensorPower H (n + 1)) :
    fullGauge T (DirectSum.lof ℂ ℕ (TensorPower H) (n + 1) v) =
      DirectSum.lof ℂ ℕ (TensorPower H) (n + 1) (tensorPowerGauge T n v) := by
  simp [fullGauge, fullGaugeFamily]

/-- The free field operator $a_\zeta^{f,+} + a_\zeta^{f,-} + p(T) + \lambda I$ on `FullFock H`. -/
def fullFieldOp (ζ : H) (T : H →ₗ[ℂ] H) (lam : ℂ) : FullFock H →ₗ[ℂ] FullFock H :=
  fullCreate ζ + fullAnnih ζ + fullGauge T + lam • LinearMap.id

lemma fullFieldOp_def (ζ : H) (T : H →ₗ[ℂ] H) (lam : ℂ) :
    fullFieldOp ζ T lam = fullCreate ζ + fullAnnih ζ + fullGauge T + lam • LinearMap.id := rfl

lemma fullFieldOp_apply (ζ : H) (T : H →ₗ[ℂ] H) (lam : ℂ) (x : FullFock H) :
    fullFieldOp ζ T lam x = fullCreate ζ x + fullAnnih ζ x + fullGauge T x + lam • x := rfl

lemma fullFieldOp_lof_zero (ζ : H) (T : H →ₗ[ℂ] H) (lam : ℂ) (c : TensorPower H 0) :
    fullFieldOp ζ T lam (DirectSum.lof ℂ ℕ (TensorPower H) 0 c) =
      DirectSum.lof ℂ ℕ (TensorPower H) 1 (c ⊗ₜ[ℂ] ζ) +
        DirectSum.lof ℂ ℕ (TensorPower H) 0 (lam • c) := by
  rw [fullFieldOp_apply, fullCreate_lof, tensorPowerCreate_zero, fullAnnih_lof_zero,
    fullGauge_lof_zero, add_zero, add_zero, ← map_smul]

lemma fullFieldOp_lof_one_tmul (ζ : H) (T : H →ₗ[ℂ] H) (lam : ℂ)
    (c : TensorPower H 0) (u : H) :
    fullFieldOp ζ T lam (DirectSum.lof ℂ ℕ (TensorPower H) 1 (c ⊗ₜ[ℂ] u)) =
      DirectSum.lof ℂ ℕ (TensorPower H) 2 ((c ⊗ₜ[ℂ] ζ) ⊗ₜ[ℂ] u) +
        DirectSum.lof ℂ ℕ (TensorPower H) 0 (ULift.up (c.down * ⟪ζ, u⟫_ℂ)) +
        DirectSum.lof ℂ ℕ (TensorPower H) 1 (c ⊗ₜ[ℂ] T u) +
        DirectSum.lof ℂ ℕ (TensorPower H) 1 ((lam • c) ⊗ₜ[ℂ] u) := by
  rw [fullFieldOp_apply, fullCreate_lof, tensorPowerCreate_succ_tmul, tensorPowerCreate_zero,
    fullAnnih_lof_succ, tensorPowerAnnih_zero_tmul, fullGauge_lof_succ,
    tensorPowerGauge_zero_tmul, ← map_smul, TensorProduct.smul_tmul']

lemma fullFieldOp_lof_succ_succ_tmul (ζ : H) (T : H →ₗ[ℂ] H) (lam : ℂ)
    (k : ℕ) (v : TensorPower H (k + 1)) (u : H) :
    fullFieldOp ζ T lam (DirectSum.lof ℂ ℕ (TensorPower H) (k + 2) (v ⊗ₜ[ℂ] u)) =
      DirectSum.lof ℂ ℕ (TensorPower H) (k + 3) (tensorPowerCreate ζ (k + 1) v ⊗ₜ[ℂ] u) +
        DirectSum.lof ℂ ℕ (TensorPower H) (k + 1) (tensorPowerAnnih ζ k v ⊗ₜ[ℂ] u) +
        DirectSum.lof ℂ ℕ (TensorPower H) (k + 2) (tensorPowerGauge T k v ⊗ₜ[ℂ] u) +
        DirectSum.lof ℂ ℕ (TensorPower H) (k + 2) ((lam • v) ⊗ₜ[ℂ] u) := by
  rw [fullFieldOp_apply, fullCreate_lof, tensorPowerCreate_succ_tmul, fullAnnih_lof_succ,
    tensorPowerAnnih_succ_tmul, fullGauge_lof_succ, tensorPowerGauge_succ_tmul, ← map_smul,
    TensorProduct.smul_tmul']

lemma fullVacuumState_fullFieldOp (ζ : H) (T : H →ₗ[ℂ] H) (lam : ℂ) :
    fullVacuumState (fullFieldOp ζ T lam) = lam := by
  rw [fullVacuumState_def, fullVacuum_def, fullFieldOp_lof_zero, ulift_complex_smul,
    ← fullVacuum_def, inner_add_right, inner_fullVacuum_left, inner_fullVacuum_left,
    DirectSum.lof_eq_of, DirectSum.of_eq_of_ne 1 0 _ (Nat.one_ne_zero).symm,
    DirectSum.lof_eq_of, DirectSum.of_eq_same]
  simp

private lemma inner_fullFock_op_eq (A B : FullFock H →ₗ[ℂ] FullFock H)
    (h : ∀ m n (u : TensorPower H m) (v : TensorPower H n),
      ⟪A (DirectSum.lof ℂ ℕ (TensorPower H) m u), DirectSum.lof ℂ ℕ (TensorPower H) n v⟫_ℂ =
        ⟪DirectSum.lof ℂ ℕ (TensorPower H) m u, B (DirectSum.lof ℂ ℕ (TensorPower H) n v)⟫_ℂ)
    (x y : FullFock H) : ⟪A x, y⟫_ℂ = ⟪x, B y⟫_ℂ := by
  induction x using DirectSum.induction_on with
  | zero => rw [map_zero, inner_zero_left, inner_zero_left]
  | of m u =>
    induction y using DirectSum.induction_on with
    | zero => rw [map_zero, inner_zero_right, inner_zero_right]
    | of n v => rw [← DirectSum.lof_eq_of ℂ, ← DirectSum.lof_eq_of ℂ]; exact h m n u v
    | add y₁ y₂ ih₁ ih₂ => rw [map_add, inner_add_right, inner_add_right, ih₁, ih₂]
  | add x₁ x₂ ih₁ ih₂ => rw [map_add, inner_add_left, inner_add_left, ih₁, ih₂]

/-- The free creation and annihilation operators are formal adjoints on `FullFock H`. -/
theorem inner_fullCreate_eq_inner_fullAnnih (ζ : H) (x y : FullFock H) :
    ⟪fullCreate ζ x, y⟫_ℂ = ⟪x, fullAnnih ζ y⟫_ℂ :=
  inner_fullFock_op_eq (fullCreate ζ) (fullAnnih ζ) (fun m n u v ↦ by
    rw [fullCreate_lof]
    cases n with
    | zero => rw [fullAnnih_lof_zero, inner_zero_right, inner_fullFock_lof_lof]; simp
    | succ k =>
      rw [fullAnnih_lof_succ, inner_fullFock_lof_lof, inner_fullFock_lof_lof]
      by_cases h : m = k
      · subst h; simpa using inner_tensorPowerCreate_eq_inner_tensorPowerAnnih ζ m u v
      · simp [h]) x y

/-- The free annihilation and creation operators are formal adjoints on `FullFock H`. -/
theorem inner_fullAnnih_eq_inner_fullCreate (ζ : H) (x y : FullFock H) :
    ⟪fullAnnih ζ x, y⟫_ℂ = ⟪x, fullCreate ζ y⟫_ℂ := by
  rw [← inner_conj_symm, ← inner_fullCreate_eq_inner_fullAnnih, inner_conj_symm]

/-- The sum `fullCreate ζ + fullAnnih ζ` is symmetric on `FullFock H`. -/
theorem isSymmetric_fullCreate_add_fullAnnih (ζ : H) :
    (fullCreate ζ + fullAnnih ζ).IsSymmetric := fun x y ↦ by
  simp only [LinearMap.add_apply, inner_add_left, inner_add_right,
    inner_fullCreate_eq_inner_fullAnnih, inner_fullAnnih_eq_inner_fullCreate, add_comm]

/-- If $T$ is symmetric on $H$, then `fullGauge T` is symmetric on `FullFock H`. -/
theorem isSymmetric_fullGauge {T : H →ₗ[ℂ] H} (hT : T.IsSymmetric) :
    (fullGauge T).IsSymmetric := fun x y ↦
  inner_fullFock_op_eq (fullGauge T) (fullGauge T) (fun m n u v ↦ by
    cases m with
    | zero =>
      rw [fullGauge_lof_zero, inner_zero_left]
      cases n with
      | zero => rw [fullGauge_lof_zero, inner_zero_right]
      | succ k => rw [fullGauge_lof_succ, inner_fullFock_lof_lof]; simp
    | succ j =>
      rw [fullGauge_lof_succ]
      cases n with
      | zero => rw [fullGauge_lof_zero, inner_zero_right, inner_fullFock_lof_lof]; simp
      | succ k =>
        rw [fullGauge_lof_succ, inner_fullFock_lof_lof, inner_fullFock_lof_lof]
        by_cases h : j = k
        · subst h; simpa using isSymmetric_tensorPowerGauge hT j u v
        · simp [h]) x y

/-- If $T$ is symmetric on $H$ and $\lambda$ is real, then `fullFieldOp ζ T λ` is symmetric on
`FullFock H`. -/
theorem isSymmetric_fullFieldOp (ζ : H) {T : H →ₗ[ℂ] H} (hT : T.IsSymmetric)
    {lam : ℂ} (hlam : lam.im = 0) :
    (fullFieldOp ζ T lam).IsSymmetric := by
  rw [fullFieldOp_def]
  exact ((isSymmetric_fullCreate_add_fullAnnih ζ).add (isSymmetric_fullGauge hT)).add
    (LinearMap.IsSymmetric.id.smul (Complex.conj_eq_iff_im.mpr hlam))

/-! ### Part 3: Canonical Decomposition and Intertwining Theorem -/

/-- Universe-lifting linear map `ℂ →ₗ[ℂ] ULift.{u} ℂ` compatible with `TensorPower H 0`. -/
def complexToTensorPowerZero : ℂ →ₗ[ℂ] TensorPower H 0 where
  toFun c := ULift.up c
  map_add' _ _ := rfl
  map_smul' _ _ := rfl

/-- Universe-lowering linear map `TensorPower H 0 →ₗ[ℂ] ℂ`. -/
def tensorPowerZeroToComplex : TensorPower H 0 →ₗ[ℂ] ℂ where
  toFun c := c.down
  map_add' _ _ := rfl
  map_smul' _ _ := rfl

/-- Forward linear map $\mathbb{C} \oplus_2 (\mathcal{F}_{\mathrm{alg}}(H) \otimes H) \to
\mathcal{F}_{\mathrm{alg}}(H)$ sending $(c, 0)$ to degree $0$ and $(0, v_n \otimes u)$ to
degree $n + 1$. -/
def boolFockToFullFockLinear :
    BooleanFock (FullFock H ⊗[ℂ] H) →ₗ[ℂ] FullFock H :=
  ((DirectSum.lof ℂ ℕ (TensorPower H) 0 ∘ₗ complexToTensorPowerZero).coprod
    (DirectSum.toModule ℂ ℕ (FullFock H)
      (fun n ↦ DirectSum.lof ℂ ℕ (TensorPower H) (n + 1)) ∘ₗ
      (TensorProduct.directSumLeft ℂ ℂ (TensorPower H) H).toLinearMap)) ∘ₗ
    (WithLp.linearEquiv 2 ℂ (ℂ × (FullFock H ⊗[ℂ] H))).toLinearMap

/-- Family of degreewise linear maps defining `fullFockToBoolFockLinear`. -/
def fullFockToBoolFockFamily :
    ∀ n : ℕ, TensorPower H n →ₗ[ℂ] ℂ × (FullFock H ⊗[ℂ] H)
  | 0 => LinearMap.inl ℂ ℂ (FullFock H ⊗[ℂ] H) ∘ₗ tensorPowerZeroToComplex
  | k + 1 => LinearMap.inr ℂ ℂ (FullFock H ⊗[ℂ] H) ∘ₗ
      (TensorProduct.directSumLeft ℂ ℂ (TensorPower H) H).symm.toLinearMap ∘ₗ
      DirectSum.lof ℂ ℕ (fun m ↦ TensorPower H m ⊗[ℂ] H) k

/-- Inverse linear map $\mathcal{F}_{\mathrm{alg}}(H) \to \mathbb{C} \oplus_2
(\mathcal{F}_{\mathrm{alg}}(H) \otimes H)$ splitting degree $0$ from degrees $n + 1$. -/
def fullFockToBoolFockLinear :
    FullFock H →ₗ[ℂ] BooleanFock (FullFock H ⊗[ℂ] H) :=
  (WithLp.linearEquiv 2 ℂ (ℂ × (FullFock H ⊗[ℂ] H))).symm.toLinearMap ∘ₗ
    DirectSum.toModule ℂ ℕ (ℂ × (FullFock H ⊗[ℂ] H)) fullFockToBoolFockFamily

private lemma boolFock_toLp_zero_zero :
    WithLp.toLp 2 ((0 : ℂ), (0 : FullFock H ⊗[ℂ] H)) = 0 :=
  boolFock_ext rfl rfl

private lemma boolFock_toLp_zero_add (t₁ t₂ : FullFock H ⊗[ℂ] H) :
    WithLp.toLp 2 ((0 : ℂ), t₁ + t₂) =
      WithLp.toLp 2 ((0 : ℂ), t₁) + WithLp.toLp 2 ((0 : ℂ), t₂) :=
  boolFock_ext (add_zero 0).symm rfl

private lemma boolFock_eq_toLp_add (x : BooleanFock (FullFock H ⊗[ℂ] H)) :
    x = WithLp.toLp 2 (x.fst, (0 : FullFock H ⊗[ℂ] H)) +
      WithLp.toLp 2 ((0 : ℂ), x.snd) :=
  boolFock_ext (add_zero x.fst).symm (zero_add x.snd).symm

private lemma boolFock_induction_snd (P : FullFock H ⊗[ℂ] H → Prop)
    (h0 : P 0)
    (htmul : ∀ n (v : TensorPower H n) (u : H),
      P (DirectSum.lof ℂ ℕ (TensorPower H) n v ⊗ₜ[ℂ] u))
    (hadd : ∀ t₁ t₂, P t₁ → P t₂ → P (t₁ + t₂))
    (t : FullFock H ⊗[ℂ] H) : P t := by
  refine TensorProduct.inductionOn t (fun w u ↦ ?_) hadd
  induction w using DirectSum.induction_on with
  | zero => rw [TensorProduct.zero_tmul]; exact h0
  | of n v => rw [← DirectSum.lof_eq_of ℂ]; exact htmul n v u
  | add w₁ w₂ ih₁ ih₂ => rw [TensorProduct.add_tmul]; exact hadd _ _ ih₁ ih₂

lemma boolFockToFullFockLinear_apply_left (c : ℂ) :
    boolFockToFullFockLinear (WithLp.toLp 2 (c, (0 : FullFock H ⊗[ℂ] H))) =
      DirectSum.lof ℂ ℕ (TensorPower H) 0 (ULift.up c) := by
  simp [boolFockToFullFockLinear, complexToTensorPowerZero]

lemma boolFockToFullFockLinear_apply_tmul (n : ℕ) (v : TensorPower H n) (u : H) :
    boolFockToFullFockLinear
      (WithLp.toLp 2 ((0 : ℂ), DirectSum.lof ℂ ℕ (TensorPower H) n v ⊗ₜ[ℂ] u)) =
      DirectSum.lof ℂ ℕ (TensorPower H) (n + 1) (v ⊗ₜ[ℂ] u) := by
  simp [boolFockToFullFockLinear, TensorProduct.directSumLeft_tmul_lof]

lemma fullFockToBoolFockLinear_lof_zero (c : TensorPower H 0) :
    fullFockToBoolFockLinear (DirectSum.lof ℂ ℕ (TensorPower H) 0 c) =
      WithLp.toLp 2 (c.down, (0 : FullFock H ⊗[ℂ] H)) := by
  simp [fullFockToBoolFockLinear, fullFockToBoolFockFamily, tensorPowerZeroToComplex]

lemma fullFockToBoolFockLinear_lof_succ_tmul (n : ℕ) (v : TensorPower H n) (u : H) :
    fullFockToBoolFockLinear (DirectSum.lof ℂ ℕ (TensorPower H) (n + 1) (v ⊗ₜ[ℂ] u)) =
      WithLp.toLp 2 ((0 : ℂ), DirectSum.lof ℂ ℕ (TensorPower H) n v ⊗ₜ[ℂ] u) := by
  rw [fullFockToBoolFockLinear, LinearMap.comp_apply, DirectSum.toModule_lof,
    fullFockToBoolFockFamily, LinearMap.comp_apply, LinearMap.comp_apply]
  have h := TensorProduct.directSumLeft_symm_lof_tmul (R := ℂ) (S := ℂ)
    (M₁ := TensorPower H) (M₂' := H) n v u
  change WithLp.toLp 2 ((0 : ℂ), (TensorProduct.directSumLeft ℂ ℂ (TensorPower H) H).symm
      (DirectSum.lof ℂ ℕ (fun m ↦ TensorPower H m ⊗[ℂ] H) n (v ⊗ₜ[ℂ] u))) = _
  rw [h]

lemma boolFockToFullFock_comp_symm :
    boolFockToFullFockLinear (H := H) ∘ₗ fullFockToBoolFockLinear = LinearMap.id := by
  apply DirectSum.linearMap_ext
  intro n
  cases n with
  | zero =>
    refine LinearMap.ext fun c ↦ ?_
    simp only [LinearMap.comp_apply, LinearMap.id_apply]
    rw [fullFockToBoolFockLinear_lof_zero, boolFockToFullFockLinear_apply_left]
  | succ k =>
    apply TensorProduct.ext'
    intro v u
    simp only [LinearMap.comp_apply, LinearMap.id_apply]
    rw [fullFockToBoolFockLinear_lof_succ_tmul, boolFockToFullFockLinear_apply_tmul]

lemma fullFockToBoolFock_comp_to :
    fullFockToBoolFockLinear (H := H) ∘ₗ boolFockToFullFockLinear = LinearMap.id := by
  refine LinearMap.ext fun x ↦ ?_
  simp only [LinearMap.comp_apply, LinearMap.id_apply]
  rw [boolFock_eq_toLp_add x, map_add, map_add]
  congr 1
  · rw [boolFockToFullFockLinear_apply_left, fullFockToBoolFockLinear_lof_zero]
  · refine boolFock_induction_snd
      (fun t ↦ fullFockToBoolFockLinear (boolFockToFullFockLinear (WithLp.toLp 2 ((0 : ℂ), t))) =
        WithLp.toLp 2 ((0 : ℂ), t)) ?_ ?_ ?_ x.snd
    · rw [boolFock_toLp_zero_zero, map_zero, map_zero]
    · intro n v u
      rw [boolFockToFullFockLinear_apply_tmul, fullFockToBoolFockLinear_lof_succ_tmul]
    · intro t₁ t₂ ih₁ ih₂
      rw [boolFock_toLp_zero_add, map_add, map_add, ih₁, ih₂]

lemma inner_boolFockToFullFockLinear (x y : BooleanFock (FullFock H ⊗[ℂ] H)) :
    ⟪boolFockToFullFockLinear x, boolFockToFullFockLinear y⟫_ℂ = ⟪x, y⟫_ℂ := by
  have hcross : ∀ (c : ℂ) (t : FullFock H ⊗[ℂ] H),
      ⟪DirectSum.lof ℂ ℕ (TensorPower H) 0 (ULift.up c),
        boolFockToFullFockLinear (WithLp.toLp 2 ((0 : ℂ), t))⟫_ℂ = 0 := fun c ↦
    boolFock_induction_snd
      (fun t ↦ ⟪DirectSum.lof ℂ ℕ (TensorPower H) 0 (ULift.up c),
        boolFockToFullFockLinear (WithLp.toLp 2 ((0 : ℂ), t))⟫_ℂ = 0)
      (by rw [boolFock_toLp_zero_zero, map_zero, inner_zero_right])
      (fun n v u ↦ by
        rw [boolFockToFullFockLinear_apply_tmul, inner_fullFock_lof_lof]
        simp)
      (fun t₁ t₂ ih₁ ih₂ ↦ by
        rw [boolFock_toLp_zero_add, map_add, inner_add_right, ih₁, ih₂, add_zero])
  have hsnd : ∀ (t₁ t₂ : FullFock H ⊗[ℂ] H),
      ⟪boolFockToFullFockLinear (WithLp.toLp 2 ((0 : ℂ), t₁)),
        boolFockToFullFockLinear (WithLp.toLp 2 ((0 : ℂ), t₂))⟫_ℂ = ⟪t₁, t₂⟫_ℂ := by
    intro t₁
    refine boolFock_induction_snd
      (fun t₁ ↦ ∀ t₂ : FullFock H ⊗[ℂ] H,
        ⟪boolFockToFullFockLinear (WithLp.toLp 2 ((0 : ℂ), t₁)),
          boolFockToFullFockLinear (WithLp.toLp 2 ((0 : ℂ), t₂))⟫_ℂ = ⟪t₁, t₂⟫_ℂ)
      (fun t₂ ↦ by rw [boolFock_toLp_zero_zero, map_zero, inner_zero_left, inner_zero_left])
      (fun m v₁ u₁ ↦ boolFock_induction_snd
        (fun t₂ ↦ ⟪boolFockToFullFockLinear
            (WithLp.toLp 2 ((0 : ℂ), DirectSum.lof ℂ ℕ (TensorPower H) m v₁ ⊗ₜ[ℂ] u₁)),
          boolFockToFullFockLinear (WithLp.toLp 2 ((0 : ℂ), t₂))⟫_ℂ =
          ⟪DirectSum.lof ℂ ℕ (TensorPower H) m v₁ ⊗ₜ[ℂ] u₁, t₂⟫_ℂ)
        (by rw [boolFock_toLp_zero_zero, map_zero, inner_zero_right, inner_zero_right])
        (fun n v₂ u₂ ↦ by
          rw [boolFockToFullFockLinear_apply_tmul, boolFockToFullFockLinear_apply_tmul,
            inner_fullFock_lof_lof, TensorProduct.inner_tmul, inner_fullFock_lof_lof]
          by_cases h : m = n
          · subst h; simp [tensorPower_inner_tmul m]
          · simp [h])
        (fun t₂' t₂'' ih₁ ih₂ ↦ by
          rw [boolFock_toLp_zero_add, map_add, inner_add_right, inner_add_right, ih₁, ih₂]))
      (fun t₁' t₁'' ih₁ ih₂ t₂ ↦ by
        rw [boolFock_toLp_zero_add, map_add, inner_add_left, inner_add_left, ih₁, ih₂]) t₁
  conv_lhs => rw [boolFock_eq_toLp_add x, boolFock_eq_toLp_add y]
  rw [map_add, map_add, boolFockToFullFockLinear_apply_left, boolFockToFullFockLinear_apply_left,
    inner_add_left, inner_add_right, inner_add_right]
  have hcross' : ⟪boolFockToFullFockLinear (WithLp.toLp 2 ((0 : ℂ), x.snd)),
      DirectSum.lof ℂ ℕ (TensorPower H) 0 (ULift.up y.fst)⟫_ℂ = 0 := by
    rw [← inner_conj_symm, hcross, map_zero]
  have h00 : ⟪DirectSum.lof ℂ ℕ (TensorPower H) 0 (ULift.up x.fst),
      DirectSum.lof ℂ ℕ (TensorPower H) 0 (ULift.up y.fst)⟫_ℂ =
      starRingEnd ℂ x.fst * y.fst := by
    rw [inner_fullFock_lof_right, DirectSum.lof_eq_of, DirectSum.of_eq_same, ulift_complex_inner]
  rw [h00, hcross, hcross', hsnd]
  simp [WithLp.prod_inner_apply, mul_comm]

/-- The canonical linear isometric equivalence
$\mathrm{BooleanFock}(\mathrm{FullFock}(H) \otimes H) \simeq_{\mathrm{li}} \mathrm{FullFock}(H)$
splitting the algebraic full Fock space into its degree-$0$ vacuum line and its positive-degree
tail $\mathcal{F}_{\mathrm{alg}}(H) \otimes H$. -/
def boolFockEquivFullFock : BooleanFock (FullFock H ⊗[ℂ] H) ≃ₗᵢ[ℂ] FullFock H :=
  (LinearEquiv.ofLinearMap boolFockToFullFockLinear fullFockToBoolFockLinear
    boolFockToFullFock_comp_symm fullFockToBoolFock_comp_to).isometryOfInner
    inner_boolFockToFullFockLinear

@[simp]
lemma boolFockEquivFullFock_vacuum :
    boolFockEquivFullFock (boolVacuum : BooleanFock (FullFock H ⊗[ℂ] H)) = fullVacuum :=
  boolFockToFullFockLinear_apply_left 1

@[simp]
lemma boolFockEquivFullFock_symm_vacuum :
    boolFockEquivFullFock.symm (fullVacuum : FullFock H) =
      (boolVacuum : BooleanFock (FullFock H ⊗[ℂ] H)) :=
  fullFockToBoolFockLinear_lof_zero (ULift.up 1)

@[simp]
lemma boolFockEquivFullFock_apply_left (c : ℂ) :
    boolFockEquivFullFock (WithLp.toLp 2 (c, (0 : FullFock H ⊗[ℂ] H))) =
      DirectSum.lof ℂ ℕ (TensorPower H) 0 (ULift.up c) :=
  boolFockToFullFockLinear_apply_left c

@[simp]
lemma boolFockEquivFullFock_apply_tmul (n : ℕ) (v : TensorPower H n) (u : H) :
    boolFockEquivFullFock
      (WithLp.toLp 2 ((0 : ℂ), DirectSum.lof ℂ ℕ (TensorPower H) n v ⊗ₜ[ℂ] u)) =
      DirectSum.lof ℂ ℕ (TensorPower H) (n + 1) (v ⊗ₜ[ℂ] u) :=
  boolFockToFullFockLinear_apply_tmul n v u

lemma boolFockEquivFullFock_symm_lof_zero (c : TensorPower H 0) :
    boolFockEquivFullFock.symm (DirectSum.lof ℂ ℕ (TensorPower H) 0 c) =
      WithLp.toLp 2 (c.down, (0 : FullFock H ⊗[ℂ] H)) :=
  fullFockToBoolFockLinear_lof_zero c

lemma boolFockEquivFullFock_symm_lof_succ_tmul (n : ℕ) (v : TensorPower H n) (u : H) :
    boolFockEquivFullFock.symm (DirectSum.lof ℂ ℕ (TensorPower H) (n + 1) (v ⊗ₜ[ℂ] u)) =
      WithLp.toLp 2 ((0 : ℂ), DirectSum.lof ℂ ℕ (TensorPower H) n v ⊗ₜ[ℂ] u) :=
  fullFockToBoolFockLinear_lof_succ_tmul n v u

/-- **Boolean-to-Free Field Operator Intertwining Theorem**: under the canonical linear isometric
equivalence `boolFockEquivFullFock`, the Boolean field operator on
$\mathbb{C}\Omega \oplus_2 (\mathcal{F}_{\mathrm{alg}}(H) \otimes H)$ with creation vector
$\Omega \otimes \zeta$, gauge operator $(X_{\zeta,T,\lambda} \otimes I) + (P_\Omega \otimes T)$,
and vacuum scalar $\lambda$ intertwines with the free field operator $X_{\zeta,T,\lambda}$ on
$\mathcal{F}_{\mathrm{alg}}(H)$. -/
theorem boolFockEquivFullFock_intertwines_fieldOp (ζ : H) (T : H →ₗ[ℂ] H) (lam : ℂ) :
    boolFockEquivFullFock.toLinearMap ∘ₗ
      boolFieldOp ((fullVacuum : FullFock H) ⊗ₜ[ℂ] ζ)
        (TensorProduct.map (fullFieldOp ζ T lam) LinearMap.id +
          TensorProduct.map (fullVacuumProj (H := H)) T) lam =
      fullFieldOp ζ T lam ∘ₗ boolFockEquivFullFock.toLinearMap := by
  let G : (FullFock H ⊗[ℂ] H) →ₗ[ℂ] (FullFock H ⊗[ℂ] H) :=
    TensorProduct.map (fullFieldOp ζ T lam) LinearMap.id +
      TensorProduct.map (fullVacuumProj (H := H)) T
  let B := boolFieldOp ((fullVacuum : FullFock H) ⊗ₜ[ℂ] ζ) G lam
  have hcomp : ∀ x : BooleanFock (FullFock H ⊗[ℂ] H),
      boolFockEquivFullFock (B x) = fullFieldOp ζ T lam (boolFockEquivFullFock x) := by
    intro x
    rw [boolFock_eq_toLp_add x, map_add, map_add, map_add, map_add]
    congr 1
    · generalize x.fst = c
      have hbf : B (WithLp.toLp 2 (c, (0 : FullFock H ⊗[ℂ] H))) =
          WithLp.toLp 2 (lam * c, (0 : FullFock H ⊗[ℂ] H)) +
            WithLp.toLp 2 ((0 : ℂ),
              DirectSum.lof ℂ ℕ (TensorPower H) 0 (ULift.up c) ⊗ₜ[ℂ] ζ) := by
        refine boolFock_ext ?_ ?_
        · simp [B]
        · simp only [B, boolFieldOp_snd, WithLp.toLp_fst, WithLp.toLp_snd, map_zero, add_zero,
            WithLp.add_snd, zero_add]
          rw [TensorProduct.smul_tmul', fullVacuum_def, ← map_smul, ulift_complex_smul]
          simp
      rw [hbf, map_add, boolFockEquivFullFock_apply_left, boolFockEquivFullFock_apply_tmul,
        boolFockEquivFullFock_apply_left, fullFieldOp_lof_zero, ulift_complex_smul]
      exact add_comm _ _
    · refine boolFock_induction_snd
        (fun t ↦ boolFockEquivFullFock (B (WithLp.toLp 2 ((0 : ℂ), t))) =
          fullFieldOp ζ T lam (boolFockEquivFullFock (WithLp.toLp 2 ((0 : ℂ), t)))) ?_ ?_ ?_ x.snd
      · rw [boolFock_toLp_zero_zero, map_zero, map_zero, map_zero]
      · intro n v u
        cases n with
        | zero =>
          have hG0 : G (DirectSum.lof ℂ ℕ (TensorPower H) 0 v ⊗ₜ[ℂ] u) =
              DirectSum.lof ℂ ℕ (TensorPower H) 1 (v ⊗ₜ[ℂ] ζ) ⊗ₜ[ℂ] u +
                DirectSum.lof ℂ ℕ (TensorPower H) 0 (lam • v) ⊗ₜ[ℂ] u +
                DirectSum.lof ℂ ℕ (TensorPower H) 0 v ⊗ₜ[ℂ] T u := by
            change TensorProduct.map (fullFieldOp ζ T lam) LinearMap.id
                (DirectSum.lof ℂ ℕ (TensorPower H) 0 v ⊗ₜ[ℂ] u) +
              TensorProduct.map (fullVacuumProj (H := H)) T
                (DirectSum.lof ℂ ℕ (TensorPower H) 0 v ⊗ₜ[ℂ] u) = _
            rw [TensorProduct.map_tmul, TensorProduct.map_tmul, LinearMap.id_apply,
              fullFieldOp_lof_zero, fullVacuumProj_lof_zero, TensorProduct.add_tmul]
          have hbf : B (WithLp.toLp 2 ((0 : ℂ),
                DirectSum.lof ℂ ℕ (TensorPower H) 0 v ⊗ₜ[ℂ] u)) =
              WithLp.toLp 2 (v.down * ⟪ζ, u⟫_ℂ, (0 : FullFock H ⊗[ℂ] H)) +
                WithLp.toLp 2 ((0 : ℂ),
                  DirectSum.lof ℂ ℕ (TensorPower H) 1 (v ⊗ₜ[ℂ] ζ) ⊗ₜ[ℂ] u) +
                WithLp.toLp 2 ((0 : ℂ),
                  DirectSum.lof ℂ ℕ (TensorPower H) 0 (lam • v) ⊗ₜ[ℂ] u) +
                WithLp.toLp 2 ((0 : ℂ),
                  DirectSum.lof ℂ ℕ (TensorPower H) 0 v ⊗ₜ[ℂ] T u) := by
            refine boolFock_ext ?_ ?_
            · simp [B, TensorProduct.inner_tmul, DirectSum.lof_eq_of]
            · simp [B, hG0]
          rw [hbf, map_add, map_add, map_add, boolFockEquivFullFock_apply_left,
            boolFockEquivFullFock_apply_tmul, boolFockEquivFullFock_apply_tmul,
            boolFockEquivFullFock_apply_tmul, boolFockEquivFullFock_apply_tmul,
            fullFieldOp_lof_one_tmul]
          abel
        | succ k =>
          have hGk : G (DirectSum.lof ℂ ℕ (TensorPower H) (k + 1) v ⊗ₜ[ℂ] u) =
              DirectSum.lof ℂ ℕ (TensorPower H) (k + 2)
                (tensorPowerCreate ζ (k + 1) v) ⊗ₜ[ℂ] u +
              DirectSum.lof ℂ ℕ (TensorPower H) k (tensorPowerAnnih ζ k v) ⊗ₜ[ℂ] u +
              DirectSum.lof ℂ ℕ (TensorPower H) (k + 1) (tensorPowerGauge T k v) ⊗ₜ[ℂ] u +
              DirectSum.lof ℂ ℕ (TensorPower H) (k + 1) (lam • v) ⊗ₜ[ℂ] u := by
            change TensorProduct.map (fullFieldOp ζ T lam) LinearMap.id
                (DirectSum.lof ℂ ℕ (TensorPower H) (k + 1) v ⊗ₜ[ℂ] u) +
              TensorProduct.map (fullVacuumProj (H := H)) T
                (DirectSum.lof ℂ ℕ (TensorPower H) (k + 1) v ⊗ₜ[ℂ] u) = _
            rw [TensorProduct.map_tmul, TensorProduct.map_tmul, LinearMap.id_apply,
              fullVacuumProj_lof_succ, TensorProduct.zero_tmul, add_zero, fullFieldOp_apply,
              fullCreate_lof, fullAnnih_lof_succ, fullGauge_lof_succ, ← map_smul,
              TensorProduct.add_tmul, TensorProduct.add_tmul, TensorProduct.add_tmul]
          have hbf : B (WithLp.toLp 2 ((0 : ℂ),
                DirectSum.lof ℂ ℕ (TensorPower H) (k + 1) v ⊗ₜ[ℂ] u)) =
              WithLp.toLp 2 ((0 : ℂ),
                DirectSum.lof ℂ ℕ (TensorPower H) (k + 2)
                  (tensorPowerCreate ζ (k + 1) v) ⊗ₜ[ℂ] u) +
              WithLp.toLp 2 ((0 : ℂ),
                DirectSum.lof ℂ ℕ (TensorPower H) k (tensorPowerAnnih ζ k v) ⊗ₜ[ℂ] u) +
              WithLp.toLp 2 ((0 : ℂ),
                DirectSum.lof ℂ ℕ (TensorPower H) (k + 1) (tensorPowerGauge T k v) ⊗ₜ[ℂ] u) +
              WithLp.toLp 2 ((0 : ℂ),
                DirectSum.lof ℂ ℕ (TensorPower H) (k + 1) (lam • v) ⊗ₜ[ℂ] u) := by
            refine boolFock_ext ?_ ?_
            · simp only [B, boolFieldOp_fst, WithLp.toLp_fst, WithLp.toLp_snd, mul_zero, zero_add,
                TensorProduct.inner_tmul, inner_fullVacuum_left, WithLp.add_fst, add_zero]
              rw [DirectSum.lof_eq_of, DirectSum.of_eq_of_ne (k + 1) 0 v (Nat.zero_ne_add_one k)]
              exact zero_mul _
            · simp [B, hGk]
          rw [hbf, map_add, map_add, map_add, boolFockEquivFullFock_apply_tmul,
            boolFockEquivFullFock_apply_tmul, boolFockEquivFullFock_apply_tmul,
            boolFockEquivFullFock_apply_tmul, boolFockEquivFullFock_apply_tmul,
            fullFieldOp_lof_succ_succ_tmul]
      · intro t₁ t₂ ih₁ ih₂
        rw [boolFock_toLp_zero_add, map_add, map_add, map_add, map_add, ih₁, ih₂]
  exact LinearMap.ext hcomp

/-- Product-level vacuum-state consequence of `boolFockEquivFullFock_intertwines_fieldOp`: for any
word $w$ in a family $(\zeta_i, T_i, \lambda_i)$, the free vacuum moment on `FullFock H` equals
the Boolean vacuum moment on `BooleanFock (FullFock H ⊗[ℂ] H)` with gauge operators
$(X_i \otimes I) + (P_\Omega \otimes T_i)$. -/
theorem fullVacuumState_listProd_eq_boolVacuumState {ι : Type*}
    (ζ : ι → H) (T : ι → H →ₗ[ℂ] H) (lam : ι → ℂ) (w : List ι) :
    fullVacuumState ((w.map fun i ↦ fullFieldOp (ζ i) (T i) (lam i)).prod) =
      boolVacuumState ((w.map fun i ↦
        boolFieldOp ((fullVacuum : FullFock H) ⊗ₜ[ℂ] ζ i)
          (TensorProduct.map (fullFieldOp (ζ i) (T i) (lam i)) LinearMap.id +
            TensorProduct.map (fullVacuumProj (H := H)) (T i)) (lam i)).prod) := by
  let Bop : ι → BooleanFock (FullFock H ⊗[ℂ] H) →ₗ[ℂ] BooleanFock (FullFock H ⊗[ℂ] H) :=
    fun i ↦ boolFieldOp ((fullVacuum : FullFock H) ⊗ₜ[ℂ] ζ i)
      (TensorProduct.map (fullFieldOp (ζ i) (T i) (lam i)) LinearMap.id +
        TensorProduct.map (fullVacuumProj (H := H)) (T i)) (lam i)
  have hvec : ∀ l : List ι,
      boolFockEquivFullFock
        ((l.map Bop).prod (boolVacuum : BooleanFock (FullFock H ⊗[ℂ] H))) =
        (l.map fun i ↦ fullFieldOp (ζ i) (T i) (lam i)).prod (fullVacuum : FullFock H) := by
    intro l
    induction l with
    | nil => simp
    | cons a rest ih =>
      simp only [List.map_cons, List.prod_cons, mul_apply_eq_comp]
      have h := DFunLike.congr_fun
        (boolFockEquivFullFock_intertwines_fieldOp (ζ a) (T a) (lam a))
        ((rest.map Bop).prod (boolVacuum : BooleanFock (FullFock H ⊗[ℂ] H)))
      simpa [LinearMap.comp_apply, Bop, ih] using h
  change ⟪(fullVacuum : FullFock H),
      (w.map fun i ↦ fullFieldOp (ζ i) (T i) (lam i)).prod fullVacuum⟫_ℂ =
    ⟪(boolVacuum : BooleanFock (FullFock H ⊗[ℂ] H)),
      (w.map Bop).prod (boolVacuum : BooleanFock (FullFock H ⊗[ℂ] H))⟫_ℂ
  rw [← hvec w, ← boolFockEquivFullFock_vacuum (H := H)]
  exact (boolFockEquivFullFock (H := H)).inner_map_map _ _

end FullFock

/-! ### Part 4: Non-Vacuity Witnesses on `ℂ` -/

section Witnesses

/-- Explicit non-vacuity witness on the nontrivial complex inner product space `ℂ`: Boolean
field operators realize distinct $1$-, $2$-, and $3$-point vacuum moments matching the Boolean
moment-cumulant recursion. -/
theorem exists_boolVacuumState_nontrivial :
    ∃ (ζ : ℂ) (T : ℂ →ₗ[ℂ] ℂ) (lam : ℂ),
      (boolFieldOp ζ T lam).IsSymmetric ∧
      boolVacuumState (boolFieldOp ζ T lam) = 2 ∧
      boolVacuumState (boolFieldOp ζ T lam * boolFieldOp ζ T lam) = 5 ∧
      boolVacuumState
        (boolFieldOp ζ T lam * (boolFieldOp ζ T lam * boolFieldOp ζ T lam)) = 15 := by
  let X : BooleanFock ℂ →ₗ[ℂ] BooleanFock ℂ := boolFieldOp (1 : ℂ) ((3 : ℂ) • LinearMap.id) (2 : ℂ)
  have h3re : starRingEnd ℂ (3 : ℂ) = 3 := Complex.conj_eq_iff_im.mpr (by norm_num)
  have h2im : (2 : ℂ).im = 0 := by norm_num
  have hsymm : X.IsSymmetric :=
    isSymmetric_boolFieldOp 1 (LinearMap.IsSymmetric.id.smul h3re) h2im
  have hX1 : X boolVacuum = WithLp.toLp 2 ((2 : ℂ), (1 : ℂ)) :=
    boolFock_ext (by simp [X]) (by simp [X])
  have hX2 : X (X boolVacuum) = WithLp.toLp 2 ((5 : ℂ), (5 : ℂ)) := by
    rw [hX1]
    exact boolFock_ext (by simp [X]; norm_num) (by simp [X]; norm_num)
  have hX3 : X (X (X boolVacuum)) = WithLp.toLp 2 ((15 : ℂ), (20 : ℂ)) := by
    rw [hX2]
    exact boolFock_ext (by simp [X]; norm_num) (by simp [X]; norm_num)
  refine ⟨(1 : ℂ), (3 : ℂ) • LinearMap.id, (2 : ℂ), hsymm, ?_, ?_, ?_⟩
  · exact boolVacuumState_boolFieldOp _ _ _
  · change boolVacuumState (X * X) = 5
    rw [boolVacuumState_apply, mul_apply_eq_comp, hX2]
    rfl
  · change boolVacuumState (X * (X * X)) = 15
    rw [boolVacuumState_apply, mul_apply_eq_comp, mul_apply_eq_comp, hX3]
    rfl

/-- Explicit non-vacuity witness on the nontrivial complex inner product space `ℂ`: free field
operators on `FullFock ℂ` are symmetric and satisfy $1$-, $2$-, and $3$-point vacuum moments
distinct from the Boolean vacuum moments (the $3$-point moment is $17$ vs. $15$). -/
theorem exists_fullVacuumState_nontrivial :
    ∃ (ζ : ℂ) (T : ℂ →ₗ[ℂ] ℂ) (lam : ℂ),
      (fullFieldOp ζ T lam).IsSymmetric ∧
      fullVacuumState (fullFieldOp ζ T lam) = 2 ∧
      fullVacuumState (fullFieldOp ζ T lam * fullFieldOp ζ T lam) = 5 ∧
      fullVacuumState
        (fullFieldOp ζ T lam * (fullFieldOp ζ T lam * fullFieldOp ζ T lam)) = 17 := by
  let X : FullFock ℂ →ₗ[ℂ] FullFock ℂ := fullFieldOp (1 : ℂ) ((3 : ℂ) • LinearMap.id) (2 : ℂ)
  have h3re : starRingEnd ℂ (3 : ℂ) = 3 := Complex.conj_eq_iff_im.mpr (by norm_num)
  have h2im : (2 : ℂ).im = 0 := by norm_num
  have hsymm : X.IsSymmetric :=
    isSymmetric_fullFieldOp (1 : ℂ) (LinearMap.IsSymmetric.id.smul h3re) h2im
  have h1 : fullVacuumState X = 2 := fullVacuumState_fullFieldOp _ _ _
  have hX1 : X fullVacuum =
      DirectSum.lof ℂ ℕ (TensorPower ℂ) 1 (ULift.up (1 : ℂ) ⊗ₜ[ℂ] (1 : ℂ)) +
      DirectSum.lof ℂ ℕ (TensorPower ℂ) 0 (ULift.up (2 : ℂ)) := by
    change fullFieldOp (1 : ℂ) ((3 : ℂ) • LinearMap.id) (2 : ℂ)
        (DirectSum.lof ℂ ℕ (TensorPower ℂ) 0 (ULift.up (1 : ℂ))) = _
    rw [fullFieldOp_lof_zero, ulift_complex_smul]
    congr 2
    apply ULift.ext
    norm_num
  have hX2 : X (X fullVacuum) =
      DirectSum.lof ℂ ℕ (TensorPower ℂ) 2 ((ULift.up (1 : ℂ) ⊗ₜ[ℂ] (1 : ℂ)) ⊗ₜ[ℂ] (1 : ℂ)) +
      DirectSum.lof ℂ ℕ (TensorPower ℂ) 1 (ULift.up (7 : ℂ) ⊗ₜ[ℂ] (1 : ℂ)) +
      DirectSum.lof ℂ ℕ (TensorPower ℂ) 0 (ULift.up (5 : ℂ)) := by
    have hstep : X (X fullVacuum) =
        X (DirectSum.lof ℂ ℕ (TensorPower ℂ) 1 (ULift.up (1 : ℂ) ⊗ₜ[ℂ] (1 : ℂ))) +
        X (DirectSum.lof ℂ ℕ (TensorPower ℂ) 0 (ULift.up (2 : ℂ))) := by
      rw [hX1, map_add]
    rw [hstep]
    change fullFieldOp (1 : ℂ) ((3 : ℂ) • LinearMap.id) (2 : ℂ)
        (DirectSum.lof ℂ ℕ (TensorPower ℂ) 1 (ULift.up (1 : ℂ) ⊗ₜ[ℂ] (1 : ℂ))) +
      fullFieldOp (1 : ℂ) ((3 : ℂ) • LinearMap.id) (2 : ℂ)
        (DirectSum.lof ℂ ℕ (TensorPower ℂ) 0 (ULift.up (2 : ℂ))) = _
    rw [fullFieldOp_lof_one_tmul, fullFieldOp_lof_zero]
    have h0 : DirectSum.lof ℂ ℕ (TensorPower ℂ) 0 (ULift.up ((1 : ℂ) * ⟪(1 : ℂ), (1 : ℂ)⟫_ℂ)) +
        DirectSum.lof ℂ ℕ (TensorPower ℂ) 0 ((2 : ℂ) • ULift.up (2 : ℂ)) =
        DirectSum.lof ℂ ℕ (TensorPower ℂ) 0 (ULift.up (5 : ℂ)) := by
      rw [← map_add]
      congr 1
      apply ULift.ext
      change (1 : ℂ) * ⟪(1 : ℂ), (1 : ℂ)⟫_ℂ + (2 : ℂ) * (2 : ℂ) = 5
      norm_num
    have h1' : DirectSum.lof ℂ ℕ (TensorPower ℂ) 1
          (ULift.up (1 : ℂ) ⊗ₜ[ℂ] (((3 : ℂ) • (LinearMap.id : ℂ →ₗ[ℂ] ℂ)) (1 : ℂ))) +
        DirectSum.lof ℂ ℕ (TensorPower ℂ) 1 (((2 : ℂ) • ULift.up (1 : ℂ)) ⊗ₜ[ℂ] (1 : ℂ)) +
        DirectSum.lof ℂ ℕ (TensorPower ℂ) 1 (ULift.up (2 : ℂ) ⊗ₜ[ℂ] (1 : ℂ)) =
        DirectSum.lof ℂ ℕ (TensorPower ℂ) 1 (ULift.up (7 : ℂ) ⊗ₜ[ℂ] (1 : ℂ)) := by
      rw [← map_add, ← map_add]
      congr 1
      change ULift.up (1 : ℂ) ⊗ₜ[ℂ] ((3 : ℂ) • (1 : ℂ)) +
        ((2 : ℂ) • ULift.up (1 : ℂ)) ⊗ₜ[ℂ] (1 : ℂ) +
        ULift.up (2 : ℂ) ⊗ₜ[ℂ] (1 : ℂ) = ULift.up (7 : ℂ) ⊗ₜ[ℂ] (1 : ℂ)
      rw [TensorProduct.tmul_smul, TensorProduct.smul_tmul', ← TensorProduct.add_tmul,
        ← TensorProduct.add_tmul]
      congr 1
      apply ULift.ext
      change (3 : ℂ) * 1 + (2 : ℂ) * 1 + 2 = 7
      norm_num
    calc
      DirectSum.lof ℂ ℕ (TensorPower ℂ) 2 ((ULift.up (1 : ℂ) ⊗ₜ[ℂ] (1 : ℂ)) ⊗ₜ[ℂ] (1 : ℂ)) +
          DirectSum.lof ℂ ℕ (TensorPower ℂ) 0 (ULift.up ((1 : ℂ) * ⟪(1 : ℂ), (1 : ℂ)⟫_ℂ)) +
          DirectSum.lof ℂ ℕ (TensorPower ℂ) 1
            (ULift.up (1 : ℂ) ⊗ₜ[ℂ] (((3 : ℂ) • (LinearMap.id : ℂ →ₗ[ℂ] ℂ)) (1 : ℂ))) +
          DirectSum.lof ℂ ℕ (TensorPower ℂ) 1 (((2 : ℂ) • ULift.up (1 : ℂ)) ⊗ₜ[ℂ] (1 : ℂ)) +
          (DirectSum.lof ℂ ℕ (TensorPower ℂ) 1 (ULift.up (2 : ℂ) ⊗ₜ[ℂ] (1 : ℂ)) +
            DirectSum.lof ℂ ℕ (TensorPower ℂ) 0 ((2 : ℂ) • ULift.up (2 : ℂ)))
        = DirectSum.lof ℂ ℕ (TensorPower ℂ) 2 ((ULift.up (1 : ℂ) ⊗ₜ[ℂ] (1 : ℂ)) ⊗ₜ[ℂ] (1 : ℂ)) +
            (DirectSum.lof ℂ ℕ (TensorPower ℂ) 1
                (ULift.up (1 : ℂ) ⊗ₜ[ℂ] (((3 : ℂ) • (LinearMap.id : ℂ →ₗ[ℂ] ℂ)) (1 : ℂ))) +
              DirectSum.lof ℂ ℕ (TensorPower ℂ) 1 (((2 : ℂ) • ULift.up (1 : ℂ)) ⊗ₜ[ℂ] (1 : ℂ)) +
              DirectSum.lof ℂ ℕ (TensorPower ℂ) 1 (ULift.up (2 : ℂ) ⊗ₜ[ℂ] (1 : ℂ))) +
            (DirectSum.lof ℂ ℕ (TensorPower ℂ) 0 (ULift.up ((1 : ℂ) * ⟪(1 : ℂ), (1 : ℂ)⟫_ℂ)) +
              DirectSum.lof ℂ ℕ (TensorPower ℂ) 0 ((2 : ℂ) • ULift.up (2 : ℂ))) := by abel
      _ = DirectSum.lof ℂ ℕ (TensorPower ℂ) 2 ((ULift.up (1 : ℂ) ⊗ₜ[ℂ] (1 : ℂ)) ⊗ₜ[ℂ] (1 : ℂ)) +
            DirectSum.lof ℂ ℕ (TensorPower ℂ) 1 (ULift.up (7 : ℂ) ⊗ₜ[ℂ] (1 : ℂ)) +
            DirectSum.lof ℂ ℕ (TensorPower ℂ) 0 (ULift.up (5 : ℂ)) := by rw [h0, h1']
  have h2 : fullVacuumState (X * X) = 5 := by
    rw [fullVacuumState_def, mul_apply_eq_comp, hX2, inner_add_right, inner_add_right,
      inner_fullVacuum_left, inner_fullVacuum_left, inner_fullVacuum_left]
    rw [DirectSum.lof_eq_of, DirectSum.of_eq_of_ne 2 0 _ (by decide),
      DirectSum.lof_eq_of, DirectSum.of_eq_of_ne 1 0 _ (by decide),
      DirectSum.lof_eq_of, DirectSum.of_eq_same]
    norm_num
  have h3 : fullVacuumState (X * (X * X)) = 17 := by
    have hinner : ⟪X fullVacuum, X (X fullVacuum)⟫_ℂ = 17 := by
      rw [hX2, hX1, inner_add_left, inner_add_right, inner_add_right, inner_add_right,
        inner_add_right]
      repeat rw [inner_fullFock_lof_lof]
      simp only [↓reduceDIte, Nat.reduceEqDiff, zero_add, add_zero]
      rw [tensorPower_inner_tmul 0, ulift_complex_inner, ulift_complex_inner, map_ofNat]
      norm_num
    rw [fullVacuumState_def, mul_apply_eq_comp, mul_apply_eq_comp, ← hsymm, hinner]
  exact ⟨(1 : ℂ), (3 : ℂ) • LinearMap.id, (2 : ℂ), hsymm, h1, h2, h3⟩

end Witnesses

end InnerProductSpace
