module

public import PaperLib.Probability.FreeProbability.QGaussian.FockSpace

import Mathlib.Analysis.InnerProductSpace.Basic

/-!
# Bounded Creation, Annihilation, and $q$-Gaussian Field Operators

Bounded creation ($a_f^*$), annihilation ($a_f$), and self-adjoint $q$-Gaussian field operators
($X_f = a_f + a_f^*$) on the $q$-deformed Fock space $\Gamma_q(\mathcal{H})$ for $-1 \le q < 1$,
together with the $q$-commutation relation, formal adjointness, $\mathbb{R}$-linearity, and the
vacuum expectation functional $\mathbb{E}(T) = \langle \Phi, T \Phi \rangle_q$, following
Bożejko–Speicher (1991) and Bożejko–Kümmerer–Speicher (1997).

## Main declarations

* `PaperLib.ProbabilityTheory.qCreate`, `PaperLib.ProbabilityTheory.qAnnih`,
  `PaperLib.ProbabilityTheory.qField`:
  bounded creation, annihilation, and self-adjoint $q$-Gaussian field operators on
  `QFockSpace q H` for $-1 \le q < 1$ (totalized to `0` outside $[-1, 1)$).
* `PaperLib.ProbabilityTheory.qAnnih_mul_qCreate_sub`:
  the $q$-commutation relation $a_f a_g^* - q\, a_g^* a_f = \langle f, g \rangle I$.
* `PaperLib.ProbabilityTheory.star_qCreate`, `PaperLib.ProbabilityTheory.star_qAnnih`,
  `PaperLib.ProbabilityTheory.isSelfAdjoint_qField`:
  adjointness of creation and annihilation operators and self-adjointness of $X_f$.
* `PaperLib.ProbabilityTheory.qVacuumExpectation`,
  `PaperLib.ProbabilityTheory.qVacuumExpectation_qField_mul_qField`:
  the vacuum expectation state $\mathbb{E}$ on $\mathcal{B}(\Gamma_q(\mathcal{H}))$ and its
  covariance identity $\mathbb{E}(X_f X_g) = \langle f, g \rangle$.

## References

* Bożejko–Speicher (1991), *An example of a generalized Brownian motion*, Comm. Math. Phys. 137,
  Lemma 4: uniform operator norm bounds for creation and annihilation operators when $-1 \le q < 1$.
* Bożejko–Kümmerer–Speicher (1997), *$q$-Gaussian processes: non-commutative and classical
  aspects*, Comm. Math. Phys. 185, Section 1: $q$-Gaussian field operators and vacuum expectation.
* arXiv:math_0009023 (source licensed under CC BY 4.0).
-/

public section
noncomputable section

open scoped DirectSum InnerProductSpace TensorProduct

namespace PaperLib.ProbabilityTheory

section QFockOperators
universe u

/-- Degree-$n$ left creation map $E^{\otimes n} \to E^{\otimes (n+1)}$ prepending $\zeta \in E$. -/
@[expose] def qTensorCreate {E : Type u} [NormedAddCommGroup E] [InnerProductSpace ℂ E] (ζ : E)
    (n : ℕ) : QTensorPower E n →ₗ[ℂ] QTensorPower E (n + 1) :=
  TensorProduct.mk ℂ E (QTensorPower E n) ζ

lemma qTensorCreate_apply {E : Type u} [NormedAddCommGroup E] [InnerProductSpace ℂ E]
    (ζ : E) (n : ℕ) (x : QTensorPower E n) : qTensorCreate ζ n x = ζ ⊗ₜ[ℂ] x := rfl

private lemma update_comp_succAbove_of_ne {E : Type u} {n : ℕ} [DecidableEq (Fin (n + 1))]
    (m : Fin (n + 1) → E) (j : Fin (n + 1)) (k : Fin n) (z : E) :
    Function.update m (j.succAbove k) z ∘ j.succAbove = Function.update (m ∘ j.succAbove) k z := by
  ext l; by_cases hlk : l = k
  · subst hlk; simp
  · simp [hlk, (Fin.succAbove_right_injective).ne hlk]

/-- Multilinear form defining degree-$(n+1)$ left $q$-annihilation on $E^{\otimes (n+1)}$. -/
def qTensorAnnihMultilinear {E : Type u} [NormedAddCommGroup E] [InnerProductSpace ℂ E]
    (q : ℝ) (ζ : E) (n : ℕ) :
    MultilinearMap (RingHom.id ℂ) (fun _ : Fin (n + 1) ↦ E) (QTensorPower E n) :=
  ∑ j : Fin (n + 1), (q : ℂ) ^ (j : ℕ) •
    { toFun := fun v ↦ ⟪ζ, v j⟫_ℂ • qTensorTuple (v ∘ j.succAbove)
      map_update_add' := fun m i x y ↦ by
        by_cases hij : i = j
        · subst hij
          have htail : ∀ z : E, Function.update m i z ∘ i.succAbove = m ∘ i.succAbove := fun z ↦ by
            ext k; exact Function.update_of_ne (Fin.succAbove_ne i k) z m
          rw [Function.update_self, Function.update_self, Function.update_self,
            htail (x + y), htail x, htail y, inner_add_right, add_smul]
        · obtain ⟨k, rfl⟩ := Fin.exists_succAbove_eq hij
          rw [Function.update_of_ne (Fin.succAbove_ne j k).symm,
            Function.update_of_ne (Fin.succAbove_ne j k).symm,
            Function.update_of_ne (Fin.succAbove_ne j k).symm,
            update_comp_succAbove_of_ne, update_comp_succAbove_of_ne, update_comp_succAbove_of_ne,
            ← qTensorMultilinear_apply, ← qTensorMultilinear_apply, ← qTensorMultilinear_apply,
            (qTensorMultilinear E n).map_update_add, smul_add]
      map_update_smul' := fun m i c x ↦ by
        by_cases hij : i = j
        · subst hij
          have htail : ∀ z : E, Function.update m i z ∘ i.succAbove = m ∘ i.succAbove := fun z ↦ by
            ext k; exact Function.update_of_ne (Fin.succAbove_ne i k) z m
          rw [Function.update_self, Function.update_self, htail (c • x), htail x,
            inner_smul_right, mul_smul, RingHom.id_apply, smul_comm]
        · obtain ⟨k, rfl⟩ := Fin.exists_succAbove_eq hij
          rw [Function.update_of_ne (Fin.succAbove_ne j k).symm,
            Function.update_of_ne (Fin.succAbove_ne j k).symm,
            update_comp_succAbove_of_ne, update_comp_succAbove_of_ne,
            ← qTensorMultilinear_apply, ← qTensorMultilinear_apply,
            (qTensorMultilinear E n).map_update_smul, smul_comm] }

/-- Degree-$(n+1)$ left $q$-annihilation map $E^{\otimes (n+1)} \to E^{\otimes n}$. -/
def qTensorAnnih {E : Type u} [NormedAddCommGroup E] [InnerProductSpace ℂ E]
    (q : ℝ) (ζ : E) (n : ℕ) : QTensorPower E (n + 1) →ₗ[ℂ] QTensorPower E n :=
  qTensorPowerLift (n + 1) (qTensorAnnihMultilinear q ζ n)

lemma qTensorAnnih_qTensorTuple {E : Type u} [NormedAddCommGroup E] [InnerProductSpace ℂ E]
    (q : ℝ) (ζ : E) {n : ℕ} (v : Fin (n + 1) → E) :
    qTensorAnnih q ζ n (qTensorTuple v) =
      ∑ j : Fin (n + 1), (q : ℂ) ^ (j : ℕ) • ⟪ζ, v j⟫_ℂ • qTensorTuple (v ∘ j.succAbove) := by
  rw [qTensorAnnih, qTensorPowerLift_qTensorTuple, qTensorAnnihMultilinear,
    FunLike.coe_sum, Finset.sum_apply]; rfl

lemma qTensorAnnih_zero_tmul {E : Type u} [NormedAddCommGroup E] [InnerProductSpace ℂ E]
    (q : ℝ) (ζ u : E) (c : QTensorPower E 0) :
    qTensorAnnih q ζ 0 (u ⊗ₜ[ℂ] c) = ⟪ζ, u⟫_ℂ • c := by
  have hc : c = c.down • qTensorTuple (0 : Fin 0 → E) := by
    apply ULift.ext; exact (mul_one c.down).symm
  rw [hc, TensorProduct.tmul_smul, map_smul, smul_comm]; congr 1
  have hcons : u ⊗ₜ[ℂ] qTensorTuple (0 : Fin 0 → E) = qTensorTuple (Fin.cons u 0) := rfl
  rw [hcons, qTensorAnnih_qTensorTuple, Fin.sum_univ_one, Fin.val_zero, pow_zero, one_smul,
    Fin.cons_zero]; rfl

lemma qTensorAnnih_succ_tmul {E : Type u} [NormedAddCommGroup E] [InnerProductSpace ℂ E]
    (q : ℝ) (ζ u : E) (n : ℕ) (x : QTensorPower E (n + 1)) :
    qTensorAnnih q ζ (n + 1) (u ⊗ₜ[ℂ] x) =
      ⟪ζ, u⟫_ℂ • x + (q : ℂ) • (u ⊗ₜ[ℂ] qTensorAnnih q ζ n x) := by
  refine qTensorPower_induction
    (fun z ↦ qTensorAnnih q ζ (n + 1) (u ⊗ₜ[ℂ] z) =
      ⟪ζ, u⟫_ℂ • z + (q : ℂ) • (u ⊗ₜ[ℂ] qTensorAnnih q ζ n z))
    (by simp) (fun c w ↦ ?_)
    (fun _ _ ih₁ ih₂ ↦ by
      rw [TensorProduct.tmul_add, map_add, ih₁, ih₂, smul_add, map_add,
        TensorProduct.tmul_add, smul_add]; abel) x
  rw [TensorProduct.tmul_smul, map_smul, map_smul, TensorProduct.tmul_smul,
    smul_comm ⟪ζ, u⟫_ℂ c, smul_comm (q : ℂ) c, ← smul_add]; congr 1
  have hv : u ⊗ₜ[ℂ] qTensorTuple w = qTensorTuple (Fin.cons u w) := by
    rw [qTensorTuple_succ]; congr 1
  rw [hv, qTensorAnnih_qTensorTuple, qTensorAnnih_qTensorTuple, Fin.sum_univ_succ,
    Fin.val_zero, pow_zero, one_smul, Fin.cons_zero]
  have h0 : qTensorTuple (Fin.cons u w ∘ Fin.succAbove 0) = qTensorTuple w := rfl
  rw [h0]; congr 1; rw [TensorProduct.tmul_sum, Finset.smul_sum]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  rw [TensorProduct.tmul_smul, TensorProduct.tmul_smul, smul_smul, smul_smul, smul_smul,
    Fin.val_succ, pow_succ', Fin.cons_succ, mul_assoc]; congr 1
  rw [qTensorTuple_succ, Function.comp_apply, Fin.succAbove_of_castSucc_lt _ _ (Fin.succ_pos i),
    Fin.castSucc_zero, Fin.cons_zero]
  congr 2; ext k; simp only [Function.comp_apply]
  rcases lt_or_ge k.castSucc i with hlt | hge
  · have hlt' : k.succ.castSucc < i.succ := by
      simpa [Fin.lt_def] using Nat.succ_lt_succ (Fin.lt_def.mp hlt)
    rw [Fin.succAbove_of_castSucc_lt _ _ hlt, Fin.succAbove_of_castSucc_lt _ _ hlt']; rfl
  · have hge' : i.succ ≤ k.succ.castSucc := by
      simpa [Fin.le_def] using Nat.succ_le_succ (Fin.le_def.mp hge)
    rw [Fin.succAbove_of_le_castSucc _ _ hge, Fin.succAbove_of_le_castSucc _ _ hge']; rfl

lemma inner_qTensorCreate_qSymmOp {E : Type u} [NormedAddCommGroup E] [InnerProductSpace ℂ E]
    (q : ℝ) (ζ : E) (n : ℕ) (x : QTensorPower E n) (y : QTensorPower E (n + 1)) :
    ⟪qTensorCreate ζ n x, qSymmOp q (n + 1) y⟫_ℂ = ⟪x, qSymmOp q n (qTensorAnnih q ζ n y)⟫_ℂ := by
  refine qTensorPower_induction
    (fun u ↦ ⟪qTensorCreate ζ n u, qSymmOp q (n + 1) y⟫_ℂ =
      ⟪u, qSymmOp q n (qTensorAnnih q ζ n y)⟫_ℂ)
    (by simp) (fun c₁ u ↦ ?_) (fun _ _ hx₁ hx₂ ↦ by rw [map_add, inner_add_left, inner_add_left,
      hx₁, hx₂]) x
  refine qTensorPower_induction
    (fun v ↦ ⟪qTensorCreate ζ n (c₁ • qTensorTuple u), qSymmOp q (n + 1) v⟫_ℂ =
      ⟪c₁ • qTensorTuple u, qSymmOp q n (qTensorAnnih q ζ n v)⟫_ℂ)
    (by simp) (fun c₂ v ↦ ?_) (fun _ _ hy₁ hy₂ ↦ by rw [map_add, inner_add_right, map_add, map_add,
      inner_add_right, hy₁, hy₂]) y
  have hcr : qTensorCreate ζ n (qTensorTuple u) = qTensorTuple (Fin.cons ζ u) := rfl
  rw [map_smul, map_smul, map_smul, map_smul, hcr,
    inner_smul_left (𝕜 := ℂ) (E := QTensorPower E (n + 1)),
    inner_smul_left (𝕜 := ℂ) (E := QTensorPower E n),
    inner_smul_right (𝕜 := ℂ) (E := QTensorPower E (n + 1)),
    inner_smul_right (𝕜 := ℂ) (E := QTensorPower E n)]
  congr 1; congr 1
  rw [inner_qTensorTuple_qSymmOp, qTensorAnnih_qTensorTuple, map_sum, inner_sum,
    ← Equiv.sum_comp (finInsertPermEquiv n), Fintype.sum_prod_type]
  refine Finset.sum_congr rfl fun j _ ↦ ?_
  rw [map_smul, map_smul, inner_smul_right, inner_smul_right, inner_qTensorTuple_qSymmOp,
    Finset.mul_sum, Finset.mul_sum]
  refine Finset.sum_congr rfl fun τ _ ↦ ?_
  rw [finInsertPermEquiv_apply, invCount_finInsertPerm, pow_add, Fin.prod_univ_succ,
    Fin.cons_zero, finInsertPerm_zero]
  simp only [Fin.cons_succ, finInsertPerm_succ, Function.comp_apply]; ring

private lemma inner_toLp_ofReal {H : Type u} [NormedAddCommGroup H] [InnerProductSpace ℝ H]
    (f g : H) :
    ⟪WithLp.toLp 2 (TauCeti.Complexification.ofReal f),
      WithLp.toLp 2 (TauCeti.Complexification.ofReal g)⟫_ℂ = (⟪f, g⟫_ℝ : ℂ) := by
  apply Complex.ext <;>
    simp

private lemma toLp_ofReal_add {H : Type u} [AddCommGroup H] (f g : H) :
    WithLp.toLp 2 (TauCeti.Complexification.ofReal (f + g)) =
      WithLp.toLp 2 (TauCeti.Complexification.ofReal f) +
        WithLp.toLp 2 (TauCeti.Complexification.ofReal g) := by
  apply WithLp.ofLp_injective 2
  ext <;> simp

private lemma toLp_ofReal_smul {H : Type u} [NormedAddCommGroup H] [InnerProductSpace ℝ H]
    (r : ℝ) (f : H) :
    WithLp.toLp 2 (TauCeti.Complexification.ofReal (r • f)) =
      (r : ℂ) • WithLp.toLp 2 (TauCeti.Complexification.ofReal f) := by
  apply WithLp.ofLp_injective 2
  ext <;> simp

/-- Algebraic left creation operator $a_f^*$ on `QFockPre q H`. -/
@[expose] def qCreatePre (q : ℝ) {H : Type u} [NormedAddCommGroup H] [InnerProductSpace ℝ H]
    (f : H) : QFockPre q H →ₗ[ℂ] QFockPre q H :=
  DirectSum.toModule ℂ ℕ (QFockPre q H) fun n ↦
    QFockPre.single q (n + 1) ∘ₗ
      qTensorCreate (WithLp.toLp 2 (TauCeti.Complexification.ofReal f)) n

@[simp] lemma qCreatePre_single (q : ℝ) {H : Type u} [NormedAddCommGroup H] [InnerProductSpace ℝ H]
    (f : H) (n : ℕ) (v : QTensorPower (WithLp 2 (TauCeti.Complexification H)) n) :
    qCreatePre q f (QFockPre.single q n v) =
      QFockPre.single q (n + 1) (WithLp.toLp 2 (TauCeti.Complexification.ofReal f) ⊗ₜ[ℂ] v) :=
  DirectSum.toModule_lof ℂ n v

/-- Degreewise family defining algebraic left annihilation on `QFockPre q H`. -/
def qAnnihPreFamily (q : ℝ) {H : Type u} [NormedAddCommGroup H] [InnerProductSpace ℝ H] (f : H) :
    ∀ n : ℕ, QTensorPower (WithLp 2 (TauCeti.Complexification H)) n →ₗ[ℂ] QFockPre q H
  | 0 => 0
  | n + 1 =>
    QFockPre.single q n ∘ₗ
      qTensorAnnih (qClamp q) (WithLp.toLp 2 (TauCeti.Complexification.ofReal f)) n

/-- Algebraic left annihilation operator $a_f$ on `QFockPre q H` (using `qClamp q`). -/
@[expose] def qAnnihPre (q : ℝ) {H : Type u} [NormedAddCommGroup H] [InnerProductSpace ℝ H]
    (f : H) : QFockPre q H →ₗ[ℂ] QFockPre q H :=
  DirectSum.toModule ℂ ℕ (QFockPre q H) (qAnnihPreFamily q f)

lemma qAnnihPre_single_zero (q : ℝ) {H : Type u} [NormedAddCommGroup H]
    [InnerProductSpace ℝ H] (f : H)
    (c : QTensorPower (WithLp 2 (TauCeti.Complexification H)) 0) :
    qAnnihPre q f (QFockPre.single q 0 c) = 0 := by
  exact DirectSum.toModule_lof ℂ 0 c

lemma qAnnihPre_single_succ (q : ℝ) {H : Type u} [NormedAddCommGroup H]
    [InnerProductSpace ℝ H] (f : H) (n : ℕ)
    (v : QTensorPower (WithLp 2 (TauCeti.Complexification H)) (n + 1)) :
    qAnnihPre q f (QFockPre.single q (n + 1) v) =
      QFockPre.single q n
        (qTensorAnnih (qClamp q) (WithLp.toLp 2 (TauCeti.Complexification.ofReal f)) n v) := by
  exact DirectSum.toModule_lof ℂ (n + 1) v

lemma inner_qCreatePre_eq_inner_qAnnihPre (q : ℝ) {H : Type u} [NormedAddCommGroup H]
    [InnerProductSpace ℝ H] (f : H) (x y : QFockPre q H) :
    ⟪qCreatePre q f x, y⟫_ℂ = ⟪x, qAnnihPre q f y⟫_ℂ := by
  refine QFockPre.induction_on (fun z ↦ ⟪qCreatePre q f z, y⟫_ℂ = ⟪z, qAnnihPre q f y⟫_ℂ)
    (by simp) (fun m u ↦ ?_)
    (fun _ _ hx₁ hx₂ ↦ by rw [map_add, inner_add_left, inner_add_left, hx₁, hx₂]) x
  refine QFockPre.induction_on
    (fun z ↦ ⟪qCreatePre q f (QFockPre.single q m u), z⟫_ℂ =
      ⟪QFockPre.single q m u, qAnnihPre q f z⟫_ℂ)
    (by simp) (fun n v ↦ ?_)
    (fun _ _ hy₁ hy₂ ↦ by rw [map_add, inner_add_right, inner_add_right, hy₁, hy₂]) y
  rw [qCreatePre_single]
  cases n with
  | zero =>
    rw [qAnnihPre_single_zero, inner_zero_right, QFockPre.inner_single_single,
      dite_eq_right (Nat.succ_ne_zero m)]
  | succ k =>
    rw [qAnnihPre_single_succ, QFockPre.inner_single_single, QFockPre.inner_single_single]
    by_cases hmk : m = k
    · subst hmk; rw [dite_eq_left rfl, dite_eq_left rfl]
      exact inner_qTensorCreate_qSymmOp (qClamp q)
        (WithLp.toLp 2 (TauCeti.Complexification.ofReal f)) m u v
    · rw [dite_eq_right (fun h ↦ hmk (Nat.succ.inj h)), dite_eq_right hmk]

lemma inner_qAnnihPre_eq_inner_qCreatePre (q : ℝ) {H : Type u} [NormedAddCommGroup H]
    [InnerProductSpace ℝ H] (f : H) (x y : QFockPre q H) :
    ⟪qAnnihPre q f x, y⟫_ℂ = ⟪x, qCreatePre q f y⟫_ℂ := by
  rw [← inner_conj_symm, ← inner_qCreatePre_eq_inner_qAnnihPre, inner_conj_symm]

lemma qAnnihPre_qCreatePre_sub (q : ℝ) {H : Type u} [NormedAddCommGroup H] [InnerProductSpace ℝ H]
    (f g : H) (x : QFockPre q H) :
    qAnnihPre q f (qCreatePre q g x) - (qClamp q : ℂ) • qCreatePre q g (qAnnihPre q f x) =
      (⟪f, g⟫_ℝ : ℂ) • x := by
  refine QFockPre.induction_on
    (fun z ↦ qAnnihPre q f (qCreatePre q g z) - (qClamp q : ℂ) • qCreatePre q g (qAnnihPre q f z) =
      (⟪f, g⟫_ℝ : ℂ) • z)
    (by simp) (fun n v ↦ ?_)
    (fun _ _ ih₁ ih₂ ↦ by
      rw [map_add, map_add, map_add, map_add, smul_add, smul_add, ← ih₁, ← ih₂]; abel) x
  cases n with
  | zero =>
    rw [qCreatePre_single, qAnnihPre_single_succ, qAnnihPre_single_zero, map_zero, smul_zero,
      sub_zero, qTensorAnnih_zero_tmul, inner_toLp_ofReal, map_smul]
  | succ m =>
    rw [qCreatePre_single, qAnnihPre_single_succ, qAnnihPre_single_succ, qCreatePre_single,
      qTensorAnnih_succ_tmul, inner_toLp_ofReal, map_add, map_smul, map_smul,
      add_sub_cancel_right]

/-- Operator norm bound constant $C(q) = 1/\sqrt{1 - q}$ for $0 \le q < 1$ and $1$ otherwise. -/
def qOpNormConst (q : ℝ) : ℝ := if 0 ≤ q ∧ q < 1 then 1 / Real.sqrt (1 - q) else 1

lemma qOpNormConst_nonneg (q : ℝ) : 0 ≤ qOpNormConst q := by
  rw [qOpNormConst]; split_ifs <;> positivity

private lemma norm_le_of_inner_le_seminorm {E : Type*} [SeminormedAddCommGroup E]
    [InnerProductSpace ℂ E] {x : E} {B : ℝ} (hB : 0 ≤ B)
    (h : ∀ y : E, ‖⟪y, x⟫_ℂ‖ ≤ B * ‖y‖) : ‖x‖ ≤ B := by
  by_cases hx : ‖x‖ = 0
  · linarith
  · have hxpos : 0 < ‖x‖ := lt_of_le_of_ne (norm_nonneg x) (Ne.symm hx)
    have hself := h x
    rw [inner_self_eq_norm_sq_to_K, norm_pow, RCLike.norm_ofReal, abs_norm, sq] at hself
    exact le_of_mul_le_mul_right (by linarith) hxpos

private lemma qCreatePre_vec_zero {q : ℝ} {H : Type u} [NormedAddCommGroup H]
    [InnerProductSpace ℝ H] (f : H) (x : QFockPre q H) : (qCreatePre q f x).vec 0 = 0 :=
  QFockPre.induction_on (fun z ↦ (qCreatePre q f z).vec 0 = 0)
    (by rw [map_zero, QFockPre.zero_vec, DirectSum.zero_apply]) (fun n _ ↦ by
      rw [qCreatePre_single, QFockPre.single_vec, DirectSum.lof_eq_of,
        DirectSum.of_eq_of_ne (n + 1) 0 _ (Nat.zero_ne_add_one n)])
    (fun _ _ ih₁ ih₂ ↦ by rw [map_add, QFockPre.add_vec, DirectSum.add_apply, ih₁, ih₂, add_zero]) x

private lemma qCreatePre_vec_succ_eq {q : ℝ} {H : Type u} [NormedAddCommGroup H]
    [InnerProductSpace ℝ H] (f : H) (z : QFockPre q H) (n : ℕ) :
    (qCreatePre q f z).vec (n + 1) =
      WithLp.toLp 2 (TauCeti.Complexification.ofReal f) ⊗ₜ[ℂ] z.vec n :=
  QFockPre.induction_on
    (fun y ↦ (qCreatePre q f y).vec (n + 1) =
      WithLp.toLp 2 (TauCeti.Complexification.ofReal f) ⊗ₜ[ℂ] y.vec n)
    (by rw [map_zero, QFockPre.zero_vec, DirectSum.zero_apply, DirectSum.zero_apply,
      TensorProduct.tmul_zero])
    (fun k w ↦ by
      rw [qCreatePre_single, QFockPre.single_vec, QFockPre.single_vec,
        DirectSum.lof_eq_of, DirectSum.lof_eq_of]
      by_cases hk : k = n
      · subst hk; rw [DirectSum.of_eq_same, DirectSum.of_eq_same]
      · have hks : n + 1 ≠ k + 1 := fun h ↦ hk (Nat.succ.inj h.symm)
        rw [DirectSum.of_eq_of_ne _ _ _ hks, DirectSum.of_eq_of_ne _ _ _ (Ne.symm hk),
          TensorProduct.tmul_zero])
    (fun _ _ hz₁ hz₂ ↦ by
      rw [map_add, QFockPre.add_vec, DirectSum.add_apply, hz₁, hz₂, QFockPre.add_vec,
        DirectSum.add_apply, TensorProduct.tmul_add]) z

private lemma qCreatePre_vec_succ {q : ℝ} {H : Type u} [NormedAddCommGroup H]
    [InnerProductSpace ℝ H] (f : H) (x : QFockPre q H) (n : ℕ) :
    (qCreatePre q f x).vec (n + 1) =
      (qCreatePre q f (QFockPre.single q n (x.vec n))).vec (n + 1) := by
  rw [qCreatePre_vec_succ_eq, qCreatePre_vec_succ_eq, QFockPre.single_vec, DirectSum.lof_eq_of,
    DirectSum.of_eq_same]

private lemma norm_qCreatePre_single_le {q : ℝ} (hq1 : -1 ≤ q) (hq2 : q < 1)
    {H : Type u} [NormedAddCommGroup H] [InnerProductSpace ℝ H] (f : H) :
    ∀ (n : ℕ) (u : QTensorPower (WithLp 2 (TauCeti.Complexification H)) n),
      ‖qCreatePre q f (QFockPre.single q n u)‖ ≤
        qOpNormConst q * ‖f‖ * ‖QFockPre.single q n u‖ := by
  have hclamp : qClamp q = q := qClamp_eq_of_mem hq1 hq2.le
  have hstep : ∀ w : QFockPre q H,
      ‖qCreatePre q f w‖ ^ 2 = ‖f‖ ^ 2 * ‖w‖ ^ 2 + q * ‖qAnnihPre q f w‖ ^ 2 := fun w ↦ by
    have hcomm := congrArg (fun z ↦ (⟪w, z⟫_ℂ).re) (qAnnihPre_qCreatePre_sub q f f w)
    have ha1 := (inner_qCreatePre_eq_inner_qAnnihPre q f w (qCreatePre q f w)).symm
    have ha2 := (inner_qAnnihPre_eq_inner_qCreatePre q f w (qAnnihPre q f w)).symm
    rw [inner_sub_right, inner_smul_right, inner_smul_right, ha1, ha2,
      real_inner_self_eq_norm_sq, hclamp, Complex.sub_re, Complex.re_ofReal_mul,
      Complex.re_ofReal_mul] at hcomm
    rw [norm_sq_eq_re_inner (𝕜 := ℂ), norm_sq_eq_re_inner (𝕜 := ℂ) w,
      norm_sq_eq_re_inner (𝕜 := ℂ) (qAnnihPre q f w)]
    change (⟪qCreatePre q f w, qCreatePre q f w⟫_ℂ).re =
      ‖f‖ ^ 2 * (⟪w, w⟫_ℂ).re + q * (⟪qAnnihPre q f w, qAnnihPre q f w⟫_ℂ).re
    linarith
  intro n
  induction n with
  | zero =>
    intro u
    have hs := hstep (QFockPre.single q 0 u)
    rw [qAnnihPre_single_zero, norm_zero] at hs
    have h1 : 1 ≤ qOpNormConst q := by
      rw [qOpNormConst]; split_ifs
      · rw [le_div_iff₀ (Real.sqrt_pos.mpr (by linarith)), one_mul]
        exact Real.sqrt_le_one.mpr (by linarith)
      · exact le_rfl
    have hsq : ‖qCreatePre q f (QFockPre.single q 0 u)‖ ^ 2 ≤
        (qOpNormConst q * ‖f‖ * ‖QFockPre.single q 0 u‖) ^ 2 := by
      have h1sq : 1 ≤ qOpNormConst q ^ 2 := by nlinarith
      have hsf : ‖qCreatePre q f (QFockPre.single q 0 u)‖ ^ 2 =
          ‖f‖ ^ 2 * ‖QFockPre.single q 0 u‖ ^ 2 := by linarith
      rw [hsf, mul_pow, mul_pow]
      nlinarith [sq_nonneg ‖f‖, sq_nonneg ‖QFockPre.single q 0 u‖]
    exact (sq_le_sq₀ (norm_nonneg _)
      (mul_nonneg (mul_nonneg (qOpNormConst_nonneg q) (norm_nonneg _)) (norm_nonneg _))).mp hsq
  | succ m ih =>
    intro u
    have hnonneg := mul_nonneg (mul_nonneg (qOpNormConst_nonneg q) (norm_nonneg f))
      (norm_nonneg (QFockPre.single q (m + 1) u))
    have han : ‖qAnnihPre q f (QFockPre.single q (m + 1) u)‖ ≤
        qOpNormConst q * ‖f‖ * ‖QFockPre.single q (m + 1) u‖ := by
      refine norm_le_of_inner_le_seminorm hnonneg fun y ↦ ?_
      rw [← inner_qCreatePre_eq_inner_qAnnihPre]
      have hy_orth : ⟪qCreatePre q f y, QFockPre.single q (m + 1) u⟫_ℂ =
          ⟪qCreatePre q f (QFockPre.single q m (y.vec m)), QFockPre.single q (m + 1) u⟫_ℂ := by
        rw [qCreatePre_single, QFockPre.inner_single_same, QFockPre.inner_single_right,
          qCreatePre_vec_succ_eq]
      have hnorm_ym : ‖QFockPre.single q m (y.vec m)‖ ≤ ‖y‖ := by
        classical
        have hsum := QFockPre.norm_sq_eq_sum y (s := insert m y.vec.support)
          (fun _ hk ↦ Finset.mem_insert_of_mem (DFinsupp.mem_support_iff.mpr hk))
        have hle : ‖QFockPre.single q m (y.vec m)‖ ^ 2 ≤ ‖y‖ ^ 2 := by
          rw [hsum]; exact Finset.single_le_sum (f := fun n ↦ ‖QFockPre.single q n (y.vec n)‖ ^ 2)
            (fun _ _ ↦ sq_nonneg _) (Finset.mem_insert_self m _)
        exact (sq_le_sq₀ (norm_nonneg _) (norm_nonneg _)).mp hle
      rw [hy_orth]
      calc
        ‖⟪qCreatePre q f (QFockPre.single q m (y.vec m)), QFockPre.single q (m + 1) u⟫_ℂ‖
          ≤ ‖qCreatePre q f (QFockPre.single q m (y.vec m))‖ *
              ‖QFockPre.single q (m + 1) u‖ := norm_inner_le_norm _ _
        _ ≤ (qOpNormConst q * ‖f‖ * ‖QFockPre.single q m (y.vec m)‖) *
              ‖QFockPre.single q (m + 1) u‖ :=
            mul_le_mul_of_nonneg_right (ih (y.vec m)) (norm_nonneg _)
        _ ≤ (qOpNormConst q * ‖f‖ * ‖y‖) * ‖QFockPre.single q (m + 1) u‖ :=
            mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hnorm_ym
              (mul_nonneg (qOpNormConst_nonneg q) (norm_nonneg _))) (norm_nonneg _)
        _ = qOpNormConst q * ‖f‖ * ‖QFockPre.single q (m + 1) u‖ * ‖y‖ := by ring
    have hs := hstep (QFockPre.single q (m + 1) u)
    by_cases hq0 : 0 ≤ q
    · have hconst : qOpNormConst q ^ 2 = 1 / (1 - q) := by
        rw [qOpNormConst, ite_eq_left ⟨hq0, hq2⟩, div_pow, one_pow, Real.sq_sqrt (by linarith)]
      have han_sq : ‖qAnnihPre q f (QFockPre.single q (m + 1) u)‖ ^ 2 ≤
          (1 / (1 - q)) * ‖f‖ ^ 2 * ‖QFockPre.single q (m + 1) u‖ ^ 2 := by
        have h1 := pow_le_pow_left₀ (norm_nonneg _) han 2
        rwa [mul_pow, mul_pow, hconst] at h1
      have hcr_sq : ‖qCreatePre q f (QFockPre.single q (m + 1) u)‖ ^ 2 ≤
          (qOpNormConst q * ‖f‖ * ‖QFockPre.single q (m + 1) u‖) ^ 2 := by
        rw [hs, mul_pow, mul_pow, hconst]
        have h1q : 1 + q * (1 / (1 - q)) = 1 / (1 - q) := by
          have : 1 - q ≠ 0 := by linarith
          field_simp; ring
        calc
          ‖f‖ ^ 2 * ‖QFockPre.single q (m + 1) u‖ ^ 2 +
              q * ‖qAnnihPre q f (QFockPre.single q (m + 1) u)‖ ^ 2
            ≤ ‖f‖ ^ 2 * ‖QFockPre.single q (m + 1) u‖ ^ 2 +
                q * (1 / (1 - q) * ‖f‖ ^ 2 * ‖QFockPre.single q (m + 1) u‖ ^ 2) :=
              add_le_add_right (mul_le_mul_of_nonneg_left han_sq hq0) _
          _ = (1 + q * (1 / (1 - q))) * ‖f‖ ^ 2 * ‖QFockPre.single q (m + 1) u‖ ^ 2 := by ring
          _ = 1 / (1 - q) * ‖f‖ ^ 2 * ‖QFockPre.single q (m + 1) u‖ ^ 2 := by rw [h1q]
      exact (sq_le_sq₀ (norm_nonneg _) hnonneg).mp hcr_sq
    · have hconst : qOpNormConst q = 1 := by rw [qOpNormConst, ite_eq_right (fun h ↦ hq0 h.1)]
      have hcr_sq : ‖qCreatePre q f (QFockPre.single q (m + 1) u)‖ ^ 2 ≤
          (qOpNormConst q * ‖f‖ * ‖QFockPre.single q (m + 1) u‖) ^ 2 := by
        rw [hs, hconst, one_mul, mul_pow]
        nlinarith [not_le.mp hq0, sq_nonneg ‖qAnnihPre q f (QFockPre.single q (m + 1) u)‖]
      exact (sq_le_sq₀ (norm_nonneg _) hnonneg).mp hcr_sq

/-- Uniform operator norm bound for `qCreatePre` on `QFockPre q H` for $-1 \le q < 1$. -/
theorem norm_qCreatePre_le {q : ℝ} (hq1 : -1 ≤ q) (hq2 : q < 1)
    {H : Type u} [NormedAddCommGroup H] [InnerProductSpace ℝ H] (f : H) (x : QFockPre q H) :
    ‖qCreatePre q f x‖ ≤ qOpNormConst q * ‖f‖ * ‖x‖ := by
  classical
  let N := x.vec.support.sup id + 2
  have hx_supp : ∀ k, x.vec k ≠ 0 → k ∈ Finset.range (N + 1) := fun k hk ↦ by
    have hle : k ≤ x.vec.support.sup id := Finset.le_sup (f := id) (DFinsupp.mem_support_iff.mpr hk)
    exact Finset.mem_range.mpr (by omega)
  have hcr_supp : ∀ k, (qCreatePre q f x).vec k ≠ 0 → k ∈ Finset.range (N + 2) := fun k hk ↦ by
    cases k with
    | zero => exact (hk (qCreatePre_vec_zero f x)).elim
    | succ m =>
      rw [qCreatePre_vec_succ f x m] at hk
      have hm := Finset.mem_range.mp (hx_supp m fun h0 ↦ hk (by simp [h0]))
      exact Finset.mem_range.mpr (by omega)
  have hsq : ‖qCreatePre q f x‖ ^ 2 ≤ (qOpNormConst q * ‖f‖ * ‖x‖) ^ 2 := by
    rw [QFockPre.norm_sq_eq_sum (qCreatePre q f x) hcr_supp, mul_pow,
      QFockPre.norm_sq_eq_sum x hx_supp, Finset.sum_range_succ', qCreatePre_vec_zero,
      map_zero, norm_zero]
    have h0z : (0 : ℝ) ^ 2 = 0 := by norm_num
    rw [h0z, add_zero, Finset.mul_sum]
    refine Finset.sum_le_sum fun k _ ↦ ?_
    rw [qCreatePre_vec_succ f x k]
    have hsingle_eq : QFockPre.single q (k + 1)
          ((qCreatePre q f (QFockPre.single q k (x.vec k))).vec (k + 1)) =
        qCreatePre q f (QFockPre.single q k (x.vec k)) := by
      rw [qCreatePre_single, QFockPre.single_vec, DirectSum.lof_eq_of, DirectSum.of_eq_same]
    rw [hsingle_eq, ← mul_pow]
    exact pow_le_pow_left₀ (norm_nonneg _) (norm_qCreatePre_single_le hq1 hq2 f k (x.vec k)) 2
  exact (sq_le_sq₀ (norm_nonneg _)
    (mul_nonneg (mul_nonneg (qOpNormConst_nonneg q) (norm_nonneg _)) (norm_nonneg _))).mp hsq

/-- Uniform operator norm bound for `qAnnihPre` on `QFockPre q H`, deduced by duality from
`norm_qCreatePre_le`. -/
theorem norm_qAnnihPre_le {q : ℝ} (hq1 : -1 ≤ q) (hq2 : q < 1)
    {H : Type u} [NormedAddCommGroup H] [InnerProductSpace ℝ H] (f : H) (x : QFockPre q H) :
    ‖qAnnihPre q f x‖ ≤ qOpNormConst q * ‖f‖ * ‖x‖ := by
  refine norm_le_of_inner_le_seminorm
    (mul_nonneg (mul_nonneg (qOpNormConst_nonneg q) (norm_nonneg _)) (norm_nonneg _)) fun y ↦ ?_
  rw [← inner_qCreatePre_eq_inner_qAnnihPre]
  calc
    ‖⟪qCreatePre q f y, x⟫_ℂ‖ ≤ ‖qCreatePre q f y‖ * ‖x‖ := norm_inner_le_norm _ _
    _ ≤ (qOpNormConst q * ‖f‖ * ‖y‖) * ‖x‖ :=
        mul_le_mul_of_nonneg_right (norm_qCreatePre_le hq1 hq2 f y) (norm_nonneg _)
    _ = qOpNormConst q * ‖f‖ * ‖x‖ * ‖y‖ := by ring

/-- Continuous linear creation operator on `QFockPre q H` for $-1 \le q < 1$. -/
def qCreatePreCLM {q : ℝ} (hq1 : -1 ≤ q) (hq2 : q < 1)
    {H : Type u} [NormedAddCommGroup H] [InnerProductSpace ℝ H] (f : H) :
    QFockPre q H →L[ℂ] QFockPre q H :=
  (qCreatePre q f).mkContinuous (qOpNormConst q * ‖f‖) (norm_qCreatePre_le hq1 hq2 f)

/-- Continuous linear annihilation operator on `QFockPre q H` for $-1 \le q < 1$. -/
def qAnnihPreCLM {q : ℝ} (hq1 : -1 ≤ q) (hq2 : q < 1)
    {H : Type u} [NormedAddCommGroup H] [InnerProductSpace ℝ H] (f : H) :
    QFockPre q H →L[ℂ] QFockPre q H :=
  (qAnnihPre q f).mkContinuous (qOpNormConst q * ‖f‖) (norm_qAnnihPre_le hq1 hq2 f)

/-- **Bounded creation operator** $a_f^* : \Gamma_q(\mathcal{H}) \to \Gamma_q(\mathcal{H})$ for
$-1 \le q < 1$ (totalized to `0` outside $[-1, 1)$). -/
@[expose] def qCreate (q : ℝ) {H : Type u} [NormedAddCommGroup H] [InnerProductSpace ℝ H]
    (f : H) : QFockSpace q H →L[ℂ] QFockSpace q H := by
  classical
  exact if hq : -1 ≤ q ∧ q < 1 then (qCreatePreCLM hq.1 hq.2 f).completion else 0

/-- **Bounded annihilation operator** $a_f : \Gamma_q(\mathcal{H}) \to \Gamma_q(\mathcal{H})$ for
$-1 \le q < 1$ (totalized to `0` outside $[-1, 1)$). -/
@[expose] def qAnnih (q : ℝ) {H : Type u} [NormedAddCommGroup H] [InnerProductSpace ℝ H]
    (f : H) : QFockSpace q H →L[ℂ] QFockSpace q H := by
  classical
  exact if hq : -1 ≤ q ∧ q < 1 then (qAnnihPreCLM hq.1 hq.2 f).completion else 0

/-- **Bounded self-adjoint $q$-Gaussian field operator**
$X_f = a_f + a_f^* : \Gamma_q(\mathcal{H}) \to \Gamma_q(\mathcal{H})$. -/
@[expose] def qField (q : ℝ) {H : Type u} [NormedAddCommGroup H] [InnerProductSpace ℝ H]
    (f : H) : QFockSpace q H →L[ℂ] QFockSpace q H := qAnnih q f + qCreate q f

lemma qField_def (q : ℝ) {H : Type u} [NormedAddCommGroup H] [InnerProductSpace ℝ H] (f : H) :
    qField q f = qAnnih q f + qCreate q f := rfl

lemma qCreate_toQFockSpace {q : ℝ} (hq1 : -1 ≤ q) (hq2 : q < 1)
    {H : Type u} [NormedAddCommGroup H] [InnerProductSpace ℝ H] (f : H) (x : QFockPre q H) :
    qCreate q f (toQFockSpace q H x) = toQFockSpace q H (qCreatePre q f x) := by
  classical
  rw [qCreate, dite_eq_left ⟨hq1, hq2⟩]
  exact ContinuousLinearMap.completion_apply_coe (qCreatePreCLM hq1 hq2 f) x

lemma qAnnih_toQFockSpace {q : ℝ} (hq1 : -1 ≤ q) (hq2 : q < 1)
    {H : Type u} [NormedAddCommGroup H] [InnerProductSpace ℝ H] (f : H) (x : QFockPre q H) :
    qAnnih q f (toQFockSpace q H x) = toQFockSpace q H (qAnnihPre q f x) := by
  classical
  rw [qAnnih, dite_eq_left ⟨hq1, hq2⟩]
  exact ContinuousLinearMap.completion_apply_coe (qAnnihPreCLM hq1 hq2 f) x

lemma qFockSpace_clm_ext {q : ℝ} {H : Type u} [NormedAddCommGroup H]
    [InnerProductSpace ℝ H] {A B : QFockSpace q H →L[ℂ] QFockSpace q H}
    (h : ∀ x : QFockPre q H, A (toQFockSpace q H x) = B (toQFockSpace q H x)) : A = B := by
  ext z; exact UniformSpace.Completion.induction_on z (isClosed_eq A.continuous B.continuous) h

/-- Action of `qCreate` on elementary tensors:
$a_f^* (f_1 \otimes \cdots \otimes f_n) = f \otimes f_1 \otimes \cdots \otimes f_n$. -/
@[simp] theorem qCreate_qPureTensor {q : ℝ} (hq1 : -1 ≤ q) (hq2 : q < 1)
    {H : Type u} [NormedAddCommGroup H] [InnerProductSpace ℝ H] (f : H) (fs : List H) :
    qCreate q f (qPureTensor q fs) = qPureTensor q (f :: fs) := by
  rw [qPureTensor_def, qCreate_toQFockSpace hq1 hq2, qPureTensorPre_def, qCreatePre_single]; rfl

/-- Action of `qCreate` on the vacuum: $a_f^* \Phi = f$. -/
theorem qCreate_qVacuum {q : ℝ} (hq1 : -1 ≤ q) (hq2 : q < 1)
    {H : Type u} [NormedAddCommGroup H] [InnerProductSpace ℝ H] (f : H) :
    qCreate q f (qVacuum q H) = qPureTensor q [f] := qCreate_qPureTensor hq1 hq2 f []

/-- Action of `qAnnih` on the vacuum: $a_f \Phi = 0$. -/
@[simp] theorem qAnnih_qVacuum {q : ℝ} (hq1 : -1 ≤ q) (hq2 : q < 1)
    {H : Type u} [NormedAddCommGroup H] [InnerProductSpace ℝ H] (f : H) :
    qAnnih q f (qVacuum q H) = 0 := by
  rw [qVacuum_def, qAnnih_toQFockSpace hq1 hq2]
  change toQFockSpace q H (qAnnihPre q f (QFockPre.single q 0 (qListTensor []))) = 0
  rw [qAnnihPre_single_zero, map_zero]

private lemma single_qTensorTuple_cast (q : ℝ) {H : Type u} [NormedAddCommGroup H]
    [InnerProductSpace ℝ H] {m k : ℕ} (h : m = k) (w : ℕ → H) :
    QFockPre.single q m
        (qTensorTuple (fun i : Fin m ↦ WithLp.toLp 2 (TauCeti.Complexification.ofReal (w i)))) =
      QFockPre.single q k
        (qTensorTuple (fun i : Fin k ↦ WithLp.toLp 2 (TauCeti.Complexification.ofReal (w i)))) := by
  subst h; rfl

private lemma qListTensor_eraseIdx_cons (q : ℝ) {H : Type u} [NormedAddCommGroup H]
    [InnerProductSpace ℝ H] (f₀ : H) (tail : List H) (j : Fin (f₀ :: tail).length) :
    QFockPre.single q ((f₀ :: tail).eraseIdx j).length (qListTensor ((f₀ :: tail).eraseIdx j)) =
      QFockPre.single q tail.length
        (qTensorTuple ((fun i : Fin (f₀ :: tail).length ↦
          WithLp.toLp 2 (TauCeti.Complexification.ofReal (f₀ :: tail)[i])) ∘ j.succAbove)) := by
  have hlen : ((f₀ :: tail).eraseIdx j).length = tail.length := List.length_eraseIdx_of_lt j.isLt
  rw [qListTensor_eq_qTensorTuple]
  let w : ℕ → H := fun idx ↦
    if h : idx < tail.length then (f₀ :: tail)[j.succAbove ⟨idx, h⟩] else f₀
  have h1 : (fun i : Fin ((f₀ :: tail).eraseIdx j).length ↦
        WithLp.toLp 2 (TauCeti.Complexification.ofReal ((f₀ :: tail).eraseIdx j)[i])) =
      (fun i : Fin ((f₀ :: tail).eraseIdx j).length ↦
        WithLp.toLp 2 (TauCeti.Complexification.ofReal (w i))) := by
    ext i : 1
    have hi : (i : ℕ) < tail.length := by omega
    simp only [w, dite_eq_left hi]; congr 2
    rcases lt_or_ge (i : ℕ) (j : ℕ) with hlt | hge
    · have hlt' : (⟨i, hi⟩ : Fin tail.length).castSucc < j := Fin.lt_def.mpr hlt
      simpa [Fin.succAbove_of_castSucc_lt _ _ hlt'] using List.getElem_eraseIdx_of_lt i.isLt hlt
    · have hge' : j ≤ (⟨i, hi⟩ : Fin tail.length).castSucc := Fin.le_def.mpr hge
      simpa [Fin.succAbove_of_le_castSucc _ _ hge'] using List.getElem_eraseIdx_of_ge i.isLt hge
  have h2 : (fun i : Fin tail.length ↦ WithLp.toLp 2 (TauCeti.Complexification.ofReal (w i))) =
      ((fun i : Fin (f₀ :: tail).length ↦
        WithLp.toLp 2 (TauCeti.Complexification.ofReal (f₀ :: tail)[i])) ∘ j.succAbove) := by
    ext i : 1; simp only [w, dite_eq_left i.isLt, Function.comp_apply]
  rw [h1, ← h2]; exact single_qTensorTuple_cast q hlen w

/-- **Action of `qAnnih` on elementary tensors**. -/
theorem qAnnih_qPureTensor {q : ℝ} (hq1 : -1 ≤ q) (hq2 : q < 1)
    {H : Type u} [NormedAddCommGroup H] [InnerProductSpace ℝ H] (f : H) (fs : List H) :
    qAnnih q f (qPureTensor q fs) =
      ∑ j : Fin fs.length, ((q : ℂ) ^ (j : ℕ) * (⟪f, fs[j]⟫_ℝ : ℂ)) •
        qPureTensor q (fs.eraseIdx j) := by
  cases fs with
  | nil => simp [hq1, hq2]
  | cons f₀ tail =>
    have hclamp : qClamp q = q := qClamp_eq_of_mem hq1 hq2.le
    rw [qPureTensor_def, qAnnih_toQFockSpace hq1 hq2, qPureTensorPre_def]
    simp only [List.length_cons]
    rw [qAnnihPre_single_succ, hclamp, qListTensor_eq_qTensorTuple, qTensorAnnih_qTensorTuple,
      map_sum, map_sum]
    refine Finset.sum_congr rfl fun j _ ↦ ?_
    rw [map_smul, map_smul, map_smul, map_smul, smul_smul, inner_toLp_ofReal,
      qPureTensor_def, qPureTensorPre_def, qListTensor_eraseIdx_cons q f₀ tail j]

/-- **The $q$-commutation relation** on $\Gamma_q(\mathcal{H})$: for $-1 \le q < 1$,
$a_f a_g^* - q\, a_g^* a_f = \langle f, g \rangle I$. -/
theorem qAnnih_mul_qCreate_sub {q : ℝ} (hq1 : -1 ≤ q) (hq2 : q < 1)
    {H : Type u} [NormedAddCommGroup H] [InnerProductSpace ℝ H] (f g : H) :
    qAnnih q f * qCreate q g - (q : ℂ) • (qCreate q g * qAnnih q f) =
      (⟪f, g⟫_ℝ : ℂ) • (1 : QFockSpace q H →L[ℂ] QFockSpace q H) := by
  refine qFockSpace_clm_ext fun x ↦ ?_
  change qAnnih q f (qCreate q g (toQFockSpace q H x)) -
      (q : ℂ) • qCreate q g (qAnnih q f (toQFockSpace q H x)) =
    (⟪f, g⟫_ℝ : ℂ) • toQFockSpace q H x
  have hsub := qAnnihPre_qCreatePre_sub q f g x
  rw [qClamp_eq_of_mem hq1 hq2.le] at hsub
  rw [qCreate_toQFockSpace hq1 hq2, qAnnih_toQFockSpace hq1 hq2,
    qAnnih_toQFockSpace hq1 hq2, qCreate_toQFockSpace hq1 hq2, ← map_smul, ← map_sub,
    hsub, map_smul]

/-- Formal adjointness $\langle a_f x, y \rangle = \langle x, a_f^* y \rangle$ on
`QFockSpace q H`. -/
theorem inner_qAnnih_left {q : ℝ} (hq1 : -1 ≤ q) (hq2 : q < 1)
    {H : Type u} [NormedAddCommGroup H] [InnerProductSpace ℝ H] (f : H)
    (x y : QFockSpace q H) : ⟪qAnnih q f x, y⟫_ℂ = ⟪x, qCreate q f y⟫_ℂ := by
  refine UniformSpace.Completion.induction_on₂ x y
    (isClosed_eq (by fun_prop) (by fun_prop)) fun a b ↦ ?_
  change ⟪qAnnih q f (toQFockSpace q H a), toQFockSpace q H b⟫_ℂ =
    ⟪toQFockSpace q H a, qCreate q f (toQFockSpace q H b)⟫_ℂ
  rw [qAnnih_toQFockSpace hq1 hq2, qCreate_toQFockSpace hq1 hq2, inner_toQFockSpace,
    inner_toQFockSpace, inner_qAnnihPre_eq_inner_qCreatePre]

/-- Formal adjointness $\langle a_f^* x, y \rangle = \langle x, a_f y \rangle$ on
`QFockSpace q H`. -/
theorem inner_qCreate_left {q : ℝ} (hq1 : -1 ≤ q) (hq2 : q < 1)
    {H : Type u} [NormedAddCommGroup H] [InnerProductSpace ℝ H] (f : H)
    (x y : QFockSpace q H) : ⟪qCreate q f x, y⟫_ℂ = ⟪x, qAnnih q f y⟫_ℂ := by
  rw [← inner_conj_symm, ← inner_qAnnih_left hq1 hq2, inner_conj_symm]

/-- Adjoint identity `star (qCreate q f) = qAnnih q f`. -/
theorem star_qCreate {q : ℝ} (hq1 : -1 ≤ q) (hq2 : q < 1)
    {H : Type u} [NormedAddCommGroup H] [InnerProductSpace ℝ H] (f : H) :
    star (qCreate q f) = qAnnih q f := by
  symm; rw [ContinuousLinearMap.star_eq_adjoint, ContinuousLinearMap.eq_adjoint_iff]
  exact inner_qAnnih_left hq1 hq2 f

/-- Adjoint identity `star (qAnnih q f) = qCreate q f`. -/
theorem star_qAnnih {q : ℝ} (hq1 : -1 ≤ q) (hq2 : q < 1)
    {H : Type u} [NormedAddCommGroup H] [InnerProductSpace ℝ H] (f : H) :
    star (qAnnih q f) = qCreate q f := by rw [← star_qCreate hq1 hq2 f, star_star]

/-- Every $q$-Gaussian field operator `qField q f` is self-adjoint. -/
theorem isSelfAdjoint_qField {q : ℝ} {H : Type u} [NormedAddCommGroup H] [InnerProductSpace ℝ H]
    (f : H) : IsSelfAdjoint (qField q f) := by
  classical
  by_cases hq : -1 ≤ q ∧ q < 1
  · rw [IsSelfAdjoint, qField_def, star_add, star_qAnnih hq.1 hq.2, star_qCreate hq.1 hq.2,
      add_comm]
  · have hc0 : qCreate q f = 0 := by rw [qCreate, dite_eq_right hq]
    have ha0 : qAnnih q f = 0 := by rw [qAnnih, dite_eq_right hq]
    rw [IsSelfAdjoint, qField_def, hc0, ha0, add_zero, star_zero]

theorem inner_qField_left {q : ℝ} {H : Type u} [NormedAddCommGroup H] [InnerProductSpace ℝ H]
    (f : H) (x y : QFockSpace q H) : ⟪qField q f x, y⟫_ℂ = ⟪x, qField q f y⟫_ℂ :=
  (isSelfAdjoint_qField f).isSymmetric x y

/-- Additivity of `qCreate` in the test vector $f \in H$. -/
theorem qCreate_add (q : ℝ) {H : Type u} [NormedAddCommGroup H] [InnerProductSpace ℝ H]
    (f g : H) : qCreate q (f + g) = qCreate q f + qCreate q g := by
  classical
  by_cases hq : -1 ≤ q ∧ q < 1
  · refine qFockSpace_clm_ext fun x ↦ ?_
    change qCreate q (f + g) (toQFockSpace q H x) =
      qCreate q f (toQFockSpace q H x) + qCreate q g (toQFockSpace q H x)
    rw [qCreate_toQFockSpace hq.1 hq.2, qCreate_toQFockSpace hq.1 hq.2,
      qCreate_toQFockSpace hq.1 hq.2, ← map_add]; congr 1
    refine QFockPre.induction_on
      (fun z ↦ qCreatePre q (f + g) z = qCreatePre q f z + qCreatePre q g z)
      (by rw [map_zero, map_zero, map_zero, add_zero]) (fun n v ↦ ?_)
      (fun _ _ ih₁ ih₂ ↦ by rw [map_add, map_add, map_add, ih₁, ih₂]; abel) x
    rw [qCreatePre_single, qCreatePre_single, qCreatePre_single, toLp_ofReal_add,
      TensorProduct.add_tmul, map_add]
  · simp [qCreate, dite_eq_right hq]

/-- Real scalar homogeneity of `qCreate` in $f \in H$. -/
theorem qCreate_smul (q : ℝ) {H : Type u} [NormedAddCommGroup H] [InnerProductSpace ℝ H]
    (r : ℝ) (f : H) : qCreate q (r • f) = (r : ℂ) • qCreate q f := by
  classical
  by_cases hq : -1 ≤ q ∧ q < 1
  · refine qFockSpace_clm_ext fun x ↦ ?_
    change qCreate q (r • f) (toQFockSpace q H x) = (r : ℂ) • qCreate q f (toQFockSpace q H x)
    rw [qCreate_toQFockSpace hq.1 hq.2, qCreate_toQFockSpace hq.1 hq.2, ← map_smul]; congr 1
    refine QFockPre.induction_on
      (fun z ↦ qCreatePre q (r • f) z = (r : ℂ) • qCreatePre q f z)
      (by rw [map_zero, map_zero, smul_zero]) (fun n v ↦ ?_)
      (fun _ _ ih₁ ih₂ ↦ by rw [map_add, map_add, smul_add, ih₁, ih₂]) x
    rw [qCreatePre_single, qCreatePre_single, toLp_ofReal_smul,
      ← TensorProduct.smul_tmul', map_smul]
  · simp [qCreate, dite_eq_right hq]

@[simp] theorem qCreate_zero (q : ℝ) (H : Type u) [NormedAddCommGroup H] [InnerProductSpace ℝ H] :
    qCreate q (0 : H) = 0 := by simpa using qCreate_smul q 0 (0 : H)

/-- Additivity of `qAnnih` in the test vector $f \in H$. -/
theorem qAnnih_add (q : ℝ) {H : Type u} [NormedAddCommGroup H] [InnerProductSpace ℝ H]
    (f g : H) : qAnnih q (f + g) = qAnnih q f + qAnnih q g := by
  classical
  by_cases hq : -1 ≤ q ∧ q < 1
  · rw [← star_qCreate hq.1 hq.2, ← star_qCreate hq.1 hq.2, ← star_qCreate hq.1 hq.2,
      qCreate_add, star_add]
  · simp [qAnnih, dite_eq_right hq]

/-- Real scalar homogeneity of `qAnnih` in $f \in H$. -/
theorem qAnnih_smul (q : ℝ) {H : Type u} [NormedAddCommGroup H] [InnerProductSpace ℝ H]
    (r : ℝ) (f : H) : qAnnih q (r • f) = (r : ℂ) • qAnnih q f := by
  classical
  by_cases hq : -1 ≤ q ∧ q < 1
  · rw [← star_qCreate hq.1 hq.2, ← star_qCreate hq.1 hq.2, qCreate_smul, star_smul]
    simp [Complex.conj_ofReal]
  · simp [qAnnih, dite_eq_right hq]

@[simp] theorem qAnnih_zero (q : ℝ) (H : Type u) [NormedAddCommGroup H] [InnerProductSpace ℝ H] :
    qAnnih q (0 : H) = 0 := by simpa using qAnnih_smul q 0 (0 : H)

/-- Additivity of `qField` in the test vector $f \in H$. -/
theorem qField_add (q : ℝ) {H : Type u} [NormedAddCommGroup H] [InnerProductSpace ℝ H]
    (f g : H) : qField q (f + g) = qField q f + qField q g := by
  rw [qField_def, qField_def, qField_def, qAnnih_add, qCreate_add]; abel

/-- Real scalar homogeneity of `qField` in $f \in H$. -/
theorem qField_smul (q : ℝ) {H : Type u} [NormedAddCommGroup H] [InnerProductSpace ℝ H]
    (r : ℝ) (f : H) : qField q (r • f) = (r : ℂ) • qField q f := by
  rw [qField_def, qField_def, qAnnih_smul, qCreate_smul, smul_add]

@[simp] theorem qField_zero (q : ℝ) (H : Type u) [NormedAddCommGroup H] [InnerProductSpace ℝ H] :
    qField q (0 : H) = 0 := by simpa using qField_smul q 0 (0 : H)

/-- **Vacuum expectation state** $\mathbb{E}(T) = \langle \Phi, T \Phi \rangle_q$ on bounded
operators on $\Gamma_q(\mathcal{H})$. -/
@[expose] def qVacuumExpectation (q : ℝ) (H : Type u) [NormedAddCommGroup H]
    [InnerProductSpace ℝ H] : (QFockSpace q H →L[ℂ] QFockSpace q H) →ₗ[ℂ] ℂ where
  toFun T := ⟪qVacuum q H, T (qVacuum q H)⟫_ℂ
  map_add' _ _ := by simp [inner_add_right]
  map_smul' _ _ := by simp [inner_smul_right]

lemma qVacuumExpectation_apply (q : ℝ) {H : Type u} [NormedAddCommGroup H] [InnerProductSpace ℝ H]
    (T : QFockSpace q H →L[ℂ] QFockSpace q H) :
    qVacuumExpectation q H T = ⟪qVacuum q H, T (qVacuum q H)⟫_ℂ := rfl

@[simp] theorem qVacuumExpectation_one (q : ℝ) (H : Type u) [NormedAddCommGroup H]
    [InnerProductSpace ℝ H] : qVacuumExpectation q H 1 = 1 := by
  simp [qVacuumExpectation_apply]

/-- Covariance identity $\mathbb{E}(X_f X_g) = \langle f, g \rangle$ for $q$-Gaussian field
operators with $-1 \le q < 1$. -/
theorem qVacuumExpectation_qField_mul_qField {q : ℝ} (hq1 : -1 ≤ q) (hq2 : q < 1)
    {H : Type u} [NormedAddCommGroup H] [InnerProductSpace ℝ H] (f g : H) :
    qVacuumExpectation q H (qField q f * qField q g) = (⟪f, g⟫_ℝ : ℂ) := by
  rw [qVacuumExpectation_apply]
  change ⟪qVacuum q H, qField q f (qField q g (qVacuum q H))⟫_ℂ = (⟪f, g⟫_ℝ : ℂ)
  rw [← inner_qField_left]
  have h1 : ∀ h : H, qField q h (qVacuum q H) = qPureTensor q [h] := fun h ↦ by
    change qAnnih q h (qVacuum q H) + qCreate q h (qVacuum q H) = qPureTensor q [h]
    rw [qAnnih_qVacuum hq1 hq2, zero_add, qCreate_qVacuum hq1 hq2]
  rw [h1 f, h1 g, inner_qPureTensor hq1 hq2.le]
  simp only [List.length_singleton, ↓reduceDIte]
  rw [Finset.univ_unique, Unique.default_eq 1, Finset.sum_singleton,
    PaperLib.Equiv.Perm.invCount_one, pow_zero, one_mul, Fin.prod_univ_one]
  rfl
end QFockOperators

end PaperLib.ProbabilityTheory
