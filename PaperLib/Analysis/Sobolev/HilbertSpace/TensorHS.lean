module

public import Mathlib.Analysis.InnerProductSpace.PiL2
public import TauCeti.Analysis.Sobolev.Wkp.Basic

/-!
# Hilbert--Schmidt Iterated-Gradient Tensors

Equips the nested continuous-linear iterated-gradient space `TauCeti.IteratedGradient E j`
(`E` at `j = 0`, `E →L[ℝ] IteratedGradient E j` at `j + 1`) with its canonical recursive
Hilbert--Schmidt inner product (`Sobolev.iteratedGradientHSInner`) and Hilbert--Schmidt norm:

* `Sobolev.IteratedGradientHS`: wrapper type carrying the genuine `InnerProductSpace ℝ` structure.
* `Sobolev.IteratedGradientHS.inner_toHS_orthonormalBasis`: invariance of the recursive
  Hilbert--Schmidt inner product under any orthonormal basis of `E`.
* `Sobolev.IteratedGradientHS.norm_le_norm_toHS` and
  `Sobolev.IteratedGradientHS.norm_toHS_le`:
  explicit two-sided norm bounds
  $\|A\|_{\mathrm{op}} \le \|\iota_{\mathrm{HS}}(A)\|_{\mathrm{HS}}
  \le (\dim_{\mathbb{R}} E)^{j/2}\|A\|_{\mathrm{op}}$,
  with exact equality at `j = 0` and when `dim E = 1`.
* `Sobolev.IteratedGradientHS.toHSCLE`: continuous linear equivalence
  `IteratedGradient E j ≃L[ℝ] IteratedGradientHS E j`.
* `Sobolev.exists_iteratedGradient_parallelogram_ne`: explicit witness showing that the
  operator norm on `IteratedGradient (EuclideanSpace ℝ (Fin 2)) 1` violates the parallelogram law
  and differs strictly from the Hilbert--Schmidt norm.

## References

* Huynh P.N. Le, Thuy T. Le, Loc H. Nguyen, *The Carleman convexification method for
  Hamilton-Jacobi equations on the whole space*, arXiv:2206.09824 (2022) (source licensed under
  CC0 1.0).
-/

public section

noncomputable section

namespace Sobolev

open Module TauCeti
open scoped InnerProductSpace

universe u

section IteratedGradientHS

/-- Type wrapper equipping `TauCeti.IteratedGradient E j` with its recursive Hilbert--Schmidt
inner product and norm rather than the nested operator norm. -/
@[ext]
structure IteratedGradientHS (E : Type u) [NormedAddCommGroup E] [NormedSpace ℝ E] (j : ℕ) :
    Type u where
  /-- Wrap a nested continuous-linear iterated gradient in the Hilbert--Schmidt carrier. -/
  toHS ::
  /-- Extract the underlying nested continuous-linear iterated gradient. -/
  ofHS : IteratedGradient E j

section Algebraic

variable {E : Type u} [NormedAddCommGroup E] [NormedSpace ℝ E] {j : ℕ}

@[simp]
theorem IteratedGradientHS.ofHS_toHS (A : IteratedGradient E j) :
    (IteratedGradientHS.toHS A).ofHS = A := by rfl

theorem IteratedGradientHS.toHS_ofHS (X : IteratedGradientHS E j) :
    IteratedGradientHS.toHS X.ofHS = X := by rfl

theorem IteratedGradientHS.ofHS_injective :
    Function.Injective (IteratedGradientHS.ofHS (E := E) (j := j)) :=
  fun _ _ ↦ IteratedGradientHS.ext

instance (j : ℕ) : Zero (IteratedGradientHS E j) := ⟨⟨0⟩⟩

instance (j : ℕ) : Add (IteratedGradientHS E j) := ⟨fun X Y ↦ ⟨X.ofHS + Y.ofHS⟩⟩

instance (j : ℕ) : Neg (IteratedGradientHS E j) := ⟨fun X ↦ ⟨-X.ofHS⟩⟩

instance (j : ℕ) : Sub (IteratedGradientHS E j) := ⟨fun X Y ↦ ⟨X.ofHS - Y.ofHS⟩⟩

instance {M : Type*} [SMul M (IteratedGradient E j)] :
    SMul M (IteratedGradientHS E j) := ⟨fun c X ↦ ⟨c • X.ofHS⟩⟩

/-- Additive group structure on `IteratedGradientHS E j` induced from `IteratedGradient E j`. -/
instance (j : ℕ) : AddCommGroup (IteratedGradientHS E j) :=
  IteratedGradientHS.ofHS_injective.addCommGroup _ rfl (fun _ _ ↦ rfl) (fun _ ↦ rfl)
    (fun _ _ ↦ rfl) (fun _ _ ↦ rfl) (fun _ _ ↦ rfl)

/-- Real module structure on `IteratedGradientHS E j` induced from `IteratedGradient E j`. -/
instance (j : ℕ) : Module ℝ (IteratedGradientHS E j) :=
  IteratedGradientHS.ofHS_injective.module ℝ ⟨⟨IteratedGradientHS.ofHS, rfl⟩, fun _ _ ↦ rfl⟩
    fun _ _ ↦ rfl

@[simp] theorem IteratedGradientHS.ofHS_zero :
    (0 : IteratedGradientHS E j).ofHS = 0 := by rfl

@[simp] theorem IteratedGradientHS.ofHS_add (X Y : IteratedGradientHS E j) :
    (X + Y).ofHS = X.ofHS + Y.ofHS := by rfl

@[simp] theorem IteratedGradientHS.ofHS_neg (X : IteratedGradientHS E j) :
    (-X).ofHS = -X.ofHS := by rfl

@[simp] theorem IteratedGradientHS.ofHS_sub (X Y : IteratedGradientHS E j) :
    (X - Y).ofHS = X.ofHS - Y.ofHS := by rfl

@[simp] theorem IteratedGradientHS.ofHS_smul (c : ℝ) (X : IteratedGradientHS E j) :
    (c • X).ofHS = c • X.ofHS := by rfl

@[simp] theorem IteratedGradientHS.toHS_zero :
    IteratedGradientHS.toHS (0 : IteratedGradient E j) = 0 := by rfl

@[simp] theorem IteratedGradientHS.toHS_add (A B : IteratedGradient E j) :
    IteratedGradientHS.toHS (A + B) = IteratedGradientHS.toHS A + IteratedGradientHS.toHS B := by
  rfl

@[simp] theorem IteratedGradientHS.toHS_neg (A : IteratedGradient E j) :
    IteratedGradientHS.toHS (-A) = -IteratedGradientHS.toHS A := by rfl

@[simp] theorem IteratedGradientHS.toHS_sub (A B : IteratedGradient E j) :
    IteratedGradientHS.toHS (A - B) = IteratedGradientHS.toHS A - IteratedGradientHS.toHS B := by
  rfl

@[simp] theorem IteratedGradientHS.toHS_smul (c : ℝ) (A : IteratedGradient E j) :
    IteratedGradientHS.toHS (c • A) = c • IteratedGradientHS.toHS A := by
  apply IteratedGradientHS.ext; rfl

variable (E j) in
/-- Linear equivalence between `IteratedGradient E j` and `IteratedGradientHS E j`. -/
def IteratedGradientHS.toHSLinearEquiv : IteratedGradient E j ≃ₗ[ℝ] IteratedGradientHS E j where
  toFun := IteratedGradientHS.toHS
  invFun := IteratedGradientHS.ofHS
  left_inv _ := rfl
  right_inv _ := rfl
  map_add' _ _ := rfl
  map_smul' _ _ := by apply IteratedGradientHS.ext; rfl

@[simp] theorem IteratedGradientHS.toHSLinearEquiv_apply (A : IteratedGradient E j) :
    IteratedGradientHS.toHSLinearEquiv E j A = IteratedGradientHS.toHS A := by
  apply IteratedGradientHS.ext; rfl

@[simp] theorem IteratedGradientHS.toHSLinearEquiv_symm_apply
    (X : IteratedGradientHS E j) :
    (IteratedGradientHS.toHSLinearEquiv E j).symm X = X.ofHS := by rfl

/-- `IteratedGradientHS E j` is finite-dimensional whenever `E` is finite-dimensional. -/
instance [FiniteDimensional ℝ E] (j : ℕ) : FiniteDimensional ℝ (IteratedGradientHS E j) :=
  Module.Finite.equiv (IteratedGradientHS.toHSLinearEquiv E j)

end Algebraic

section InnerProduct

variable {E : Type u} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]

/-- Recursive Hilbert--Schmidt inner product on `TauCeti.IteratedGradient E j`. -/
@[expose]
def iteratedGradientHSInner : (j : ℕ) → IteratedGradient E j → IteratedGradient E j → ℝ
  | 0, x, y => ⟪x, y⟫_ℝ
  | j + 1, A, B =>
      ∑ i : Fin (finrank ℝ E),
        iteratedGradientHSInner j (A (stdOrthonormalBasis ℝ E i)) (B (stdOrthonormalBasis ℝ E i))

@[simp]
theorem iteratedGradientHSInner_zero (x y : E) :
    iteratedGradientHSInner (E := E) 0 x y = ⟪x, y⟫_ℝ := by rfl

/-- Recursive unfolding of `iteratedGradientHSInner` at order `j + 1`. -/
theorem iteratedGradientHSInner_succ (j : ℕ) (A B : IteratedGradient E (j + 1)) :
    iteratedGradientHSInner (E := E) (j + 1) A B =
      ∑ i : Fin (finrank ℝ E),
        iteratedGradientHSInner j (A (stdOrthonormalBasis ℝ E i))
          (B (stdOrthonormalBasis ℝ E i)) := by rfl

private lemma hsInner_comm :
    ∀ (j : ℕ) (A B : IteratedGradient E j),
      iteratedGradientHSInner j A B = iteratedGradientHSInner j B A
  | 0, x, y => real_inner_comm y x
  | j + 1, A, B => Finset.sum_congr rfl fun i _ ↦
      hsInner_comm j (A (stdOrthonormalBasis ℝ E i)) (B (stdOrthonormalBasis ℝ E i))

private lemma hsInner_add_left :
    ∀ (j : ℕ) (A₁ A₂ B : IteratedGradient E j),
      iteratedGradientHSInner j (A₁ + A₂) B =
        iteratedGradientHSInner j A₁ B + iteratedGradientHSInner j A₂ B
  | 0, x₁, x₂, y => inner_add_left x₁ x₂ y
  | j + 1, A₁, A₂, B => by
      rw [iteratedGradientHSInner_succ, iteratedGradientHSInner_succ,
        iteratedGradientHSInner_succ, ← Finset.sum_add_distrib]
      exact Finset.sum_congr rfl fun i _ ↦ hsInner_add_left j _ _ _

private lemma hsInner_smul_left :
    ∀ (j : ℕ) (c : ℝ) (A B : IteratedGradient E j),
      iteratedGradientHSInner j (c • A) B = c * iteratedGradientHSInner j A B
  | 0, c, x, y => real_inner_smul_left x y c
  | j + 1, c, A, B => by
      rw [iteratedGradientHSInner_succ, iteratedGradientHSInner_succ, Finset.mul_sum]
      exact Finset.sum_congr rfl fun i _ ↦ hsInner_smul_left j c _ _

private lemma hsInner_self_nonneg :
    ∀ (j : ℕ) (A : IteratedGradient E j), 0 ≤ iteratedGradientHSInner j A A
  | 0, _ => real_inner_self_nonneg
  | j + 1, A => Finset.sum_nonneg fun i _ ↦ hsInner_self_nonneg j (A (stdOrthonormalBasis ℝ E i))

private lemma hsInner_eq_zero :
    ∀ (j : ℕ) {A : IteratedGradient E j}, iteratedGradientHSInner j A A = 0 → A = 0
  | 0, _, hx => inner_self_eq_zero.mp hx
  | j + 1, A, hA => by
      rw [iteratedGradientHSInner_succ,
        Finset.sum_eq_zero_iff_of_nonneg fun i _ ↦
          hsInner_self_nonneg j (A (stdOrthonormalBasis ℝ E i))] at hA
      have hbasis : ∀ i : Fin (finrank ℝ E), A (stdOrthonormalBasis ℝ E i) = 0 :=
        fun i ↦ hsInner_eq_zero j (hA i (Finset.mem_univ i))
      ext v
      rw [← (stdOrthonormalBasis ℝ E).sum_repr' v, map_sum]
      simp [hbasis]

/-- Inner-product instance on `IteratedGradientHS E j` via `iteratedGradientHSInner`. -/
instance (j : ℕ) : Inner ℝ (IteratedGradientHS E j) where
  inner X Y := iteratedGradientHSInner j X.ofHS Y.ofHS

/-- `InnerProductSpace.Core` witnessing the Hilbert--Schmidt inner product on
`IteratedGradientHS E j`. -/
@[instance_reducible, expose]
def IteratedGradientHS.innerProductCore (j : ℕ) :
    InnerProductSpace.Core ℝ (IteratedGradientHS E j) where
  inner X Y := iteratedGradientHSInner j X.ofHS Y.ofHS
  conj_inner_symm X Y := by
    simpa only [RCLike.conj_to_real] using hsInner_comm j Y.ofHS X.ofHS
  re_inner_nonneg X := by
    simpa only [RCLike.re_to_real] using hsInner_self_nonneg j X.ofHS
  add_left X Y Z := by exact hsInner_add_left j X.ofHS Y.ofHS Z.ofHS
  smul_left X Y c := by
    simpa only [RCLike.conj_to_real, IteratedGradientHS.ofHS_smul] using
      hsInner_smul_left j c X.ofHS Y.ofHS
  definite X hX := by exact IteratedGradientHS.ext (hsInner_eq_zero j hX)

/-- Hilbert--Schmidt normed group structure on `IteratedGradientHS E j`. -/
instance (j : ℕ) : NormedAddCommGroup (IteratedGradientHS E j) :=
  (IteratedGradientHS.innerProductCore (E := E) j).toNormedAddCommGroup

/-- Hilbert--Schmidt real inner product space structure on `IteratedGradientHS E j`. -/
instance (j : ℕ) : InnerProductSpace ℝ (IteratedGradientHS E j) := .ofCore _

/-- Definitional expansion of the Hilbert--Schmidt inner product on `IteratedGradientHS E j`. -/
theorem IteratedGradientHS.inner_def (j : ℕ) (X Y : IteratedGradientHS E j) :
    ⟪X, Y⟫_ℝ = iteratedGradientHSInner j X.ofHS Y.ofHS := by rfl

/-- At order `0`, the Hilbert--Schmidt inner product on `IteratedGradientHS E 0` coincides with
the inner product of `E`. -/
@[simp]
theorem IteratedGradientHS.inner_toHS_zero (x y : E) :
    ⟪IteratedGradientHS.toHS (E := E) (j := 0) x,
      IteratedGradientHS.toHS (E := E) (j := 0) y⟫_ℝ = ⟪x, y⟫_ℝ := by rfl

/-- Recursive expansion of the Hilbert--Schmidt inner product in `stdOrthonormalBasis ℝ E`. -/
theorem IteratedGradientHS.inner_toHS_succ (j : ℕ) (A B : IteratedGradient E (j + 1)) :
    ⟪IteratedGradientHS.toHS A, IteratedGradientHS.toHS B⟫_ℝ =
      ∑ i : Fin (finrank ℝ E),
        ⟪IteratedGradientHS.toHS (A (stdOrthonormalBasis ℝ E i)),
          IteratedGradientHS.toHS (B (stdOrthonormalBasis ℝ E i))⟫_ℝ := by rfl

/-- **Orthonormal-basis independence of the Hilbert--Schmidt inner product**: for any orthonormal
basis `b` of `E`, `⟪toHS A, toHS B⟫_ℝ = ∑ a, ⟪toHS (A (b a)), toHS (B (b a))⟫_ℝ`. -/
theorem IteratedGradientHS.inner_toHS_orthonormalBasis {ι : Type*} [Fintype ι]
    (b : OrthonormalBasis ι ℝ E) (j : ℕ) (A B : IteratedGradient E (j + 1)) :
    ⟪IteratedGradientHS.toHS A, IteratedGradientHS.toHS B⟫_ℝ =
      ∑ a : ι, ⟪IteratedGradientHS.toHS (A (b a)), IteratedGradientHS.toHS (B (b a))⟫_ℝ := by
  classical
  let e := stdOrthonormalBasis ℝ E
  let toL := (IteratedGradientHS.toHSLinearEquiv E j).toLinearMap
  rw [IteratedGradientHS.inner_toHS_succ]
  have hexp : ∀ i : Fin (finrank ℝ E),
      ⟪IteratedGradientHS.toHS (A (e i)), IteratedGradientHS.toHS (B (e i))⟫_ℝ =
        ∑ a : ι, ∑ a' : ι, (⟪b a, e i⟫_ℝ * ⟪e i, b a'⟫_ℝ) *
          ⟪IteratedGradientHS.toHS (A (b a)), IteratedGradientHS.toHS (B (b a'))⟫_ℝ := fun i ↦ by
    have hA : IteratedGradientHS.toHS (A (e i)) =
        ∑ a : ι, ⟪b a, e i⟫_ℝ • IteratedGradientHS.toHS (A (b a)) := by
      have h0 : A (e i) = ∑ a : ι, ⟪b a, e i⟫_ℝ • A (b a) := by
        conv_lhs => rw [← b.sum_repr' (e i)]
        rw [map_sum]; exact Finset.sum_congr rfl fun a _ ↦ map_smul A _ _
      exact (congrArg toL h0).trans (by simp [toL])
    have hB : IteratedGradientHS.toHS (B (e i)) =
        ∑ a' : ι, ⟪b a', e i⟫_ℝ • IteratedGradientHS.toHS (B (b a')) := by
      have h0 : B (e i) = ∑ a' : ι, ⟪b a', e i⟫_ℝ • B (b a') := by
        conv_lhs => rw [← b.sum_repr' (e i)]
        rw [map_sum]; exact Finset.sum_congr rfl fun a' _ ↦ map_smul B _ _
      exact (congrArg toL h0).trans (by simp [toL])
    rw [hA, hB, sum_inner]
    refine Finset.sum_congr rfl fun a _ ↦ ?_
    rw [inner_sum]
    refine Finset.sum_congr rfl fun a' _ ↦ ?_
    rw [real_inner_smul_left, real_inner_smul_right, real_inner_comm (b a') (e i)]
    ring
  have hswap :
      (∑ i : Fin (finrank ℝ E), ∑ a : ι, ∑ a' : ι, (⟪b a, e i⟫_ℝ * ⟪e i, b a'⟫_ℝ) *
          ⟪IteratedGradientHS.toHS (A (b a)), IteratedGradientHS.toHS (B (b a'))⟫_ℝ) =
        ∑ a : ι, ∑ a' : ι, ∑ i : Fin (finrank ℝ E), (⟪b a, e i⟫_ℝ * ⟪e i, b a'⟫_ℝ) *
          ⟪IteratedGradientHS.toHS (A (b a)), IteratedGradientHS.toHS (B (b a'))⟫_ℝ := by
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun a _ ↦ Finset.sum_comm
  rw [Finset.sum_congr rfl fun i _ ↦ hexp i, hswap]
  refine Finset.sum_congr rfl fun a _ ↦ ?_
  have hparseval : ∀ a' : ι,
      (∑ i : Fin (finrank ℝ E), (⟪b a, e i⟫_ℝ * ⟪e i, b a'⟫_ℝ) *
          ⟪IteratedGradientHS.toHS (A (b a)), IteratedGradientHS.toHS (B (b a'))⟫_ℝ) =
        if a = a' then
          ⟪IteratedGradientHS.toHS (A (b a)), IteratedGradientHS.toHS (B (b a'))⟫_ℝ
        else 0 := fun a' ↦ by
    rw [← Finset.sum_mul, e.sum_inner_mul_inner (b a) (b a'), b.inner_eq_ite]
    split_ifs <;> simp
  simp_rw [hparseval]
  simp

/-- Squared Hilbert--Schmidt norm expansion at order `j + 1` along any orthonormal basis `b`. -/
theorem IteratedGradientHS.norm_toHS_succ_sq_orthonormalBasis {ι : Type*} [Fintype ι]
    (b : OrthonormalBasis ι ℝ E) (j : ℕ) (A : IteratedGradient E (j + 1)) :
    ‖IteratedGradientHS.toHS A‖ ^ 2 =
      ∑ a : ι, ‖IteratedGradientHS.toHS (A (b a))‖ ^ 2 := by
  simp_rw [← real_inner_self_eq_norm_sq]
  exact IteratedGradientHS.inner_toHS_orthonormalBasis b j A A

/-- At order `0`, the Hilbert--Schmidt norm equals the vector norm on `E`. -/
@[simp]
theorem IteratedGradientHS.norm_toHS_zero (x : E) :
    ‖IteratedGradientHS.toHS (E := E) (j := 0) x‖ = ‖x‖ := by
  have hsq : ‖IteratedGradientHS.toHS (E := E) (j := 0) x‖ ^ 2 = ‖x‖ ^ 2 := by
    rw [← real_inner_self_eq_norm_sq, IteratedGradientHS.inner_toHS_zero,
      real_inner_self_eq_norm_sq]
  exact le_antisymm (le_of_sq_le_sq hsq.le (norm_nonneg x))
    (le_of_sq_le_sq hsq.ge (norm_nonneg _))

/-- **Lower bound (operator norm $\le$ Hilbert--Schmidt norm)**: for every `j : ℕ` and every
`A : IteratedGradient E j`, `‖A‖ ≤ ‖IteratedGradientHS.toHS A‖`. -/
theorem IteratedGradientHS.norm_le_norm_toHS :
    ∀ {j : ℕ} (A : IteratedGradient E j), ‖A‖ ≤ ‖IteratedGradientHS.toHS A‖
  | 0, x => (IteratedGradientHS.norm_toHS_zero (E := E) x).symm.le
  | j + 1, A => by
      let b := stdOrthonormalBasis ℝ E
      refine ContinuousLinearMap.opNorm_le_bound A (norm_nonneg _) fun v ↦ ?_
      have hv : A v = ∑ i : Fin (finrank ℝ E), ⟪b i, v⟫_ℝ • A (b i) := by
        conv_lhs => rw [← b.sum_repr' v]
        rw [map_sum]; exact Finset.sum_congr rfl fun i _ ↦ map_smul A _ _
      have h1 : ‖A v‖ ≤ ∑ i : Fin (finrank ℝ E), |⟪b i, v⟫_ℝ| *
          ‖IteratedGradientHS.toHS (A (b i))‖ := by
        rw [hv]
        refine (norm_sum_le _ _).trans (Finset.sum_le_sum fun i _ ↦ ?_)
        rw [norm_smul, Real.norm_eq_abs]
        exact mul_le_mul_of_nonneg_left (IteratedGradientHS.norm_le_norm_toHS (A (b i)))
          (abs_nonneg _)
      have hcs := Finset.sum_mul_sq_le_sq_mul_sq Finset.univ
        (fun i : Fin (finrank ℝ E) ↦ ‖IteratedGradientHS.toHS (A (b i))‖) (fun i ↦ |⟪b i, v⟫_ℝ|)
      have hA_sq := (IteratedGradientHS.norm_toHS_succ_sq_orthonormalBasis b j A).symm
      have hv_sq : ∑ i : Fin (finrank ℝ E), |⟪b i, v⟫_ℝ| ^ 2 = ‖v‖ ^ 2 := by
        have h := b.sum_inner_mul_inner v v
        rw [real_inner_self_eq_norm_sq] at h
        exact (Finset.sum_congr rfl fun i _ ↦ by rw [sq_abs, real_inner_comm v (b i), sq]).trans h
      refine h1.trans (le_of_sq_le_sq ?_ (mul_nonneg (norm_nonneg _) (norm_nonneg v)))
      calc (∑ i : Fin (finrank ℝ E), |⟪b i, v⟫_ℝ| * ‖IteratedGradientHS.toHS (A (b i))‖) ^ 2
          = (∑ i : Fin (finrank ℝ E), ‖IteratedGradientHS.toHS (A (b i))‖ * |⟪b i, v⟫_ℝ|) ^ 2 := by
            congr 1; exact Finset.sum_congr rfl fun _ _ ↦ mul_comm _ _
        _ ≤ ‖IteratedGradientHS.toHS A‖ ^ 2 * ‖v‖ ^ 2 := by rwa [hA_sq, hv_sq] at hcs
        _ = (‖IteratedGradientHS.toHS A‖ * ‖v‖) ^ 2 := (mul_pow _ _ 2).symm

/-- Companion form of `IteratedGradientHS.norm_le_norm_toHS` on `X : IteratedGradientHS E j`. -/
theorem IteratedGradientHS.norm_ofHS_le {j : ℕ} (X : IteratedGradientHS E j) :
    ‖X.ofHS‖ ≤ ‖X‖ :=
  IteratedGradientHS.norm_le_norm_toHS X.ofHS

private lemma norm_toHS_sq_le :
    ∀ {j : ℕ} (A : IteratedGradient E j),
      ‖IteratedGradientHS.toHS A‖ ^ 2 ≤ (finrank ℝ E : ℝ) ^ j * ‖A‖ ^ 2
  | 0, x => by rw [IteratedGradientHS.norm_toHS_zero (E := E) x, pow_zero, one_mul]
  | j + 1, A => by
      let b := stdOrthonormalBasis ℝ E
      rw [IteratedGradientHS.norm_toHS_succ_sq_orthonormalBasis b j A]
      calc ∑ i : Fin (finrank ℝ E), ‖IteratedGradientHS.toHS (A (b i))‖ ^ 2
          ≤ ∑ i : Fin (finrank ℝ E), (finrank ℝ E : ℝ) ^ j * ‖A (b i)‖ ^ 2 :=
            Finset.sum_le_sum fun i _ ↦ norm_toHS_sq_le (A (b i))
        _ ≤ ∑ _i : Fin (finrank ℝ E), (finrank ℝ E : ℝ) ^ j * ‖A‖ ^ 2 := by
            refine Finset.sum_le_sum fun i _ ↦ mul_le_mul_of_nonneg_left ?_ (by positivity)
            have hbi : ‖A (b i)‖ ≤ ‖A‖ := by
              simpa only [b.orthonormal.1 i, mul_one] using A.le_opNorm (b i)
            exact pow_le_pow_left₀ (norm_nonneg _) hbi 2
        _ = (finrank ℝ E : ℝ) ^ (j + 1) * ‖A‖ ^ 2 := by
            simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul, pow_succ]
            ring

/-- **Upper bound (Hilbert--Schmidt norm $\le (\dim E)^{j/2}$ operator norm)**:
`‖IteratedGradientHS.toHS A‖ ≤ √((finrank ℝ E : ℝ) ^ j) * ‖A‖`. -/
theorem IteratedGradientHS.norm_toHS_le {j : ℕ} (A : IteratedGradient E j) :
    ‖IteratedGradientHS.toHS A‖ ≤ Real.sqrt ((finrank ℝ E : ℝ) ^ j) * ‖A‖ := by
  refine le_of_sq_le_sq ?_ (mul_nonneg (Real.sqrt_nonneg _) (norm_nonneg A))
  rw [mul_pow, Real.sq_sqrt (by positivity)]
  exact norm_toHS_sq_le A

/-- In ambient dimension `1`, the Hilbert--Schmidt norm and operator norm coincide for all `j`. -/
theorem IteratedGradientHS.norm_toHS_of_finrank_eq_one {j : ℕ} (hd : finrank ℝ E = 1)
    (A : IteratedGradient E j) :
    ‖IteratedGradientHS.toHS A‖ = ‖A‖ :=
  le_antisymm (by simpa [hd] using IteratedGradientHS.norm_toHS_le A)
    (IteratedGradientHS.norm_le_norm_toHS A)

variable (E) in
/-- Continuous linear equivalence between `IteratedGradient E j` and `IteratedGradientHS E j`. -/
def IteratedGradientHS.toHSCLE (j : ℕ) : IteratedGradient E j ≃L[ℝ] IteratedGradientHS E j :=
  ContinuousLinearEquiv.ofContinuousLinearMap
    (LinearMap.mkContinuous (IteratedGradientHS.toHSLinearEquiv E j).toLinearMap
      (Real.sqrt ((finrank ℝ E : ℝ) ^ j)) fun A ↦ IteratedGradientHS.norm_toHS_le A)
    (LinearMap.mkContinuous (IteratedGradientHS.toHSLinearEquiv E j).symm.toLinearMap
      1 fun X ↦ by rw [one_mul]; exact IteratedGradientHS.norm_ofHS_le X)
    (ContinuousLinearMap.ext fun _ ↦ rfl) (ContinuousLinearMap.ext fun _ ↦ rfl)

@[simp] theorem IteratedGradientHS.toHSCLE_apply (j : ℕ) (A : IteratedGradient E j) :
    IteratedGradientHS.toHSCLE E j A = IteratedGradientHS.toHS A := by
  apply IteratedGradientHS.ext; rfl

@[simp] theorem IteratedGradientHS.toHSCLE_symm_apply (j : ℕ)
    (X : IteratedGradientHS E j) :
    (IteratedGradientHS.toHSCLE E j).symm X = X.ofHS := by rfl

/-- **Planar parallelogram-law failure in operator norm**: on `ℝ²` (`EuclideanSpace ℝ (Fin 2)`),
orthogonal rank-1 projections `P₀, P₁` violate the parallelogram identity in the operator norm of
`IteratedGradient _ 1 = (E →L[ℝ] E)`, and `‖P₀ + P₁‖ < ‖IteratedGradientHS.toHS (P₀ + P₁)‖`. -/
theorem exists_iteratedGradient_parallelogram_ne :
    ∃ P₀ P₁ : IteratedGradient (EuclideanSpace ℝ (Fin 2)) 1,
      ‖P₀ + P₁‖ ^ 2 + ‖P₀ - P₁‖ ^ 2 ≠ 2 * (‖P₀‖ ^ 2 + ‖P₁‖ ^ 2) ∧
      ‖P₀ + P₁‖ < ‖IteratedGradientHS.toHS (P₀ + P₁)‖ := by
  let e₀ : EuclideanSpace ℝ (Fin 2) := EuclideanSpace.single 0 1
  let e₁ : EuclideanSpace ℝ (Fin 2) := EuclideanSpace.single 1 1
  let P₀ : IteratedGradient (EuclideanSpace ℝ (Fin 2)) 1 := (innerSL ℝ e₀).smulRight e₀
  let P₁ : IteratedGradient (EuclideanSpace ℝ (Fin 2)) 1 := (innerSL ℝ e₁).smulRight e₁
  have he₀ : ‖e₀‖ = 1 := by simp [e₀]
  have he₁ : ‖e₁‖ = 1 := by simp [e₁]
  have hP₀_apply (x : EuclideanSpace ℝ (Fin 2)) : P₀ x = x 0 • e₀ := by
    rw [ContinuousLinearMap.smulRight_apply, innerSL_apply_apply]
    simp [e₀, PiLp.inner_apply]
  have hP₁_apply (x : EuclideanSpace ℝ (Fin 2)) : P₁ x = x 1 • e₁ := by
    rw [ContinuousLinearMap.smulRight_apply, innerSL_apply_apply]
    simp [e₁, PiLp.inner_apply]
  have hP₀_norm : ‖P₀‖ = 1 := by
    refine le_antisymm (P₀.opNorm_le_bound zero_le_one fun x ↦ ?_) ?_
    · rw [hP₀_apply x, norm_smul, he₀, mul_one, Real.norm_eq_abs, one_mul]
      exact PiLp.norm_apply_le x 0
    · have h1 := P₀.le_opNorm e₀
      rw [hP₀_apply e₀, he₀, mul_one] at h1
      simpa [e₀, he₀] using h1
  have hP₁_norm : ‖P₁‖ = 1 := by
    refine le_antisymm (P₁.opNorm_le_bound zero_le_one fun x ↦ ?_) ?_
    · rw [hP₁_apply x, norm_smul, he₁, mul_one, Real.norm_eq_abs, one_mul]
      exact PiLp.norm_apply_le x 1
    · have h1 := P₁.le_opNorm e₁
      rw [hP₁_apply e₁, he₁, mul_one] at h1
      simpa [e₁, he₁] using h1
  have hsum_id : ∀ x : EuclideanSpace ℝ (Fin 2), (P₀ + P₁) x = x := fun x ↦ by
    rw [FunLike.coe_add, Pi.add_apply, hP₀_apply, hP₁_apply]
    ext i; fin_cases i <;> simp [e₀, e₁]
  have hsub_iso : ∀ x : EuclideanSpace ℝ (Fin 2), ‖(P₀ - P₁) x‖ = ‖x‖ := fun x ↦ by
    rw [FunLike.coe_sub, Pi.sub_apply, hP₀_apply, hP₁_apply,
      ← sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _), EuclideanSpace.norm_sq_eq,
      EuclideanSpace.norm_sq_eq, Fin.sum_univ_two, Fin.sum_univ_two]
    simp [e₀, e₁, sq_abs]
  have hsum_norm : ‖P₀ + P₁‖ = 1 := by
    refine le_antisymm ((P₀ + P₁).opNorm_le_bound zero_le_one fun x ↦ by rw [hsum_id, one_mul]) ?_
    have h1 := (P₀ + P₁).le_opNorm e₀
    rwa [hsum_id, he₀, mul_one] at h1
  have hsub_norm : ‖P₀ - P₁‖ = 1 := by
    refine le_antisymm ((P₀ - P₁).opNorm_le_bound zero_le_one fun x ↦ by
      rw [hsub_iso, one_mul]) ?_
    have h1 := (P₀ - P₁).le_opNorm e₀
    rwa [hsub_iso, he₀, mul_one] at h1
  have hhs_sq : ‖IteratedGradientHS.toHS (P₀ + P₁)‖ ^ 2 = 2 := by
    let b := EuclideanSpace.basisFun (Fin 2) ℝ
    rw [IteratedGradientHS.norm_toHS_succ_sq_orthonormalBasis b 0 (P₀ + P₁)]
    have hterm : ∀ i : Fin 2, ‖IteratedGradientHS.toHS ((P₀ + P₁) (b i))‖ ^ 2 = 1 := fun i ↦ by
      rw [IteratedGradientHS.norm_toHS_zero, hsum_id, b.orthonormal.1 i, one_pow]
    simp_rw [hterm]
    norm_num
  have hhs_gt : 1 < ‖IteratedGradientHS.toHS (P₀ + P₁)‖ := by
    nlinarith [norm_nonneg (IteratedGradientHS.toHS (P₀ + P₁))]
  refine ⟨P₀, P₁, ?_, hsum_norm ▸ hhs_gt⟩
  rw [hsum_norm, hsub_norm, hP₀_norm, hP₁_norm]
  norm_num

end InnerProduct

end IteratedGradientHS

end Sobolev
