module

public import PaperLib.Algebra.Lie.Witt.LaurentDeriv
public import Mathlib.Algebra.Lie.Semisimple.Defs
public import Mathlib.FieldTheory.IsAlgClosed.Basic

import PaperLib.Algebra.Lie.Witt.Reductive
import Mathlib.FieldTheory.IsAlgClosed.AlgebraicClosure
import Mathlib.LinearAlgebra.Charpoly.Basic

/-!
# Univariate Augmentation Witt Subalgebra and Finite-Dimensional Representations

Let $A = K[t^{\pm 1}]$ be `AddMonoidAlgebra K (Fin 1 → ℤ)` over a commutative ring `K` and let
$T' = \mathfrak{m}\,\mathrm{Der}_K(K[t^{\pm 1}])$ (`Derivation.augIdealDerivSubalgebra K 1 1
le_rfl`) be the augmentation subalgebra of derivations vanishing at $t = 1$.

This module develops the spanning set $\{I(r) = (t^r - 1) d_0 \mid r \in \mathbb{Z}\}$ of $T'$,
its bracket formula, the polynomial intertwining identity for $x_0 = (t - 1) d_{-1}$ and
$y_k = (t - 1)^{k+1} d_{-1}$, finite-jet annihilation $\mathfrak{m}^{k_0}\mathrm{Der}_K(A) \cdot M
= 0$ for every finite-dimensional $T'$-module $M$ in characteristic zero, and the vanishing
$\mathfrak{m}^2 \mathrm{Der}_K(A) \cdot M = 0$ on finite-dimensional irreducible $T'$-modules
over an algebraically closed field of characteristic zero.

## Main declarations

* `Derivation.wittAugDerivOne`, `Derivation.wittAugDerivOne_eq_sub`,
  `Derivation.wittAugDerivOne_mem_augIdealDerivSubalgebra`, `Derivation.lie_wittAugDerivOne`,
  `Derivation.toSubmodule_augIdealDerivSubalgebra_one_eq_span`.
* `Derivation.wittAugOneGen`, `Derivation.wittAugOneGen_mem_augIdealDerivSubalgebra`,
  `Derivation.wittAugOnePow`, `Derivation.wittAugOnePow_mem_augIdealDerivSubalgebra`,
  `Derivation.lie_x₀_y_k`, `Derivation.aeval_sub_lie_y_k`.
* `Polynomial.exists_forall_gt_isCoprime_comp_X_sub_C_natCast`.
* `Derivation.exists_forall_lie_y_k_eq_zero`, `Derivation.lie_pow_sub_one_smul_wittDerivOne_comm`,
  `Derivation.exists_forall_mem_augIdealDerivIdeal_lie_eq_zero`,
  `Derivation.derivedSeriesOfIdeal_augIdealDerivIdeal_two_le`,
  `Derivation.forall_mem_augIdealDerivIdeal_two_lie_eq_zero`.

## References

* Y. Cai, R. Lu, and Y. Wang, *Weight modules for map (super) algebras related to Virasoro
  algebra* (2020), Section 2.
* Priyanshu Chakraborty, S. Eswara Rao, *Partial classification of irreducible modules for
  loop-Witt algebras*, arXiv:2105.03722 (2021) (source licensed under CC0 1.0).
-/

public section

private abbrev LAlgOne (K : Type*) [CommSemiring K] := AddMonoidAlgebra K (Fin 1 → ℤ)

private abbrev WDerOne (K : Type*) [CommRing K] :=
  Derivation K (AddMonoidAlgebra K (Fin 1 → ℤ)) (AddMonoidAlgebra K (Fin 1 → ℤ))

private theorem wittDerivOne_eq_single_smul_wittBasisDeriv {K : Type*} [CommRing K] (m : ℤ) :
    Derivation.wittDerivOne (K := K) m =
      AddMonoidAlgebra.single (fun _ : Fin 1 ↦ m) (1 : K) • Derivation.wittBasisDeriv 0 0 := by
  rw [Derivation.wittDerivOne_def, Derivation.single_smul_wittBasisDeriv, add_zero, one_smul]

namespace Derivation

section SpanningSet

variable (K : Type*) [CommRing K]

/-- The univariate augmentation Witt derivation $I(r) = (t^r - 1) d_0$ on
`AddMonoidAlgebra K (Fin 1 → ℤ)`. -/
noncomputable def wittAugDerivOne (r : ℤ) :
    Derivation K (AddMonoidAlgebra K (Fin 1 → ℤ)) (AddMonoidAlgebra K (Fin 1 → ℤ)) :=
  (AddMonoidAlgebra.single (fun _ : Fin 1 ↦ r) (1 : K) - 1) • wittDerivOne 0

theorem wittAugDerivOne_def (r : ℤ) :
    wittAugDerivOne K r =
      (AddMonoidAlgebra.single (fun _ : Fin 1 ↦ r) (1 : K) - 1) • wittDerivOne 0 :=
  (rfl)

@[simp] theorem wittAugDerivOne_zero : wittAugDerivOne K 0 = 0 := by
  rw [wittAugDerivOne_def, show (fun _ : Fin 1 ↦ (0 : ℤ)) = 0 from rfl,
    ← AddMonoidAlgebra.one_def, sub_self, zero_smul]

/-- Decomposition $I(r) = d_r - d_0$. -/
theorem wittAugDerivOne_eq_sub (r : ℤ) :
    wittAugDerivOne K r = wittDerivOne r - wittDerivOne 0 := by
  rw [wittAugDerivOne_def, sub_smul, single_smul_wittDerivOne, add_zero, one_smul, one_smul]

/-- Every $I(r)$ belongs to $T' = \mathfrak{m}\,\mathrm{Der}_K(K[t^{\pm 1}])$. -/
theorem wittAugDerivOne_mem_augIdealDerivSubalgebra (r : ℤ) :
    wittAugDerivOne K r ∈ augIdealDerivSubalgebra K 1 1 le_rfl := by
  rw [wittAugDerivOne_def, wittDerivOne_def]
  exact smul_wittBasisDeriv_mem_augIdealDerivSubalgebra le_rfl
    (by rw [pow_one]; exact AddMonoidAlgebra.single_sub_one_mem_augIdealAtOne _) 0

/-- Lie bracket of augmentation basis elements:
$[I(r), I(s)] = (s - r) I(r + s) + r I(r) - s I(s)$. -/
@[simp] theorem lie_wittAugDerivOne (r s : ℤ) :
    ⁅wittAugDerivOne K r, wittAugDerivOne K s⁆ =
      ((s - r : ℤ) : K) • wittAugDerivOne K (r + s) +
        (r : K) • wittAugDerivOne K r -
        (s : K) • wittAugDerivOne K s :=
  lie_sub_one_smul_wittDerivOne r s

/-- The underlying `K`-submodule of $T' = \mathfrak{m}\,\mathrm{Der}_K(K[t^{\pm 1}])$ is spanned
by $\{I(r) \mid r \in \mathbb{Z}\}$. -/
theorem toSubmodule_augIdealDerivSubalgebra_one_eq_span :
    (augIdealDerivSubalgebra K 1 1 le_rfl).toSubmodule =
      Submodule.span K (Set.range (wittAugDerivOne K)) := by
  let S : Submodule K (WDerOne K) := Submodule.span K (Set.range (wittAugDerivOne K))
  have hmem_span : ∀ {f : LAlgOne K}, f ∈ AddMonoidAlgebra.augIdealAtOne K 1 →
      f • wittDerivOne (K := K) 0 ∈ S := by
    intro f hf
    have hdecomp : ∀ g : LAlgOne K, g - algebraMap K _ (AddMonoidAlgebra.evalOneAlgHom K 1 g) ∈
        Submodule.span K (Set.range fun r : ℤ ↦
          AddMonoidAlgebra.single (fun _ : Fin 1 ↦ r) (1 : K) - 1) := by
      intro g
      induction g using AddMonoidAlgebra.induction_linear with
      | zero => simp
      | add a b ha hb =>
        rw [show a + b - algebraMap K _ (AddMonoidAlgebra.evalOneAlgHom K 1 (a + b)) =
            (a - algebraMap K _ (AddMonoidAlgebra.evalOneAlgHom K 1 a)) +
              (b - algebraMap K _ (AddMonoidAlgebra.evalOneAlgHom K 1 b)) by
          simp only [_root_.map_add]; abel]
        exact Submodule.add_mem _ ha hb
      | single s c =>
        have hs : s = fun _ : Fin 1 ↦ s 0 := by ext i; rw [Fin.eq_zero i]
        rw [AddMonoidAlgebra.evalOneAlgHom_single, Algebra.algebraMap_eq_smul_one, hs,
          show AddMonoidAlgebra.single (fun _ : Fin 1 ↦ s 0) c - c • (1 : LAlgOne K) =
              c • (AddMonoidAlgebra.single (fun _ : Fin 1 ↦ s 0) (1 : K) - 1) by
            rw [smul_sub, AddMonoidAlgebra.smul_single, smul_eq_mul, mul_one]]
        exact Submodule.smul_mem _ c (Submodule.subset_span ⟨s 0, rfl⟩)
    have hf' : f ∈ Submodule.span K (Set.range fun r : ℤ ↦
        AddMonoidAlgebra.single (fun _ : Fin 1 ↦ r) (1 : K) - 1) := by
      have h0 : AddMonoidAlgebra.evalOneAlgHom K 1 f = 0 :=
        AddMonoidAlgebra.mem_augIdealAtOne_iff.mp hf
      simpa [h0] using hdecomp f
    clear hf
    induction hf' using Submodule.span_induction with
    | mem _ h =>
      rcases h with ⟨r, rfl⟩
      exact Submodule.subset_span ⟨r, rfl⟩
    | zero => simp
    | add a b _ _ ha hb => rw [add_smul]; exact S.add_mem ha hb
    | smul c a _ ha => rw [smul_assoc]; exact S.smul_mem c ha
  refine le_antisymm (fun δ hδ ↦ ?_) (Submodule.span_le.mpr ?_)
  · rw [toSubmodule_augIdealDerivSubalgebra] at hδ
    induction hδ using Submodule.span_induction with
    | mem _ h =>
      rcases h with ⟨f, hf, i, rfl⟩
      rw [Fin.eq_zero i]
      have hw0 : wittBasisDeriv (K := K) 0 0 = wittDerivOne 0 := (wittDerivOne_def 0).symm
      rw [hw0]
      exact hmem_span (by simpa only [pow_one] using hf)
    | zero => exact S.zero_mem
    | add _ _ _ _ ha hb => exact S.add_mem ha hb
    | smul c _ _ ha => exact S.smul_mem c ha
  · rintro _ ⟨r, rfl⟩
    exact wittAugDerivOne_mem_augIdealDerivSubalgebra K r

end SpanningSet

section Intertwining

variable (K : Type*) [CommRing K]

/-- The element $x_0 = (t - 1) d_{-1} = (1 - t^{-1}) d_0$ in $T'$. -/
noncomputable def wittAugOneGen :
    Derivation K (AddMonoidAlgebra K (Fin 1 → ℤ)) (AddMonoidAlgebra K (Fin 1 → ℤ)) :=
  (AddMonoidAlgebra.single (fun _ : Fin 1 ↦ (1 : ℤ)) (1 : K) - 1) • wittDerivOne (-1)

theorem wittAugOneGen_def :
    wittAugOneGen K =
      (AddMonoidAlgebra.single (fun _ : Fin 1 ↦ (1 : ℤ)) (1 : K) - 1) • wittDerivOne (-1) :=
  (rfl)

/-- The filtration element $y_k = (t - 1)^{k + 1} d_{-1}$ in $T'$ ($k \in \mathbb{N}$). -/
noncomputable def wittAugOnePow (k : ℕ) :
    Derivation K (AddMonoidAlgebra K (Fin 1 → ℤ)) (AddMonoidAlgebra K (Fin 1 → ℤ)) :=
  (AddMonoidAlgebra.single (fun _ : Fin 1 ↦ (1 : ℤ)) (1 : K) - 1) ^ (k + 1) • wittDerivOne (-1)

theorem wittAugOnePow_def (k : ℕ) :
    wittAugOnePow K k =
      (AddMonoidAlgebra.single (fun _ : Fin 1 ↦ (1 : ℤ)) (1 : K) - 1) ^ (k + 1) •
        wittDerivOne (-1) :=
  (rfl)

@[simp] theorem wittAugOnePow_zero : wittAugOnePow K 0 = wittAugOneGen K := by
  rw [wittAugOnePow_def, wittAugOneGen_def, zero_add, pow_one]

/-- Every $y_k = (t - 1)^{k + 1} d_{-1}$ lies in $\mathfrak{m}^{k + 1}\mathrm{Der}_K(K[t^{\pm 1}])$.
-/
theorem wittAugOnePow_mem_augIdealDerivSubalgebra_pow (k : ℕ) :
    wittAugOnePow K k ∈ augIdealDerivSubalgebra K 1 (k + 1) (by omega) := by
  rw [wittAugOnePow_def, wittDerivOne_eq_single_smul_wittBasisDeriv, ← mul_smul]
  refine smul_wittBasisDeriv_mem_augIdealDerivSubalgebra (by omega) ?_ 0
  exact Ideal.mul_mem_right _ _
    (Ideal.pow_mem_pow (AddMonoidAlgebra.single_sub_one_mem_augIdealAtOne _) (k + 1))

/-- Every $y_k = (t - 1)^{k + 1} d_{-1}$ belongs to
$T' = \mathfrak{m}\,\mathrm{Der}_K(K[t^{\pm 1}])$. -/
theorem wittAugOnePow_mem_augIdealDerivSubalgebra (k : ℕ) :
    wittAugOnePow K k ∈ augIdealDerivSubalgebra K 1 1 le_rfl := by
  rw [mem_augIdealDerivSubalgebra_iff]
  intro i
  have hmem := (mem_augIdealDerivSubalgebra_iff.mp
    (wittAugOnePow_mem_augIdealDerivSubalgebra_pow K k)) i
  exact Ideal.pow_le_pow_right (by omega : 1 ≤ k + 1) hmem

/-- The generator $x_0 = (t - 1) d_{-1}$ belongs to
$T' = \mathfrak{m}\,\mathrm{Der}_K(K[t^{\pm 1}])$. -/
theorem wittAugOneGen_mem_augIdealDerivSubalgebra :
    wittAugOneGen K ∈ augIdealDerivSubalgebra K 1 1 le_rfl :=
  wittAugOnePow_zero K ▸ wittAugOnePow_mem_augIdealDerivSubalgebra K 0

/-- Adjoint bracket identity $[x_0, y_k] = k y_k$ in $\mathrm{Der}_K(K[t^{\pm 1}])$. -/
theorem lie_wittAugOneGen_wittAugOnePow (k : ℕ) :
    ⁅wittAugOneGen K, wittAugOnePow K k⁆ = (k : K) • wittAugOnePow K k := by
  rw [wittAugOneGen_def, wittAugOnePow_def]
  have h1 : (AddMonoidAlgebra.single (fun _ : Fin 1 ↦ (1 : ℤ)) (1 : K) - 1) •
      wittDerivOne (K := K) (-1) =
      (AddMonoidAlgebra.single (fun _ : Fin 1 ↦ (1 : ℤ)) (1 : K) - 1) ^ 1 •
        wittDerivOne (K := K) (-1) := by
    rw [pow_one]
  rw [h1, lie_pow_sub_one_smul_wittDerivOne le_rfl (by omega : 1 ≤ k + 1) (-1) (-1)]
  have hcoeff1 : (((k + 1 : ℕ) : ℤ) - (1 : ℕ) + (-1) - (-1) : ℤ) = (k : ℤ) := by
    push_cast; omega
  have hcoeff2 : (((k + 1 : ℕ) : ℤ) - (1 : ℕ) : ℤ) = (k : ℤ) := by
    push_cast; omega
  rw [hcoeff1, hcoeff2, Int.cast_natCast, ← smul_add]
  congr 1
  set u : LAlgOne K := AddMonoidAlgebra.single (fun _ : Fin 1 ↦ (1 : ℤ)) (1 : K) - 1
  have hexp1 : 1 + (k + 1) = (k + 1) + 1 := by omega
  simp only [hexp1, Nat.add_sub_cancel]
  rw [pow_succ, ← add_smul]
  have hfac : u ^ (k + 1) * u + u ^ (k + 1) =
      u ^ (k + 1) * AddMonoidAlgebra.single (fun _ : Fin 1 ↦ (1 : ℤ)) (1 : K) := by
    dsimp only [u]; ring
  rw [hfac, mul_smul, single_smul_wittDerivOne, one_smul]
  norm_num

variable {K} {M : Type*} [AddCommGroup M] [Module K M]
  [LieRingModule (augIdealDerivSubalgebra K 1 1 le_rfl) M]
  [LieModule K (augIdealDerivSubalgebra K 1 1 le_rfl) M]

/-- Module commutator intertwining $[x_0, [y_k, v]] - k [y_k, v] = [y_k, [x_0, v]]$ on any
$T'$-module $M$. -/
theorem lie_x₀_y_k (k : ℕ) (v : M) :
    ⁅(⟨wittAugOneGen K, wittAugOneGen_mem_augIdealDerivSubalgebra K⟩ :
        augIdealDerivSubalgebra K 1 1 le_rfl),
      ⁅(⟨wittAugOnePow K k, wittAugOnePow_mem_augIdealDerivSubalgebra K k⟩ :
          augIdealDerivSubalgebra K 1 1 le_rfl), v⁆⁆ -
      (k : K) • ⁅(⟨wittAugOnePow K k, wittAugOnePow_mem_augIdealDerivSubalgebra K k⟩ :
          augIdealDerivSubalgebra K 1 1 le_rfl), v⁆ =
    ⁅(⟨wittAugOnePow K k, wittAugOnePow_mem_augIdealDerivSubalgebra K k⟩ :
        augIdealDerivSubalgebra K 1 1 le_rfl),
      ⁅(⟨wittAugOneGen K, wittAugOneGen_mem_augIdealDerivSubalgebra K⟩ :
          augIdealDerivSubalgebra K 1 1 le_rfl), v⁆⁆ := by
  let x₀ : augIdealDerivSubalgebra K 1 1 le_rfl :=
    ⟨wittAugOneGen K, wittAugOneGen_mem_augIdealDerivSubalgebra K⟩
  let yk : augIdealDerivSubalgebra K 1 1 le_rfl :=
    ⟨wittAugOnePow K k, wittAugOnePow_mem_augIdealDerivSubalgebra K k⟩
  have hbr : ⁅x₀, yk⁆ = (k : K) • yk := Subtype.ext (lie_wittAugOneGen_wittAugOnePow K k)
  change ⁅x₀, ⁅yk, v⁆⁆ - (k : K) • ⁅yk, v⁆ = ⁅yk, ⁅x₀, v⁆⁆
  rw [leibniz_lie, hbr, smul_lie, add_sub_cancel_left]

/-- Polynomial intertwining identity $f(x_0 - k) \cdot (y_k \cdot v) = y_k \cdot (f(x_0) \cdot v)$
for every $f \in K[X]$, $k \in \mathbb{N}$, and $v \in M$. -/
theorem aeval_sub_lie_y_k (f : Polynomial K) (k : ℕ) (v : M) :
    Polynomial.aeval
      (LieModule.toEnd K (augIdealDerivSubalgebra K 1 1 le_rfl) M
          ⟨wittAugOneGen K, wittAugOneGen_mem_augIdealDerivSubalgebra K⟩ -
        algebraMap K (Module.End K M) (k : K)) f
      ⁅(⟨wittAugOnePow K k, wittAugOnePow_mem_augIdealDerivSubalgebra K k⟩ :
          augIdealDerivSubalgebra K 1 1 le_rfl), v⁆ =
    ⁅(⟨wittAugOnePow K k, wittAugOnePow_mem_augIdealDerivSubalgebra K k⟩ :
        augIdealDerivSubalgebra K 1 1 le_rfl),
      Polynomial.aeval
        (LieModule.toEnd K (augIdealDerivSubalgebra K 1 1 le_rfl) M
          ⟨wittAugOneGen K, wittAugOneGen_mem_augIdealDerivSubalgebra K⟩) f v⁆ := by
  set T : Module.End K M :=
    LieModule.toEnd K (augIdealDerivSubalgebra K 1 1 le_rfl) M
      ⟨wittAugOneGen K, wittAugOneGen_mem_augIdealDerivSubalgebra K⟩
  set yk : augIdealDerivSubalgebra K 1 1 le_rfl :=
    ⟨wittAugOnePow K k, wittAugOnePow_mem_augIdealDerivSubalgebra K k⟩
  have hstep : ∀ w : M, (T - algebraMap K (Module.End K M) (k : K)) ⁅yk, w⁆ = ⁅yk, T w⁆ :=
    fun w ↦ lie_x₀_y_k k w
  have hpow : ∀ (n : ℕ) (w : M),
      ((T - algebraMap K (Module.End K M) (k : K)) ^ n) ⁅yk, w⁆ = ⁅yk, (T ^ n) w⁆ := by
    intro n
    induction n with
    | zero => intro w; simp
    | succ n ih =>
      intro w
      simp only [pow_succ, mul_apply_eq_comp, ih, hstep]
  induction f using Polynomial.induction_on' with
  | add p q hp hq =>
    simp only [_root_.map_add, LinearMap.add_apply, hp, hq, lie_add]
  | monomial n c =>
    rw [Polynomial.aeval_monomial, Polynomial.aeval_monomial, Algebra.algebraMap_eq_smul_one,
      mul_apply_eq_comp, LinearMap.smul_apply, one_apply_eq_self, hpow,
      mul_apply_eq_comp, LinearMap.smul_apply, one_apply_eq_self, lie_smul]

end Intertwining

end Derivation

namespace Polynomial

/-- Over a field `K` of characteristic zero, any nonzero polynomial `f : Polynomial K` is coprime
to all sufficiently large integer shifts `f(X - l)`. -/
theorem exists_forall_gt_isCoprime_comp_X_sub_C_natCast {K : Type*} [Field K] [CharZero K]
    {f : Polynomial K} (hf : f ≠ 0) :
    ∃ k : ℕ, ∀ l > k, IsCoprime f (f.comp (Polynomial.X - Polynomial.C (l : K))) := by
  classical
  let L := AlgebraicClosure K
  let fL : Polynomial L := f.map (algebraMap K L)
  have hfL : fL ≠ 0 := Polynomial.map_ne_zero hf
  let S : Finset L := fL.roots.toFinset
  let diffs : Finset L := (S ×ˢ S).image (fun p ↦ p.1 - p.2)
  have hfin : {l : ℕ | ((l : ℕ) : L) ∈ diffs}.Finite :=
    diffs.finite_toSet.preimage Nat.cast_injective.injOn
  refine ⟨hfin.toFinset.sup id, fun l hl ↦ ?_⟩
  by_contra hnc
  let q := f.comp (Polynomial.X - Polynomial.C (l : K))
  have hd_not_unit : ¬ IsUnit (EuclideanDomain.gcd f q) := by
    rintro ⟨u, hu⟩
    refine hnc ⟨(u⁻¹ : (Polynomial K)ˣ).val * EuclideanDomain.gcdA f q,
      (u⁻¹ : (Polynomial K)ˣ).val * EuclideanDomain.gcdB f q, ?_⟩
    have hbez : (EuclideanDomain.gcd f q : Polynomial K) =
        f * EuclideanDomain.gcdA f q + q * EuclideanDomain.gcdB f q :=
      EuclideanDomain.gcd_eq_gcd_ab f q
    dsimp only [q] at hu hbez ⊢
    set p := f.comp (Polynomial.X - Polynomial.C (l : K))
    calc
      (u⁻¹ : (Polynomial K)ˣ).val * EuclideanDomain.gcdA f p * f +
          (u⁻¹ : (Polynomial K)ˣ).val * EuclideanDomain.gcdB f p * p
        = (u⁻¹ : (Polynomial K)ˣ).val *
            (f * EuclideanDomain.gcdA f p + p * EuclideanDomain.gcdB f p) := by ring
      _ = (u⁻¹ : (Polynomial K)ˣ).val * (u : Polynomial K) := by rw [← hbez, ← hu]
      _ = 1 := Units.inv_mul u
  have hd_ne : EuclideanDomain.gcd f q ≠ 0 := by
    intro h0
    exact hf (EuclideanDomain.gcd_eq_zero_iff.mp h0).1
  obtain ⟨g, hg_irr, hg_dvd⟩ := WfDvdMonoid.exists_irreducible_factor hd_not_unit hd_ne
  have hg_f : g ∣ f := dvd_trans hg_dvd (EuclideanDomain.gcd_dvd_left _ _)
  have hg_fl : g ∣ q := dvd_trans hg_dvd (EuclideanDomain.gcd_dvd_right _ _)
  let gL : Polynomial L := g.map (algebraMap K L)
  have hgL_deg : gL.degree ≠ 0 := by
    have hpos : 0 < g.degree := Polynomial.degree_pos_of_irreducible hg_irr
    rw [Polynomial.degree_map]
    exact ne_of_gt hpos
  obtain ⟨α, hα⟩ := IsAlgClosed.exists_root gL hgL_deg
  have hα_f : α ∈ S := by
    rw [Multiset.mem_toFinset, Polynomial.mem_roots hfL, Polynomial.IsRoot]
    have hdvdL : gL ∣ fL := Polynomial.map_dvd (algebraMap K L) hg_f
    obtain ⟨r, hr⟩ := hdvdL
    rw [hr, Polynomial.eval_mul, hα, zero_mul]
  have hα_fl : α - (l : L) ∈ S := by
    rw [Multiset.mem_toFinset, Polynomial.mem_roots hfL, Polynomial.IsRoot]
    have hdvdL : gL ∣ q.map (algebraMap K L) := Polynomial.map_dvd (algebraMap K L) hg_fl
    dsimp only [q] at hdvdL
    rw [Polynomial.map_comp, Polynomial.map_sub, Polynomial.map_X, Polynomial.map_C,
      map_natCast] at hdvdL
    obtain ⟨r, hr⟩ := hdvdL
    have hev : (fL.comp (Polynomial.X - Polynomial.C (l : L))).eval α = 0 := by
      rw [hr, Polynomial.eval_mul, hα, zero_mul]
    simpa [Polynomial.eval_comp] using hev
  have hl_mem : l ∈ hfin.toFinset := by
    rw [Set.Finite.mem_toFinset, Set.mem_ofPred_eq]
    refine Finset.mem_image.mpr ⟨(α, α - (l : L)), Finset.mem_product.mpr ⟨hα_f, hα_fl⟩, ?_⟩
    ring
  have hle : l ≤ hfin.toFinset.sup id := Finset.le_sup (f := id) hl_mem
  omega

end Polynomial

namespace Derivation

section FiniteJetAndIrreducible

/-- Commutator identity in $\mathfrak{m}\mathrm{Der}_K(K[t^{\pm 1}])$:
$[(t - 1)^{l+2} d_{-1}, (t - 1) d_i] - [(t - 1)^{l+1} d_{-1}, (t - 1)^2 d_i] =
  -2 (t - 1)^{l+2} d_i$. -/
theorem lie_pow_sub_one_smul_wittDerivOne_comm (K : Type*) [CommRing K] (l : ℕ) (i : ℤ) :
    ⁅(AddMonoidAlgebra.single (fun _ : Fin 1 ↦ (1 : ℤ)) (1 : K) - 1) ^ (l + 2) •
        wittDerivOne (K := K) (-1),
      (AddMonoidAlgebra.single (fun _ : Fin 1 ↦ (1 : ℤ)) (1 : K) - 1) •
        wittDerivOne (K := K) i⁆ -
    ⁅(AddMonoidAlgebra.single (fun _ : Fin 1 ↦ (1 : ℤ)) (1 : K) - 1) ^ (l + 1) •
        wittDerivOne (K := K) (-1),
      (AddMonoidAlgebra.single (fun _ : Fin 1 ↦ (1 : ℤ)) (1 : K) - 1) ^ 2 •
        wittDerivOne (K := K) i⁆ =
    (-2 : K) •
      ((AddMonoidAlgebra.single (fun _ : Fin 1 ↦ (1 : ℤ)) (1 : K) - 1) ^ (l + 2) •
        wittDerivOne (K := K) i) := by
  have h1 : (AddMonoidAlgebra.single (fun _ : Fin 1 ↦ (1 : ℤ)) (1 : K) - 1) •
      wittDerivOne (K := K) i =
      (AddMonoidAlgebra.single (fun _ : Fin 1 ↦ (1 : ℤ)) (1 : K) - 1) ^ 1 •
        wittDerivOne (K := K) i := by
    rw [pow_one]
  rw [h1, lie_pow_sub_one_smul_wittDerivOne (by omega : 1 ≤ l + 2) le_rfl (-1) i,
    lie_pow_sub_one_smul_wittDerivOne (by omega : 1 ≤ l + 1) (by omega : 1 ≤ 2) (-1) i]
  have he : l + 1 + 2 = (l + 2) + 1 := by omega
  simp only [he, Nat.add_sub_cancel, Int.cast_sub, Int.cast_add, Int.cast_natCast, Int.cast_neg,
    Int.cast_one]
  rw [add_sub_add_comm, ← sub_smul, ← sub_smul]
  set u : LAlgOne K := AddMonoidAlgebra.single (fun _ : Fin 1 ↦ (1 : ℤ)) (1 : K) - 1
  have hfac : u ^ ((l + 2) + 1) + u ^ (l + 2) =
      u ^ (l + 2) * AddMonoidAlgebra.single (fun _ : Fin 1 ↦ (1 : ℤ)) (1 : K) := by
    rw [pow_succ]; dsimp only [u]; ring
  have hc1 : ((1 : ℕ) : K) - (((l + 2 : ℕ) : K)) + (i : K) - -(1 : K) -
      (((2 : ℕ) : K) - (((l + 1 : ℕ) : K)) + (i : K) - -(1 : K)) = (-2 : K) := by
    push_cast; ring
  have hc2 : ((1 : ℕ) : K) - (((l + 2 : ℕ) : K)) -
      (((2 : ℕ) : K) - (((l + 1 : ℕ) : K))) = (-2 : K) := by
    push_cast; ring
  rw [hc1, hc2, ← smul_add, ← add_smul, hfac, mul_smul, single_smul_wittDerivOne, one_smul]
  congr 1; congr 1; congr 1; ring

/-- Every derived power of $\mathfrak{m}^2 \mathrm{Der}_K(K[t^{\pm 1}])$ is contained in the
corresponding augmentation ideal power. -/
theorem derivedSeriesOfIdeal_augIdealDerivIdeal_two_le (K : Type*) [CommRing K] (m : ℕ) :
    LieAlgebra.derivedSeriesOfIdeal K (augIdealDerivSubalgebra K 1 1 le_rfl) m
        (augIdealDerivIdeal K 1 2 (by omega)) ≤
      augIdealDerivIdeal K 1 (m + 2) (by omega) := by
  induction m with
  | zero =>
    rw [LieAlgebra.derivedSeriesOfIdeal_zero]
  | succ m ih =>
    rw [LieAlgebra.derivedSeriesOfIdeal_succ]
    refine (le_trans ?_
      (lie_augIdealDerivIdeal_le K 1 (m + 2) (m + 2) (by omega) (by omega))).trans ?_
    · rw [LieSubmodule.lie_le_iff]
      exact fun _ hx _ hy ↦ LieSubmodule.lie_mem_lie (ih hx) (ih hy)
    · intro x hx
      rw [mem_augIdealDerivIdeal_iff, mem_augIdealDerivSubalgebra_iff] at hx ⊢
      intro i
      exact Ideal.pow_le_pow_right (by omega : m + 1 + 2 ≤ m + 2 + (m + 2) - 1) (hx i)

section Representations

variable {K M : Type*} [Field K] [CharZero K] [AddCommGroup M] [Module K M]
  [FiniteDimensional K M] [LieRingModule (augIdealDerivSubalgebra K 1 1 le_rfl) M]
  [LieModule K (augIdealDerivSubalgebra K 1 1 le_rfl) M]

/-- On any finite-dimensional $T'$-module $M$ over a field `K` of characteristic zero, the
elements $y_l = (t - 1)^{l+1} d_{-1}$ annihilate $M$ for all sufficiently large $l$. -/
theorem exists_forall_lie_y_k_eq_zero :
    ∃ k : ℕ, ∀ l > k, ∀ v : M,
      ⁅(⟨wittAugOnePow K l, wittAugOnePow_mem_augIdealDerivSubalgebra K l⟩ :
          augIdealDerivSubalgebra K 1 1 le_rfl), v⁆ = 0 := by
  let L := augIdealDerivSubalgebra K 1 1 le_rfl
  let x₀ : L := ⟨wittAugOneGen K, wittAugOneGen_mem_augIdealDerivSubalgebra K⟩
  let T : Module.End K M := LieModule.toEnd K L M x₀
  let f : Polynomial K := T.charpoly
  obtain ⟨k, hk⟩ := Polynomial.exists_forall_gt_isCoprime_comp_X_sub_C_natCast
    (LinearMap.charpoly_monic T).ne_zero
  refine ⟨k, fun l hl v ↦ ?_⟩
  let g : Polynomial K := f.comp (Polynomial.X - Polynomial.C (l : K))
  obtain ⟨a, b, hab⟩ := hk l hl
  have hTf : Polynomial.aeval T f = 0 := LinearMap.aeval_self_charpoly T
  have hTg_eq : Polynomial.aeval (T - algebraMap K (Module.End K M) (l : K)) f =
      Polynomial.aeval T g := by
    dsimp only [g]
    rw [Polynomial.aeval_comp, map_sub, Polynomial.aeval_X, Polynomial.aeval_C]
  have hinv : Polynomial.aeval T b * Polynomial.aeval T g = 1 := by
    have h1 := congrArg (Polynomial.aeval T) hab
    rw [map_add, map_mul, map_mul, map_one, hTf, mul_zero, zero_add] at h1
    exact h1
  let yl : L := ⟨wittAugOnePow K l, wittAugOnePow_mem_augIdealDerivSubalgebra K l⟩
  have hzero : Polynomial.aeval T g ⁅yl, v⁆ = 0 := by
    rw [← hTg_eq, aeval_sub_lie_y_k f l v, hTf, LinearMap.zero_apply, lie_zero]
  calc
    ⁅yl, v⁆ = (1 : Module.End K M) ⁅yl, v⁆ := (one_apply_eq_self _).symm
    _ = (Polynomial.aeval T b * Polynomial.aeval T g) ⁅yl, v⁆ := by rw [hinv]
    _ = Polynomial.aeval T b (Polynomial.aeval T g ⁅yl, v⁆) := mul_apply_eq_comp _ _ _
    _ = 0 := by rw [hzero, _root_.map_zero]

/-- On any finite-dimensional $T'$-module $M$ over a field `K` of characteristic zero, there exists
$k_0 \in \mathbb{N}$ such that $\mathfrak{m}^{k_0 + 1} \mathrm{Der}_K(K[t^{\pm 1}]) \cdot M = 0$.
-/
theorem exists_forall_mem_augIdealDerivIdeal_lie_eq_zero :
    ∃ k₀ : ℕ, ∀ x ∈ augIdealDerivIdeal K 1 (k₀ + 1) (by omega), ∀ v : M, ⁅x, v⁆ = 0 := by
  let L := augIdealDerivSubalgebra K 1 1 le_rfl
  obtain ⟨k, hk⟩ := exists_forall_lie_y_k_eq_zero (K := K) (M := M)
  let u : LAlgOne K := AddMonoidAlgebra.single (fun _ : Fin 1 ↦ (1 : ℤ)) (1 : K) - 1
  have hu_mem : u ∈ AddMonoidAlgebra.augIdealAtOne K 1 :=
    AddMonoidAlgebra.single_sub_one_mem_augIdealAtOne _
  have hpow_mem : ∀ (p : ℕ) (i : ℤ), 1 ≤ p → u ^ p • wittDerivOne (K := K) i ∈ L := by
    intro p i hp
    rw [wittDerivOne_eq_single_smul_wittBasisDeriv, ← mul_smul]
    refine smul_wittBasisDeriv_mem_augIdealDerivSubalgebra le_rfl ?_ 0
    rw [pow_one]
    exact Ideal.mul_mem_right _ _
      (Ideal.pow_le_self (by omega : p ≠ 0) (Ideal.pow_mem_pow hu_mem p))
  have hbasis_ann : ∀ (i : ℤ) (v : M),
      ⁅(⟨u ^ ((k + 1) + 2) • wittDerivOne (K := K) i,
          hpow_mem ((k + 1) + 2) i (by omega)⟩ : L), v⁆ = 0 := by
    intro i v
    let d1 : L := ⟨u • wittDerivOne (K := K) i,
      by simpa only [pow_one] using hpow_mem 1 i le_rfl⟩
    let d2 : L := ⟨u ^ 2 • wittDerivOne (K := K) i, hpow_mem 2 i (by omega)⟩
    let yk1 : L := ⟨wittAugOnePow K (k + 1), wittAugOnePow_mem_augIdealDerivSubalgebra K (k + 1)⟩
    let yk2 : L := ⟨wittAugOnePow K (k + 2), wittAugOnePow_mem_augIdealDerivSubalgebra K (k + 2)⟩
    let target : L :=
      ⟨u ^ ((k + 1) + 2) • wittDerivOne (K := K) i, hpow_mem ((k + 1) + 2) i (by omega)⟩
    have hcomm : ⁅yk2, d1⁆ - ⁅yk1, d2⁆ = (-2 : K) • target := by
      apply Subtype.ext
      exact lie_pow_sub_one_smul_wittDerivOne_comm K (k + 1) i
    have hann1 : ∀ w : M, ⁅yk1, w⁆ = 0 := hk (k + 1) (by omega)
    have hann2 : ∀ w : M, ⁅yk2, w⁆ = 0 := hk (k + 2) (by omega)
    have hzero : ⁅(-2 : K) • target, v⁆ = 0 := by
      rw [← hcomm, sub_lie, lie_lie, lie_lie, hann1, hann1, hann2, hann2]
      simp
    rw [smul_lie] at hzero
    have hne : (-2 : K) ≠ 0 := neg_ne_zero.mpr two_ne_zero
    calc
      ⁅target, v⁆ = (-2 : K)⁻¹ • ((-2 : K) • ⁅target, v⁆) := (inv_smul_smul₀ hne _).symm
      _ = 0 := by rw [hzero, smul_zero]
  refine ⟨k + 2, fun x hx v ↦ ?_⟩
  let m := (k + 2) + 1
  have hm_eq : m = (k + 1) + 2 := by omega
  let annL : Submodule K L :=
    { carrier := {y : L | ⁅y, v⁆ = 0}
      zero_mem' := zero_lie v
      add_mem' := fun {a b} ha hb ↦ by change ⁅a + b, v⁆ = 0; rw [add_lie, ha, hb, add_zero]
      smul_mem' := fun c {a} ha ↦ by change ⁅c • a, v⁆ = 0; rw [smul_lie, ha, smul_zero] }
  let annSub : Submodule K (WDerOne K) := annL.map L.incl.toLinearMap
  have hmem_iff : ∀ y : L, (y : WDerOne K) ∈ annSub ↔ ⁅y, v⁆ = 0 := by
    intro y
    rw [Submodule.mem_map]
    refine ⟨?_, fun hy ↦ ⟨y, hy, rfl⟩⟩
    rintro ⟨y', hy', hEq⟩
    have hy_eq : y' = y := Subtype.ext hEq
    rwa [← hy_eq]
  rw [← hmem_iff x]
  have hx' : (x : WDerOne K) ∈ (augIdealDerivSubalgebra K 1 m (by omega)).toSubmodule :=
    mem_augIdealDerivIdeal_iff.mp hx
  rw [toSubmodule_augIdealDerivSubalgebra] at hx'
  have haug_span : AddMonoidAlgebra.augIdealAtOne K 1 ^ m = Ideal.span {u ^ m} := by
    have hpi : (Pi.single 0 1 : Fin 1 → ℤ) = fun _ : Fin 1 ↦ (1 : ℤ) := by
      ext j; rw [Fin.eq_zero j, Pi.single_eq_same]
    rw [AddMonoidAlgebra.augIdealAtOne_eq_span,
      show Set.range (fun j : Fin 1 ↦
          AddMonoidAlgebra.single (Pi.single j 1 : Fin 1 → ℤ) (1 : K) - 1) = {u} by
        ext z
        simp only [Set.mem_range, Set.mem_singleton_iff]
        refine ⟨?_, fun hz ↦ ⟨0, by subst hz; rw [hpi]⟩⟩
        rintro ⟨j, rfl⟩
        rw [Fin.eq_zero j, hpi],
      Ideal.span_singleton_pow]
  generalize (x : WDerOne K) = δ at hx' ⊢
  induction hx' using Submodule.span_induction with
  | mem _ h =>
    rcases h with ⟨f, hf, j, rfl⟩
    rw [Fin.eq_zero j]
    have hw0 : wittBasisDeriv (K := K) 0 0 = wittDerivOne 0 := (wittDerivOne_def 0).symm
    rw [hw0]
    rw [haug_span, Ideal.mem_span_singleton] at hf
    obtain ⟨g, rfl⟩ := hf
    induction g using AddMonoidAlgebra.induction_linear with
    | zero => simp
    | add a b ha hb =>
      rw [mul_add, add_smul]
      exact annSub.add_mem ha hb
    | single s c =>
      have hs : s = fun _ : Fin 1 ↦ s 0 := by ext i; rw [Fin.eq_zero i]
      have hsingle : AddMonoidAlgebra.single s c =
          c • AddMonoidAlgebra.single (fun _ : Fin 1 ↦ s 0) (1 : K) := by
        rw [hs, AddMonoidAlgebra.smul_single, smul_eq_mul, mul_one]
      rw [hsingle, mul_smul_comm, smul_assoc]
      refine annSub.smul_mem c ?_
      rw [mul_smul, single_smul_wittDerivOne, one_smul, add_zero]
      have hmemL : u ^ m • wittDerivOne (K := K) (s 0) ∈ L := hpow_mem m (s 0) (by omega)
      change ((⟨u ^ m • wittDerivOne (K := K) (s 0), hmemL⟩ : L) : WDerOne K) ∈ annSub
      rw [hmem_iff]
      have h1 : (⟨u ^ m • wittDerivOne (K := K) (s 0), hmemL⟩ : L) =
          ⟨u ^ ((k + 1) + 2) • wittDerivOne (K := K) (s 0),
            hpow_mem ((k + 1) + 2) (s 0) (by omega)⟩ :=
        Subtype.ext (congrArg (fun n ↦ u ^ n • wittDerivOne (K := K) (s 0)) hm_eq)
      rw [h1]
      exact hbasis_ann (s 0) v
  | zero => exact annSub.zero_mem
  | add _ _ _ _ ha hb => exact annSub.add_mem ha hb
  | smul c _ _ ha => exact annSub.smul_mem c ha

/-- Over an algebraically closed field `K` of characteristic zero,
$\mathfrak{m}^2 \mathrm{Der}_K(K[t^{\pm 1}])$ annihilates every finite-dimensional irreducible
$\mathfrak{m}\mathrm{Der}_K(K[t^{\pm 1}])$-module $M$. -/
theorem forall_mem_augIdealDerivIdeal_two_lie_eq_zero [IsAlgClosed K]
    [LieModule.IsIrreducible K (augIdealDerivSubalgebra K 1 1 le_rfl) M] :
    ∀ x ∈ augIdealDerivIdeal K 1 2 (by omega), ∀ v : M, ⁅x, v⁆ = 0 := by
  let L := augIdealDerivSubalgebra K 1 1 le_rfl
  let I : LieIdeal K L := augIdealDerivIdeal K 1 2 (by omega)
  obtain ⟨k₀, hk₀⟩ := exists_forall_mem_augIdealDerivIdeal_lie_eq_zero (K := K) (M := M)
  have hker : LieAlgebra.derivedSeriesOfIdeal K L k₀ I ≤ LieModule.ker K L M := by
    intro x hx
    rw [LieModule.mem_ker]
    intro v
    have hx' : x ∈ augIdealDerivIdeal K 1 (k₀ + 2) (by omega) :=
      derivedSeriesOfIdeal_augIdealDerivIdeal_two_le K k₀ hx
    have hx'' : x ∈ augIdealDerivIdeal K 1 (k₀ + 1) (by omega) := by
      rw [mem_augIdealDerivIdeal_iff, mem_augIdealDerivSubalgebra_iff]
      intro i
      exact Ideal.pow_le_pow_right (by omega : k₀ + 1 ≤ k₀ + 2)
        ((mem_augIdealDerivSubalgebra_iff.mp (mem_augIdealDerivIdeal_iff.mp hx')) i)
    exact hk₀ x hx'' v
  intro x hx v
  exact LieModule.lie_eq_zero_of_mem_le_derivedSeries_of_derivedSeriesOfIdeal_le_ker
    (augIdealDerivIdeal_two_le_derivedSeries K 1) hker hx v

end Representations

end FiniteJetAndIrreducible

end Derivation
