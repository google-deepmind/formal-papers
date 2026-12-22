module

public import Mathlib.Analysis.Normed.Operator.Basic
public import Mathlib.Analysis.SpecialFunctions.Pow.Real
public import Mathlib.Basic.Real.Sign

/-!
# Two-Sided Discrete-Time Nonautonomous Linear Systems and Growth Rates

Foundational infrastructure for two-sided discrete-time nonautonomous linear systems
$x_{k+1} = A_k x_k$ ($k \in \mathbb{Z}$) on real normed spaces: non-decreasing two-sided
discrete growth rates on $\mathbb{Z}$, invertible two-sided discrete evolution families, uniform
$\mu$-dichotomies, $\mu$-bounded growth, $(\mu, \gamma)$-weighted systems, and the extended
dichotomy spectrum $\Sigma_{\mu\mathrm{D}}(\Phi) \subseteq [-\infty, +\infty]$.

## Main declarations

- `Dynamics.IsTwoSidedDiscreteGrowthRate`, `Dynamics.symmDiscreteGrowthRate`,
  `Dynamics.discreteExpZRate`, `Dynamics.not_isTwoSidedDiscreteGrowthRate_const_one`:
  two-sided non-decreasing discrete growth rates $\mu : \mathbb{Z} \to (0, \infty)$ with
  $\mu(0) = 1$, $\lim_{k\to+\infty}\mu(k)=+\infty$, and $\lim_{k\to-\infty}\mu(k)=0$.
- `Dynamics.IsInvertibleDiscreteZEvol`, `Dynamics.discreteZEvol`, `Dynamics.IsInvariantZProj`,
  `Dynamics.scalarDiscreteEquiv`: invertible two-sided discrete evolution families on $\mathbb{Z}$,
  construction from continuous linear automorphisms $A : \mathbb{Z} \to E \simeq_L[\mathbb{R}] E$,
  and invariant projections.
- `Dynamics.HasDiscreteZMuDichotomyWith`, `Dynamics.HasDiscreteZMuDichotomy`,
  `Dynamics.HasDiscreteZMuGrowthWith`, `Dynamics.HasDiscreteZMuGrowth`,
  `Dynamics.discreteZWeightedEvol`, `Dynamics.HasDiscreteZExtendedDichotomy`,
  `Dynamics.discreteZResolvent`, `Dynamics.discreteZSpectrum`,
  `Dynamics.discreteZFiniteResolvent`, `Dynamics.discreteZFiniteSpectrum`:
  uniform discrete $\mu$-dichotomy, $\mu$-bounded growth, $(\mu,\gamma)$-weighted evolution
  families, and the extended dichotomy spectrum in $\mathrm{EReal}$.

## References

* Néstor Jara, Claudio A. Gallegos, *The interplay of $μ$-dichotomy, bounded growth, and
  spectral properties via growth rate comparisons*, arXiv:2507.21940 (2025) (source licensed
  under CC BY 4.0).
-/

public section

open Filter Function Set
open scoped Topology

namespace Dynamics

/-! ### 1. Two-sided discrete growth rates on `ℤ` -/

section TwoSidedDiscreteGrowthRate

/-- A sequence `μ : ℤ → ℝ` is a two-sided discrete growth rate if it is everywhere positive,
non-decreasing, satisfies `μ 0 = 1`, `μ k → +∞` as `k → +∞`, and `μ k → 0` as `k → -∞`. -/
@[expose] def IsTwoSidedDiscreteGrowthRate (μ : ℤ → ℝ) : Prop :=
  (∀ k : ℤ, 0 < μ k) ∧ μ 0 = 1 ∧ Monotone μ ∧
    Tendsto μ atTop atTop ∧ Tendsto μ atBot (𝓝 0)

lemma isTwoSidedDiscreteGrowthRate_def (μ : ℤ → ℝ) :
    IsTwoSidedDiscreteGrowthRate μ =
      ((∀ k : ℤ, 0 < μ k) ∧ μ 0 = 1 ∧ Monotone μ ∧
        Tendsto μ atTop atTop ∧ Tendsto μ atBot (𝓝 0)) := rfl

@[grind =]
lemma isTwoSidedDiscreteGrowthRate_iff {μ : ℤ → ℝ} :
    IsTwoSidedDiscreteGrowthRate μ ↔
      (∀ k : ℤ, 0 < μ k) ∧ μ 0 = 1 ∧ Monotone μ ∧
        Tendsto μ atTop atTop ∧ Tendsto μ atBot (𝓝 0) := Iff.rfl

namespace IsTwoSidedDiscreteGrowthRate

variable {μ : ℤ → ℝ}

lemma pos (hμ : IsTwoSidedDiscreteGrowthRate μ) (k : ℤ) : 0 < μ k := hμ.1 k

lemma ne_zero (hμ : IsTwoSidedDiscreteGrowthRate μ) (k : ℤ) : μ k ≠ 0 := (hμ.pos k).ne'

lemma apply_zero (hμ : IsTwoSidedDiscreteGrowthRate μ) : μ 0 = 1 := hμ.2.1

lemma monotone (hμ : IsTwoSidedDiscreteGrowthRate μ) : Monotone μ := hμ.2.2.1

lemma tendsto_atTop (hμ : IsTwoSidedDiscreteGrowthRate μ) : Tendsto μ atTop atTop := hμ.2.2.2.1

lemma tendsto_atBot (hμ : IsTwoSidedDiscreteGrowthRate μ) : Tendsto μ atBot (𝓝 0) := hμ.2.2.2.2

lemma le_of_le (hμ : IsTwoSidedDiscreteGrowthRate μ) {m n : ℤ} (h : m ≤ n) : μ m ≤ μ n :=
  hμ.monotone h

lemma one_le_of_nonneg (hμ : IsTwoSidedDiscreteGrowthRate μ) {k : ℤ} (hk : 0 ≤ k) :
    1 ≤ μ k := by
  simpa only [hμ.apply_zero] using hμ.le_of_le hk

lemma le_one_of_nonpos (hμ : IsTwoSidedDiscreteGrowthRate μ) {k : ℤ} (hk : k ≤ 0) :
    μ k ≤ 1 := by
  simpa only [hμ.apply_zero] using hμ.le_of_le hk

lemma div_pos (hμ : IsTwoSidedDiscreteGrowthRate μ) (k n : ℤ) : 0 < μ k / μ n :=
  _root_.div_pos (hμ.pos k) (hμ.pos n)

lemma one_le_div (hμ : IsTwoSidedDiscreteGrowthRate μ) {k n : ℤ} (hnk : n ≤ k) :
    1 ≤ μ k / μ n :=
  (_root_.one_le_div (hμ.pos n)).mpr (hμ.le_of_le hnk)

lemma div_le_one (hμ : IsTwoSidedDiscreteGrowthRate μ) {k n : ℤ} (hkn : k ≤ n) :
    μ k / μ n ≤ 1 :=
  (_root_.div_le_one (hμ.pos n)).mpr (hμ.le_of_le hkn)

end IsTwoSidedDiscreteGrowthRate

/-- Symmetric two-sided extension of a half-line sequence `ν : ℕ → ℝ`, given by `ν k.toNat` for
`0 ≤ k` and `(ν (-k).toNat)⁻¹` for `k < 0`. -/
@[expose] noncomputable def symmDiscreteGrowthRate (ν : ℕ → ℝ) (k : ℤ) : ℝ :=
  if 0 ≤ k then ν k.toNat else (ν (-k).toNat)⁻¹

lemma symmDiscreteGrowthRate_def (ν : ℕ → ℝ) (k : ℤ) :
    symmDiscreteGrowthRate ν k =
      if 0 ≤ k then ν k.toNat else (ν (-k).toNat)⁻¹ := rfl

@[simp, grind =]
lemma symmDiscreteGrowthRate_of_nonneg (ν : ℕ → ℝ) {k : ℤ} (hk : 0 ≤ k) :
    symmDiscreteGrowthRate ν k = ν k.toNat := by
  simp [symmDiscreteGrowthRate_def, hk]

@[simp, grind =]
lemma symmDiscreteGrowthRate_of_neg (ν : ℕ → ℝ) {k : ℤ} (hk : k < 0) :
    symmDiscreteGrowthRate ν k = (ν (-k).toNat)⁻¹ := by
  simp [symmDiscreteGrowthRate_def, not_le.mpr hk]

/-- If `ν 0 = 1`, `ν` is monotone, and `ν n → +∞`, then `symmDiscreteGrowthRate ν` is a
two-sided discrete growth rate. -/
theorem isTwoSidedDiscreteGrowthRate_symmDiscreteGrowthRate {ν : ℕ → ℝ} (h0 : ν 0 = 1)
    (hmono : Monotone ν) (htop : Tendsto ν atTop atTop) :
    IsTwoSidedDiscreteGrowthRate (symmDiscreteGrowthRate ν) := by
  have hge1 : ∀ n : ℕ, 1 ≤ ν n := fun n ↦ h0 ▸ hmono (Nat.zero_le n)
  have hpos : ∀ n : ℕ, 0 < ν n := fun n ↦ lt_of_lt_of_le zero_lt_one (hge1 n)
  refine ⟨fun k ↦ ?_, by simp [h0], fun m n hmn ↦ ?_, ?_, ?_⟩
  · by_cases hk : 0 ≤ k
    · rw [symmDiscreteGrowthRate_of_nonneg ν hk]; exact hpos _
    · rw [symmDiscreteGrowthRate_of_neg ν (not_le.mp hk)]; exact inv_pos.mpr (hpos _)
  · by_cases hm : 0 ≤ m
    · have hn : 0 ≤ n := hm.trans hmn
      rw [symmDiscreteGrowthRate_of_nonneg ν hm, symmDiscreteGrowthRate_of_nonneg ν hn]
      exact hmono (Int.toNat_le_toNat hmn)
    · rw [not_le] at hm; rw [symmDiscreteGrowthRate_of_neg ν hm]
      by_cases hn : 0 ≤ n
      · rw [symmDiscreteGrowthRate_of_nonneg ν hn]
        exact (inv_le_one_of_one_le₀ (hge1 _)).trans (hge1 _)
      · rw [not_le] at hn; rw [symmDiscreteGrowthRate_of_neg ν hn]
        exact (inv_anti₀ (hpos _) (hmono (Int.toNat_le_toNat (neg_le_neg hmn))))
  · have hto : Tendsto (fun k : ℤ ↦ k.toNat) atTop atTop :=
      tendsto_atTop_atTop.mpr fun N ↦ ⟨(N : ℤ), fun k hk ↦ by
        have h1 : ((N : ℤ).toNat) ≤ k.toNat := Int.toNat_le_toNat hk
        simpa using h1⟩
    exact (htop.comp hto).congr'
      ((eventually_ge_atTop (0 : ℤ)).mono fun k hk ↦ (symmDiscreteGrowthRate_of_nonneg ν hk).symm)
  · have hbot : Tendsto (fun k : ℤ ↦ (-k).toNat) atBot atTop :=
      tendsto_atBot_atTop.mpr fun N ↦ ⟨-(N : ℤ), fun k hk ↦ by
        have h1 : (N : ℤ) ≤ -k := le_neg.mp hk
        exact (Int.le_toNat ((Int.natCast_nonneg N).trans h1)).mpr h1⟩
    exact (tendsto_inv_atTop_zero.comp (htop.comp hbot)).congr'
      ((eventually_lt_atBot (0 : ℤ)).mono fun k hk ↦ (symmDiscreteGrowthRate_of_neg ν hk).symm)

/-- The canonical discrete exponential growth rate `k ↦ exp k` on `ℤ`. -/
@[expose] noncomputable def discreteExpZRate (k : ℤ) : ℝ := Real.exp k

lemma discreteExpZRate_def (k : ℤ) : discreteExpZRate k = Real.exp k := rfl

@[simp, grind =]
lemma discreteExpZRate_apply (k : ℤ) : discreteExpZRate k = Real.exp k := rfl

/-- The exponential sequence `k ↦ exp k` is a two-sided discrete growth rate. -/
theorem isTwoSidedDiscreteGrowthRate_discreteExpZRate :
    IsTwoSidedDiscreteGrowthRate discreteExpZRate := by
  refine ⟨fun k ↦ Real.exp_pos k, by simp [discreteExpZRate], ?_, ?_, ?_⟩
  · intro m n hmn; exact Real.exp_le_exp.mpr (Int.cast_le.mpr hmn)
  · exact Real.tendsto_exp_atTop.comp tendsto_intCast_atTop_atTop
  · have hbot : Tendsto (fun k : ℤ ↦ (k : ℝ)) atBot atBot :=
      tendsto_atBot_atBot.mpr fun b ↦ ⟨Int.floor b, fun k hk ↦ by
        have h1 : (k : ℝ) ≤ (Int.floor b : ℝ) := Int.cast_le.mpr hk
        exact h1.trans (Int.floor_le b)⟩
    exact Real.tendsto_exp_atBot.comp hbot

/-- Negative witness: the constant sequence `1` is not a two-sided discrete growth rate. -/
theorem not_isTwoSidedDiscreteGrowthRate_const_one :
    ¬ IsTwoSidedDiscreteGrowthRate (fun _ : ℤ ↦ (1 : ℝ)) := by
  intro h
  have hlt := (h.tendsto_atTop.eventually_gt_atTop (1 : ℝ)).and
    (Filter.Eventually.of_forall fun _ ↦ (rfl : (1 : ℝ) = 1))
  obtain ⟨k, hk1, hk2⟩ := hlt.exists
  linarith

end TwoSidedDiscreteGrowthRate

/-! ### 2. Invertible two-sided discrete evolution families -/

section DiscreteZEvolution

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]

/-- An invertible two-sided discrete linear evolution family on `ℤ`: `Φ k k = id` and
`Φ k m ∘ Φ m n = Φ k n` for all `k, m, n : ℤ`. -/
@[expose] def IsInvertibleDiscreteZEvol (Φ : ℤ → ℤ → E →L[ℝ] E) : Prop :=
  (∀ k : ℤ, Φ k k = ContinuousLinearMap.id ℝ E) ∧
  (∀ k m n : ℤ, (Φ k m).comp (Φ m n) = Φ k n)

lemma isInvertibleDiscreteZEvol_def (Φ : ℤ → ℤ → E →L[ℝ] E) :
    IsInvertibleDiscreteZEvol Φ =
      ((∀ k : ℤ, Φ k k = ContinuousLinearMap.id ℝ E) ∧
       (∀ k m n : ℤ, (Φ k m).comp (Φ m n) = Φ k n)) := rfl

@[grind =]
lemma isInvertibleDiscreteZEvol_iff {Φ : ℤ → ℤ → E →L[ℝ] E} :
    IsInvertibleDiscreteZEvol Φ ↔
      (∀ k : ℤ, Φ k k = ContinuousLinearMap.id ℝ E) ∧
      (∀ k m n : ℤ, (Φ k m).comp (Φ m n) = Φ k n) := Iff.rfl

lemma IsInvertibleDiscreteZEvol.diag {Φ : ℤ → ℤ → E →L[ℝ] E}
    (hΦ : IsInvertibleDiscreteZEvol Φ) (k : ℤ) : Φ k k = ContinuousLinearMap.id ℝ E := hΦ.1 k

lemma IsInvertibleDiscreteZEvol.comp {Φ : ℤ → ℤ → E →L[ℝ] E}
    (hΦ : IsInvertibleDiscreteZEvol Φ) (k m n : ℤ) : (Φ k m).comp (Φ m n) = Φ k n := hΦ.2 k m n

lemma IsInvertibleDiscreteZEvol.comp_apply {Φ : ℤ → ℤ → E →L[ℝ] E}
    (hΦ : IsInvertibleDiscreteZEvol Φ) (k m n : ℤ) (v : E) :
    Φ k m (Φ m n v) = Φ k n v :=
  DFunLike.congr_fun (hΦ.comp k m n) v

lemma IsInvertibleDiscreteZEvol.comp_symm {Φ : ℤ → ℤ → E →L[ℝ] E}
    (hΦ : IsInvertibleDiscreteZEvol Φ) (k n : ℤ) :
    (Φ k n).comp (Φ n k) = ContinuousLinearMap.id ℝ E := by
  rw [hΦ.comp k n k, hΦ.diag k]

lemma IsInvertibleDiscreteZEvol.comp_symm_apply {Φ : ℤ → ℤ → E →L[ℝ] E}
    (hΦ : IsInvertibleDiscreteZEvol Φ) (k n : ℤ) (v : E) :
    Φ k n (Φ n k v) = v := by
  simpa only [ContinuousLinearMap.comp_apply, ContinuousLinearMap.id_apply] using
    DFunLike.congr_fun (hΦ.comp_symm k n) v

theorem IsInvertibleDiscreteZEvol.bijective {Φ : ℤ → ℤ → E →L[ℝ] E}
    (hΦ : IsInvertibleDiscreteZEvol Φ) (k n : ℤ) : Bijective (Φ k n) :=
  ⟨fun x y hxy ↦ by
    have := congrArg (Φ n k) hxy
    rwa [hΦ.comp_symm_apply n k x, hΦ.comp_symm_apply n k y] at this,
   fun y ↦ ⟨Φ n k y, hΦ.comp_symm_apply k n y⟩⟩

/-- Helper recursion defining the forward `d`-step product `A(k + d - 1) ∘ ⋯ ∘ A(k)`. -/
@[expose] def discreteZEvolAux (A : ℤ → E ≃L[ℝ] E) (k : ℤ) : ℕ → E ≃L[ℝ] E
  | 0 => ContinuousLinearEquiv.refl ℝ E
  | d + 1 => (discreteZEvolAux A k d).trans (A (k + d))

@[simp, grind =]
lemma discreteZEvolAux_zero (A : ℤ → E ≃L[ℝ] E) (k : ℤ) :
    discreteZEvolAux A k 0 = ContinuousLinearEquiv.refl ℝ E := rfl

@[simp, grind =]
lemma discreteZEvolAux_succ (A : ℤ → E ≃L[ℝ] E) (k : ℤ) (d : ℕ) :
    discreteZEvolAux A k (d + 1) = (discreteZEvolAux A k d).trans (A (k + d)) := rfl

/-- The two-sided discrete evolution operator `Φ(k, n) : E ≃L[ℝ] E` associated to a sequence of
continuous linear automorphisms `A : ℤ → E ≃L[ℝ] E` via `x(k + 1) = A(k) x(k)`. -/
@[expose] def discreteZEvol (A : ℤ → E ≃L[ℝ] E) (k n : ℤ) : E ≃L[ℝ] E :=
  if n ≤ k then discreteZEvolAux A n (k - n).toNat
  else (discreteZEvolAux A k (n - k).toNat).symm

lemma discreteZEvol_def (A : ℤ → E ≃L[ℝ] E) (k n : ℤ) :
    discreteZEvol A k n =
      if n ≤ k then discreteZEvolAux A n (k - n).toNat
      else (discreteZEvolAux A k (n - k).toNat).symm := rfl

@[simp, grind =]
lemma discreteZEvol_self (A : ℤ → E ≃L[ℝ] E) (k : ℤ) :
    discreteZEvol A k k = ContinuousLinearEquiv.refl ℝ E := by
  simp [discreteZEvol_def]

lemma discreteZEvol_symm (A : ℤ → E ≃L[ℝ] E) (k n : ℤ) :
    (discreteZEvol A k n).symm = discreteZEvol A n k := by
  by_cases hnk : n ≤ k
  · rcases eq_or_lt_of_le hnk with rfl | hlt
    · simp
    · simp [discreteZEvol_def, hnk, not_le.mpr hlt]
  · have hkn : k ≤ n := (not_le.mp hnk).le
    simp [discreteZEvol_def, hnk, hkn]

private lemma discreteZEvolAux_add (A : ℤ → E ≃L[ℝ] E) (n : ℤ) (d₁ d₂ : ℕ) :
    (discreteZEvolAux A n d₁).trans (discreteZEvolAux A (n + d₁) d₂) =
      discreteZEvolAux A n (d₁ + d₂) := by
  induction d₂ with
  | zero => ext x; simp [discreteZEvolAux]
  | succ d₂ ih =>
    ext x
    rw [← Nat.add_assoc, discreteZEvolAux, discreteZEvolAux, ContinuousLinearEquiv.trans_apply,
      ContinuousLinearEquiv.trans_apply, ContinuousLinearEquiv.trans_apply]
    have h1 := congrArg (fun (e : E ≃L[ℝ] E) ↦ e x) ih
    rw [ContinuousLinearEquiv.trans_apply] at h1
    rw [h1]
    have hidx : n + (d₁ : ℤ) + (d₂ : ℤ) = n + ↑(d₁ + d₂) := by push_cast; ring
    rw [hidx]

lemma discreteZEvol_trans (A : ℤ → E ≃L[ℝ] E) (k m n : ℤ) :
    (discreteZEvol A m n).trans (discreteZEvol A k m) = discreteZEvol A k n := by
  have hfwd : ∀ a b c : ℤ, a ≤ b → b ≤ c →
      (discreteZEvol A b a).trans (discreteZEvol A c b) = discreteZEvol A c a := by
    intro a b c hab hbc
    simp only [discreteZEvol_def, hab, ↓reduceIte, hbc, hab.trans hbc]
    have h1 : a + ((b - a).toNat : ℤ) = b := by omega
    have h2 : (b - a).toNat + (c - b).toNat = (c - a).toNat := by omega
    rw [← h2, ← discreteZEvolAux_add A a, h1]
  have hcancel_left : ∀ e₁ e₂ e₃ : E ≃L[ℝ] E,
      e₁.trans e₂ = e₃ → e₁.symm.trans e₃ = e₂ := fun e₁ e₂ e₃ h ↦ by
    ext x; simp [← h]
  have hcancel_right : ∀ e₁ e₂ e₃ : E ≃L[ℝ] E,
      e₁.trans e₂ = e₃ → e₃.trans e₂.symm = e₁ := fun e₁ e₂ e₃ h ↦ by
    ext x; simp [← h]
  have hsymm_eq : ∀ e₁ e₂ e₃ : E ≃L[ℝ] E,
      e₁.trans e₂ = e₃ → e₂.symm.trans e₁.symm = e₃.symm := fun e₁ e₂ e₃ h ↦ by
    ext x; apply e₃.injective; simp [← h]
  rcases le_total n m with hnm | hmn <;> rcases le_total m k with hmk | hkm
  · exact hfwd n m k hnm hmk
  · rcases le_total n k with hnk | hkn
    · have h := hcancel_right _ _ _ (hfwd n k m hnk hkm)
      rwa [discreteZEvol_symm A m k] at h
    · have h := hfwd k n m hkn hnm
      ext x
      have h1 := congrArg (fun (e : E ≃L[ℝ] E) ↦ e (discreteZEvol A k n x)) h
      simp only [ContinuousLinearEquiv.trans_apply, ← discreteZEvol_symm A n k,
        ContinuousLinearEquiv.apply_symm_apply] at h1
      have h2 := congrArg (discreteZEvol A k m) h1
      rw [← discreteZEvol_symm A k m, ContinuousLinearEquiv.apply_symm_apply,
        discreteZEvol_symm A n k] at h2
      exact h2
  · rcases le_total n k with hnk | hkn
    · have h := hcancel_left _ _ _ (hfwd m n k hmn hnk)
      rwa [discreteZEvol_symm A n m] at h
    · have h1 := hcancel_right _ _ _ (hfwd m k n hmk hkn)
      rw [discreteZEvol_symm A n k] at h1
      have h3 := hcancel_left _ _ _ h1
      rwa [discreteZEvol_symm A n m] at h3
  · have h := hsymm_eq _ _ _ (hfwd k m n hkm hmn)
    simpa only [discreteZEvol_symm] using h

/-- The continuous-linear-map evolution family `fun k n ↦ (discreteZEvol A k n : E →L[ℝ] E)`
satisfies `IsInvertibleDiscreteZEvol`. -/
theorem isInvertibleDiscreteZEvol_discreteZEvol (A : ℤ → E ≃L[ℝ] E) :
    IsInvertibleDiscreteZEvol (fun k n ↦ (discreteZEvol A k n : E →L[ℝ] E)) := by
  refine ⟨fun k ↦ by ext v; simp, fun k m n ↦ ?_⟩
  ext v
  simp only [ContinuousLinearMap.comp_apply, ContinuousLinearEquiv.coe_coe]
  rw [← ContinuousLinearEquiv.trans_apply, discreteZEvol_trans]

/-- One-step recurrence `A(k) ∘ Φ(k, n) = Φ(k + 1, n)`. -/
lemma discreteZEvol_succ_left (A : ℤ → E ≃L[ℝ] E) (k n : ℤ) :
    (discreteZEvol A k n).trans (A k) = discreteZEvol A (k + 1) n := by
  have h1 : discreteZEvol A (k + 1) k = A k := by
    simp only [discreteZEvol_def, show k ≤ k + 1 by omega, ↓reduceIte]
    have hto : (k + 1 - k).toNat = 1 := by omega
    rw [hto, discreteZEvolAux, discreteZEvolAux]
    ext x; simp
  rw [← h1, discreteZEvol_trans]

/-- An invariant projector family for the discrete system `x(k+1) = A(k) x(k)` is a sequence of
idempotent operators `P : ℤ → E →L[ℝ] E` satisfying `A(k) ∘ P(k) = P(k+1) ∘ A(k)`. -/
@[expose] def IsInvariantZProj (A : ℤ → E ≃L[ℝ] E) (P : ℤ → E →L[ℝ] E) : Prop :=
  (∀ k : ℤ, IsIdempotentElem (P k)) ∧
  (∀ k : ℤ, (A k : E →L[ℝ] E).comp (P k) = (P (k + 1)).comp (A k : E →L[ℝ] E))

lemma isInvariantZProj_def (A : ℤ → E ≃L[ℝ] E) (P : ℤ → E →L[ℝ] E) :
    IsInvariantZProj A P =
      ((∀ k : ℤ, IsIdempotentElem (P k)) ∧
       (∀ k : ℤ, (A k : E →L[ℝ] E).comp (P k) = (P (k + 1)).comp (A k : E →L[ℝ] E))) := rfl

@[grind =]
lemma isInvariantZProj_iff {A : ℤ → E ≃L[ℝ] E} {P : ℤ → E →L[ℝ] E} :
    IsInvariantZProj A P ↔
      (∀ k : ℤ, IsIdempotentElem (P k)) ∧
      (∀ k : ℤ, (A k : E →L[ℝ] E).comp (P k) = (P (k + 1)).comp (A k : E →L[ℝ] E)) := Iff.rfl

/-- An invariant projector for `A` commutes with the evolution family `discreteZEvol A` at all
pairs of times `k, n : ℤ`. -/
theorem IsInvariantZProj.comm_evol {A : ℤ → E ≃L[ℝ] E} {P : ℤ → E →L[ℝ] E}
    (hP : IsInvariantZProj A P) (k n : ℤ) :
    (P k).comp (discreteZEvol A k n : E →L[ℝ] E) =
      (discreteZEvol A k n : E →L[ℝ] E).comp (P n) := by
  have hΦ := isInvertibleDiscreteZEvol_discreteZEvol A
  have hfwd : ∀ m : ℤ, ∀ d : ℕ, (P (m + d)).comp (discreteZEvol A (m + d) m : E →L[ℝ] E) =
      (discreteZEvol A (m + d) m : E →L[ℝ] E).comp (P m) := by
    intro m d
    induction d with
    | zero => simp
    | succ d ih =>
      have hsucc : (discreteZEvol A (m + ↑(d + 1)) m : E →L[ℝ] E) =
          (A (m + d) : E →L[ℝ] E).comp (discreteZEvol A (m + d) m : E →L[ℝ] E) := by
        ext v
        have hstep := discreteZEvol_succ_left A (m + d) m
        have := congrArg (fun (e : E ≃L[ℝ] E) ↦ e v) hstep
        simpa [ContinuousLinearEquiv.trans_apply, show m + (d : ℤ) + 1 = m + ↑(d + 1) by
          push_cast; ring] using this.symm
      have hcomm1 := hP.2 (m + d)
      rw [show (m + (d : ℤ) + 1) = m + ↑(d + 1) by push_cast; ring] at hcomm1
      rw [hsucc, ← ContinuousLinearMap.comp_assoc, ← hcomm1, ContinuousLinearMap.comp_assoc,
        ih, ContinuousLinearMap.comp_assoc]
  rcases le_total n k with hnk | hkn
  · obtain ⟨d, hd⟩ : ∃ d : ℕ, k = n + d := ⟨(k - n).toNat, by omega⟩
    subst hd; exact hfwd n d
  · obtain ⟨d, hd⟩ : ∃ d : ℕ, n = k + d := ⟨(n - k).toNat, by omega⟩
    subst hd
    have hc := hfwd k d
    have h1 := congrArg (fun f ↦ ((discreteZEvol A k (k + d) : E →L[ℝ] E).comp f).comp
      (discreteZEvol A k (k + d) : E →L[ℝ] E)) hc.symm
    have hL : (discreteZEvol A k (k + d) : E →L[ℝ] E).comp
        (discreteZEvol A (k + d) k : E →L[ℝ] E) = ContinuousLinearMap.id ℝ E :=
      hΦ.comp_symm k (k + d)
    have hR : (discreteZEvol A (k + d) k : E →L[ℝ] E).comp
        (discreteZEvol A k (k + d) : E →L[ℝ] E) = ContinuousLinearMap.id ℝ E :=
      hΦ.comp_symm (k + d) k
    simpa only [ContinuousLinearMap.comp_assoc, hR, ContinuousLinearMap.comp_id,
      ← ContinuousLinearMap.comp_assoc _ (discreteZEvol A (k + d) k : E →L[ℝ] E),
      hL, ContinuousLinearMap.id_comp] using h1

/-- Scalar discrete linear automorphism sequence `x(k + 1) = a(k) x(k)` on `ℝ`. -/
@[expose] noncomputable def scalarDiscreteEquiv (a : ℤ → ℝ) (ha : ∀ k : ℤ, a k ≠ 0) (k : ℤ) :
    ℝ ≃L[ℝ] ℝ :=
  { toFun := fun x ↦ a k * x
    invFun := fun x ↦ (a k)⁻¹ * x
    map_add' := fun x y ↦ mul_add (a k) x y
    map_smul' := fun c x ↦ by simp only [smul_eq_mul, RingHom.id_apply]; ring
    left_inv := fun x ↦ by simp [ha k]
    right_inv := fun x ↦ by simp [ha k]
    continuous_toFun := continuous_const.mul continuous_id
    continuous_invFun := continuous_const.mul continuous_id }

@[simp, grind =]
lemma scalarDiscreteEquiv_apply (a : ℤ → ℝ) (ha : ∀ k : ℤ, a k ≠ 0) (k : ℤ) (x : ℝ) :
    scalarDiscreteEquiv a ha k x = a k * x := rfl

end DiscreteZEvolution

/-! ### 3. Uniform `μ`-dichotomy, `μ`-bounded growth, weighted systems, and extended spectrum -/

section DichotomyAndGrowth

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]

/-- Uniform two-sided discrete `μ`-dichotomy on `ℤ` with invariant projections `P`, constant
`K ≥ 1`, and exponents `α < 0`, `β > 0`. -/
@[expose] def HasDiscreteZMuDichotomyWith (Φ : ℤ → ℤ → E →L[ℝ] E) (P : ℤ → E →L[ℝ] E) (μ : ℤ → ℝ)
    (K α β : ℝ) : Prop :=
  1 ≤ K ∧ α < 0 ∧ 0 < β ∧
  (∀ k : ℤ, IsIdempotentElem (P k)) ∧
  (∀ k n : ℤ, (P k).comp (Φ k n) = (Φ k n).comp (P n)) ∧
  (∀ k n : ℤ, n ≤ k → ‖(Φ k n).comp (P n)‖ ≤ K * (μ k / μ n) ^ α) ∧
  (∀ k n : ℤ, k ≤ n → ‖(Φ k n).comp (ContinuousLinearMap.id ℝ E - P n)‖ ≤ K * (μ k / μ n) ^ β)

lemma hasDiscreteZMuDichotomyWith_def (Φ : ℤ → ℤ → E →L[ℝ] E) (P : ℤ → E →L[ℝ] E)
    (μ : ℤ → ℝ) (K α β : ℝ) :
    HasDiscreteZMuDichotomyWith Φ P μ K α β =
      (1 ≤ K ∧ α < 0 ∧ 0 < β ∧
       (∀ k : ℤ, IsIdempotentElem (P k)) ∧
       (∀ k n : ℤ, (P k).comp (Φ k n) = (Φ k n).comp (P n)) ∧
       (∀ k n : ℤ, n ≤ k → ‖(Φ k n).comp (P n)‖ ≤ K * (μ k / μ n) ^ α) ∧
       (∀ k n : ℤ, k ≤ n →
         ‖(Φ k n).comp (ContinuousLinearMap.id ℝ E - P n)‖ ≤ K * (μ k / μ n) ^ β)) := rfl

@[grind =]
lemma hasDiscreteZMuDichotomyWith_iff {Φ : ℤ → ℤ → E →L[ℝ] E} {P : ℤ → E →L[ℝ] E}
    {μ : ℤ → ℝ} {K α β : ℝ} :
    HasDiscreteZMuDichotomyWith Φ P μ K α β ↔
      1 ≤ K ∧ α < 0 ∧ 0 < β ∧
      (∀ k : ℤ, IsIdempotentElem (P k)) ∧
      (∀ k n : ℤ, (P k).comp (Φ k n) = (Φ k n).comp (P n)) ∧
      (∀ k n : ℤ, n ≤ k → ‖(Φ k n).comp (P n)‖ ≤ K * (μ k / μ n) ^ α) ∧
      (∀ k n : ℤ, k ≤ n →
        ‖(Φ k n).comp (ContinuousLinearMap.id ℝ E - P n)‖ ≤ K * (μ k / μ n) ^ β) := Iff.rfl

/-- Existence of a uniform two-sided discrete `μ`-dichotomy for `Φ` on `ℤ`. -/
@[expose] def HasDiscreteZMuDichotomy (Φ : ℤ → ℤ → E →L[ℝ] E) (μ : ℤ → ℝ) : Prop :=
  ∃ (P : ℤ → E →L[ℝ] E) (K α β : ℝ), HasDiscreteZMuDichotomyWith Φ P μ K α β

lemma hasDiscreteZMuDichotomy_def (Φ : ℤ → ℤ → E →L[ℝ] E) (μ : ℤ → ℝ) :
    HasDiscreteZMuDichotomy Φ μ =
      ∃ (P : ℤ → E →L[ℝ] E) (K α β : ℝ), HasDiscreteZMuDichotomyWith Φ P μ K α β := rfl

@[grind =]
lemma hasDiscreteZMuDichotomy_iff {Φ : ℤ → ℤ → E →L[ℝ] E} {μ : ℤ → ℝ} :
    HasDiscreteZMuDichotomy Φ μ ↔
      ∃ (P : ℤ → E →L[ℝ] E) (K α β : ℝ), HasDiscreteZMuDichotomyWith Φ P μ K α β := Iff.rfl

/-- Convenient constructor for a dichotomy with projector `P = id` (`(Id; α, *)`). -/
lemma hasDiscreteZMuDichotomyWith_id {Φ : ℤ → ℤ → E →L[ℝ] E} {μ : ℤ → ℝ}
    (hμ : IsTwoSidedDiscreteGrowthRate μ) {K α : ℝ} (hK : 1 ≤ K) (hα : α < 0)
    (hfwd : ∀ k n : ℤ, n ≤ k → ‖Φ k n‖ ≤ K * (μ k / μ n) ^ α) :
    HasDiscreteZMuDichotomyWith Φ (fun _ ↦ ContinuousLinearMap.id ℝ E) μ K α 1 := by
  refine ⟨hK, hα, zero_lt_one, fun _ ↦ ContinuousLinearMap.id_comp _,
    fun _ _ ↦ by simp, fun k n hnk ↦ by simpa using hfwd k n hnk, fun k n _ ↦ ?_⟩
  simp only [sub_self, ContinuousLinearMap.comp_zero, norm_zero]
  exact mul_nonneg (by linarith) (Real.rpow_nonneg (hμ.div_pos k n).le _)

/-- Convenient constructor for a dichotomy with projector `P = 0` (`(0; *, β)`). -/
lemma hasDiscreteZMuDichotomyWith_zero {Φ : ℤ → ℤ → E →L[ℝ] E} {μ : ℤ → ℝ}
    (hμ : IsTwoSidedDiscreteGrowthRate μ) {K β : ℝ} (hK : 1 ≤ K) (hβ : 0 < β)
    (hbwd : ∀ k n : ℤ, k ≤ n → ‖Φ k n‖ ≤ K * (μ k / μ n) ^ β) :
    HasDiscreteZMuDichotomyWith Φ 0 μ K (-1) β := by
  refine ⟨hK, by norm_num, hβ, fun _ ↦ ContinuousLinearMap.zero_comp _,
    fun _ _ ↦ by simp, fun k n _ ↦ ?_, fun k n hkn ↦ by simpa using hbwd k n hkn⟩
  simp only [Pi.zero_apply, ContinuousLinearMap.comp_zero, norm_zero]
  exact mul_nonneg (by linarith) (Real.rpow_nonneg (hμ.div_pos k n).le _)

/-- Two-sided discrete `μ`-bounded growth with constants `K ≥ 1`, `a ≥ 0`:
`‖Φ(k, n)‖ ≤ K * (μ k / μ n) ^ (sgn(k - n) * a)` for all `k, n : ℤ`. -/
@[expose] def HasDiscreteZMuGrowthWith (Φ : ℤ → ℤ → E →L[ℝ] E) (μ : ℤ → ℝ) (K a : ℝ) : Prop :=
  1 ≤ K ∧ 0 ≤ a ∧
  ∀ k n : ℤ, ‖Φ k n‖ ≤ K * (μ k / μ n) ^ (Real.sign (k - n : ℝ) * a)

lemma hasDiscreteZMuGrowthWith_def (Φ : ℤ → ℤ → E →L[ℝ] E) (μ : ℤ → ℝ) (K a : ℝ) :
    HasDiscreteZMuGrowthWith Φ μ K a =
      (1 ≤ K ∧ 0 ≤ a ∧
        ∀ k n : ℤ, ‖Φ k n‖ ≤ K * (μ k / μ n) ^ (Real.sign (k - n : ℝ) * a)) := rfl

@[grind =]
lemma hasDiscreteZMuGrowthWith_iff {Φ : ℤ → ℤ → E →L[ℝ] E} {μ : ℤ → ℝ} {K a : ℝ} :
    HasDiscreteZMuGrowthWith Φ μ K a ↔
      1 ≤ K ∧ 0 ≤ a ∧
      ∀ k n : ℤ, ‖Φ k n‖ ≤ K * (μ k / μ n) ^ (Real.sign (k - n : ℝ) * a) := Iff.rfl

/-- Existence of two-sided discrete `μ`-bounded growth for `Φ`. -/
@[expose] def HasDiscreteZMuGrowth (Φ : ℤ → ℤ → E →L[ℝ] E) (μ : ℤ → ℝ) : Prop :=
  ∃ K a : ℝ, HasDiscreteZMuGrowthWith Φ μ K a

lemma hasDiscreteZMuGrowth_def (Φ : ℤ → ℤ → E →L[ℝ] E) (μ : ℤ → ℝ) :
    HasDiscreteZMuGrowth Φ μ = ∃ K a : ℝ, HasDiscreteZMuGrowthWith Φ μ K a := rfl

@[grind =]
lemma hasDiscreteZMuGrowth_iff {Φ : ℤ → ℤ → E →L[ℝ] E} {μ : ℤ → ℝ} :
    HasDiscreteZMuGrowth Φ μ ↔ ∃ K a : ℝ, HasDiscreteZMuGrowthWith Φ μ K a := Iff.rfl

lemma HasDiscreteZMuGrowthWith.mono {Φ : ℤ → ℤ → E →L[ℝ] E} {μ : ℤ → ℝ}
    (hμ : IsTwoSidedDiscreteGrowthRate μ) {K K' a a' : ℝ}
    (hg : HasDiscreteZMuGrowthWith Φ μ K a) (hK : K ≤ K') (ha : a ≤ a') :
    HasDiscreteZMuGrowthWith Φ μ K' a' := by
  rcases hg with ⟨hK₀, ha₀, hb⟩
  refine ⟨hK₀.trans hK, ha₀.trans ha, fun k n ↦ (hb k n).trans ?_⟩
  have hdiv := hμ.div_pos k n
  refine mul_le_mul hK ?_ (Real.rpow_nonneg hdiv.le _) (by linarith)
  rcases lt_trichotomy k n with hkn | rfl | hnk
  · have hsign : Real.sign (k - n : ℝ) = -1 := Real.sign_of_neg (sub_neg.mpr (Int.cast_lt.mpr hkn))
    rw [hsign, neg_one_mul, neg_one_mul]
    exact Real.rpow_le_rpow_of_exponent_ge hdiv (hμ.div_le_one hkn.le) (neg_le_neg ha)
  · simp
  · have hsign : Real.sign (k - n : ℝ) = 1 := Real.sign_of_pos (sub_pos.mpr (Int.cast_lt.mpr hnk))
    rw [hsign, one_mul, one_mul]
    exact Real.rpow_le_rpow_of_exponent_le (hμ.one_le_div hnk.le) ha

lemma HasDiscreteZMuGrowthWith.bound_of_le {Φ : ℤ → ℤ → E →L[ℝ] E} {μ : ℤ → ℝ}
    (hμ : IsTwoSidedDiscreteGrowthRate μ) {K a : ℝ} (hg : HasDiscreteZMuGrowthWith Φ μ K a)
    {k n : ℤ} (hnk : n ≤ k) :
    ‖Φ k n‖ ≤ K * (μ k / μ n) ^ a := by
  rcases hg with ⟨_, _, hb⟩
  rcases eq_or_lt_of_le hnk with rfl | hlt
  · simpa [hμ.ne_zero n] using hb n n
  · have hsign : Real.sign (k - n : ℝ) = 1 := Real.sign_of_pos (sub_pos.mpr (Int.cast_lt.mpr hlt))
    simpa [hsign] using hb k n

lemma HasDiscreteZMuGrowthWith.bound_of_ge {Φ : ℤ → ℤ → E →L[ℝ] E} {μ : ℤ → ℝ}
    (hμ : IsTwoSidedDiscreteGrowthRate μ) {K a : ℝ} (hg : HasDiscreteZMuGrowthWith Φ μ K a)
    {k n : ℤ} (hkn : k ≤ n) :
    ‖Φ k n‖ ≤ K * (μ k / μ n) ^ (-a) := by
  rcases hg with ⟨_, _, hb⟩
  rcases eq_or_lt_of_le hkn with rfl | hlt
  · simpa [hμ.ne_zero k] using hb k k
  · have hsign : Real.sign (k - n : ℝ) = -1 := Real.sign_of_neg (sub_neg.mpr (Int.cast_lt.mpr hlt))
    simpa [hsign] using hb k n

/-- The `(μ, γ)`-weighted evolution family `Φ_{μ,γ}(k, n) = (μ k / μ n) ^ (-γ) • Φ(k, n)`. -/
@[expose] noncomputable def discreteZWeightedEvol (Φ : ℤ → ℤ → E →L[ℝ] E) (μ : ℤ → ℝ) (γ : ℝ)
    (k n : ℤ) : E →L[ℝ] E :=
  (μ k / μ n) ^ (-γ) • Φ k n

lemma discreteZWeightedEvol_def (Φ : ℤ → ℤ → E →L[ℝ] E) (μ : ℤ → ℝ) (γ : ℝ) (k n : ℤ) :
    discreteZWeightedEvol Φ μ γ k n = (μ k / μ n) ^ (-γ) • Φ k n := rfl

@[simp, grind =]
lemma discreteZWeightedEvol_apply (Φ : ℤ → ℤ → E →L[ℝ] E) (μ : ℤ → ℝ) (γ : ℝ)
    (k n : ℤ) (v : E) :
    discreteZWeightedEvol Φ μ γ k n v = (μ k / μ n) ^ (-γ) • Φ k n v := rfl

@[simp, grind =]
lemma discreteZWeightedEvol_zero (Φ : ℤ → ℤ → E →L[ℝ] E) (μ : ℤ → ℝ) :
    discreteZWeightedEvol Φ μ 0 = Φ := by
  ext k n v; simp [discreteZWeightedEvol_def]

lemma discreteZWeightedEvol_eq_smul (Φ : ℤ → ℤ → E →L[ℝ] E) {μ : ℤ → ℝ}
    (hμ : IsTwoSidedDiscreteGrowthRate μ) (γ γ₀ : ℝ) (k n : ℤ) :
    discreteZWeightedEvol Φ μ γ k n =
      (μ k / μ n) ^ (γ₀ - γ) • discreteZWeightedEvol Φ μ γ₀ k n := by
  rw [discreteZWeightedEvol_def, discreteZWeightedEvol_def, smul_smul,
    ← Real.rpow_add (hμ.div_pos k n)]
  congr 2; ring

theorem IsInvertibleDiscreteZEvol.weighted {Φ : ℤ → ℤ → E →L[ℝ] E}
    (hΦ : IsInvertibleDiscreteZEvol Φ) {μ : ℤ → ℝ} (hμ : IsTwoSidedDiscreteGrowthRate μ)
    (γ : ℝ) : IsInvertibleDiscreteZEvol (discreteZWeightedEvol Φ μ γ) := by
  refine ⟨fun k ↦ by simp [discreteZWeightedEvol_def, hμ.ne_zero k, hΦ.diag k], fun k m n ↦ ?_⟩
  ext v
  simp only [ContinuousLinearMap.comp_apply, discreteZWeightedEvol_apply, map_smul,
    hΦ.comp_apply k m n v, smul_smul]
  rw [mul_comm ((μ m / μ n) ^ (-γ)), ← Real.mul_rpow (hμ.div_pos k m).le (hμ.div_pos m n).le]
  congr 2
  field_simp [hμ.ne_zero k, hμ.ne_zero m, hμ.ne_zero n]

/-- Extended dichotomy predicate for `γ ∈ [-∞, +∞]` (`EReal`), using Rasmussen's convention at
`±∞`: `+∞` admits dichotomy iff some real shift admits dichotomy with projector `id`, and `-∞`
admits dichotomy iff some real shift admits dichotomy with projector `0`. -/
@[expose] def HasDiscreteZExtendedDichotomy (Φ : ℤ → ℤ → E →L[ℝ] E) (μ : ℤ → ℝ)
    (γ : EReal) : Prop :=
  match γ with
  | ⊥ => ∃ r : ℝ, ∃ K α β : ℝ, HasDiscreteZMuDichotomyWith (discreteZWeightedEvol Φ μ r) 0 μ K α β
  | ⊤ => ∃ r : ℝ, ∃ K α β : ℝ,
      HasDiscreteZMuDichotomyWith (discreteZWeightedEvol Φ μ r)
        (fun _ ↦ ContinuousLinearMap.id ℝ E) μ K α β
  | (r : ℝ) => HasDiscreteZMuDichotomy (discreteZWeightedEvol Φ μ r) μ

lemma hasDiscreteZExtendedDichotomy_coe_iff {Φ : ℤ → ℤ → E →L[ℝ] E} {μ : ℤ → ℝ} {r : ℝ} :
    HasDiscreteZExtendedDichotomy Φ μ (r : EReal) ↔
      HasDiscreteZMuDichotomy (discreteZWeightedEvol Φ μ r) μ := Iff.rfl

@[grind =]
lemma hasDiscreteZExtendedDichotomy_top_iff {Φ : ℤ → ℤ → E →L[ℝ] E} {μ : ℤ → ℝ} :
    HasDiscreteZExtendedDichotomy Φ μ ⊤ ↔
      ∃ r : ℝ, ∃ K α β : ℝ, HasDiscreteZMuDichotomyWith (discreteZWeightedEvol Φ μ r)
        (fun _ ↦ ContinuousLinearMap.id ℝ E) μ K α β := Iff.rfl

@[grind =]
lemma hasDiscreteZExtendedDichotomy_bot_iff {Φ : ℤ → ℤ → E →L[ℝ] E} {μ : ℤ → ℝ} :
    HasDiscreteZExtendedDichotomy Φ μ ⊥ ↔
      ∃ r : ℝ, ∃ K α β : ℝ, HasDiscreteZMuDichotomyWith (discreteZWeightedEvol Φ μ r)
        0 μ K α β := Iff.rfl

/-- The extended `μ`-resolvent set `ρ_{μD}(Φ) ⊆ [-∞, +∞]`. -/
@[expose] def discreteZResolvent (Φ : ℤ → ℤ → E →L[ℝ] E) (μ : ℤ → ℝ) : Set EReal :=
  {γ : EReal | HasDiscreteZExtendedDichotomy Φ μ γ}

/-- The extended `μ`-dichotomy spectrum `Σ_{μD}(Φ) = [-∞, +∞] \ ρ_{μD}(Φ)`. -/
@[expose] def discreteZSpectrum (Φ : ℤ → ℤ → E →L[ℝ] E) (μ : ℤ → ℝ) : Set EReal :=
  (discreteZResolvent Φ μ)ᶜ

lemma discreteZResolvent_def (Φ : ℤ → ℤ → E →L[ℝ] E) (μ : ℤ → ℝ) :
    discreteZResolvent Φ μ = {γ : EReal | HasDiscreteZExtendedDichotomy Φ μ γ} := rfl

lemma discreteZSpectrum_def (Φ : ℤ → ℤ → E →L[ℝ] E) (μ : ℤ → ℝ) :
    discreteZSpectrum Φ μ = (discreteZResolvent Φ μ)ᶜ := rfl

@[simp, grind =]
lemma mem_discreteZResolvent_iff {Φ : ℤ → ℤ → E →L[ℝ] E} {μ : ℤ → ℝ} {γ : EReal} :
    γ ∈ discreteZResolvent Φ μ ↔ HasDiscreteZExtendedDichotomy Φ μ γ := Iff.rfl

@[simp, grind =]
lemma mem_discreteZSpectrum_iff {Φ : ℤ → ℤ → E →L[ℝ] E} {μ : ℤ → ℝ} {γ : EReal} :
    γ ∈ discreteZSpectrum Φ μ ↔ ¬ HasDiscreteZExtendedDichotomy Φ μ γ := Iff.rfl

/-- The finite part `ρ_{μD}(Φ) ∩ ℝ` of the `μ`-resolvent set. -/
@[expose] def discreteZFiniteResolvent (Φ : ℤ → ℤ → E →L[ℝ] E) (μ : ℤ → ℝ) : Set ℝ :=
  {r : ℝ | (r : EReal) ∈ discreteZResolvent Φ μ}

/-- The finite part `Σ_{μD}(Φ) ∩ ℝ` of the `μ`-dichotomy spectrum. -/
@[expose] def discreteZFiniteSpectrum (Φ : ℤ → ℤ → E →L[ℝ] E) (μ : ℤ → ℝ) : Set ℝ :=
  {r : ℝ | (r : EReal) ∈ discreteZSpectrum Φ μ}

@[simp, grind =]
lemma mem_discreteZFiniteResolvent_iff {Φ : ℤ → ℤ → E →L[ℝ] E} {μ : ℤ → ℝ} {r : ℝ} :
    r ∈ discreteZFiniteResolvent Φ μ ↔ HasDiscreteZMuDichotomy (discreteZWeightedEvol Φ μ r) μ :=
  Iff.rfl

@[simp, grind =]
lemma mem_discreteZFiniteSpectrum_iff {Φ : ℤ → ℤ → E →L[ℝ] E} {μ : ℤ → ℝ} {r : ℝ} :
    r ∈ discreteZFiniteSpectrum Φ μ ↔ ¬ HasDiscreteZMuDichotomy (discreteZWeightedEvol Φ μ r) μ :=
  Iff.rfl

lemma discreteZFiniteSpectrum_eq_compl (Φ : ℤ → ℤ → E →L[ℝ] E) (μ : ℤ → ℝ) :
    discreteZFiniteSpectrum Φ μ = (discreteZFiniteResolvent Φ μ)ᶜ := rfl

end DichotomyAndGrowth

end Dynamics
