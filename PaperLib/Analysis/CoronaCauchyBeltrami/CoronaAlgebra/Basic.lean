module

public import Mathlib.Analysis.Calculus.FDeriv.Defs
public import Mathlib.Analysis.Complex.UpperHalfPlane.Basic
import TauCeti.Analysis.Complex.UpperHalfPlane.Cayley

/-!
# Bounded Holomorphic Algebras, Corona Tuples, and Cayley Transport

This module develops the complex algebra $H^\infty(\Omega)$ of bounded holomorphic functions on a
planar subset $\Omega \subseteq \mathbb{C}$, the supremum seminorm $\|f\|_{H^\infty(\Omega)}$,
uniformly lower-bounded $\delta$-corona tuples and corona Bézout solutions together with rescaling
reduction, and isometric Cayley transport between the open unit disc $B(0, 1) \subseteq \mathbb{C}$
and the open upper half-plane $\mathbb{H} = \{z \in \mathbb{C} : \mathrm{Im}\, z > 0\}$.

## Main declarations

- `Complex.IsBoundedHolomorphicOn`, `Complex.BoundedHolomorphicAlg`,
  `Complex.BoundedHolomorphicAlg.supNorm`: bounded holomorphic functions on $\Omega \subseteq
  \mathbb{C}$, the unital $\mathbb{C}$-subalgebra $H^\infty(\Omega)$, and its supremum seminorm.
- `Complex.IsCoronaTupleOn`, `Complex.HasCoronaBezoutSolutionOn`,
  `Complex.exists_bezout_of_forall_isCoronaTupleOn`: $\delta$-corona tuples, quantitative corona
  Bézout solutions $\sum_{j=1}^n f_j g_j = 1$, and rescaled Bézout reduction.
- `Complex.cayleyTransform`, `Complex.cayleyTransformInv`, `Complex.cayleyPullbackToDisk`,
  `Complex.cayleyPushforwardToUHP`, `Complex.isCoronaTupleOn_cayleyPullbackToDisk_iff`,
  `Complex.hasCoronaBezoutSolutionOn_upperHalfPlaneSet_iff_ball`: Cayley transforms between
  $\mathbb{H}$ and $B(0, 1)$ and isometric transport of $H^\infty$ norms and corona data.

## References

* Michael Landrigan, Matthew Powell, *Fine dimensional properties of spectral measures*,
  arXiv:2107.10883 (2021) (source licensed under CC BY 4.0).
-/

@[expose] public section

open Set Metric

namespace Complex

section BoundedHolomorphicAndCoronaTuple

/-- A function $f : \mathbb{C} \to \mathbb{C}$ is *bounded holomorphic* on $\Omega \subseteq
\mathbb{C}$ if $f$ is complex-differentiable on $\Omega$ and uniformly bounded in modulus on
$\Omega$. -/
def IsBoundedHolomorphicOn (Ω : Set ℂ) (f : ℂ → ℂ) : Prop :=
  DifferentiableOn ℂ f Ω ∧ ∃ M : ℝ, 0 ≤ M ∧ ∀ z ∈ Ω, ‖f z‖ ≤ M

/-- Definitional unfolding of `IsBoundedHolomorphicOn`. -/
@[simp, grind =]
lemma isBoundedHolomorphicOn_iff {Ω : Set ℂ} {f : ℂ → ℂ} :
    IsBoundedHolomorphicOn Ω f ↔
      DifferentiableOn ℂ f Ω ∧ ∃ M : ℝ, 0 ≤ M ∧ ∀ z ∈ Ω, ‖f z‖ ≤ M := Iff.rfl

/-- Every bounded holomorphic function on $\Omega$ is complex-differentiable on $\Omega$. -/
lemma IsBoundedHolomorphicOn.differentiableOn {Ω : Set ℂ} {f : ℂ → ℂ}
    (hf : IsBoundedHolomorphicOn Ω f) : DifferentiableOn ℂ f Ω := hf.1

/-- Every bounded holomorphic function on $\Omega$ admits a nonnegative uniform modulus bound on
$\Omega$. -/
lemma IsBoundedHolomorphicOn.exists_norm_le {Ω : Set ℂ} {f : ℂ → ℂ}
    (hf : IsBoundedHolomorphicOn Ω f) : ∃ M : ℝ, 0 ≤ M ∧ ∀ z ∈ Ω, ‖f z‖ ≤ M := hf.2

/-- `IsBoundedHolomorphicOn` is invariant under pointwise equality on $\Omega$. -/
lemma IsBoundedHolomorphicOn.congr {Ω : Set ℂ} {f g : ℂ → ℂ}
    (hf : IsBoundedHolomorphicOn Ω f) (h : ∀ z ∈ Ω, g z = f z) :
    IsBoundedHolomorphicOn Ω g := by
  rcases hf with ⟨hd, M, hM0, hMb⟩
  exact ⟨hd.congr h, M, hM0, fun z hz ↦ (h z hz).symm ▸ hMb z hz⟩

/-- Constant functions $z \mapsto c$ are bounded holomorphic on every subset $\Omega \subseteq
\mathbb{C}$. -/
lemma isBoundedHolomorphicOn_const (Ω : Set ℂ) (c : ℂ) :
    IsBoundedHolomorphicOn Ω (fun _ ↦ c) :=
  ⟨differentiableOn_const c, ‖c‖, norm_nonneg c, fun _ _ ↦ le_rfl⟩

/-- The zero function is bounded holomorphic on every subset $\Omega \subseteq \mathbb{C}$. -/
lemma isBoundedHolomorphicOn_zero (Ω : Set ℂ) : IsBoundedHolomorphicOn Ω 0 :=
  isBoundedHolomorphicOn_const Ω 0

/-- The constant function $1$ is bounded holomorphic on every subset
$\Omega \subseteq \mathbb{C}$. -/
lemma isBoundedHolomorphicOn_one (Ω : Set ℂ) : IsBoundedHolomorphicOn Ω 1 :=
  isBoundedHolomorphicOn_const Ω 1

/-- Pointwise sum of bounded holomorphic functions on $\Omega$. -/
lemma IsBoundedHolomorphicOn.add {Ω : Set ℂ} {f g : ℂ → ℂ}
    (hf : IsBoundedHolomorphicOn Ω f) (hg : IsBoundedHolomorphicOn Ω g) :
    IsBoundedHolomorphicOn Ω (f + g) := by
  rcases hf.2 with ⟨Mf, hMf, hfb⟩
  rcases hg.2 with ⟨Mg, hMg, hgb⟩
  exact ⟨hf.1.add hg.1, Mf + Mg, add_nonneg hMf hMg, fun z hz ↦
    (norm_add_le (f z) (g z)).trans (add_le_add (hfb z hz) (hgb z hz))⟩

/-- Pointwise negation of a bounded holomorphic function on $\Omega$. -/
lemma IsBoundedHolomorphicOn.neg {Ω : Set ℂ} {f : ℂ → ℂ}
    (hf : IsBoundedHolomorphicOn Ω f) : IsBoundedHolomorphicOn Ω (-f) := by
  rcases hf.2 with ⟨Mf, hMf, hfb⟩
  exact ⟨hf.1.neg, Mf, hMf, fun z hz ↦ by simpa only [Pi.neg_apply, norm_neg] using hfb z hz⟩

/-- Pointwise difference of bounded holomorphic functions on $\Omega$. -/
lemma IsBoundedHolomorphicOn.sub {Ω : Set ℂ} {f g : ℂ → ℂ}
    (hf : IsBoundedHolomorphicOn Ω f) (hg : IsBoundedHolomorphicOn Ω g) :
    IsBoundedHolomorphicOn Ω (f - g) := by
  simpa only [sub_eq_add_neg] using hf.add hg.neg

/-- Pointwise product of bounded holomorphic functions on $\Omega$. -/
lemma IsBoundedHolomorphicOn.mul {Ω : Set ℂ} {f g : ℂ → ℂ}
    (hf : IsBoundedHolomorphicOn Ω f) (hg : IsBoundedHolomorphicOn Ω g) :
    IsBoundedHolomorphicOn Ω (f * g) := by
  rcases hf.2 with ⟨Mf, hMf, hfb⟩
  rcases hg.2 with ⟨Mg, hMg, hgb⟩
  refine ⟨hf.1.mul hg.1, Mf * Mg, mul_nonneg hMf hMg, fun z hz ↦ ?_⟩
  rw [Pi.mul_apply, norm_mul]
  exact mul_le_mul (hfb z hz) (hgb z hz) (norm_nonneg _) hMf

/-- Complex scalar multiple of a bounded holomorphic function on $\Omega$. -/
lemma IsBoundedHolomorphicOn.smul {Ω : Set ℂ} (c : ℂ) {f : ℂ → ℂ}
    (hf : IsBoundedHolomorphicOn Ω f) : IsBoundedHolomorphicOn Ω (c • f) :=
  (isBoundedHolomorphicOn_const Ω c).mul hf

/-- Positive non-vacuity witness: the identity map $z \mapsto z$ belongs to
$H^\infty(B(0, 1))$. -/
theorem isBoundedHolomorphicOn_id_ball :
    IsBoundedHolomorphicOn (Metric.ball (0 : ℂ) 1) (fun z : ℂ ↦ z) :=
  ⟨differentiableOn_id, 1, zero_le_one, fun _ hz ↦ (mem_ball_zero_iff.mp hz).le⟩

/-- Negative non-tautology witness: the identity map $z \mapsto z$ does not belong to
$H^\infty(\mathbb{H})$. -/
theorem not_isBoundedHolomorphicOn_id_upperHalfPlaneSet :
    ¬ IsBoundedHolomorphicOn UpperHalfPlane.upperHalfPlaneSet (fun z : ℂ ↦ z) := by
  rintro ⟨_, M, hM0, hM⟩
  have hpos : 0 < M + 1 := by linarith
  have hz : ((M + 1 : ℝ) : ℂ) * I ∈ UpperHalfPlane.upperHalfPlaneSet := by
    simpa [UpperHalfPlane.upperHalfPlaneSet] using hpos
  have hle := hM (((M + 1 : ℝ) : ℂ) * I) hz
  rw [norm_mul, norm_I, mul_one, Complex.norm_of_nonneg hpos.le] at hle
  linarith

/-- The complex $\mathbb{C}$-subalgebra $H^\infty(\Omega)$ of bounded holomorphic functions on
$\Omega \subseteq \mathbb{C}$. -/
def BoundedHolomorphicAlg (Ω : Set ℂ) : Subalgebra ℂ (ℂ → ℂ) where
  carrier := {f : ℂ → ℂ | IsBoundedHolomorphicOn Ω f}
  mul_mem' hf hg := hf.mul hg
  one_mem' := isBoundedHolomorphicOn_one Ω
  add_mem' hf hg := hf.add hg
  zero_mem' := isBoundedHolomorphicOn_zero Ω
  algebraMap_mem' c := isBoundedHolomorphicOn_const Ω c

/-- Membership characterization for `BoundedHolomorphicAlg`. -/
@[simp, grind =]
lemma BoundedHolomorphicAlg.mem_iff {Ω : Set ℂ} {f : ℂ → ℂ} :
    f ∈ BoundedHolomorphicAlg Ω ↔ IsBoundedHolomorphicOn Ω f := Iff.rfl

/-- Explicit carrier formula for `BoundedHolomorphicAlg`. -/
lemma boundedHolomorphicAlg_def (Ω : Set ℂ) :
    (BoundedHolomorphicAlg Ω : Set (ℂ → ℂ)) = {f : ℂ → ℂ | IsBoundedHolomorphicOn Ω f} := rfl

/-- Supremum seminorm $\|f\|_{H^\infty(\Omega)} = \sup_{z \in \Omega} \|f(z)\|$ on $\Omega$
(equal to $0$ when $\Omega = \emptyset$). -/
noncomputable def BoundedHolomorphicAlg.supNorm (Ω : Set ℂ) (f : ℂ → ℂ) : ℝ :=
  ⨆ z : Ω, ‖f z.val‖

/-- Explicit formula for `BoundedHolomorphicAlg.supNorm`. -/
lemma BoundedHolomorphicAlg.supNorm_def (Ω : Set ℂ) (f : ℂ → ℂ) :
    BoundedHolomorphicAlg.supNorm Ω f = ⨆ z : Ω, ‖f z.val‖ := rfl

/-- On the empty domain $\emptyset$, the $H^\infty$ supremum seminorm vanishes. -/
@[simp]
theorem BoundedHolomorphicAlg.supNorm_empty (f : ℂ → ℂ) :
    BoundedHolomorphicAlg.supNorm ∅ f = 0 := by
  simp [BoundedHolomorphicAlg.supNorm_def]

/-- Pointwise modulus bound $\|f(z)\| \le \|f\|_{H^\infty(\Omega)}$ for $f \in H^\infty(\Omega)$
and $z \in \Omega$. -/
theorem BoundedHolomorphicAlg.norm_apply_le_supNorm {Ω : Set ℂ} {f : ℂ → ℂ}
    (hf : IsBoundedHolomorphicOn Ω f) {z : ℂ} (hz : z ∈ Ω) :
    ‖f z‖ ≤ BoundedHolomorphicAlg.supNorm Ω f := by
  rcases hf.2 with ⟨M, _, hM⟩
  exact le_ciSup (f :=
    fun w : Ω ↦ ‖f w.val‖) ⟨M, by rintro _ ⟨w, rfl⟩; exact hM w.val w.property⟩ ⟨z, hz⟩

/-- Nonnegativity of $\|f\|_{H^\infty(\Omega)}$ for every $f : \mathbb{C} \to \mathbb{C}$. -/
theorem BoundedHolomorphicAlg.supNorm_nonneg (Ω : Set ℂ) (f : ℂ → ℂ) :
    0 ≤ BoundedHolomorphicAlg.supNorm Ω f :=
  Real.iSup_nonneg fun z : Ω ↦ norm_nonneg (f z.val)

/-- Least upper bound property $\|f\|_{H^\infty(\Omega)} \le M$ whenever $0 \le M$ and $\|f(z)\|
\le M$ for all $z \in \Omega$. -/
theorem BoundedHolomorphicAlg.supNorm_le_of_forall_norm_le {Ω : Set ℂ} {f : ℂ → ℂ} {M : ℝ}
    (hM0 : 0 ≤ M) (hM : ∀ z ∈ Ω, ‖f z‖ ≤ M) :
    BoundedHolomorphicAlg.supNorm Ω f ≤ M := by
  rcases Ω.eq_empty_or_nonempty with rfl | hne
  · simpa using hM0
  · have : Nonempty Ω := hne.to_subtype
    exact ciSup_le fun z ↦ hM z.val z.property

/-- The $H^\infty$ supremum seminorm of the zero function vanishes on every subset
$\Omega \subseteq \mathbb{C}$. -/
@[simp]
theorem BoundedHolomorphicAlg.supNorm_zero (Ω : Set ℂ) :
    BoundedHolomorphicAlg.supNorm Ω 0 = 0 :=
  le_antisymm
    (BoundedHolomorphicAlg.supNorm_le_of_forall_norm_le le_rfl fun _ _ ↦ by simp)
    (BoundedHolomorphicAlg.supNorm_nonneg Ω 0)

/-- Invariance of the $H^\infty$ supremum seminorm under pointwise negation. -/
@[simp]
theorem BoundedHolomorphicAlg.supNorm_neg (Ω : Set ℂ) (f : ℂ → ℂ) :
    BoundedHolomorphicAlg.supNorm Ω (-f) = BoundedHolomorphicAlg.supNorm Ω f := by
  simp only [BoundedHolomorphicAlg.supNorm_def, Pi.neg_apply, norm_neg]

/-- Uniformly bounded $\delta$-corona tuple on $\Omega \subseteq \mathbb{C}$: an $n$-tuple $f =
(f_1, \dots, f_n)$ of functions in $H^\infty(\Omega)$ with $\|f_j(z)\| \le 1$ and $\max_{1 \le j
\le n} \|f_j(z)\| \ge \delta$ on $\Omega$, where $n \ge 1$ and $\delta > 0$. -/
def IsCoronaTupleOn (Ω : Set ℂ) {n : ℕ} (δ : ℝ) (f : Fin n → ℂ → ℂ) : Prop :=
  0 < n ∧ 0 < δ ∧ (∀ j : Fin n, IsBoundedHolomorphicOn Ω (f j)) ∧
    (∀ j : Fin n, ∀ z ∈ Ω, ‖f j z‖ ≤ 1) ∧
    ∀ z ∈ Ω, ∃ j : Fin n, δ ≤ ‖f j z‖

/-- Definitional unfolding of `IsCoronaTupleOn`. -/
@[simp, grind =]
lemma isCoronaTupleOn_iff {Ω : Set ℂ} {n : ℕ} {δ : ℝ} {f : Fin n → ℂ → ℂ} :
    IsCoronaTupleOn Ω δ f ↔
      0 < n ∧ 0 < δ ∧ (∀ j : Fin n, IsBoundedHolomorphicOn Ω (f j)) ∧
        (∀ j : Fin n, ∀ z ∈ Ω, ‖f j z‖ ≤ 1) ∧
        ∀ z ∈ Ω, ∃ j : Fin n, δ ≤ ‖f j z‖ := Iff.rfl

/-- Corona Bézout solvability on $\Omega \subseteq \mathbb{C}$ with norm bound $C \ge 0$: there
exists an $n$-tuple $g = (g_1, \dots, g_n)$ in $H^\infty(\Omega)$ satisfying $\|g_j(z)\| \le C$
and $\sum_{j=1}^n f_j(z) g_j(z) = 1$ for all $z \in \Omega$. -/
def HasCoronaBezoutSolutionOn (Ω : Set ℂ) {n : ℕ} (C : ℝ) (f : Fin n → ℂ → ℂ) : Prop :=
  0 ≤ C ∧ ∃ g : Fin n → ℂ → ℂ,
    (∀ j : Fin n, IsBoundedHolomorphicOn Ω (g j)) ∧
    (∀ j : Fin n, ∀ z ∈ Ω, ‖g j z‖ ≤ C) ∧
    ∀ z ∈ Ω, ∑ j : Fin n, f j z * g j z = 1

/-- Definitional unfolding of `HasCoronaBezoutSolutionOn`. -/
@[simp, grind =]
lemma hasCoronaBezoutSolutionOn_iff {Ω : Set ℂ} {n : ℕ} {C : ℝ} {f : Fin n → ℂ → ℂ} :
    HasCoronaBezoutSolutionOn Ω C f ↔
      0 ≤ C ∧ ∃ g : Fin n → ℂ → ℂ,
        (∀ j : Fin n, IsBoundedHolomorphicOn Ω (g j)) ∧
        (∀ j : Fin n, ∀ z ∈ Ω, ‖g j z‖ ≤ C) ∧
        ∀ z ∈ Ω, ∑ j : Fin n, f j z * g j z = 1 := Iff.rfl

/-- Rescaling reduction for corona Bézout solvability on $\Omega \subseteq \mathbb{C}$: if
every uniformly bounded $(\delta / B)$-corona $n$-tuple on $\Omega$ admits a corona Bézout
solution for every $B > 0$, then any $n$-tuple $f_1, \dots, f_n \in H^\infty(\Omega)$ ($n \ge 1$)
satisfying $\max_{1 \le j \le n} \|f_j(z)\| \ge \delta > 0$ on $\Omega$ (without assuming
$\|f_j(z)\| \le 1$) admits $g_1, \dots, g_n \in H^\infty(\Omega)$ with $\sum_{j=1}^n f_j(z)
g_j(z) = 1$ for all $z \in \Omega$. -/
theorem exists_bezout_of_forall_isCoronaTupleOn {Ω : Set ℂ} {n : ℕ} (hn : 0 < n) {δ : ℝ}
    (hδ : 0 < δ) {f : Fin n → ℂ → ℂ} (hhol : ∀ j : Fin n, IsBoundedHolomorphicOn Ω (f j))
    (hlow : ∀ z ∈ Ω, ∃ j : Fin n, δ ≤ ‖f j z‖)
    (hsol : ∀ δ' : ℝ, 0 < δ' → ∀ f' : Fin n → ℂ → ℂ, IsCoronaTupleOn Ω δ' f' →
      ∃ C : ℝ, HasCoronaBezoutSolutionOn Ω C f') :
    ∃ g : Fin n → ℂ → ℂ, (∀ j : Fin n, IsBoundedHolomorphicOn Ω (g j)) ∧
      ∀ z ∈ Ω, ∑ j : Fin n, f j z * g j z = 1 := by
  choose M hM0 hMb using fun j ↦ (hhol j).exists_norm_le
  let B : ℝ := 1 + ∑ j : Fin n, M j
  have hB_pos : 0 < B := add_pos_of_pos_of_nonneg zero_lt_one (Finset.sum_nonneg fun j _ ↦ hM0 j)
  have hMj_le : ∀ j : Fin n, M j ≤ B := fun j ↦ by
    have hsum : M j ≤ ∑ k : Fin n, M k :=
      Finset.single_le_sum (fun k _ ↦ hM0 k) (Finset.mem_univ j)
    linarith
  let f' : Fin n → ℂ → ℂ := fun j z ↦ (B : ℂ)⁻¹ * f j z
  have hf'_corona : IsCoronaTupleOn Ω (δ / B) f' := by
    refine ⟨hn, div_pos hδ hB_pos, fun j ↦ (hhol j).smul (B : ℂ)⁻¹, fun j z hz ↦ ?_, fun z hz ↦ ?_⟩
    · rw [norm_mul, norm_inv, Complex.norm_of_nonneg hB_pos.le, inv_mul_le_iff₀ hB_pos, mul_one]
      exact (hMb j z hz).trans (hMj_le j)
    · rcases hlow z hz with ⟨j, hj⟩
      refine ⟨j, ?_⟩
      rw [norm_mul, norm_inv, Complex.norm_of_nonneg hB_pos.le, div_eq_inv_mul]
      exact mul_le_mul_of_nonneg_left hj (inv_nonneg.mpr hB_pos.le)
  obtain ⟨_, _, g', hg'_hol, _, hg'_sum⟩ := hsol (δ / B) (div_pos hδ hB_pos) f' hf'_corona
  refine ⟨fun j z ↦ (B : ℂ)⁻¹ * g' j z, fun j ↦ (hg'_hol j).smul (B : ℂ)⁻¹, fun z hz ↦ ?_⟩
  calc ∑ j : Fin n, f j z * ((B : ℂ)⁻¹ * g' j z)
      = ∑ j : Fin n, f' j z * g' j z := by
        refine Finset.sum_congr rfl fun j _ ↦ ?_
        dsimp [f']
        ring
    _ = 1 := hg'_sum z hz

/-- Positive non-vacuity witness for `IsCoronaTupleOn`: the constant $1$-tuple $(1)$ on
$B(0, 1)$. -/
theorem exists_isCoronaTupleOn_ball :
    ∃ f : Fin 1 → ℂ → ℂ, IsCoronaTupleOn (Metric.ball (0 : ℂ) 1) 1 f :=
  ⟨fun _ _ ↦ 1, Nat.one_pos, zero_lt_one,
    fun _ ↦ isBoundedHolomorphicOn_one (Metric.ball (0 : ℂ) 1),
    fun _ _ _ ↦ by simp, fun _ _ ↦ ⟨0, by simp⟩⟩

/-- Negative non-tautology witness for `IsCoronaTupleOn`: the zero $1$-tuple $(0)$ on $B(0, 1)$
is not a corona tuple for any $\delta$. -/
theorem not_isCoronaTupleOn_zero_ball (δ : ℝ) :
    ¬ IsCoronaTupleOn (Metric.ball (0 : ℂ) 1) δ (fun _ : Fin 1 ↦ (0 : ℂ → ℂ)) := by
  rintro ⟨_, hδ, _, _, hlow⟩
  rcases hlow 0 (mem_ball_self zero_lt_one) with ⟨_, hj⟩
  simp only [Pi.zero_apply, norm_zero] at hj
  linarith

/-- Positive non-vacuity witness for `HasCoronaBezoutSolutionOn`: the constant $1$-tuple $(1)$ on
$B(0, 1)$ has Bézout bound $1$. -/
theorem exists_hasCoronaBezoutSolutionOn_ball :
    ∃ f : Fin 1 → ℂ → ℂ, HasCoronaBezoutSolutionOn (Metric.ball (0 : ℂ) 1) 1 f :=
  ⟨fun _ _ ↦ 1, zero_le_one, fun _ _ ↦ 1,
    fun _ ↦ isBoundedHolomorphicOn_one (Metric.ball (0 : ℂ) 1),
    fun _ _ _ ↦ by simp, fun _ _ ↦ by simp⟩

/-- Negative non-tautology witness for `HasCoronaBezoutSolutionOn`: the zero $1$-tuple $(0)$ on
$B(0, 1)$ admits no corona Bézout solution. -/
theorem not_hasCoronaBezoutSolutionOn_zero_ball (C : ℝ) :
    ¬ HasCoronaBezoutSolutionOn (Metric.ball (0 : ℂ) 1) C (fun _ : Fin 1 ↦ (0 : ℂ → ℂ)) := by
  rintro ⟨_, g, _, _, hg⟩
  have h0 := hg 0 (mem_ball_self zero_lt_one)
  simp at h0

end BoundedHolomorphicAndCoronaTuple

section CayleyTransport

/-- The Cayley transform $\mathcal{C}(z) = (z - i)/(z + i)$ mapping the open upper half-plane
$\mathbb{H}$ bijectively onto the open unit disc $B(0, 1)$. -/
noncomputable def cayleyTransform (z : ℂ) : ℂ :=
  (z - I) / (z + I)

/-- Pointwise evaluation of `cayleyTransform`. -/
@[simp, grind =]
lemma cayleyTransform_apply (z : ℂ) :
    cayleyTransform z = (z - I) / (z + I) := rfl

/-- Explicit function-level formula for `cayleyTransform`. -/
lemma cayleyTransform_def :
    cayleyTransform = fun z : ℂ ↦ (z - I) / (z + I) := rfl

/-- The inverse Cayley transform $\mathcal{C}^{-1}(w) = i(1 + w)/(1 - w)$ mapping the open unit
disc $B(0, 1)$ bijectively onto the open upper half-plane $\mathbb{H}$. -/
noncomputable def cayleyTransformInv (w : ℂ) : ℂ :=
  I * (1 + w) / (1 - w)

/-- Pointwise evaluation of `cayleyTransformInv`. -/
@[simp, grind =]
lemma cayleyTransformInv_apply (w : ℂ) :
    cayleyTransformInv w = I * (1 + w) / (1 - w) := rfl

/-- Explicit function-level formula for `cayleyTransformInv`. -/
lemma cayleyTransformInv_def :
    cayleyTransformInv = fun w : ℂ ↦ I * (1 + w) / (1 - w) := rfl

/-- Pullback $F \circ \mathcal{C}^{-1} : \mathbb{C} \to \mathbb{C}$ of a function $F$ on the upper
half-plane $\mathbb{H}$ to the open unit disc $B(0, 1)$ via the inverse Cayley transform. -/
noncomputable def cayleyPullbackToDisk (F : ℂ → ℂ) (w : ℂ) : ℂ :=
  F (cayleyTransformInv w)

/-- Pointwise evaluation of `cayleyPullbackToDisk`. -/
@[simp, grind =]
lemma cayleyPullbackToDisk_apply (F : ℂ → ℂ) (w : ℂ) :
    cayleyPullbackToDisk F w = F (cayleyTransformInv w) := rfl

/-- Explicit function-level formula for `cayleyPullbackToDisk`. -/
lemma cayleyPullbackToDisk_def (F : ℂ → ℂ) :
    cayleyPullbackToDisk F = fun w ↦ F (cayleyTransformInv w) := rfl

/-- Pushforward $f \circ \mathcal{C} : \mathbb{C} \to \mathbb{C}$ of a function $f$ on the open
unit disc $B(0, 1)$ to the upper half-plane $\mathbb{H}$ via the Cayley transform. -/
noncomputable def cayleyPushforwardToUHP (f : ℂ → ℂ) (z : ℂ) : ℂ :=
  f (cayleyTransform z)

/-- Pointwise evaluation of `cayleyPushforwardToUHP`. -/
@[simp, grind =]
lemma cayleyPushforwardToUHP_apply (f : ℂ → ℂ) (z : ℂ) :
    cayleyPushforwardToUHP f z = f (cayleyTransform z) := rfl

/-- Explicit function-level formula for `cayleyPushforwardToUHP`. -/
lemma cayleyPushforwardToUHP_def (f : ℂ → ℂ) :
    cayleyPushforwardToUHP f = fun z ↦ f (cayleyTransform z) := rfl

private lemma cayleyTransform_mem_ball {z : ℂ} (hz : z ∈ UpperHalfPlane.upperHalfPlaneSet) :
    cayleyTransform z ∈ Metric.ball (0 : ℂ) 1 :=
  TauCeti.bijOn_sub_I_div_add_I_upperHalfPlaneSet.mapsTo hz

private lemma cayleyTransformInv_mem_upperHalfPlaneSet {w : ℂ}
    (hw : w ∈ Metric.ball (0 : ℂ) 1) :
    cayleyTransformInv w ∈ UpperHalfPlane.upperHalfPlaneSet :=
  TauCeti.bijOn_I_mul_one_add_div_one_sub_ball.mapsTo hw

private lemma cayleyTransformInv_cayleyTransform {z : ℂ}
    (hz : z ∈ UpperHalfPlane.upperHalfPlaneSet) :
    cayleyTransformInv (cayleyTransform z) = z :=
  TauCeti.I_mul_one_add_sub_I_div_add_I_div_one_sub
    (TauCeti.add_I_ne_zero_of_im_nonneg (le_of_lt hz))

private lemma cayleyTransform_cayleyTransformInv {w : ℂ} (hw : w ∈ Metric.ball (0 : ℂ) 1) :
    cayleyTransform (cayleyTransformInv w) = w := by
  have hz : cayleyTransformInv w ∈ UpperHalfPlane.upperHalfPlaneSet :=
    cayleyTransformInv_mem_upperHalfPlaneSet hw
  exact TauCeti.bijOn_I_mul_one_add_div_one_sub_ball.injOn
    (cayleyTransform_mem_ball hz) hw (cayleyTransformInv_cayleyTransform hz)

private lemma differentiableOn_cayleyTransform_upperHalfPlaneSet :
    DifferentiableOn ℂ cayleyTransform UpperHalfPlane.upperHalfPlaneSet :=
  TauCeti.differentiableOn_sub_I_div_add_I_im_nonneg.mono fun _ (hz : 0 < _) ↦ le_of_lt hz

private lemma differentiableOn_cayleyTransformInv_ball :
    DifferentiableOn ℂ cayleyTransformInv (Metric.ball (0 : ℂ) 1) := by
  intro w hw
  have hw1 : w ≠ 1 := by
    rintro rfl
    simp at hw
  exact (TauCeti.hasDerivAt_I_mul_one_add_div_one_sub hw1).differentiableAt.differentiableWithinAt

/-- Pulling back $F \in H^\infty(\mathbb{H})$ along $\mathcal{C}^{-1}$ yields an element of
$H^\infty(B(0, 1))$. -/
theorem isBoundedHolomorphicOn_cayleyPullbackToDisk {F : ℂ → ℂ}
    (hF : IsBoundedHolomorphicOn UpperHalfPlane.upperHalfPlaneSet F) :
    IsBoundedHolomorphicOn (Metric.ball (0 : ℂ) 1) (cayleyPullbackToDisk F) := by
  rcases hF with ⟨hd, M, hM0, hMb⟩
  refine ⟨hd.comp differentiableOn_cayleyTransformInv_ball
    (fun _ ↦ cayleyTransformInv_mem_upperHalfPlaneSet), M, hM0, fun w hw ↦ ?_⟩
  exact hMb (cayleyTransformInv w) (cayleyTransformInv_mem_upperHalfPlaneSet hw)

/-- Pushing forward $f \in H^\infty(B(0, 1))$ along $\mathcal{C}$ yields an element of
$H^\infty(\mathbb{H})$. -/
theorem isBoundedHolomorphicOn_cayleyPushforwardToUHP {f : ℂ → ℂ}
    (hf : IsBoundedHolomorphicOn (Metric.ball (0 : ℂ) 1) f) :
    IsBoundedHolomorphicOn UpperHalfPlane.upperHalfPlaneSet (cayleyPushforwardToUHP f) := by
  rcases hf with ⟨hd, M, hM0, hMb⟩
  refine ⟨hd.comp differentiableOn_cayleyTransform_upperHalfPlaneSet
    (fun _ ↦ cayleyTransform_mem_ball), M, hM0, fun z hz ↦ ?_⟩
  exact hMb (cayleyTransform z) (cayleyTransform_mem_ball hz)

/-- Supremum seminorm contraction for `cayleyPullbackToDisk` on $H^\infty(\mathbb{H})$. -/
theorem supNorm_cayleyPullbackToDisk_le {F : ℂ → ℂ}
    (hF : IsBoundedHolomorphicOn UpperHalfPlane.upperHalfPlaneSet F) :
    BoundedHolomorphicAlg.supNorm (Metric.ball (0 : ℂ) 1) (cayleyPullbackToDisk F) ≤
      BoundedHolomorphicAlg.supNorm UpperHalfPlane.upperHalfPlaneSet F :=
  BoundedHolomorphicAlg.supNorm_le_of_forall_norm_le
    (BoundedHolomorphicAlg.supNorm_nonneg UpperHalfPlane.upperHalfPlaneSet F) fun _ hw ↦
      BoundedHolomorphicAlg.norm_apply_le_supNorm hF (cayleyTransformInv_mem_upperHalfPlaneSet hw)

/-- Supremum seminorm contraction for `cayleyPushforwardToUHP` on $H^\infty(B(0, 1))$. -/
theorem supNorm_cayleyPushforwardToUHP_le {f : ℂ → ℂ}
    (hf : IsBoundedHolomorphicOn (Metric.ball (0 : ℂ) 1) f) :
    BoundedHolomorphicAlg.supNorm UpperHalfPlane.upperHalfPlaneSet (cayleyPushforwardToUHP f) ≤
      BoundedHolomorphicAlg.supNorm (Metric.ball (0 : ℂ) 1) f :=
  BoundedHolomorphicAlg.supNorm_le_of_forall_norm_le
    (BoundedHolomorphicAlg.supNorm_nonneg (Metric.ball (0 : ℂ) 1) f) fun _ hz ↦
      BoundedHolomorphicAlg.norm_apply_le_supNorm hf (cayleyTransform_mem_ball hz)

/-- Isometric preservation of the $H^\infty$ supremum seminorm under Cayley pullback
$H^\infty(\mathbb{H}) \to H^\infty(B(0, 1))$. -/
theorem supNorm_cayleyPullbackToDisk_eq {F : ℂ → ℂ}
    (hF : IsBoundedHolomorphicOn UpperHalfPlane.upperHalfPlaneSet F) :
    BoundedHolomorphicAlg.supNorm (Metric.ball (0 : ℂ) 1) (cayleyPullbackToDisk F) =
      BoundedHolomorphicAlg.supNorm UpperHalfPlane.upperHalfPlaneSet F := by
  refine le_antisymm (supNorm_cayleyPullbackToDisk_le hF) ?_
  refine BoundedHolomorphicAlg.supNorm_le_of_forall_norm_le
    (BoundedHolomorphicAlg.supNorm_nonneg (Metric.ball (0 : ℂ) 1) (cayleyPullbackToDisk F))
    fun z hz ↦ ?_
  have heq : cayleyPullbackToDisk F (cayleyTransform z) = F z := by
    rw [cayleyPullbackToDisk_apply, cayleyTransformInv_cayleyTransform hz]
  rw [← heq]
  exact BoundedHolomorphicAlg.norm_apply_le_supNorm
    (isBoundedHolomorphicOn_cayleyPullbackToDisk hF)
    (cayleyTransform_mem_ball hz)

/-- Isometric preservation of the $H^\infty$ supremum seminorm under Cayley pushforward
$H^\infty(B(0, 1)) \to H^\infty(\mathbb{H})$. -/
theorem supNorm_cayleyPushforwardToUHP_eq {f : ℂ → ℂ}
    (hf : IsBoundedHolomorphicOn (Metric.ball (0 : ℂ) 1) f) :
    BoundedHolomorphicAlg.supNorm UpperHalfPlane.upperHalfPlaneSet (cayleyPushforwardToUHP f) =
      BoundedHolomorphicAlg.supNorm (Metric.ball (0 : ℂ) 1) f := by
  refine le_antisymm (supNorm_cayleyPushforwardToUHP_le hf) ?_
  refine BoundedHolomorphicAlg.supNorm_le_of_forall_norm_le
    (BoundedHolomorphicAlg.supNorm_nonneg UpperHalfPlane.upperHalfPlaneSet
      (cayleyPushforwardToUHP f))
    fun w hw ↦ ?_
  have heq : cayleyPushforwardToUHP f (cayleyTransformInv w) = f w := by
    rw [cayleyPushforwardToUHP_apply, cayleyTransform_cayleyTransformInv hw]
  rw [← heq]
  exact BoundedHolomorphicAlg.norm_apply_le_supNorm
    (isBoundedHolomorphicOn_cayleyPushforwardToUHP hf)
    (cayleyTransformInv_mem_upperHalfPlaneSet hw)

/-- Equivalence of $\delta$-corona tuples between $\mathbb{H}$ and $B(0, 1)$ under
`cayleyPullbackToDisk`. -/
theorem isCoronaTupleOn_cayleyPullbackToDisk_iff {n : ℕ} {δ : ℝ} {F : Fin n → ℂ → ℂ} :
    IsCoronaTupleOn (Metric.ball (0 : ℂ) 1) δ (fun j ↦ cayleyPullbackToDisk (F j)) ↔
      IsCoronaTupleOn UpperHalfPlane.upperHalfPlaneSet δ F := by
  refine ⟨fun ⟨hn, hδ, hhol, hle, hlow⟩ ↦ ⟨hn, hδ, fun j ↦ ?_, fun j z hz ↦ ?_, fun z hz ↦ ?_⟩,
    fun ⟨hn, hδ, hhol, hle, hlow⟩ ↦
      ⟨hn, hδ, fun j ↦ isBoundedHolomorphicOn_cayleyPullbackToDisk (hhol j),
        fun j _ hw ↦ hle j _ (cayleyTransformInv_mem_upperHalfPlaneSet hw),
        fun _ hw ↦ hlow _ (cayleyTransformInv_mem_upperHalfPlaneSet hw)⟩⟩
  · refine (isBoundedHolomorphicOn_cayleyPushforwardToUHP (hhol j)).congr fun z hz ↦ ?_
    simp only [cayleyPushforwardToUHP_apply, cayleyPullbackToDisk_apply]
    rw [cayleyTransformInv_cayleyTransform hz]
  · have h := hle j (cayleyTransform z) (cayleyTransform_mem_ball hz)
    simp only [cayleyPullbackToDisk_apply] at h
    rwa [cayleyTransformInv_cayleyTransform hz] at h
  · rcases hlow (cayleyTransform z) (cayleyTransform_mem_ball hz) with ⟨j, hj⟩
    simp only [cayleyPullbackToDisk_apply] at hj
    rw [cayleyTransformInv_cayleyTransform hz] at hj
    exact ⟨j, hj⟩

/-- Equivalence of corona Bézout solvability with norm bound $C$ between $\mathbb{H}$ and
$B(0, 1)$ under `cayleyPullbackToDisk`. -/
theorem hasCoronaBezoutSolutionOn_upperHalfPlaneSet_iff_ball {n : ℕ} {C : ℝ}
    {F : Fin n → ℂ → ℂ} :
    HasCoronaBezoutSolutionOn UpperHalfPlane.upperHalfPlaneSet C F ↔
      HasCoronaBezoutSolutionOn (Metric.ball (0 : ℂ) 1) C (fun j ↦ cayleyPullbackToDisk (F j)) := by
  refine ⟨fun ⟨hC, G, hGhol, hGle, hGsum⟩ ↦
    ⟨hC, fun j ↦ cayleyPullbackToDisk (G j),
      fun j ↦ isBoundedHolomorphicOn_cayleyPullbackToDisk (hGhol j),
      fun j _ hw ↦ hGle j _ (cayleyTransformInv_mem_upperHalfPlaneSet hw),
      fun _ hw ↦ hGsum _ (cayleyTransformInv_mem_upperHalfPlaneSet hw)⟩,
    fun ⟨hC, g, hghol, hgle, hgsum⟩ ↦
      ⟨hC, fun j ↦ cayleyPushforwardToUHP (g j),
        fun j ↦ isBoundedHolomorphicOn_cayleyPushforwardToUHP (hghol j),
        fun j _ hz ↦ hgle j _ (cayleyTransform_mem_ball hz),
        fun z hz ↦ ?_⟩⟩
  have h := hgsum (cayleyTransform z) (cayleyTransform_mem_ball hz)
  simpa only [cayleyPullbackToDisk_apply, cayleyPushforwardToUHP_apply,
    cayleyTransformInv_cayleyTransform hz] using h

end CayleyTransport

end Complex
