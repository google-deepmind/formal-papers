module

public import PaperLib.Analysis.OperatorAlgebraClassification.IndexExactness
public import Mathlib.Analysis.CStarAlgebra.ContinuousMap
import TauCeti.Analysis.CStarAlgebra.Quotient

/-!
# Cone, Suspension, and the Natural Suspension Isomorphism

Defines the cone $CA = \{f \in C([0, 1], A) \mid f(0) = 0\}$ and suspension
$SA = \{f \in C([0, 1], A) \mid f(0) = f(1) = 0\}$ as closed `NonUnitalStarSubalgebra`s of
$C([0, 1], A)$, proves contractibility of $CA$ ($K_0(CA) = 0$, $K_1(CA) = 0$), shows that $S$
preserves short exact sequences via a piecewise-linear tent partition of unity and
`NonUnitalStarAlgHom.surjective_of_denseRange`, and establishes the natural suspension isomorphism
$$\theta_A : K_1(A) \xrightarrow{\;\simeq_+\;} K_0(SA).$$

## Main declarations

- `CStarAlgebra.coneSubalgebra`, `CStarAlgebra.ConeCStar`, `CStarAlgebra.ConeCStar.nontrivial`,
  `CStarAlgebra.suspSubalgebra`, `CStarAlgebra.SuspCStar`, `CStarAlgebra.SuspCStar.nontrivial`,
  `CStarAlgebra.suspToCone`, `CStarAlgebra.coneEvalOne`, `CStarAlgebra.coneExact`: cone and
  suspension $C^*$-algebras, non-vacuity witnesses, and the canonical cone short exact sequence.
- `CStarAlgebra.ConeCStar.map`, `CStarAlgebra.SuspCStar.map`, `CStarAlgebra.coneHomotopy`,
  `CStarAlgebra.NonUnitalK0.cone_eq_zero`, `CStarAlgebra.NonUnitalK1.cone_eq_zero`: functoriality
  and $K$-theoretic contractibility of the cone.
- `CStarAlgebra.tentFun`, `CStarAlgebra.SuspCStar.map_injective`, `CStarAlgebra.SuspCStar.exact`,
  `CStarAlgebra.SuspCStar.map_surjective`: exactness of the suspension functor via piecewise-linear
  tent partitions of unity.
- `CStarAlgebra.NonUnitalK1.suspHom`, `CStarAlgebra.NonUnitalK1.suspHom_bijective`,
  `CStarAlgebra.NonUnitalK1.suspEquiv`, `CStarAlgebra.NonUnitalK1.suspEquiv_natural`: the natural
  suspension isomorphism $\theta_A : K_1(A) \simeq_+ K_0(SA)$.

## References

- B. Blackadar, *K-Theory for Operator Algebras*, Springer, 1986.
- M. Rørdam, F. Larsen, N. J. Laustsen, *An Introduction to K-Theory for $C^*$-Algebras*,
  Cambridge University Press, 2000.
- N. E. Wegge-Olsen, *K-Theory and $C^*$-Algebras*, Oxford University Press, 1993.
-/

public section

open scoped CStarAlgebra ComplexOrder Topology

namespace CStarAlgebra

/-! ### Cone and Suspension $C^*$-Algebras -/

section ConeAndSuspension

/-- The cone $CA = \{f \in C([0, 1], A) \mid f(0) = 0\}$ as a `NonUnitalStarSubalgebra`. -/
@[expose] def coneSubalgebra (A : Type*) [NonUnitalCStarAlgebra A] :
    NonUnitalStarSubalgebra ℂ C(unitInterval, A) where
  carrier := {f | f 0 = 0}
  add_mem' {f g} hf hg := by change f 0 + g 0 = 0; rw [hf, hg, add_zero]
  zero_mem' := rfl
  mul_mem' {f g} hf hg := by change f 0 * g 0 = 0; rw [hf, zero_mul]
  smul_mem' c {f} hf := by change c • f 0 = 0; rw [hf, smul_zero]
  star_mem' {f} hf := by change star (f 0) = 0; rw [hf, star_zero]

private lemma continuous_eval_unitInterval {A : Type*} [NonUnitalCStarAlgebra A]
    (t : unitInterval) : Continuous (fun f : C(unitInterval, A) ↦ f t) :=
  LipschitzWith.continuous (K := 1) fun f g ↦ by
    simpa [edist_dist] using
      ENNReal.ofReal_le_ofReal (ContinuousMap.dist_apply_le_dist (f := f) (g := g) t)

/-- `coneSubalgebra A` is closed in $C([0, 1], A)$. -/
instance isClosed_coneSubalgebra (A : Type*) [NonUnitalCStarAlgebra A] :
    IsClosed (coneSubalgebra A : Set C(unitInterval, A)) :=
  isClosed_eq (continuous_eval_unitInterval 0) continuous_const

/-- The cone $C^*$-algebra $CA = \{f \in C([0, 1], A) \mid f(0) = 0\}$. -/
abbrev ConeCStar (A : Type*) [NonUnitalCStarAlgebra A] : Type _ :=
  coneSubalgebra A

/-- Non-vacuity: if $A$ is nontrivial, then the cone $CA$ is nontrivial (witnessed by
$t \mapsto t \cdot a$ for $a \ne 0$). -/
theorem ConeCStar.nontrivial (A : Type*) [NonUnitalCStarAlgebra A] [Nontrivial A] :
    Nontrivial (ConeCStar A) := by
  obtain ⟨a, ha⟩ := exists_ne (0 : A)
  let f : ConeCStar A :=
    ⟨⟨fun t ↦ ((t : ℝ) : ℂ) • a,
      (Complex.continuous_ofReal.comp continuous_subtypeVal).smul continuous_const⟩,
      by change ((0 : ℝ) : ℂ) • a = 0; simp⟩
  refine ⟨⟨f, 0, fun h ↦ ha ?_⟩⟩
  have h1 : f.val 1 = 0 := congrArg (fun g : ConeCStar A ↦ g.val 1) h
  simpa [f] using h1

/-- The suspension $SA = \{f \in C([0, 1], A) \mid f(0) = 0 \land f(1) = 0\}$ as a
`NonUnitalStarSubalgebra`. -/
@[expose] def suspSubalgebra (A : Type*) [NonUnitalCStarAlgebra A] :
    NonUnitalStarSubalgebra ℂ C(unitInterval, A) where
  carrier := {f | f 0 = 0 ∧ f 1 = 0}
  add_mem' {f g} hf hg := ⟨by change f 0 + g 0 = 0; rw [hf.1, hg.1, add_zero],
    by change f 1 + g 1 = 0; rw [hf.2, hg.2, add_zero]⟩
  zero_mem' := ⟨rfl, rfl⟩
  mul_mem' {f g} hf hg := ⟨by change f 0 * g 0 = 0; rw [hf.1, zero_mul],
    by change f 1 * g 1 = 0; rw [hf.2, zero_mul]⟩
  smul_mem' c {f} hf := ⟨by change c • f 0 = 0; rw [hf.1, smul_zero],
    by change c • f 1 = 0; rw [hf.2, smul_zero]⟩
  star_mem' {f} hf := ⟨by change star (f 0) = 0; rw [hf.1, star_zero],
    by change star (f 1) = 0; rw [hf.2, star_zero]⟩

/-- `suspSubalgebra A` is closed in $C([0, 1], A)$. -/
instance isClosed_suspSubalgebra (A : Type*) [NonUnitalCStarAlgebra A] :
    IsClosed (suspSubalgebra A : Set C(unitInterval, A)) :=
  (isClosed_eq (continuous_eval_unitInterval 0) continuous_const).inter
    (isClosed_eq (continuous_eval_unitInterval 1) continuous_const)

/-- The suspension $C^*$-algebra $SA = \{f \in C([0, 1], A) \mid f(0) = f(1) = 0\}$. -/
abbrev SuspCStar (A : Type*) [NonUnitalCStarAlgebra A] : Type _ :=
  suspSubalgebra A

/-- Non-vacuity: if $A$ is nontrivial, then the suspension $SA$ is nontrivial (witnessed by
$t \mapsto t(1 - t) \cdot a$ for $a \ne 0$). -/
theorem SuspCStar.nontrivial (A : Type*) [NonUnitalCStarAlgebra A] [Nontrivial A] :
    Nontrivial (SuspCStar A) := by
  obtain ⟨a, ha⟩ := exists_ne (0 : A)
  let f : SuspCStar A :=
    ⟨⟨fun t ↦ (((t : ℝ) * (1 - (t : ℝ)) : ℝ) : ℂ) • a,
      (Complex.continuous_ofReal.comp
        (continuous_subtypeVal.mul (continuous_const.sub continuous_subtypeVal))).smul
        continuous_const⟩,
      ⟨by change ((((0 : ℝ) * (1 - (0 : ℝ)) : ℝ) : ℂ) • a) = 0; simp,
       by change ((((1 : ℝ) * (1 - (1 : ℝ)) : ℝ) : ℂ) • a) = 0; simp⟩⟩
  refine ⟨⟨f, 0, fun h ↦ ha ?_⟩⟩
  let mid : unitInterval := ⟨(1 / 2 : ℝ), by norm_num, by norm_num⟩
  have hmid : f.val mid = 0 := congrArg (fun g : SuspCStar A ↦ g.val mid) h
  have hscalar : (((mid : ℝ) * (1 - (mid : ℝ)) : ℝ) : ℂ) ≠ 0 := by
    norm_num [mid]
  exact (smul_eq_zero.mp hmid).resolve_left hscalar

/-- Canonical inclusion $SA \hookrightarrow CA$. -/
@[expose] def suspToCone (A : Type*) [NonUnitalCStarAlgebra A] :
    SuspCStar A →⋆ₙₐ[ℂ] ConeCStar A where
  toFun f := ⟨f.val, f.property.1⟩
  map_add' _ _ := rfl
  map_zero' := rfl
  map_mul' _ _ := rfl
  map_smul' _ _ := rfl
  map_star' _ := rfl

/-- Underlying continuous map of `suspToCone A f`. -/
@[simp] lemma suspToCone_apply {A : Type*} [NonUnitalCStarAlgebra A] (f : SuspCStar A) :
    (suspToCone A f).val = f.val := rfl

/-- The canonical inclusion $SA \hookrightarrow CA$ is injective. -/
lemma suspToCone_injective (A : Type*) [NonUnitalCStarAlgebra A] :
    Function.Injective (suspToCone A) :=
  fun _ _ h ↦ Subtype.ext (congrArg (fun f : ConeCStar A ↦ f.val) h)

/-- Canonical evaluation $CA \to A$ at $t = 1$. -/
@[expose] def coneEvalOne (A : Type*) [NonUnitalCStarAlgebra A] : ConeCStar A →⋆ₙₐ[ℂ] A where
  toFun f := f.val 1
  map_add' _ _ := rfl
  map_zero' := rfl
  map_mul' _ _ := rfl
  map_smul' _ _ := rfl
  map_star' _ := rfl

/-- Evaluation formula for `coneEvalOne A f`. -/
@[simp] lemma coneEvalOne_apply {A : Type*} [NonUnitalCStarAlgebra A] (f : ConeCStar A) :
    coneEvalOne A f = f.val 1 := rfl

/-- Endpoint evaluation $\mathrm{ev}_1 : CA \to^{\star} A$ is surjective. -/
lemma coneEvalOne_surjective (A : Type*) [NonUnitalCStarAlgebra A] :
    Function.Surjective (coneEvalOne A) := by
  intro a
  let f : C(unitInterval, A) :=
    ⟨fun t ↦ ((t : ℝ) : ℂ) • a,
      (Complex.continuous_ofReal.comp continuous_subtypeVal).smul continuous_const⟩
  have hf0 : f 0 = 0 := by change ((0 : ℝ) : ℂ) • a = 0; simp
  exact ⟨⟨f, hf0⟩, by change ((1 : ℝ) : ℂ) • a = a; simp⟩

/-- Exactness of the cone sequence $0 \to SA \to CA \xrightarrow{\mathrm{ev}_1} A \to 0$. -/
lemma coneExact (A : Type*) [NonUnitalCStarAlgebra A] (f : ConeCStar A) :
    coneEvalOne A f = 0 ↔ f ∈ Set.range (suspToCone A) := by
  constructor
  · intro h1
    exact ⟨⟨f.val, f.property, h1⟩, Subtype.ext rfl⟩
  · rintro ⟨g, rfl⟩
    exact g.property.2

/-- Functoriality of `ConeCStar`. -/
@[expose] def ConeCStar.map {A B : Type*} [NonUnitalCStarAlgebra A] [NonUnitalCStarAlgebra B]
    (φ : A →⋆ₙₐ[ℂ] B) : ConeCStar A →⋆ₙₐ[ℂ] ConeCStar B where
  toFun f := ⟨⟨fun t ↦ φ (f.val t), (map_continuous φ).comp f.val.continuous⟩, by
    change φ (f.val 0) = 0; rw [f.property, map_zero]⟩
  map_add' _ _ := Subtype.ext (ContinuousMap.ext fun _ ↦ map_add φ _ _)
  map_zero' := Subtype.ext (ContinuousMap.ext fun _ ↦ map_zero φ)
  map_mul' _ _ := Subtype.ext (ContinuousMap.ext fun _ ↦ map_mul φ _ _)
  map_smul' c _ := Subtype.ext (ContinuousMap.ext fun _ ↦ map_smul φ c _)
  map_star' _ := Subtype.ext (ContinuousMap.ext fun _ ↦ map_star φ _)

/-- Pointwise evaluation of `ConeCStar.map φ f`. -/
@[simp] lemma ConeCStar.map_apply {A B : Type*} [NonUnitalCStarAlgebra A] [NonUnitalCStarAlgebra B]
    (φ : A →⋆ₙₐ[ℂ] B) (f : ConeCStar A) (t : unitInterval) :
    (ConeCStar.map φ f).val t = φ (f.val t) := rfl

/-- Functoriality of `SuspCStar`. -/
@[expose] def SuspCStar.map {A B : Type*} [NonUnitalCStarAlgebra A] [NonUnitalCStarAlgebra B]
    (φ : A →⋆ₙₐ[ℂ] B) : SuspCStar A →⋆ₙₐ[ℂ] SuspCStar B where
  toFun f := ⟨⟨fun t ↦ φ (f.val t), (map_continuous φ).comp f.val.continuous⟩,
    ⟨by change φ (f.val 0) = 0; rw [f.property.1, map_zero],
     by change φ (f.val 1) = 0; rw [f.property.2, map_zero]⟩⟩
  map_add' _ _ := Subtype.ext (ContinuousMap.ext fun _ ↦ map_add φ _ _)
  map_zero' := Subtype.ext (ContinuousMap.ext fun _ ↦ map_zero φ)
  map_mul' _ _ := Subtype.ext (ContinuousMap.ext fun _ ↦ map_mul φ _ _)
  map_smul' c _ := Subtype.ext (ContinuousMap.ext fun _ ↦ map_smul φ c _)
  map_star' _ := Subtype.ext (ContinuousMap.ext fun _ ↦ map_star φ _)

/-- Pointwise evaluation of `SuspCStar.map φ f`. -/
@[simp] lemma SuspCStar.map_apply {A B : Type*} [NonUnitalCStarAlgebra A] [NonUnitalCStarAlgebra B]
    (φ : A →⋆ₙₐ[ℂ] B) (f : SuspCStar A) (t : unitInterval) :
    (SuspCStar.map φ f).val t = φ (f.val t) := rfl

/-- `SuspCStar.map` sends the identity morphism to the identity morphism. -/
@[simp] lemma SuspCStar.map_id (A : Type*) [NonUnitalCStarAlgebra A] :
    SuspCStar.map (NonUnitalStarAlgHom.id ℂ A) = NonUnitalStarAlgHom.id ℂ (SuspCStar A) :=
  NonUnitalStarAlgHom.ext fun _ ↦ Subtype.ext (ContinuousMap.ext fun _ ↦ rfl)

/-- `SuspCStar.map` preserves composition of $*$-homomorphisms. -/
lemma SuspCStar.map_comp {A B C : Type*} [NonUnitalCStarAlgebra A] [NonUnitalCStarAlgebra B]
    [NonUnitalCStarAlgebra C] (ψ : B →⋆ₙₐ[ℂ] C) (φ : A →⋆ₙₐ[ℂ] B) :
    SuspCStar.map (ψ.comp φ) = (SuspCStar.map ψ).comp (SuspCStar.map φ) :=
  NonUnitalStarAlgHom.ext fun _ ↦ Subtype.ext (ContinuousMap.ext fun _ ↦ rfl)

/-! ### Contractibility of the Cone -/

/-- Rescaling homotopy $H_t(f)(s) = f(t s)$ contracting `ConeCStar A` to $0$. -/
@[expose] def coneHomotopy (A : Type*) [NonUnitalCStarAlgebra A] (t : unitInterval) :
    ConeCStar A →⋆ₙₐ[ℂ] ConeCStar A where
  toFun f :=
    ⟨⟨fun s ↦ f.val (t * s),
      f.val.continuous.comp (continuous_const.mul continuous_id)⟩,
      by change f.val (t * 0) = 0; rw [mul_zero]; exact f.property⟩
  map_add' _ _ := Subtype.ext (ContinuousMap.ext fun _ ↦ rfl)
  map_zero' := Subtype.ext (ContinuousMap.ext fun _ ↦ rfl)
  map_mul' _ _ := Subtype.ext (ContinuousMap.ext fun _ ↦ rfl)
  map_smul' _ _ := Subtype.ext (ContinuousMap.ext fun _ ↦ rfl)
  map_star' _ := Subtype.ext (ContinuousMap.ext fun _ ↦ rfl)

/-- At $t = 0$, the contraction homotopy `coneHomotopy A` is the zero map. -/
lemma coneHomotopy_zero (A : Type*) [NonUnitalCStarAlgebra A] :
    coneHomotopy A 0 = 0 := by
  refine NonUnitalStarAlgHom.ext fun f ↦ Subtype.ext (ContinuousMap.ext fun s ↦ ?_)
  change f.val (0 * s) = 0
  rw [zero_mul]
  exact f.property

/-- At $t = 1$, the contraction homotopy `coneHomotopy A` is the identity. -/
lemma coneHomotopy_one (A : Type*) [NonUnitalCStarAlgebra A] :
    coneHomotopy A 1 = NonUnitalStarAlgHom.id ℂ (ConeCStar A) := by
  refine NonUnitalStarAlgHom.ext fun f ↦ Subtype.ext (ContinuousMap.ext fun s ↦ ?_)
  change f.val (1 * s) = f.val s
  rw [one_mul]

/-- Pointwise norm-continuity of the cone contraction homotopy $t \mapsto H_t(f)$. -/
lemma continuous_coneHomotopy (A : Type*) [NonUnitalCStarAlgebra A] (f : ConeCStar A) :
    Continuous fun t : unitInterval ↦ coneHomotopy A t f := by
  rw [Metric.continuous_iff]
  intro t₀ ε hε
  have huc : UniformContinuous f.val :=
      CompactSpace.uniformContinuous_of_continuous f.val.continuous
  obtain ⟨δ, hδpos, hδ⟩ := Metric.uniformContinuous_iff.mp huc (ε / 2) (half_pos hε)
  refine ⟨δ, hδpos, fun t ht ↦ ?_⟩
  change dist (coneHomotopy A t f).val (coneHomotopy A t₀ f).val < ε
  rw [dist_eq_norm]
  refine lt_of_le_of_lt ((ContinuousMap.norm_le _ (le_of_lt (half_pos hε))).mpr fun s ↦ ?_)
    (half_lt_self hε)
  change ‖f.val (t * s) - f.val (t₀ * s)‖ ≤ ε / 2
  rw [← dist_eq_norm]
  refine le_of_lt (hδ ?_)
  change |(t : ℝ) * (s : ℝ) - (t₀ : ℝ) * (s : ℝ)| < δ
  rw [← sub_mul, abs_mul, abs_of_nonneg s.property.1]
  calc |(t : ℝ) - (t₀ : ℝ)| * (s : ℝ)
      ≤ |(t : ℝ) - (t₀ : ℝ)| * 1 := mul_le_mul_of_nonneg_left s.property.2 (abs_nonneg _)
    _ = dist t t₀ := by rw [mul_one, Subtype.dist_eq, Real.dist_eq]
    _ < δ := ht

/-- $K_0(CA) = 0$ for every $C^*$-algebra $A$. -/
theorem NonUnitalK0.cone_eq_zero (A : Type*) [NonUnitalCStarAlgebra A]
    (x : NonUnitalK0 (ConeCStar A)) : x = 0 := by
  have hhom := NonUnitalK0.map_eq_of_homotopy (continuous_coneHomotopy A)
  rw [coneHomotopy_zero, coneHomotopy_one, NonUnitalK0.map_id, NonUnitalK0.map_zero_hom] at hhom
  exact (DFunLike.congr_fun hhom x).symm

/-- $K_1(CA) = 0$ for every $C^*$-algebra $A$. -/
theorem NonUnitalK1.cone_eq_zero (A : Type*) [NonUnitalCStarAlgebra A]
    (x : NonUnitalK1 (ConeCStar A)) : x = 0 := by
  have hhom := NonUnitalK1.map_eq_of_homotopy (continuous_coneHomotopy A)
  rw [coneHomotopy_zero, coneHomotopy_one, NonUnitalK1.map_id, NonUnitalK1.map_zero_hom] at hhom
  exact (DFunLike.congr_fun hhom x).symm

/-! ### Exactness of the Suspension Functor -/

/-- Tent function $\varphi_k(t) = \max(0, 1 - N |t - k/N|)$ on $[0, 1]$. -/
@[expose] noncomputable def tentFun (N : ℕ) (k : Fin (N + 1)) (t : unitInterval) : ℝ :=
  max 0 (1 - (N : ℝ) * |(t : ℝ) - (k : ℝ) / (N : ℝ)|)

/-- Each tent function `tentFun N k` is continuous on $[0, 1]$. -/
lemma continuous_tentFun (N : ℕ) (k : Fin (N + 1)) : Continuous (tentFun N k) :=
  continuous_const.max (continuous_const.sub
    (continuous_const.mul ((continuous_subtypeVal.sub continuous_const).abs)))

/-- Tent functions take nonnegative values on $[0, 1]$. -/
lemma tentFun_nonneg (N : ℕ) (k : Fin (N + 1)) (t : unitInterval) : 0 ≤ tentFun N k t :=
  le_max_left _ _

/-- For $N > 0$ and $k > 0$, the tent function `tentFun N k` vanishes at $0$. -/
lemma tentFun_zero_of_pos {N : ℕ} (hN : 0 < N) (k : Fin (N + 1)) (hk : 0 < k.val) :
    tentFun N k 0 = 0 := by
  have hNpos : (0 : ℝ) < N := Nat.cast_pos.mpr hN
  have hk1 : (1 : ℝ) ≤ (k : ℝ) := by exact_mod_cast hk
  simp only [tentFun, Set.Icc.coe_zero, zero_sub, abs_neg,
    abs_of_nonneg (div_nonneg (Nat.cast_nonneg _) hNpos.le), mul_div_cancel₀ _ hNpos.ne']
  exact max_eq_left (by linarith)

/-- For $N > 0$ and $k < N$, the tent function `tentFun N k` vanishes at $1$. -/
lemma tentFun_one_of_lt {N : ℕ} (hN : 0 < N) (k : Fin (N + 1)) (hk : k.val < N) :
    tentFun N k 1 = 0 := by
  have hNpos : (0 : ℝ) < N := Nat.cast_pos.mpr hN
  have hle : (k : ℝ) + 1 ≤ (N : ℝ) := by exact_mod_cast hk
  have hsub : 0 ≤ 1 - (k : ℝ) / (N : ℝ) := by
    rw [sub_nonneg, div_le_one hNpos]; linarith
  simp only [tentFun, Set.Icc.coe_one, abs_of_nonneg hsub, mul_sub, mul_one,
    mul_div_cancel₀ _ hNpos.ne']
  exact max_eq_left (by linarith)

/-- Partition-of-unity identity: the tent functions `tentFun N k` sum to $1$ on $[0, 1]$. -/
lemma sum_tentFun {N : ℕ} (hN : 0 < N) (t : unitInterval) :
    ∑ k : Fin (N + 1), tentFun N k t = 1 := by
  have hNpos : (0 : ℝ) < N := Nat.cast_pos.mpr hN
  by_cases ht1 : (t : ℝ) = 1
  · rw [Finset.sum_eq_single (Fin.last N)]
    · simp only [tentFun, ht1, Fin.val_last, div_self hNpos.ne', sub_self, abs_zero,
        mul_zero, sub_zero]
      exact max_eq_right zero_le_one
    · intro k _ hk
      have hklt : k.val < N := by
        have := k.isLt; have hne : k.val ≠ N := fun h ↦ hk (Fin.ext h); omega
      have : t = 1 := Subtype.ext ht1
      rw [this]; exact tentFun_one_of_lt hN k hklt
    · intro h; exact (h (Finset.mem_univ _)).elim
  · have htlt : (t : ℝ) < 1 := lt_of_le_of_ne t.property.2 ht1
    let m := Nat.floor ((N : ℝ) * (t : ℝ))
    have hm_le : (m : ℝ) ≤ (N : ℝ) * (t : ℝ) := Nat.floor_le (mul_nonneg hNpos.le t.property.1)
    have hm_lt : (N : ℝ) * (t : ℝ) < (m : ℝ) + 1 := Nat.lt_floor_add_one _
    have hmN : m < N := by
      have : (m : ℝ) < (N : ℝ) := lt_of_le_of_lt hm_le (by nlinarith)
      exact_mod_cast this
    let km : Fin (N + 1) := ⟨m, by omega⟩
    let km1 : Fin (N + 1) := ⟨m + 1, by omega⟩
    have hne : km ≠ km1 := fun h ↦ by have := congrArg Fin.val h; simp [km, km1] at this
    have hmul_gen (k : Fin (N + 1)) :
        (N : ℝ) * |(t : ℝ) - (k : ℝ) / (N : ℝ)| = |(N : ℝ) * (t : ℝ) - (k : ℝ)| := by
      nth_rw 1 [← abs_of_pos hNpos]
      rw [← abs_mul, mul_sub, mul_div_cancel₀ _ hNpos.ne']
    have hsum : ∑ k : Fin (N + 1), tentFun N k t = tentFun N km t + tentFun N km1 t := by
      rw [← Finset.sum_pair (f := fun k ↦ tentFun N k t) hne]
      symm
      refine Finset.sum_subset (Finset.subset_univ _) fun k _ hk ↦ ?_
      simp only [Finset.mem_insert, Finset.mem_singleton, not_or] at hk
      have hk_ne1 : k.val ≠ m := fun h ↦ hk.1 (Fin.ext h)
      have hk_ne2 : k.val ≠ m + 1 := fun h ↦ hk.2 (Fin.ext h)
      rw [tentFun, hmul_gen k]
      apply max_eq_left
      rcases lt_or_gt_of_ne hk_ne1 with hlt | hgt
      · have hk_le : (k : ℝ) + 1 ≤ (m : ℝ) := by exact_mod_cast hlt
        rw [abs_of_nonneg (by linarith)]; linarith
      · have hk_ge : (m : ℝ) + 2 ≤ (k : ℝ) := by exact_mod_cast (show m + 1 < k.val by omega)
        rw [abs_of_neg (by linarith)]; linarith
    rw [hsum]
    have hmul_m : (N : ℝ) * |(t : ℝ) - (km : ℝ) / (N : ℝ)| = (N : ℝ) * (t : ℝ) - (m : ℝ) := by
      rw [hmul_gen km, show (km : ℝ) = (m : ℝ) by rfl, abs_of_nonneg (sub_nonneg.mpr hm_le)]
    have hmul_m1 : (N : ℝ) * |(t : ℝ) - (km1 : ℝ) / (N : ℝ)| =
        ((m : ℝ) + 1) - (N : ℝ) * (t : ℝ) := by
      rw [hmul_gen km1, show (km1 : ℝ) = (m : ℝ) + 1 by simp [km1],
        abs_of_neg (by linarith), neg_sub]
    rw [tentFun, tentFun, hmul_m, hmul_m1,
      max_eq_right (by linarith), max_eq_right (by linarith)]
    ring

/-- Support bound: if `tentFun N k t > 0`, then $|t - k / N| < 1 / N$. -/
lemma dist_lt_of_tentFun_pos {N : ℕ} (hN : 0 < N) (k : Fin (N + 1)) (t : unitInterval)
    (hpos : 0 < tentFun N k t) :
    |(t : ℝ) - (k : ℝ) / (N : ℝ)| < 1 / (N : ℝ) := by
  have hNpos : (0 : ℝ) < N := Nat.cast_pos.mpr hN
  have h1 : 0 < 1 - (N : ℝ) * |(t : ℝ) - (k : ℝ) / (N : ℝ)| := by
    rw [tentFun] at hpos
    exact (lt_max_iff.mp hpos).resolve_left (lt_irrefl 0)
  rw [lt_div_iff₀ hNpos, mul_comm]; linarith

/-- `SuspCStar.map` preserves injectivity. -/
lemma SuspCStar.map_injective {I E : Type*} [NonUnitalCStarAlgebra I] [NonUnitalCStarAlgebra E]
    {j : I →⋆ₙₐ[ℂ] E} (hj : Function.Injective j) :
    Function.Injective (SuspCStar.map j) := fun _ _ h ↦
  Subtype.ext (ContinuousMap.ext fun t ↦
    hj (congrFun (congrArg DFunLike.coe (congrArg Subtype.val h)) t))

/-- `SuspCStar.map` preserves exactness at the middle term. -/
lemma SuspCStar.exact {I E Q : Type*} [NonUnitalCStarAlgebra I] [NonUnitalCStarAlgebra E]
    [NonUnitalCStarAlgebra Q] {j : I →⋆ₙₐ[ℂ] E} {q : E →⋆ₙₐ[ℂ] Q}
    (hj : Function.Injective j) (hexact : ∀ e, q e = 0 ↔ e ∈ Set.range j) (f : SuspCStar E) :
    SuspCStar.map q f = 0 ↔ f ∈ Set.range (SuspCStar.map j) := by
  constructor
  · intro hqf
    have hlift : ∀ t : unitInterval, ∃ a : I, j a = f.val t := fun t ↦
      (hexact (f.val t)).mp (congrFun (congrArg DFunLike.coe (congrArg Subtype.val hqf)) t)
    choose g hg using hlift
    have hj_iso : Isometry j := NonUnitalStarAlgHom.isometry j hj
    have hg_cont : Continuous g := by
      rw [hj_iso.isUniformInducing.isInducing.continuous_iff]
      change Continuous fun t ↦ j (g t)
      simp_rw [hg]; exact f.val.continuous
    have hg0 : g 0 = 0 := hj (by rw [hg, f.property.1, map_zero])
    have hg1 : g 1 = 0 := hj (by rw [hg, f.property.2, map_zero])
    exact ⟨⟨⟨g, hg_cont⟩, hg0, hg1⟩, Subtype.ext (ContinuousMap.ext hg)⟩
  · rintro ⟨g, rfl⟩
    refine Subtype.ext (ContinuousMap.ext fun t ↦ ?_)
    exact (hexact (j (g.val t))).mpr ⟨g.val t, rfl⟩

/-- `SuspCStar.map` preserves surjectivity (via tent-function approximation +
`NonUnitalStarAlgHom.surjective_of_denseRange`). -/
theorem SuspCStar.map_surjective {E Q : Type*} [NonUnitalCStarAlgebra E] [NonUnitalCStarAlgebra Q]
    {q : E →⋆ₙₐ[ℂ] Q} (hq : Function.Surjective q) :
    Function.Surjective (SuspCStar.map q) := by
  refine NonUnitalStarAlgHom.surjective_of_denseRange ?_
  rw [Metric.denseRange_iff]
  intro g ε hε
  have huc : UniformContinuous g.val :=
      CompactSpace.uniformContinuous_of_continuous g.val.continuous
  obtain ⟨δ, hδpos, hδ⟩ := Metric.uniformContinuous_iff.mp huc (ε / 2) (half_pos hε)
  obtain ⟨N, hN⟩ := exists_nat_gt (1 / δ)
  have hNpos : 0 < N := by
    by_contra h0; push Not at h0
    have hN0 : N = 0 := Nat.eq_zero_of_le_zero h0
    rw [hN0, Nat.cast_zero] at hN
    linarith [one_div_pos.mpr hδpos]
  have hinv_lt : 1 / (N : ℝ) < δ := by
    rw [div_lt_iff₀ (Nat.cast_pos.mpr hNpos)]
    have h1 := (div_lt_iff₀ hδpos).mp hN
    linarith
  let gridPt : Fin (N + 1) → unitInterval := fun k ↦
    ⟨(k : ℝ) / (N : ℝ), div_nonneg (Nat.cast_nonneg _) (Nat.cast_nonneg _),
      (div_le_one (Nat.cast_pos.mpr hNpos)).mpr (by exact_mod_cast Nat.le_of_lt_succ k.isLt)⟩
  have hlift : ∀ k : Fin (N + 1), ∃ e : E, q e = g.val (gridPt k) ∧
      (k.val = 0 ∨ k.val = N → e = 0) := fun k ↦ by
    by_cases hk0 : k.val = 0
    · refine ⟨0, ?_, fun _ ↦ rfl⟩
      have hpt : gridPt k = 0 := Subtype.ext (by simp [gridPt, hk0])
      rw [hpt, map_zero]; exact g.property.1.symm
    · by_cases hkN : k.val = N
      · refine ⟨0, ?_, fun _ ↦ rfl⟩
        have hpt : gridPt k = 1 := Subtype.ext (by
          simp [gridPt, hkN, (Nat.cast_pos.mpr hNpos).ne'])
        rw [hpt, map_zero]; exact g.property.2.symm
      · obtain ⟨e, he⟩ := hq (g.val (gridPt k))
        exact ⟨e, he, fun h ↦ (h.elim hk0 hkN).elim⟩
  choose e heq he0 using hlift
  let fFun : unitInterval → E := fun t ↦
    ∑ k : Fin (N + 1), ((tentFun N k t : ℝ) : ℂ) • e k
  have hf_cont : Continuous fFun := by
    change Continuous fun t : unitInterval ↦
      ∑ k ∈ (Finset.univ : Finset (Fin (N + 1))), ((tentFun N k t : ℝ) : ℂ) • e k
    refine Finset.induction_on (Finset.univ : Finset (Fin (N + 1))) ?_ ?_
    · simpa using (continuous_const : Continuous fun _ : unitInterval ↦ (0 : E))
    · intro k s hk ih
      have hterm : Continuous fun t : unitInterval ↦ ((tentFun N k t : ℝ) : ℂ) • e k :=
        (Complex.continuous_ofReal.comp (continuous_tentFun N k)).smul continuous_const
      simp only [Finset.sum_insert hk]
      exact hterm.add ih
  have hf0 : fFun 0 = 0 := Finset.sum_eq_zero fun k _ ↦ by
    by_cases hk : k.val = 0
    · rw [he0 k (Or.inl hk), smul_zero]
    · rw [tentFun_zero_of_pos hNpos k (Nat.pos_of_ne_zero hk), Complex.ofReal_zero, zero_smul]
  have hf1 : fFun 1 = 0 := Finset.sum_eq_zero fun k _ ↦ by
    by_cases hk : k.val = N
    · rw [he0 k (Or.inr hk), smul_zero]
    · have hklt : k.val < N := by have := k.isLt; omega
      rw [tentFun_one_of_lt hNpos k hklt, Complex.ofReal_zero, zero_smul]
  refine ⟨⟨⟨fFun, hf_cont⟩, hf0, hf1⟩, ?_⟩
  change dist g.val (SuspCStar.map q ⟨⟨fFun, hf_cont⟩, hf0, hf1⟩).val < ε
  rw [dist_comm, dist_eq_norm]
  refine lt_of_le_of_lt ((ContinuousMap.norm_le _ (le_of_lt (half_pos hε))).mpr fun t ↦ ?_)
    (half_lt_self hε)
  change ‖q (fFun t) - g.val t‖ ≤ ε / 2
  have hqf : q (fFun t) = ∑ k : Fin (N + 1), ((tentFun N k t : ℝ) : ℂ) • g.val (gridPt k) := by
    simp only [fFun, map_sum, map_smul, heq]
  have hgt : g.val t = ∑ k : Fin (N + 1), ((tentFun N k t : ℝ) : ℂ) • g.val t := by
    rw [← Finset.sum_smul]
    have hsumC : (∑ k : Fin (N + 1), ((tentFun N k t : ℝ) : ℂ)) = 1 := by
      rw [← Complex.ofReal_sum, sum_tentFun hNpos t, Complex.ofReal_one]
    rw [hsumC, one_smul]
  rw [hqf, hgt, ← Finset.sum_sub_distrib]
  calc ‖∑ k : Fin (N + 1), (((tentFun N k t : ℝ) : ℂ) • g.val (gridPt k) -
          ((tentFun N k t : ℝ) : ℂ) • g.val t)‖
      ≤ ∑ k : Fin (N + 1), ‖((tentFun N k t : ℝ) : ℂ) • (g.val (gridPt k) - g.val t)‖ := by
        simpa [smul_sub] using norm_sum_le Finset.univ
          (fun k ↦ ((tentFun N k t : ℝ) : ℂ) • (g.val (gridPt k) - g.val t))
    _ = ∑ k : Fin (N + 1), tentFun N k t * ‖g.val (gridPt k) - g.val t‖ := by
        refine Finset.sum_congr rfl fun k _ ↦ ?_
        rw [norm_smul, Complex.norm_real, Real.norm_of_nonneg (tentFun_nonneg N k t)]
    _ ≤ ∑ k : Fin (N + 1), tentFun N k t * (ε / 2) := by
        refine Finset.sum_le_sum fun k _ ↦ ?_
        by_cases hpos : 0 < tentFun N k t
        · refine mul_le_mul_of_nonneg_left (le_of_lt ?_) (tentFun_nonneg N k t)
          rw [← dist_eq_norm]
          refine hδ ?_
          change |(k : ℝ) / (N : ℝ) - (t : ℝ)| < δ
          rw [abs_sub_comm]
          exact lt_trans (dist_lt_of_tentFun_pos hNpos k t hpos) hinv_lt
        · have h0 : tentFun N k t = 0 :=
            le_antisymm (not_lt.mp hpos) (tentFun_nonneg N k t)
          rw [h0, zero_mul, zero_mul]
    _ = ε / 2 := by rw [← Finset.sum_mul, sum_tentFun hNpos t, one_mul]

/-! ### The Natural Suspension Isomorphism $\theta_A : K_1(A) \simeq_+ K_0(SA)$ -/

/-- The canonical connecting homomorphism $\theta_A : K_1(A) \to_+ K_0(SA)$ of the cone short exact
sequence $0 \to SA \to CA \to A \to 0$. -/
@[expose] noncomputable def NonUnitalK1.suspHom (A : Type*) [NonUnitalCStarAlgebra A] :
    NonUnitalK1 A →+ NonUnitalK0 (SuspCStar A) :=
  NonUnitalK1.indexMap (suspToCone_injective A) (coneEvalOne_surjective A) (coneExact A)

/-- `NonUnitalK1.suspHom A` is bijective. -/
theorem NonUnitalK1.suspHom_bijective (A : Type*) [NonUnitalCStarAlgebra A] :
    Function.Bijective (NonUnitalK1.suspHom A) := by
  constructor
  · refine (injective_iff_map_eq_zero (NonUnitalK1.suspHom A)).mpr fun x hx ↦ ?_
    obtain ⟨y, rfl⟩ := (NonUnitalK1.indexMap_ker_eq_range
      (suspToCone_injective A) (coneEvalOne_surjective A) (coneExact A) x).mp hx
    rw [NonUnitalK1.cone_eq_zero A y, map_zero]
  · intro y
    have hy : NonUnitalK0.map (suspToCone A) y = 0 := NonUnitalK0.cone_eq_zero A _
    exact (NonUnitalK0.ker_map_eq_range_indexMap
      (suspToCone_injective A) (coneEvalOne_surjective A) (coneExact A) y).mp hy

/-- The natural **suspension isomorphism** $\theta_A : K_1(A) \simeq_+ K_0(SA)$. -/
@[expose] noncomputable def NonUnitalK1.suspEquiv (A : Type*) [NonUnitalCStarAlgebra A] :
    NonUnitalK1 A ≃+ NonUnitalK0 (SuspCStar A) :=
  AddEquiv.ofBijective (NonUnitalK1.suspHom A) (NonUnitalK1.suspHom_bijective A)

/-- Evaluation of the suspension isomorphism `NonUnitalK1.suspEquiv A`. -/
@[simp] lemma NonUnitalK1.suspEquiv_apply {A : Type*} [NonUnitalCStarAlgebra A]
    (x : NonUnitalK1 A) :
    NonUnitalK1.suspEquiv A x = NonUnitalK1.suspHom A x := rfl

/-- **Naturality of the suspension isomorphism**: $K_0(S\varphi) \circ \theta_A =
\theta_B \circ K_1(\varphi)$. -/
theorem NonUnitalK1.suspEquiv_natural {A B : Type*} [NonUnitalCStarAlgebra A]
    [NonUnitalCStarAlgebra B] (φ : A →⋆ₙₐ[ℂ] B) (x : NonUnitalK1 A) :
    NonUnitalK0.map (SuspCStar.map φ) (NonUnitalK1.suspEquiv A x) =
      NonUnitalK1.suspEquiv B (NonUnitalK1.map φ x) :=
  NonUnitalK1.indexMap_natural (suspToCone_injective A) (coneEvalOne_surjective A) (coneExact A)
    (suspToCone_injective B) (coneEvalOne_surjective B) (coneExact B)
    (SuspCStar.map φ) (ConeCStar.map φ) φ (fun _ ↦ rfl) (fun _ ↦ rfl) x

end ConeAndSuspension

end CStarAlgebra
