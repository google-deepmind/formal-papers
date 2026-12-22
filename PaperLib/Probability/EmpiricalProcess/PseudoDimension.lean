module

public import PaperLib.Probability.EmpiricalProcess.Shattering
public import Mathlib.Topology.MetricSpace.CoveringNumbers

/-!
# Pseudo-Dimension, Uniform $L^\infty$ Covering Numbers, and Uniform Deviation Bounds

Pollard's pseudo-shattering and pseudo-dimension on $\mathcal{F} \subseteq (\alpha \to \mathbb{R})$,
equivalence with VC dimension of strict subgraph classes, Anthony–Bartlett uniform $L^\infty$
covering bounds, Rademacher and coordinatewise Lipschitz-composition bounds from covering numbers,
high-probability uniform deviation bounds, and canonical `[Nontrivial]` witnesses on $\mathbb{R}$.

## Main declarations

- `ProbabilityTheory.PseudoShatters`, `ProbabilityTheory.subgraphSet`,
  `ProbabilityTheory.subgraphClass`, `ProbabilityTheory.HasPseudoDimLe`,
  `ProbabilityTheory.pseudoDim`, `ProbabilityTheory.pseudoShatters_iff_shattersSet_subgraphClass`,
  `ProbabilityTheory.hasPseudoDimLe_iff`, `ProbabilityTheory.pseudoDim_le_iff_hasPseudoDimLe`.
- `ProbabilityTheory.evalSet`, `ProbabilityTheory.uniformLinfCoveringNumber`,
  `ProbabilityTheory.HasPseudoDimLe.coveringNumber_evalSet_le_add_one_pow`,
  `ProbabilityTheory.HasPseudoDimLe.coveringNumber_evalSet_le_exp_mul_div_pow`,
  `ProbabilityTheory.HasPseudoDimLe.uniformLinfCoveringNumber_le_add_one_pow`,
  `ProbabilityTheory.HasPseudoDimLe.uniformLinfCoveringNumber_le_exp_mul_div_pow`.
- `ProbabilityTheory.rademacherComplexity_comp_le_of_coveringNumber_evalSet`,
  `ProbabilityTheory.absRademacherComplexity_comp_le_of_coveringNumber_evalSet`,
  `ProbabilityTheory.empiricalRademacherComplexity_le_of_coveringNumber_evalSet`,
  `ProbabilityTheory.absEmpiricalRademacherComplexity_le_of_coveringNumber_evalSet`,
  `ProbabilityTheory.lossClass`,
  `ProbabilityTheory.HasPseudoDimLe.integral_empiricalSupDiscrepancy_lossClass_le`,
  `ProbabilityTheory.HasPseudoDimLe.measureReal_empiricalSupDiscrepancy_lossClass_ge_le`,
  `ProbabilityTheory.HasPseudoDimLe.measureReal_empiricalSupDiscrepancy_lossClass_gt_le`,
  `ProbabilityTheory.measureReal_empiricalSupDiscrepancy_ge_delta_of_uniform_cover`.
- `Real.clipReal`, `ProbabilityTheory.clipClass`, `ProbabilityTheory.HasPseudoDimLe.clipClass`,
  `ProbabilityTheory.hasPseudoDimLe_clipClass`, `ProbabilityTheory.pseudoDim_clipClass_le`.
- `ProbabilityTheory.constRealClass`, `ProbabilityTheory.affineRealClass`,
  `ProbabilityTheory.pseudoDim_constRealClass`, `ProbabilityTheory.pseudoDim_affineRealClass`,
  `ProbabilityTheory.exists_nontrivial_pseudoDim_separation`.

## References

* Maria-Florina Balcan, Siddharth Prasad, Tuomas Sandholm, Ellen Vitercik, *Improved Sample
  Complexity Bounds for Branch-and-Cut*, arXiv:2111.11207 (2021) (source licensed under CC BY
  4.0).
-/

public section
noncomputable section

open Filter MeasureTheory Real Set
open scoped BigOperators ENNReal NNReal ProbabilityTheory Topology

namespace ProbabilityTheory

/-! ### 1. Pseudo-Shattering, Subgraph Classes, and Pseudo-Dimension -/

section PseudoShattering
variable {α : Type*}

/-- Pollard pseudo-shattering of $x$ with witnesses $y$ by $\mathcal{F}$. -/
@[expose] def PseudoShatters {m : ℕ} (ℱ : Set (α → ℝ)) (x : Fin m → α) (y : Fin m → ℝ) : Prop :=
  ∀ γ : Fin m → Bool, ∃ f ∈ ℱ, ∀ i : Fin m, (y i < f (x i)) ↔ γ i = true

lemma pseudoShatters_def {m : ℕ} (ℱ : Set (α → ℝ)) (x : Fin m → α) (y : Fin m → ℝ) :
    PseudoShatters ℱ x y =
      (∀ γ : Fin m → Bool, ∃ f ∈ ℱ, ∀ i : Fin m, (y i < f (x i)) ↔ γ i = true) := rfl

@[simp, grind =] theorem pseudoShatters_iff {m : ℕ} {ℱ : Set (α → ℝ)} {x : Fin m → α}
    {y : Fin m → ℝ} : PseudoShatters ℱ x y ↔
      ∀ γ : Fin m → Bool, ∃ f ∈ ℱ, ∀ i : Fin m, (y i < f (x i)) ↔ γ i = true := Iff.rfl

/-- Enlarging $\mathcal{F} \subseteq \mathcal{G}$ preserves `PseudoShatters`. -/
theorem PseudoShatters.mono_left {m : ℕ} {ℱ 𝒢 : Set (α → ℝ)} (hsub : ℱ ⊆ 𝒢) {x : Fin m → α}
    {y : Fin m → ℝ} (h : PseudoShatters ℱ x y) : PseudoShatters 𝒢 x y :=
  fun γ ↦ let ⟨f, hf, hiff⟩ := h γ; ⟨f, hsub hf, hiff⟩

/-- Pseudo-shattered sample–witness pairs $i \mapsto (x_i, y_i)$ are injective. -/
theorem PseudoShatters.injective_pair {m : ℕ} {ℱ : Set (α → ℝ)} {x : Fin m → α} {y : Fin m → ℝ}
    (h : PseudoShatters ℱ x y) : Function.Injective (fun i ↦ (x i, y i)) := by
  intro i j hij; by_contra hne; obtain ⟨f, _, hiff⟩ := h (fun k ↦ decide (k = i))
  have hi : y i < f (x i) := (hiff i).mpr (by simp)
  have hj : ¬ y j < f (x j) := by simpa [Ne.symm hne] using (hiff j).not
  obtain ⟨hx, hy⟩ := Prod.mk.inj hij; rw [hx, hy] at hi; exact hj hi

/-- Strict subgraph set $\{(a, t) \in \alpha \times \mathbb{R} \mid t < f(a)\}$ of $f$. -/
@[expose] def subgraphSet (f : α → ℝ) : Set (α × ℝ) := { p | p.2 < f p.1 }

lemma subgraphSet_def (f : α → ℝ) : subgraphSet f = { p : α × ℝ | p.2 < f p.1 } := rfl

@[simp, grind =] theorem mem_subgraphSet_iff {f : α → ℝ} {p : α × ℝ} :
    p ∈ subgraphSet f ↔ p.2 < f p.1 := Iff.rfl

/-- Strict subgraph set family $\{\mathrm{subgraphSet}(f) : f \in \mathcal{F}\}$. -/
@[expose] def subgraphClass (ℱ : Set (α → ℝ)) : Set (Set (α × ℝ)) := subgraphSet '' ℱ

lemma subgraphClass_def (ℱ : Set (α → ℝ)) : subgraphClass ℱ = subgraphSet '' ℱ := rfl

@[simp, grind =] theorem mem_subgraphClass_iff {ℱ : Set (α → ℝ)} {C : Set (α × ℝ)} :
    C ∈ subgraphClass ℱ ↔ ∃ f ∈ ℱ, subgraphSet f = C := Iff.rfl

/-- Every $f \in \mathcal{F}$ contributes `subgraphSet f` to `subgraphClass ℱ`. -/
theorem subgraphSet_mem_subgraphClass {ℱ : Set (α → ℝ)} {f : α → ℝ} (hf : f ∈ ℱ) :
    subgraphSet f ∈ subgraphClass ℱ := ⟨f, hf, rfl⟩

@[simp, grind =] theorem subgraphClass_empty : subgraphClass (∅ : Set (α → ℝ)) = ∅ :=
  image_empty subgraphSet

@[simp, grind =] theorem subgraphClass_singleton (f : α → ℝ) :
    subgraphClass ({f} : Set (α → ℝ)) = {subgraphSet f} := by simp [subgraphClass_def]

@[simp] theorem subgraphClass_nonempty_iff {ℱ : Set (α → ℝ)} :
    (subgraphClass ℱ).Nonempty ↔ ℱ.Nonempty := image_nonempty

/-- Monotonicity of `subgraphClass` under $\mathcal{F} \subseteq \mathcal{G}$. -/
theorem subgraphClass_mono {ℱ 𝒢 : Set (α → ℝ)} (hsub : ℱ ⊆ 𝒢) :
    subgraphClass ℱ ⊆ subgraphClass 𝒢 := image_mono hsub

/-- Equivalence between `PseudoShatters` and `ShattersSet` of `subgraphClass ℱ`. -/
theorem pseudoShatters_iff_shattersSet_subgraphClass {m : ℕ} {ℱ : Set (α → ℝ)} {x : Fin m → α}
    {y : Fin m → ℝ} : PseudoShatters ℱ x y ↔ Function.Injective (fun i ↦ (x i, y i)) ∧
        ShattersSet (subgraphClass ℱ) (Set.range fun i ↦ (x i, y i)) := by
  let p : Fin m → α × ℝ := fun i ↦ (x i, y i)
  refine ⟨fun h ↦ ⟨h.injective_pair, fun T hT ↦ ?_⟩, fun ⟨hinj, hshat⟩ γ ↦ ?_⟩
  · classical
    obtain ⟨f, hf, hiff⟩ := h (fun i ↦ decide (p i ∈ T))
    refine ⟨subgraphSet f, subgraphSet_mem_subgraphClass hf, Subset.antisymm ?_ ?_⟩
    · rintro q ⟨⟨i, rfl⟩, hq⟩; exact of_decide_eq_true ((hiff i).mp hq)
    · intro q hq; obtain ⟨i, rfl⟩ := hT hq
      exact ⟨mem_range_self i, (hiff i).mpr (decide_eq_true hq)⟩
  · obtain ⟨C, hC, hEq⟩ := hshat (image_subset_range p { i : Fin m | γ i = true })
    obtain ⟨f, hf, rfl⟩ := mem_subgraphClass_iff.mp hC
    refine ⟨f, hf, fun i ↦ ⟨fun hlt ↦ ?_, fun htrue ↦ ?_⟩⟩
    · obtain ⟨j, hj, hji⟩ : p i ∈ p '' { j : Fin m | γ j = true } := hEq ▸ ⟨mem_range_self i, hlt⟩
      exact hinj hji ▸ hj
    · exact (show p i ∈ Set.range p ∩ subgraphSet f from hEq.symm ▸ ⟨i, htrue, rfl⟩).2

/-- Bounded pseudo-dimension: `subgraphClass ℱ` has VC dimension at most $d \in \mathbb{N}$. -/
@[expose] def HasPseudoDimLe (ℱ : Set (α → ℝ)) (d : ℕ) : Prop := HasVCDimLe (subgraphClass ℱ) d

lemma hasPseudoDimLe_def (ℱ : Set (α → ℝ)) (d : ℕ) :
    HasPseudoDimLe ℱ d = HasVCDimLe (subgraphClass ℱ) d := rfl

/-- Characterization of `HasPseudoDimLe ℱ d` via absence of pseudo-shattered $(d + 1)$-tuples. -/
theorem hasPseudoDimLe_iff {ℱ : Set (α → ℝ)} {d : ℕ} :
    HasPseudoDimLe ℱ d ↔ ∀ (x : Fin (d + 1) → α) (y : Fin (d + 1) → ℝ), ¬ PseudoShatters ℱ x y := by
  refine ⟨fun h x y hshat ↦ ?_, fun h S hcard hshat ↦ ?_⟩
  · obtain ⟨hinj, hvc⟩ := pseudoShatters_iff_shattersSet_subgraphClass.mp hshat
    let S : Finset (α × ℝ) := Finset.univ.map ⟨fun i ↦ (x i, y i), hinj⟩
    have hcoe : (S : Set (α × ℝ)) = Set.range fun i ↦ (x i, y i) := by ext q; simp [S]
    exact h S (by simp [S]) (hcoe.symm ▸ hvc)
  · let e : Fin (d + 1) ≃ S := (Fintype.equivFinOfCardEq (by simpa using hcard)).symm
    let x : Fin (d + 1) → α := fun i ↦ (e i).val.1; let y : Fin (d + 1) → ℝ := fun i ↦ (e i).val.2
    have hinj : Function.Injective (fun i ↦ (x i, y i)) :=
      fun _ _ hij ↦ e.injective (Subtype.ext hij)
    have hrng : Set.range (fun i ↦ (x i, y i)) = (S : Set (α × ℝ)) := by
      ext q; exact ⟨fun ⟨i, hi⟩ ↦ hi ▸ (e i).property, fun hq ↦ ⟨e.symm ⟨q, hq⟩, by simp [x, y]⟩⟩
    exact h x y (pseudoShatters_iff_shattersSet_subgraphClass.mpr ⟨hinj, hrng.symm ▸ hshat⟩)

/-- Restricting to a subclass $\mathcal{F} \subseteq \mathcal{G}$ preserves `HasPseudoDimLe`. -/
theorem HasPseudoDimLe.mono_left {ℱ 𝒢 : Set (α → ℝ)} (hsub : ℱ ⊆ 𝒢) {d : ℕ}
    (h : HasPseudoDimLe 𝒢 d) : HasPseudoDimLe ℱ d :=
  HasVCDimLe.mono_left (subgraphClass_mono hsub) h

/-- Increasing the dimension bound $d_1 \le d_2$ preserves `HasPseudoDimLe`. -/
theorem HasPseudoDimLe.mono_dim {ℱ : Set (α → ℝ)} {d₁ d₂ : ℕ} (hd : d₁ ≤ d₂)
    (h : HasPseudoDimLe ℱ d₁) : HasPseudoDimLe ℱ d₂ := HasVCDimLe.mono_dim hd h

/-- The empty function class has pseudo-dimension at most $d$ for every $d \in \mathbb{N}$. -/
theorem hasPseudoDimLe_empty (d : ℕ) : HasPseudoDimLe (∅ : Set (α → ℝ)) d := by
  rw [hasPseudoDimLe_def, subgraphClass_empty]; exact hasVCDimLe_empty d

/-- Every singleton function class `{f}` has pseudo-dimension at most $d$. -/
theorem hasPseudoDimLe_singleton (f : α → ℝ) (d : ℕ) : HasPseudoDimLe ({f} : Set (α → ℝ)) d := by
  rw [hasPseudoDimLe_def, subgraphClass_singleton]; exact hasVCDimLe_singleton (subgraphSet f) d

/-- Pollard pseudo-dimension $\mathrm{Pdim}(\mathcal{F}) \in \mathbb{N}_\infty$. -/
@[expose] def pseudoDim (ℱ : Set (α → ℝ)) : ℕ∞ :=
  sSup ((Nat.cast : ℕ → ℕ∞) '' { m : ℕ | ∃ (x : Fin m → α) (y : Fin m → ℝ), PseudoShatters ℱ x y })

lemma pseudoDim_def (ℱ : Set (α → ℝ)) : pseudoDim ℱ = sSup ((Nat.cast : ℕ → ℕ∞) ''
    { m : ℕ | ∃ (x : Fin m → α) (y : Fin m → ℝ), PseudoShatters ℱ x y }) := rfl

/-- Any pseudo-shattered $m$-tuple witnesses $m \le \mathrm{Pdim}(\mathcal{F})$. -/
theorem le_pseudoDim_of_pseudoShatters {m : ℕ} {ℱ : Set (α → ℝ)} {x : Fin m → α} {y : Fin m → ℝ}
    (h : PseudoShatters ℱ x y) : (m : ℕ∞) ≤ pseudoDim ℱ := le_sSup ⟨m, ⟨x, y, h⟩, rfl⟩

/-- Exact correspondence between `pseudoDim ℱ ≤ d` and `HasPseudoDimLe ℱ d`. -/
theorem pseudoDim_le_iff_hasPseudoDimLe {ℱ : Set (α → ℝ)} {d : ℕ} :
    pseudoDim ℱ ≤ (d : ℕ∞) ↔ HasPseudoDimLe ℱ d := by
  refine ⟨fun hle ↦ hasPseudoDimLe_iff.mpr fun x y hshat ↦
      Nat.not_succ_le_self d (Nat.cast_le.mp ((le_pseudoDim_of_pseudoShatters hshat).trans hle)),
    fun hpdim ↦ sSup_le fun _ ⟨m, ⟨x, y, hshat⟩, hEq⟩ ↦ hEq ▸ ?_⟩
  by_contra! hgt; have hle : d + 1 ≤ m := Nat.succ_le_of_lt (Nat.cast_lt.mp hgt)
  refine hasPseudoDimLe_iff.mp hpdim (x ∘ Fin.castLE hle) (y ∘ Fin.castLE hle) fun γ ↦ ?_
  obtain ⟨f, hf, hiff⟩ := hshat fun j ↦ if hj : j.val < d + 1 then γ ⟨j.val, hj⟩ else false
  exact ⟨f, hf, fun i ↦ by simpa [Nat.lt_succ_iff.mp i.isLt] using hiff (Fin.castLE hle i)⟩

@[simp, grind =] theorem pseudoDim_empty : pseudoDim (∅ : Set (α → ℝ)) = 0 :=
  le_antisymm (pseudoDim_le_iff_hasPseudoDimLe.mpr (hasPseudoDimLe_empty 0)) bot_le

/-- Monotonicity of `pseudoDim` under $\mathcal{F} \subseteq \mathcal{G}$. -/
theorem pseudoDim_mono {ℱ 𝒢 : Set (α → ℝ)} (hsub : ℱ ⊆ 𝒢) : pseudoDim ℱ ≤ pseudoDim 𝒢 :=
  sSup_le_sSup fun _ ⟨m, ⟨x, y, h⟩, hEq⟩ ↦ ⟨m, ⟨x, y, h.mono_left hsub⟩, hEq⟩
end PseudoShattering

end ProbabilityTheory

/-! ### 2. Symmetric Real Clipping and Clipped Function Classes -/

namespace Real

/-- Symmetric clipping $\mathrm{clip}_M(t) := \max(-M, \min(M, t))$ onto $[-M, M]$. -/
@[expose] def clipReal (M t : ℝ) : ℝ := max (-M) (min M t)

/-- Definitional expansion of `Real.clipReal`. -/
lemma clipReal_def (M t : ℝ) : clipReal M t = max (-M) (min M t) := rfl

/-- Symmetric clipping at height `0` collapses every real number to `0`. -/
@[simp, grind =] theorem clipReal_zero (t : ℝ) : clipReal 0 t = 0 := by
  rw [clipReal_def, neg_zero]; exact max_eq_left (min_le_left 0 t)

/-- Symmetric clipping at nonnegative height `M` fixes `0`. -/
@[simp] theorem clipReal_zero_right {M : ℝ} (hM : 0 ≤ M) : clipReal M 0 = 0 := by
  rw [clipReal_def, min_eq_right hM, max_eq_right (neg_nonpos.mpr hM)]

/-- When $M \le 0$, $\mathrm{clip}_M(t) = -M$ is constant on $\mathbb{R}$. -/
theorem clipReal_of_nonpos {M : ℝ} (hM : M ≤ 0) (t : ℝ) : clipReal M t = -M :=
  max_eq_left ((min_le_left M t).trans (by linarith))

/-- Lower bound $-M \le \mathrm{clip}_M(t)$ valid for every $M, t \in \mathbb{R}$. -/
theorem neg_le_clipReal (M t : ℝ) : -M ≤ clipReal M t := le_max_left (-M) (min M t)

/-- Upper bound $\mathrm{clip}_M(t) \le M$ valid whenever $0 \le M$. -/
theorem clipReal_le {M : ℝ} (hM : 0 ≤ M) (t : ℝ) : clipReal M t ≤ M :=
  max_le (by linarith) (min_le_left M t)

/-- Clipped values lie in $[-M, M]$ whenever $0 \le M$. -/
theorem clipReal_mem_Icc {M : ℝ} (hM : 0 ≤ M) (t : ℝ) : clipReal M t ∈ Set.Icc (-M) M :=
  ⟨neg_le_clipReal M t, clipReal_le hM t⟩

/-- Clipped values satisfy $|\mathrm{clip}_M(t)| \le M$ whenever $0 \le M$. -/
theorem abs_clipReal_le {M : ℝ} (hM : 0 ≤ M) (t : ℝ) : |clipReal M t| ≤ M :=
  abs_le.mpr (clipReal_mem_Icc hM t)

/-- Symmetric clipping acts as the identity on $[-M, M]$. -/
theorem clipReal_eq_self {M t : ℝ} (ht : t ∈ Set.Icc (-M) M) : clipReal M t = t := by
  rw [clipReal_def, min_eq_right ht.2, max_eq_right ht.1]

/-- Symmetric clipping acts as the identity when $|t| \le M$. -/
theorem clipReal_eq_self_of_abs_le {M t : ℝ} (ht : |t| ≤ M) : clipReal M t = t :=
  clipReal_eq_self (abs_le.mp ht)

/-- Symmetric clipping is $1$-Lipschitz for every $M \in \mathbb{R}$. -/
theorem abs_clipReal_sub_clipReal_le (M t₁ t₂ : ℝ) :
    |clipReal M t₁ - clipReal M t₂| ≤ |t₁ - t₂| := by
  have hmin : ∀ a b : ℝ, |min M a - min M b| ≤ |a - b| := fun a b ↦ by
    have h1 := le_abs_self (a - b); have h2 := neg_le_abs (a - b)
    rcases le_total M a with ha | ha <;> rcases le_total M b with hb | hb
    · simp [ha, hb]
    · rw [min_eq_left ha, min_eq_right hb, abs_le]; constructor <;> linarith
    · rw [min_eq_right ha, min_eq_left hb, abs_le]; constructor <;> linarith
    · rw [min_eq_right ha, min_eq_right hb]
  have hmax : ∀ a b : ℝ, |max (-M) a - max (-M) b| ≤ |a - b| := fun a b ↦ by
    have h1 := le_abs_self (a - b); have h2 := neg_le_abs (a - b)
    rcases le_total (-M) a with ha | ha <;> rcases le_total (-M) b with hb | hb
    · rw [max_eq_right ha, max_eq_right hb]
    · rw [max_eq_right ha, max_eq_left hb, abs_le]; constructor <;> linarith
    · rw [max_eq_left ha, max_eq_right hb, abs_le]; constructor <;> linarith
    · simp [ha, hb]
  rw [clipReal_def, clipReal_def]; exact (hmax _ _).trans (hmin t₁ t₂)

/-- Clipping to $[-M, M]$ never increases distance to any target $y \in [-M, M]$. -/
theorem abs_clipReal_sub_le_abs_sub {M t y : ℝ} (hy : |y| ≤ M) :
    |clipReal M t - y| ≤ |t - y| := by
  calc |clipReal M t - y| = |clipReal M t - clipReal M y| := by
        rw [clipReal_eq_self_of_abs_le hy]
    _ ≤ |t - y| := abs_clipReal_sub_clipReal_le M t y

/-- Monotonicity of `Real.clipReal M`. -/
theorem clipReal_mono (M : ℝ) {t₁ t₂ : ℝ} (h : t₁ ≤ t₂) : clipReal M t₁ ≤ clipReal M t₂ :=
  max_le_max_left (-M) (min_le_min_left M h)

/-- Bundled monotonicity of `Real.clipReal M`. -/
theorem monotone_clipReal (M : ℝ) : Monotone (clipReal M) := fun _ _ h ↦ clipReal_mono M h

/-- Continuity of `Real.clipReal M`. -/
@[continuity, fun_prop] theorem continuous_clipReal (M : ℝ) : Continuous (clipReal M) :=
  continuous_const.max (continuous_const.min continuous_id)

/-- Borel measurability of `Real.clipReal M`. -/
@[fun_prop] theorem measurable_clipReal (M : ℝ) : Measurable (clipReal M) :=
  (continuous_clipReal M).measurable

/-- Branch formula for `Real.clipReal` when $0 \le M$. -/
theorem clipReal_of_nonneg_eq_ite {M : ℝ} (hM : 0 ≤ M) (t : ℝ) :
    clipReal M t = if t = 0 then 0 else if 0 < t then min M t else -min M (-t) := by
  rcases lt_trichotomy t 0 with hlt | rfl | hgt
  · rw [ite_eq_right hlt.ne, ite_eq_right hlt.not_gt, clipReal_def,
      min_eq_right (hlt.le.trans hM)]
    rcases le_total (-M) t with h | h
    · rw [max_eq_right h, min_eq_right (by linarith), neg_neg]
    · rw [max_eq_left h, min_eq_left (by linarith)]
  · simp [clipReal_zero_right hM]
  · rw [ite_eq_right hgt.ne', ite_eq_left hgt, clipReal_def]
    exact max_eq_right (le_min (by linarith) (by linarith))

/-- Odd symmetry of symmetric clipping for $0 \le M$. -/
theorem clipReal_neg {M : ℝ} (hM : 0 ≤ M) (t : ℝ) : clipReal M (-t) = -clipReal M t := by
  rw [clipReal_of_nonneg_eq_ite hM, clipReal_of_nonneg_eq_ite hM]
  rcases lt_trichotomy t 0 with h | rfl | h
  · rw [ite_eq_right h.ne, ite_eq_right h.not_gt, ite_eq_right (neg_ne_zero.mpr h.ne),
      ite_eq_left (neg_pos.mpr h), neg_neg]
  · simp
  · rw [ite_eq_right h.ne', ite_eq_left h, ite_eq_right (neg_ne_zero.mpr h.ne'),
      ite_eq_right (not_lt.mpr (neg_nonpos.mpr h.le)), neg_neg]

/-- Sign-magnitude identity $\mathrm{clip}_M(t) = \min(M, |t|) \cdot \mathrm{sign}(t)$ for
$0 \le M$. -/
theorem clipReal_of_nonneg_eq_min_abs_sign {M : ℝ} (hM : 0 ≤ M) (t : ℝ) :
    clipReal M t = min M |t| * (SignType.sign t : ℝ) := by
  rw [clipReal_of_nonneg_eq_ite hM]
  rcases lt_trichotomy t 0 with hlt | rfl | hgt
  · rw [ite_eq_right hlt.ne, ite_eq_right hlt.not_gt, _root_.sign_neg hlt,
      SignType.coe_neg_one, abs_of_neg hlt, mul_neg_one]
  · simp
  · rw [ite_eq_right hgt.ne', ite_eq_left hgt, _root_.sign_pos hgt, SignType.coe_one,
      abs_of_pos hgt, mul_one]

end Real

namespace ProbabilityTheory

section ClipClass
variable {α : Type*}

/-- Function class obtained by symmetrically clipping each $f \in \mathcal{F}$ to $[-M, M]$. -/
@[expose] def clipClass (M : ℝ) (ℱ : Set (α → ℝ)) : Set (α → ℝ) :=
  (fun f a ↦ Real.clipReal M (f a)) '' ℱ

/-- Definitional expansion of `clipClass`. -/
lemma clipClass_def (M : ℝ) (ℱ : Set (α → ℝ)) :
    clipClass M ℱ = (fun f a ↦ Real.clipReal M (f a)) '' ℱ := rfl

/-- Membership characterization for `clipClass`. -/
@[simp, grind =] theorem mem_clipClass_iff {M : ℝ} {ℱ : Set (α → ℝ)} {g : α → ℝ} :
    g ∈ clipClass M ℱ ↔ ∃ f ∈ ℱ, (fun a ↦ Real.clipReal M (f a)) = g := Iff.rfl

@[simp, grind =] theorem clipClass_empty (M : ℝ) : clipClass M (∅ : Set (α → ℝ)) = ∅ := by
  simp [clipClass_def]

@[simp, grind =] theorem clipClass_singleton (M : ℝ) (f : α → ℝ) :
    clipClass M ({f} : Set (α → ℝ)) = {fun a ↦ Real.clipReal M (f a)} := by
  simp [clipClass_def]

@[simp] theorem clipClass_nonempty_iff {M : ℝ} {ℱ : Set (α → ℝ)} :
    (clipClass M ℱ).Nonempty ↔ ℱ.Nonempty := image_nonempty

/-- Monotonicity of `clipClass M` under $\mathcal{F} \subseteq \mathcal{G}$. -/
theorem clipClass_mono (M : ℝ) {ℱ 𝒢 : Set (α → ℝ)} (hsub : ℱ ⊆ 𝒢) :
    clipClass M ℱ ⊆ clipClass M 𝒢 := image_mono hsub

/-- Countability transfers from $\mathcal{F}$ to `clipClass M ℱ`. -/
theorem countable_clipClass {M : ℝ} {ℱ : Set (α → ℝ)} (hcount : ℱ.Countable) :
    (clipClass M ℱ).Countable := hcount.image _

/-- Measurability transfers from $\mathcal{F}$ to `clipClass M ℱ`. -/
theorem measurable_of_mem_clipClass [MeasurableSpace α] {M : ℝ} {ℱ : Set (α → ℝ)}
    (hmeas : ∀ f ∈ ℱ, Measurable f) {g : α → ℝ} (hg : g ∈ clipClass M ℱ) : Measurable g := by
  obtain ⟨f, hf, rfl⟩ := mem_clipClass_iff.mp hg
  exact (Real.measurable_clipReal M).comp (hmeas f hf)

/-- Every function in `clipClass M ℱ` is uniformly bounded by $M$ whenever $0 \le M$. -/
theorem abs_le_of_mem_clipClass {M : ℝ} (hM : 0 ≤ M) {ℱ : Set (α → ℝ)} {g : α → ℝ}
    (hg : g ∈ clipClass M ℱ) (a : α) : |g a| ≤ M := by
  obtain ⟨f, _, rfl⟩ := mem_clipClass_iff.mp hg; exact Real.abs_clipReal_le hM (f a)

/-- Any sample–threshold tuple pseudo-shattered by `clipClass M ℱ` ($0 \le M$) is already
pseudo-shattered by $\mathcal{F}$. -/
theorem PseudoShatters.of_clipClass {m : ℕ} {M : ℝ} (hM : 0 ≤ M) {ℱ : Set (α → ℝ)}
    {x : Fin m → α} {y : Fin m → ℝ} (h : PseudoShatters (clipClass M ℱ) x y) :
    PseudoShatters ℱ x y := by
  rw [pseudoShatters_iff] at h ⊢
  intro γ
  obtain ⟨g, hg, hiff⟩ := h γ
  obtain ⟨f, hf, rfl⟩ := mem_clipClass_iff.mp hg
  refine ⟨f, hf, fun i ↦ ?_⟩
  obtain ⟨g₁, hg₁, hiff₁⟩ := h (fun _ ↦ true)
  obtain ⟨g₀, hg₀, hiff₀⟩ := h (fun _ ↦ false)
  have hy_lt : y i < M :=
    ((hiff₁ i).mpr rfl).trans_le (abs_le.mp (abs_le_of_mem_clipClass hM hg₁ (x i))).2
  have hnegM_le : -M ≤ y i :=
    (abs_le.mp (abs_le_of_mem_clipClass hM hg₀ (x i))).1.trans
      (not_lt.mp (by simpa using (hiff₀ i).not))
  rw [← hiff i]
  refine ⟨fun hlt ↦ ?_, fun hclip ↦ ?_⟩
  · dsimp only; rw [Real.clipReal_def]; exact lt_max_of_lt_right (lt_min hy_lt hlt)
  · by_contra! hle
    have hc : Real.clipReal M (f (x i)) ≤ y i := by
      rw [Real.clipReal_def]; exact max_le hnegM_le ((min_le_right _ _).trans hle)
    exact hclip.not_ge hc

/-- Symmetric clipping does not increase bounded pseudo-dimension (`HasPseudoDimLe`). -/
theorem HasPseudoDimLe.clipClass {M : ℝ} (hM : 0 ≤ M) {ℱ : Set (α → ℝ)} {d : ℕ}
    (hpdim : HasPseudoDimLe ℱ d) : HasPseudoDimLe (clipClass M ℱ) d :=
  hasPseudoDimLe_iff.mpr fun x y hshat ↦ hasPseudoDimLe_iff.mp hpdim x y (hshat.of_clipClass hM)

/-- Symmetric clipping preserves bounded pseudo-dimension (`HasPseudoDimLe`) for arbitrary
$M \in \mathbb{R}$. -/
theorem hasPseudoDimLe_clipClass (M : ℝ) {ℱ : Set (α → ℝ)} {d : ℕ}
    (hpdim : HasPseudoDimLe ℱ d) : HasPseudoDimLe (clipClass M ℱ) d := by
  rcases le_or_gt M 0 with hM | hM
  · refine (hasPseudoDimLe_singleton (fun _ : α ↦ -M) d).mono_left ?_
    rintro _ ⟨f, _, rfl⟩
    exact funext fun a ↦ Real.clipReal_of_nonpos hM (f a)
  · exact hpdim.clipClass hM.le

/-- Symmetric clipping does not increase `pseudoDim` whenever $0 \le M$. -/
theorem pseudoDim_clipClass_le {M : ℝ} (hM : 0 ≤ M) (ℱ : Set (α → ℝ)) :
    pseudoDim (clipClass M ℱ) ≤ pseudoDim ℱ := by
  rw [pseudoDim_def, pseudoDim_def]
  exact sSup_le_sSup fun _ ⟨m, ⟨x, y, h⟩, hEq⟩ ↦ ⟨m, ⟨x, y, h.of_clipClass hM⟩, hEq⟩

end ClipClass

/-! ### 3. Sample Restrictions and Anthony–Bartlett Uniform $L^\infty$ Covering Bounds -/

section UniformCoveringBound
variable {α : Type*}

/-- Sample evaluation restriction $\mathcal{F}|_x := \{(f(x_i))_i : f \in \mathcal{F}\}$. -/
@[expose] def evalSet {κ : Type*} (ℱ : Set (α → ℝ)) (x : κ → α) : Set (κ → ℝ) :=
  (fun f i ↦ f (x i)) '' ℱ

lemma evalSet_def {κ : Type*} (ℱ : Set (α → ℝ)) (x : κ → α) :
    evalSet ℱ x = (fun f i ↦ f (x i)) '' ℱ := rfl

@[simp, grind =] theorem mem_evalSet_iff {κ : Type*} {ℱ : Set (α → ℝ)} {x : κ → α} {u : κ → ℝ} :
    u ∈ evalSet ℱ x ↔ ∃ f ∈ ℱ, (fun i ↦ f (x i)) = u := Iff.rfl

@[simp, grind =] theorem evalSet_empty {κ : Type*} (x : κ → α) :
    evalSet (∅ : Set (α → ℝ)) x = ∅ := by simp [evalSet_def]

@[simp, grind =] theorem evalSet_singleton {κ : Type*} (f : α → ℝ) (x : κ → α) :
    evalSet ({f} : Set (α → ℝ)) x = {fun i ↦ f (x i)} := by simp [evalSet_def]

@[simp] theorem evalSet_nonempty_iff {κ : Type*} {ℱ : Set (α → ℝ)} {x : κ → α} :
    (evalSet ℱ x).Nonempty ↔ ℱ.Nonempty := image_nonempty

/-- Monotonicity of `evalSet` under $\mathcal{F} \subseteq \mathcal{G}$. -/
theorem evalSet_mono {κ : Type*} {ℱ 𝒢 : Set (α → ℝ)} (hsub : ℱ ⊆ 𝒢) (x : κ → α) :
    evalSet ℱ x ⊆ evalSet 𝒢 x := image_mono hsub

/-- Uniform $L^\infty$ covering number $\mathcal{N}_\infty(\varepsilon, \mathcal{F}, n)$. -/
@[expose] def uniformLinfCoveringNumber (ε : ℝ≥0) (ℱ : Set (α → ℝ)) (n : ℕ) : ℕ∞ :=
  ⨆ x : Fin n → α, Metric.coveringNumber ε (evalSet ℱ x)

lemma uniformLinfCoveringNumber_def (ε : ℝ≥0) (ℱ : Set (α → ℝ)) (n : ℕ) :
    uniformLinfCoveringNumber ε ℱ n = ⨆ x : Fin n → α, Metric.coveringNumber ε (evalSet ℱ x) := rfl

/-- Every sample $x$ has covering number at most `uniformLinfCoveringNumber ε ℱ n`. -/
theorem coveringNumber_evalSet_le_uniformLinfCoveringNumber (ε : ℝ≥0) (ℱ : Set (α → ℝ)) {n : ℕ}
    (x : Fin n → α) : Metric.coveringNumber ε (evalSet ℱ x) ≤ uniformLinfCoveringNumber ε ℱ n :=
  le_iSup (fun y : Fin n → α ↦ Metric.coveringNumber ε (evalSet ℱ y)) x

/-- Upper-bound characterization of `uniformLinfCoveringNumber`. -/
theorem uniformLinfCoveringNumber_le_iff {ε : ℝ≥0} {ℱ : Set (α → ℝ)} {n : ℕ} {k : ℕ∞} :
    uniformLinfCoveringNumber ε ℱ n ≤ k ↔
      ∀ x : Fin n → α, Metric.coveringNumber ε (evalSet ℱ x) ≤ k := iSup_le_iff

@[simp, grind =] theorem uniformLinfCoveringNumber_empty (ε : ℝ≥0) (n : ℕ) :
    uniformLinfCoveringNumber ε (∅ : Set (α → ℝ)) n = 0 := by simp [uniformLinfCoveringNumber_def]

/-- Antitonicity of `uniformLinfCoveringNumber` in the covering radius $\varepsilon$. -/
theorem uniformLinfCoveringNumber_anti {ε₁ ε₂ : ℝ≥0} (h : ε₁ ≤ ε₂) (ℱ : Set (α → ℝ)) (n : ℕ) :
    uniformLinfCoveringNumber ε₂ ℱ n ≤ uniformLinfCoveringNumber ε₁ ℱ n :=
  iSup_mono fun _ ↦ Metric.coveringNumber_anti h

private lemma exists_grid_level_between {B ε a b : ℝ} (hε : 0 < ε) (ha : -B ≤ a) (hb : b ≤ B)
    (hgap : ε < b - a) : ∃ r : Fin ⌊2 * B / ε⌋₊,
      a < -B + ((r : ℕ) + 1 : ℝ) * ε ∧ -B + ((r : ℕ) + 1 : ℝ) * ε < b := by
  let r : ℕ := ⌊(a + B) / ε⌋₊
  have hr_le : (r : ℝ) * ε ≤ a + B :=
    (le_div_iff₀ hε).mp (Nat.floor_le (div_nonneg (by linarith) hε.le))
  have hr_lt : a + B < ((r : ℝ) + 1) * ε := (div_lt_iff₀ hε).mp (Nat.lt_floor_add_one _)
  exact ⟨⟨r, Nat.lt_of_succ_le (Nat.le_floor ((lt_div_iff₀ hε).mpr (by push_cast; linarith)).le)⟩,
    by linarith, by linarith⟩

/-- **Anthony–Bartlett binomial packing bound** on $\mathcal{F}|_x$. -/
theorem HasPseudoDimLe.packingNumber_evalSet_le_sum_choose {ℱ : Set (α → ℝ)} {d n : ℕ}
    (hpdim : HasPseudoDimLe ℱ d) {B : ℝ} (hbdd : ∀ f ∈ ℱ, ∀ a, |f a| ≤ B)
    {ε : ℝ≥0} (hε : 0 < (ε : ℝ)) (x : Fin n → α) : Metric.packingNumber ε (evalSet ℱ x) ≤
      (∑ k ∈ Finset.range (d + 1), (n * ⌊2 * B / (ε : ℝ)⌋₊).choose k : ℕ) := by
  classical
  let level : Fin ⌊2 * B / (ε : ℝ)⌋₊ → ℝ := fun r ↦ -B + ((r : ℕ) + 1 : ℝ) * (ε : ℝ)
  let grid : Fin n × Fin ⌊2 * B / (ε : ℝ)⌋₊ → α × ℝ := fun p ↦ (x p.1, level p.2)
  have htrace : (tupleTrace (subgraphClass ℱ) grid).card ≤
      ∑ k ∈ Finset.range (d + 1), (n * ⌊2 * B / (ε : ℝ)⌋₊).choose k := by
    simpa [Fintype.card_prod] using hpdim.card_tupleTrace_le_sum_choose grid
  refine iSup_le fun C ↦ iSup_le fun hC_sub ↦ iSup_le fun hC_sep ↦ ?_
  let Φ : (Fin n → ℝ) → Finset (Fin n × Fin ⌊2 * B / (ε : ℝ)⌋₊) :=
    fun u ↦ Finset.univ.filter fun p ↦ level p.2 < u p.1
  have hΦ_mem : ∀ u ∈ C, Φ u ∈ tupleTrace (subgraphClass ℱ) grid := fun u hu ↦ by
    obtain ⟨f, hf, rfl⟩ := mem_evalSet_iff.mp (hC_sub hu)
    exact mem_tupleTrace_iff.mpr ⟨subgraphSet f, subgraphSet_mem_subgraphClass hf, fun p ↦ by
      simp [Φ, grid]⟩
  have hsep {f g : α → ℝ} (hf : f ∈ ℱ) (hg : g ∈ ℱ) {i : Fin n}
      (hfg : (ε : ℝ) < g (x i) - f (x i)) : Φ (fun j ↦ f (x j)) ≠ Φ (fun j ↦ g (x j)) := fun h ↦ by
    obtain ⟨r, hr1, hr2⟩ := exists_grid_level_between hε (abs_le.mp (hbdd f hf (x i))).1
      (abs_le.mp (hbdd g hg (x i))).2 hfg
    have hm : (i, r) ∈ Φ (fun j ↦ g (x j)) := Finset.mem_filter.mpr ⟨Finset.mem_univ _, hr2⟩
    exact hr1.not_ge (Finset.mem_filter.mp (h.symm ▸ hm)).2.le
  have hΦ_inj : Set.InjOn Φ C := by
    intro u hu v hv hEq; by_contra hne
    have hed : (ε : ℝ≥0∞) < edist u v := hC_sep hu hv hne
    have hdist : (ε : ℝ) < dist u v := by
      rw [edist_dist, ← ENNReal.ofReal_coe_nnreal] at hed
      exact lt_of_not_ge fun hle ↦ hed.not_ge (ENNReal.ofReal_le_ofReal hle)
    obtain ⟨i, hi⟩ : ∃ i : Fin n, (ε : ℝ) < |u i - v i| := by
      by_contra! hall
      exact hdist.not_ge ((dist_pi_le_iff hε.le).mpr fun i ↦ by simpa [Real.dist_eq] using hall i)
    obtain ⟨fu, hfu, rfl⟩ := mem_evalSet_iff.mp (hC_sub hu)
    obtain ⟨fv, hfv, rfl⟩ := mem_evalSet_iff.mp (hC_sub hv)
    exact (lt_abs.mp hi).elim (hsep hfv hfu · hEq.symm) (fun h2 ↦ hsep hfu hfv (by linarith) hEq)
  have hsub_tr : Φ '' C ⊆ (tupleTrace (subgraphClass ℱ) grid : Set _) := by
    rintro _ ⟨u, hu, rfl⟩; exact hΦ_mem u hu
  exact (hΦ_inj.encard_image.symm.trans_le ((Set.encard_le_encard hsub_tr).trans_eq
    (Set.encard_coe_eq_coe_finsetCard _))).trans (Nat.cast_le.mpr htrace)

/-- **Anthony–Bartlett binomial covering bound** on $\mathcal{F}|_x$. -/
theorem HasPseudoDimLe.coveringNumber_evalSet_le_sum_choose {ℱ : Set (α → ℝ)} {d n : ℕ}
    (hpdim : HasPseudoDimLe ℱ d) {B : ℝ} (hbdd : ∀ f ∈ ℱ, ∀ a, |f a| ≤ B)
    {ε : ℝ≥0} (hε : 0 < (ε : ℝ)) (x : Fin n → α) : Metric.coveringNumber ε (evalSet ℱ x) ≤
      (∑ k ∈ Finset.range (d + 1), (n * ⌊2 * B / (ε : ℝ)⌋₊).choose k : ℕ) :=
  (Metric.coveringNumber_le_packingNumber ε (evalSet ℱ x)).trans
    (hpdim.packingNumber_evalSet_le_sum_choose hbdd hε x)

/-- **Anthony–Bartlett polynomial covering bound** on $\mathcal{F}|_x$. -/
theorem HasPseudoDimLe.coveringNumber_evalSet_le_add_one_pow {ℱ : Set (α → ℝ)} {d n : ℕ}
    (hpdim : HasPseudoDimLe ℱ d) {B : ℝ} (hbdd : ∀ f ∈ ℱ, ∀ a, |f a| ≤ B)
    {ε : ℝ≥0} (hε : 0 < (ε : ℝ)) (x : Fin n → α) :
    Metric.coveringNumber ε (evalSet ℱ x) ≤ ((n * ⌊2 * B / (ε : ℝ)⌋₊ + 1) ^ d : ℕ) :=
  (hpdim.coveringNumber_evalSet_le_sum_choose hbdd hε x).trans
    (Nat.cast_le.mpr (sum_choose_le_add_one_pow _ d))

/-- Finiteness of `Metric.coveringNumber ε (evalSet ℱ x)` under bounded pseudo-dimension. -/
theorem HasPseudoDimLe.coveringNumber_evalSet_ne_top {ℱ : Set (α → ℝ)} {d n : ℕ}
    (hpdim : HasPseudoDimLe ℱ d) {B : ℝ} (hbdd : ∀ f ∈ ℱ, ∀ a, |f a| ≤ B)
    {ε : ℝ≥0} (hε : 0 < (ε : ℝ)) (x : Fin n → α) : Metric.coveringNumber ε (evalSet ℱ x) ≠ ⊤ :=
  ne_top_of_le_ne_top (ENat.natCast_ne_top _)
    (hpdim.coveringNumber_evalSet_le_add_one_pow hbdd hε x)

private lemma sum_choose_grid_le_exp_mul_div_pow {d n : ℕ} {B ε : ℝ} (hd : 1 ≤ d) (hdn : d ≤ n)
    (hε : 0 < ε) (hεB : ε ≤ 2 * B) :
    (∑ k ∈ Finset.range (d + 1), ((n * ⌊2 * B / ε⌋₊).choose k : ℝ)) ≤
      (2 * Real.exp 1 * (n : ℝ) * B / (ε * (d : ℝ))) ^ d := by
  have hB_pos : 0 < B := by linarith
  have hK_pos : 1 ≤ ⌊2 * B / ε⌋₊ := Nat.le_floor (by rw [Nat.cast_one, one_le_div hε]; exact hεB)
  have h1 := sum_choose_le_exp_mul_div_pow hd (hdn.trans (Nat.le_mul_of_pos_right n hK_pos))
  refine h1.trans (pow_le_pow_left₀ (by positivity) ?_ d)
  have hfloor : (⌊2 * B / ε⌋₊ : ℝ) ≤ 2 * B / ε := Nat.floor_le (by positivity)
  have hd_pos : (0 : ℝ) < d := Nat.cast_pos.mpr hd
  calc Real.exp 1 * ((n * ⌊2 * B / ε⌋₊ : ℕ) : ℝ) / (d : ℝ)
      = Real.exp 1 * (n : ℝ) * (⌊2 * B / ε⌋₊ : ℝ) / (d : ℝ) := by push_cast; ring
    _ ≤ Real.exp 1 * (n : ℝ) * (2 * B / ε) / (d : ℝ) := by gcongr
    _ = 2 * Real.exp 1 * (n : ℝ) * B / (ε * (d : ℝ)) := by field_simp [hε.ne', hd_pos.ne']

/-- **Anthony–Bartlett exponential-ratio covering bound** on $\mathcal{F}|_x$. -/
theorem HasPseudoDimLe.coveringNumber_evalSet_le_exp_mul_div_pow {ℱ : Set (α → ℝ)} {d n : ℕ}
    (hpdim : HasPseudoDimLe ℱ d) {B : ℝ} (hbdd : ∀ f ∈ ℱ, ∀ a, |f a| ≤ B) (hd : 1 ≤ d)
    (hdn : d ≤ n) {ε : ℝ≥0} (hε : 0 < (ε : ℝ)) (hεB : (ε : ℝ) ≤ 2 * B) (x : Fin n → α) :
    ((Metric.coveringNumber ε (evalSet ℱ x)).toNat : ℝ) ≤
      (2 * Real.exp 1 * (n : ℝ) * B / ((ε : ℝ) * (d : ℝ))) ^ d := by
  have hnat : (Metric.coveringNumber ε (evalSet ℱ x)).toNat ≤
      ∑ k ∈ Finset.range (d + 1), (n * ⌊2 * B / (ε : ℝ)⌋₊).choose k :=
    Nat.cast_le.mp ((ENat.natCast_toNat (hpdim.coveringNumber_evalSet_ne_top hbdd hε x)).symm ▸
      hpdim.coveringNumber_evalSet_le_sum_choose hbdd hε x)
  exact (by exact_mod_cast hnat : ((Metric.coveringNumber ε (evalSet ℱ x)).toNat : ℝ) ≤ _).trans
    (sum_choose_grid_le_exp_mul_div_pow hd hdn hε hεB)

/-- **Anthony–Bartlett binomial uniform covering bound** for `uniformLinfCoveringNumber`. -/
theorem HasPseudoDimLe.uniformLinfCoveringNumber_le_sum_choose {ℱ : Set (α → ℝ)} {d : ℕ}
    (hpdim : HasPseudoDimLe ℱ d) {B : ℝ} (hbdd : ∀ f ∈ ℱ, ∀ a, |f a| ≤ B)
    {ε : ℝ≥0} (hε : 0 < (ε : ℝ)) (n : ℕ) : uniformLinfCoveringNumber ε ℱ n ≤
      (∑ k ∈ Finset.range (d + 1), (n * ⌊2 * B / (ε : ℝ)⌋₊).choose k : ℕ) :=
  uniformLinfCoveringNumber_le_iff.mpr (hpdim.coveringNumber_evalSet_le_sum_choose hbdd hε)

/-- **Anthony–Bartlett polynomial uniform covering bound**. -/
theorem HasPseudoDimLe.uniformLinfCoveringNumber_le_add_one_pow {ℱ : Set (α → ℝ)} {d : ℕ}
    (hpdim : HasPseudoDimLe ℱ d) {B : ℝ} (hbdd : ∀ f ∈ ℱ, ∀ a, |f a| ≤ B)
    {ε : ℝ≥0} (hε : 0 < (ε : ℝ)) (n : ℕ) :
    uniformLinfCoveringNumber ε ℱ n ≤ ((n * ⌊2 * B / (ε : ℝ)⌋₊ + 1) ^ d : ℕ) :=
  uniformLinfCoveringNumber_le_iff.mpr (hpdim.coveringNumber_evalSet_le_add_one_pow hbdd hε)

/-- Finiteness of `uniformLinfCoveringNumber ε ℱ n` under bounded pseudo-dimension. -/
theorem HasPseudoDimLe.uniformLinfCoveringNumber_ne_top {ℱ : Set (α → ℝ)} {d : ℕ}
    (hpdim : HasPseudoDimLe ℱ d) {B : ℝ} (hbdd : ∀ f ∈ ℱ, ∀ a, |f a| ≤ B)
    {ε : ℝ≥0} (hε : 0 < (ε : ℝ)) (n : ℕ) : uniformLinfCoveringNumber ε ℱ n ≠ ⊤ :=
  ne_top_of_le_ne_top (ENat.natCast_ne_top _)
    (hpdim.uniformLinfCoveringNumber_le_add_one_pow hbdd hε n)

/-- **Anthony–Bartlett exponential-ratio uniform covering bound**. -/
theorem HasPseudoDimLe.uniformLinfCoveringNumber_le_exp_mul_div_pow {ℱ : Set (α → ℝ)} {d n : ℕ}
    (hpdim : HasPseudoDimLe ℱ d) {B : ℝ} (hbdd : ∀ f ∈ ℱ, ∀ a, |f a| ≤ B) (hd : 1 ≤ d)
    (hdn : d ≤ n) {ε : ℝ≥0} (hε : 0 < (ε : ℝ)) (hεB : (ε : ℝ) ≤ 2 * B) :
    ((uniformLinfCoveringNumber ε ℱ n).toNat : ℝ) ≤
      (2 * Real.exp 1 * (n : ℝ) * B / ((ε : ℝ) * (d : ℝ))) ^ d := by
  have hnat : (uniformLinfCoveringNumber ε ℱ n).toNat ≤
      ∑ k ∈ Finset.range (d + 1), (n * ⌊2 * B / (ε : ℝ)⌋₊).choose k :=
    Nat.cast_le.mp ((ENat.natCast_toNat (hpdim.uniformLinfCoveringNumber_ne_top hbdd hε n)).symm ▸
      hpdim.uniformLinfCoveringNumber_le_sum_choose hbdd hε n)
  exact (by exact_mod_cast hnat : ((uniformLinfCoveringNumber ε ℱ n).toNat : ℝ) ≤ _).trans
    (sum_choose_grid_le_exp_mul_div_pow hd hdn hε hεB)
end UniformCoveringBound

/-! ### 4. Rademacher Complexity and Uniform Deviation Bounds -/

section CoveringRademacherAndDeviation
section CoveringRademacher
variable {α κ : Type*} [Fintype κ]

private lemma eucl_norm_le_of_sup_le {v : κ → ℝ} {M : ℝ} (hM : 0 ≤ M) (hv : ∀ i : κ, |v i| ≤ M) :
    √(∑ i : κ, (v i) ^ 2) ≤ M * √(Fintype.card κ : ℝ) := by
  have hsum : ∑ i : κ, (v i) ^ 2 ≤ (Fintype.card κ : ℝ) * M ^ 2 := by
    simpa [sq_abs] using Finset.sum_le_sum fun i (_ : i ∈ Finset.univ) ↦
      pow_le_pow_left₀ (abs_nonneg _) (hv i) 2
  exact (Real.sqrt_le_sqrt hsum).trans_eq
    (by rw [Real.sqrt_mul (Nat.cast_nonneg _), Real.sqrt_sq hM, mul_comm])

private lemma exists_finset_cover_evalSet {ℱ : Set (α → ℝ)} (hℱ : ℱ.Nonempty) (x : κ → α)
    {ε : ℝ≥0} (hcov : Metric.coveringNumber ε (evalSet ℱ x) ≠ ⊤) :
    ∃ S : Finset (κ → ℝ), S.Nonempty ∧ (S : Set (κ → ℝ)) ⊆ evalSet ℱ x ∧
      S.card = (Metric.coveringNumber ε (evalSet ℱ x)).toNat ∧
      ∀ f ∈ ℱ, ∃ c ∈ S, ∀ i : κ, |f (x i) - c i| ≤ (ε : ℝ) := by
  obtain ⟨C, hC_sub, hC_fin, hC_cov, hC_enc⟩ := Metric.exists_set_encard_eq_coveringNumber hcov
  let S : Finset (κ → ℝ) := hC_fin.toFinset
  have hS_coe : (S : Set (κ → ℝ)) = C := hC_fin.coe_toFinset
  have hS_ne : S.Nonempty := Finset.coe_nonempty.mp (hS_coe ▸ hC_cov.nonempty (hℱ.image _))
  have hS_card : S.card = (Metric.coveringNumber ε (evalSet ℱ x)).toNat := Nat.cast_injective <| by
    rw [← Set.encard_coe_eq_coe_finsetCard, hS_coe, hC_enc, ENat.natCast_toNat hcov]
  refine ⟨S, hS_ne, hS_coe ▸ hC_sub, hS_card, fun f hf ↦ ?_⟩
  obtain ⟨c, hcC, hed⟩ := hC_cov (mem_evalSet_iff.mpr ⟨f, hf, rfl⟩)
  have hdist : dist (fun i ↦ f (x i)) c ≤ (ε : ℝ) := by
    simpa [edist_dist, ENNReal.ofReal_le_iff_le_toReal] using hed
  exact ⟨c, hC_fin.mem_toFinset.mpr hcC, fun i ↦ by
    simpa [Real.dist_eq] using ((dist_pi_le_iff (NNReal.coe_nonneg ε)).mp hdist) i⟩

variable [Nonempty κ]

private lemma abs_inv_card_sum_sign_mul_le (σ : κ → ℤˣ) {v : κ → ℝ} {C : ℝ}
    (hv : ∀ i : κ, |v i| ≤ C) :
    |(Fintype.card κ : ℝ)⁻¹ * ∑ i : κ, ((σ i : ℤ) : ℝ) * v i| ≤ C := by
  have hp : (0 : ℝ) < Fintype.card κ := Nat.cast_pos.mpr Fintype.card_pos
  rw [abs_mul, abs_of_pos (inv_pos.mpr hp)]
  have hsum : |∑ i : κ, ((σ i : ℤ) : ℝ) * v i| ≤ ∑ _i : κ, C :=
    (Finset.abs_sum_le_sum_abs _ _).trans <| Finset.sum_le_sum fun i _ ↦ by
      rcases Int.units_eq_one_or (σ i) with h | h <;> simp [h, hv i]
  exact (mul_le_mul_of_nonneg_left hsum (inv_nonneg.mpr hp.le)).trans_eq (by simp [hp.ne'])

private lemma mul_sqrt_div_card_eq {M A : ℝ} (hA : 0 ≤ A) :
    (M * √(Fintype.card κ : ℝ)) * √A / (Fintype.card κ : ℝ) = M * √(A / (Fintype.card κ : ℝ)) := by
  have hp : (0 : ℝ) < Fintype.card κ := Nat.cast_pos.mpr Fintype.card_pos
  rw [mul_assoc, mul_div_assoc]; congr 1
  refine (sq_eq_sq₀ (by positivity) (by positivity)).mp ?_
  rw [div_pow, mul_pow, Real.sq_sqrt hp.le, Real.sq_sqrt hA, Real.sq_sqrt (div_nonneg hA hp.le)]
  field_simp [hp.ne']

private lemma rademacher_cover_perturbation [DecidableEq (κ → ℝ)] {ℱ : Set (α → ℝ)}
    (hℱ : ℱ.Nonempty) (x : κ → α) {ε : ℝ≥0} {S : Finset (κ → ℝ)} (hS_ne : S.Nonempty)
    (hS_cov : ∀ f ∈ ℱ, ∃ c ∈ S, ∀ i : κ, |f (x i) - c i| ≤ (ε : ℝ))
    {φ : κ → ℝ → ℝ} {L : ℝ} (hL : 0 ≤ L) (hφ_lip : ∀ i a b, |φ i a - φ i b| ≤ L * |a - b|) :
    rademacherComplexity ((fun f i ↦ φ i (f (x i))) '' ℱ) ≤
        L * (ε : ℝ) + rademacherComplexity ((S.image fun u i ↦ φ i (u i)) : Set (κ → ℝ)) ∧
      absRademacherComplexity ((fun f i ↦ φ i (f (x i))) '' ℱ) ≤
        L * (ε : ℝ) + absRademacherComplexity ((S.image fun u i ↦ φ i (u i)) : Set (κ → ℝ)) := by
  let T : Finset (κ → ℝ) := S.image fun u i ↦ φ i (u i)
  have hT_ne : T.Nonempty := hS_ne.image _
  have hpair : ∀ (σ : κ → ℤˣ) (f : α → ℝ), f ∈ ℱ → ∃ w ∈ T,
      |(Fintype.card κ : ℝ)⁻¹ * ∑ i : κ, ((σ i : ℤ) : ℝ) * φ i (f (x i)) -
        (Fintype.card κ : ℝ)⁻¹ * ∑ i : κ, ((σ i : ℤ) : ℝ) * w i| ≤ L * (ε : ℝ) := fun σ f hf ↦ by
    obtain ⟨c, hcS, hc_close⟩ := hS_cov f hf
    refine ⟨fun i ↦ φ i (c i), Finset.mem_image_of_mem _ hcS, ?_⟩
    simp_rw [← mul_sub, ← Finset.sum_sub_distrib, ← mul_sub]
    exact abs_inv_card_sum_sign_mul_le σ fun i ↦
      (hφ_lip i (f (x i)) (c i)).trans (mul_le_mul_of_nonneg_left (hc_close i) hL)
  let _ := Classical.decEq κ
  have hconst : L * (ε : ℝ) = 𝔼 _σ : κ → ℤˣ, (L * (ε : ℝ)) := by simp
  constructor
  · change rademacherComplexity _ ≤ L * (ε : ℝ) + rademacherComplexity (T : Set (κ → ℝ))
    rw [rademacherComplexity_def, rademacherComplexity_coe_finset T hT_ne, hconst,
      ← Finset.expect_add_distrib]
    refine Finset.expect_le_expect fun σ _ ↦ csSup_le ((hℱ.image _).image _) ?_
    rintro _ ⟨_, ⟨f, hf, rfl⟩, rfl⟩; obtain ⟨w, hwT, hdiff⟩ := hpair σ f hf
    linarith [(abs_sub_le_iff.mp hdiff).1,
      Finset.le_sup' (fun v : κ → ℝ ↦ (Fintype.card κ : ℝ)⁻¹ * ∑ i, ((σ i : ℤ) : ℝ) * v i) hwT]
  · change absRademacherComplexity _ ≤ L * (ε : ℝ) + absRademacherComplexity (T : Set (κ → ℝ))
    rw [absRademacherComplexity_def, absRademacherComplexity_coe_finset T hT_ne, hconst,
      ← Finset.expect_add_distrib]
    refine Finset.expect_le_expect fun σ _ ↦ csSup_le ((hℱ.image _).image _) ?_
    rintro _ ⟨_, ⟨f, hf, rfl⟩, rfl⟩; obtain ⟨w, hwT, hdiff⟩ := hpair σ f hf
    linarith [(abs_sub_abs_le_abs_sub
        ((Fintype.card κ : ℝ)⁻¹ * ∑ i : κ, ((σ i : ℤ) : ℝ) * φ i (f (x i)))
        ((Fintype.card κ : ℝ)⁻¹ * ∑ i : κ, ((σ i : ℤ) : ℝ) * w i)).trans hdiff,
      Finset.le_sup' (fun v : κ → ℝ ↦ |(Fintype.card κ : ℝ)⁻¹ * ∑ i, ((σ i : ℤ) : ℝ) * v i|) hwT]

/-- **One-sided coordinatewise Lipschitz-composition covering Rademacher bound**. -/
theorem rademacherComplexity_comp_le_of_coveringNumber_evalSet {ℱ : Set (α → ℝ)} (x : κ → α)
    {ε : ℝ≥0} (hcov : Metric.coveringNumber ε (evalSet ℱ x) ≠ ⊤) {φ : κ → ℝ → ℝ} {L M : ℝ}
    (hL : 0 ≤ L) (hM : 0 ≤ M) (hφ_lip : ∀ i a b, |φ i a - φ i b| ≤ L * |a - b|)
    (hφ_bdd : ∀ f ∈ ℱ, ∀ i : κ, |φ i (f (x i))| ≤ M) :
    rademacherComplexity ((fun f i ↦ φ i (f (x i))) '' ℱ) ≤
      L * (ε : ℝ) + M * √(2 * Real.log ((Metric.coveringNumber ε (evalSet ℱ x)).toNat : ℝ) /
        (Fintype.card κ : ℝ)) := by
  classical
  rcases ℱ.eq_empty_or_nonempty with rfl | hℱ
  · rw [image_empty, rademacherComplexity_empty]; positivity
  obtain ⟨S, hS_ne, hS_sub, hS_card, hS_cov⟩ := exists_finset_cover_evalSet hℱ x hcov
  let T : Finset (κ → ℝ) := S.image fun u i ↦ φ i (u i)
  have hT_ne : T.Nonempty := hS_ne.image _
  have hlog_nn : 0 ≤ 2 * Real.log (T.card : ℝ) :=
    mul_nonneg zero_le_two (Real.log_nonneg (by exact_mod_cast Finset.one_le_card.mpr hT_ne))
  have hmassart := (rademacherComplexity_finset_le T hT_ne (by positivity) fun w hw ↦
    eucl_norm_le_of_sup_le hM fun i ↦ by
      obtain ⟨u, huS, rfl⟩ := Finset.mem_image.mp hw
      obtain ⟨f, hf, rfl⟩ := mem_evalSet_iff.mp (hS_sub huS); exact hφ_bdd f hf i).trans_eq
    (mul_sqrt_div_card_eq (κ := κ) hlog_nn)
  have hlog_le : Real.log (T.card : ℝ) ≤ Real.log (S.card : ℝ) :=
    Real.log_le_log (Nat.cast_pos.mpr hT_ne.card_pos) (by exact_mod_cast Finset.card_image_le)
  have h1 : rademacherComplexity ((fun f i ↦ φ i (f (x i))) '' ℱ) ≤
      L * (ε : ℝ) + M * √(2 * Real.log (T.card : ℝ) / (Fintype.card κ : ℝ)) := by
    linarith [(rademacher_cover_perturbation hℱ x hS_ne hS_cov hL hφ_lip).1]
  exact h1.trans ((by gcongr : L * (ε : ℝ) + M * √(2 * Real.log (T.card : ℝ) / _) ≤
    L * (ε : ℝ) + M * √(2 * Real.log (S.card : ℝ) / _)).trans_eq (by rw [hS_card]))

/-- **Two-sided coordinatewise Lipschitz-composition covering Rademacher bound**. -/
theorem absRademacherComplexity_comp_le_of_coveringNumber_evalSet {ℱ : Set (α → ℝ)} (x : κ → α)
    {ε : ℝ≥0} (hcov : Metric.coveringNumber ε (evalSet ℱ x) ≠ ⊤) {φ : κ → ℝ → ℝ} {L M : ℝ}
    (hL : 0 ≤ L) (hM : 0 ≤ M) (hφ_lip : ∀ i a b, |φ i a - φ i b| ≤ L * |a - b|)
    (hφ_bdd : ∀ f ∈ ℱ, ∀ i : κ, |φ i (f (x i))| ≤ M) :
    absRademacherComplexity ((fun f i ↦ φ i (f (x i))) '' ℱ) ≤
      L * (ε : ℝ) + M * √(2 * Real.log (2 * ((Metric.coveringNumber ε (evalSet ℱ x)).toNat : ℝ)) /
        (Fintype.card κ : ℝ)) := by
  classical
  rcases ℱ.eq_empty_or_nonempty with rfl | hℱ
  · rw [image_empty, absRademacherComplexity_empty]; positivity
  obtain ⟨S, hS_ne, hS_sub, hS_card, hS_cov⟩ := exists_finset_cover_evalSet hℱ x hcov
  let T : Finset (κ → ℝ) := S.image fun u i ↦ φ i (u i)
  have hT_ne : T.Nonempty := hS_ne.image _
  have h2T : (1 : ℝ) ≤ 2 * (T.card : ℝ) := by
    exact_mod_cast (by linarith [Finset.one_le_card.mpr hT_ne] : 1 ≤ 2 * T.card)
  have hlog_nn : 0 ≤ 2 * Real.log (2 * (T.card : ℝ)) := mul_nonneg zero_le_two (Real.log_nonneg h2T)
  have hmassart := (absRademacherComplexity_finset_le T hT_ne (by positivity) fun w hw ↦
    eucl_norm_le_of_sup_le hM fun i ↦ by
      obtain ⟨u, huS, rfl⟩ := Finset.mem_image.mp hw
      obtain ⟨f, hf, rfl⟩ := mem_evalSet_iff.mp (hS_sub huS); exact hφ_bdd f hf i).trans_eq
    (mul_sqrt_div_card_eq (κ := κ) hlog_nn)
  have hlog_le : Real.log (2 * (T.card : ℝ)) ≤ Real.log (2 * (S.card : ℝ)) :=
    Real.log_le_log (by positivity : (0 : ℝ) < 2 * T.card)
      (by exact_mod_cast Nat.mul_le_mul_left 2 Finset.card_image_le)
  have h1 : absRademacherComplexity ((fun f i ↦ φ i (f (x i))) '' ℱ) ≤
      L * (ε : ℝ) + M * √(2 * Real.log (2 * (T.card : ℝ)) / (Fintype.card κ : ℝ)) := by
    linarith [(rademacher_cover_perturbation hℱ x hS_ne hS_cov hL hφ_lip).2]
  exact h1.trans ((by gcongr : L * (ε : ℝ) + M * √(2 * Real.log (2 * (T.card : ℝ)) / _) ≤
    L * (ε : ℝ) + M * √(2 * Real.log (2 * (S.card : ℝ)) / _)).trans_eq (by rw [hS_card]))

/-- **One-sided covering-number empirical Rademacher bound**. -/
theorem empiricalRademacherComplexity_le_of_coveringNumber_evalSet {ℱ : Set (α → ℝ)} (x : κ → α)
    {B : ℝ} (hB : 0 ≤ B) (hbdd : ∀ f ∈ ℱ, ∀ i : κ, |f (x i)| ≤ B)
    {ε : ℝ≥0} (hcov : Metric.coveringNumber ε (evalSet ℱ x) ≠ ⊤) :
    empiricalRademacherComplexity ℱ x ≤
      (ε : ℝ) + B * √(2 * Real.log ((Metric.coveringNumber ε (evalSet ℱ x)).toNat : ℝ) /
        (Fintype.card κ : ℝ)) := by
  rw [empiricalRademacherComplexity_eq_rademacherComplexity]
  simpa using rademacherComplexity_comp_le_of_coveringNumber_evalSet x hcov
    (φ := fun _ y ↦ y) zero_le_one hB (fun _ a b ↦ by simp) hbdd

/-- **Two-sided covering-number empirical Rademacher bound**. -/
theorem absEmpiricalRademacherComplexity_le_of_coveringNumber_evalSet {ℱ : Set (α → ℝ)} (x : κ → α)
    {B : ℝ} (hB : 0 ≤ B) (hbdd : ∀ f ∈ ℱ, ∀ i : κ, |f (x i)| ≤ B)
    {ε : ℝ≥0} (hcov : Metric.coveringNumber ε (evalSet ℱ x) ≠ ⊤) :
    absEmpiricalRademacherComplexity ℱ x ≤
      (ε : ℝ) + B * √(2 * Real.log (2 * ((Metric.coveringNumber ε (evalSet ℱ x)).toNat : ℝ)) /
        (Fintype.card κ : ℝ)) := by
  rw [absEmpiricalRademacherComplexity_eq_absRademacherComplexity]
  simpa using absRademacherComplexity_comp_le_of_coveringNumber_evalSet x hcov
    (φ := fun _ y ↦ y) zero_le_one hB (fun _ a b ↦ by simp) hbdd
end CoveringRademacher
section LossClassAndUniformDeviation

/-- Loss-composed function class $\{(a, b) \mapsto \ell(f(a), b) : f \in \mathcal{F}\}$. -/
@[expose] def lossClass {α β : Type*} (loss : ℝ → β → ℝ) (ℱ : Set (α → ℝ)) :
    Set (α × β → ℝ) :=
  (fun f p ↦ loss (f p.1) p.2) '' ℱ

lemma lossClass_def {α β : Type*} (loss : ℝ → β → ℝ) (ℱ : Set (α → ℝ)) :
    lossClass loss ℱ = (fun f p ↦ loss (f p.1) p.2) '' ℱ := rfl

@[simp, grind =] theorem mem_lossClass_iff {α β : Type*} {loss : ℝ → β → ℝ} {ℱ : Set (α → ℝ)}
    {g : α × β → ℝ} : g ∈ lossClass loss ℱ ↔ ∃ f ∈ ℱ, (fun p ↦ loss (f p.1) p.2) = g := Iff.rfl

@[simp, grind =] theorem lossClass_empty {α β : Type*} (loss : ℝ → β → ℝ) :
    lossClass loss (∅ : Set (α → ℝ)) = ∅ := by simp [lossClass_def]

/-- Monotonicity of `lossClass` under $\mathcal{F} \subseteq \mathcal{G}$. -/
theorem lossClass_mono {α β : Type*} (loss : ℝ → β → ℝ) {ℱ 𝒢 : Set (α → ℝ)} (hsub : ℱ ⊆ 𝒢) :
    lossClass loss ℱ ⊆ lossClass loss 𝒢 := image_mono hsub

/-- Countability transfers from $\mathcal{F}$ to `lossClass loss ℱ`. -/
theorem _root_.Set.Countable.lossClass {α β : Type*} {loss : ℝ → β → ℝ} {ℱ : Set (α → ℝ)}
    (hcount : ℱ.Countable) : (lossClass loss ℱ).Countable := hcount.image _

/-- Shifting $P$-integrable functions by $c$ preserves `empiricalSupDiscrepancy`. -/
theorem empiricalSupDiscrepancy_sub_const {α κ : Type*} [MeasurableSpace α] (P : Measure α)
    [IsProbabilityMeasure P] [Fintype κ] [Nonempty κ] {ℱ : Set (α → ℝ)}
    (hint : ∀ f ∈ ℱ, Integrable f P) (c : ℝ) (x : κ → α) :
    empiricalSupDiscrepancy P ((fun f a ↦ f a - c) '' ℱ) x = empiricalSupDiscrepancy P ℱ x := by
  have heq : ∀ f ∈ ℱ, |empiricalExpectation x (fun a ↦ f a - c) - ∫ a, (f a - c) ∂P| =
      |empiricalExpectation x f - ∫ a, f a ∂P| := fun f hf ↦ by
    rw [empiricalExpectation_sub, empiricalExpectation_const, integral_sub (hint f hf)
      (integrable_const c), integral_const, probReal_univ, one_smul]; ring_nf
  simp_rw [empiricalSupDiscrepancy_def]; congr 1; ext r; simp only [mem_image]
  exact ⟨fun ⟨_, ⟨f, hf, rfl⟩, hr⟩ ↦ ⟨f, hf, heq f hf ▸ hr⟩,
    fun ⟨f, hf, hr⟩ ↦ ⟨fun a ↦ f a - c, ⟨f, hf, rfl⟩, (heq f hf).trans hr⟩⟩

private lemma one_le_log_ratio_of_pdim_params {d n : ℕ} {B ε : ℝ} (hd : 1 ≤ d) (hdn : d ≤ n)
    (hε : 0 < ε) (hεB : ε ≤ 2 * B) :
    1 ≤ Real.log (2 * Real.exp 1 * (n : ℝ) * B / (ε * (d : ℝ))) := by
  have hd_pos : (0 : ℝ) < d := Nat.cast_pos.mpr hd
  have h12 : (1 : ℝ) ≤ (n : ℝ) / (d : ℝ) * (2 * B / ε) :=
    one_le_mul_of_one_le_of_one_le ((one_le_div hd_pos).mpr (by exact_mod_cast hdn))
      ((one_le_div hε).mpr hεB)
  have hge : Real.exp 1 ≤ 2 * Real.exp 1 * (n : ℝ) * B / (ε * (d : ℝ)) :=
    (show Real.exp 1 ≤ Real.exp 1 * ((n : ℝ) / (d : ℝ) * (2 * B / ε)) by
      nlinarith [Real.exp_pos 1]).trans_eq (by field_simp [hε.ne', hd_pos.ne'])
  simpa [Real.log_exp] using Real.log_le_log (Real.exp_pos 1) hge

private lemma half_sqrt_two_log_two_mul_le {d n N : ℕ} {B ε M : ℝ} (hM : 0 ≤ M) (hd : 1 ≤ d)
    (hdn : d ≤ n) (hε : 0 < ε) (hεB : ε ≤ 2 * B) (hN_pos : 1 ≤ N)
    (hN_le : (N : ℝ) ≤ (2 * Real.exp 1 * (n : ℝ) * B / (ε * (d : ℝ))) ^ d) :
    (M / 2) * √(2 * Real.log (2 * (N : ℝ)) / (n : ℝ)) ≤
      M * √((d : ℝ) * Real.log (2 * Real.exp 1 * (n : ℝ) * B / (ε * (d : ℝ))) / (n : ℝ)) := by
  have hn_pos : (0 : ℝ) < n := Nat.cast_pos.mpr (hd.trans hdn)
  set R : ℝ := 2 * Real.exp 1 * (n : ℝ) * B / (ε * (d : ℝ))
  have hlogR_ge_one : 1 ≤ Real.log R := one_le_log_ratio_of_pdim_params hd hdn hε hεB
  have hlog2_le_one : Real.log 2 ≤ 1 := by
    simpa [Real.log_exp] using
      Real.log_le_log zero_lt_two (by linarith [Real.add_one_le_exp (1 : ℝ)] : (2 : ℝ) ≤ Real.exp 1)
  have hN_cast_pos : (0 : ℝ) < N := Nat.cast_pos.mpr hN_pos
  have hlogN : Real.log (N : ℝ) ≤ (d : ℝ) * Real.log R := by
    have h := Real.log_le_log hN_cast_pos hN_le; rwa [Real.log_pow] at h
  have hA_ge : 1 ≤ (d : ℝ) * Real.log R :=
    one_le_mul_of_one_le_of_one_le (by exact_mod_cast hd) hlogR_ge_one
  have hlog2N : 2 * Real.log (2 * (N : ℝ)) ≤ 4 * ((d : ℝ) * Real.log R) := by
    rw [Real.log_mul two_ne_zero hN_cast_pos.ne']; linarith
  have h4 : √(2 * Real.log (2 * (N : ℝ)) / (n : ℝ)) ≤ √(4 * ((d : ℝ) * Real.log R / (n : ℝ))) :=
    Real.sqrt_le_sqrt (by rw [← mul_div_assoc]; exact div_le_div_of_nonneg_right hlog2N hn_pos.le)
  have hsqrt : √(2 * Real.log (2 * (N : ℝ)) / (n : ℝ)) ≤ 2 * √((d : ℝ) * Real.log R / (n : ℝ)) :=
    h4.trans_eq (by
      rw [Real.sqrt_mul (by norm_num : (0 : ℝ) ≤ 4),
        show √(4 : ℝ) = 2 by rw [show (4 : ℝ) = 2 ^ 2 by norm_num, Real.sqrt_sq zero_le_two]])
  exact (mul_le_mul_of_nonneg_left hsqrt (div_nonneg hM zero_le_two)).trans_eq (by ring)

section PseudoDimDeviation
variable {α β : Type*} [MeasurableSpace α] [MeasurableSpace β] (P : Measure (α × β))
  [IsProbabilityMeasure P]

private lemma integrable_lossClass_of_rng {ℱ : Set (α → ℝ)} {loss : ℝ → β → ℝ} {M : ℝ}
    (hmeas : ∀ f ∈ ℱ, Measurable fun p : α × β ↦ loss (f p.1) p.2)
    (hloss_rng : ∀ f ∈ ℱ, ∀ p : α × β, 0 ≤ loss (f p.1) p.2 ∧ loss (f p.1) p.2 ≤ M) :
    ∀ g ∈ lossClass loss ℱ, Integrable g P := fun _ ⟨f, hf, hEq⟩ ↦
  hEq ▸ Integrable.of_bound (hmeas f hf).aestronglyMeasurable M (ae_of_all P fun p ↦ by
    obtain ⟨h0, h1⟩ := hloss_rng f hf p; rw [Real.norm_eq_abs, abs_of_nonneg h0]; exact h1)

/-- **Pseudo-dimension expected uniform deviation bound** for bounded Lipschitz losses. -/
theorem HasPseudoDimLe.integral_empiricalSupDiscrepancy_lossClass_le {ℱ : Set (α → ℝ)} {d n : ℕ}
    (hpdim : HasPseudoDimLe ℱ d) (hcount : ℱ.Countable) {B L M : ℝ}
    (hbdd : ∀ f ∈ ℱ, ∀ a, |f a| ≤ B) {loss : ℝ → β → ℝ}
    (hmeas : ∀ f ∈ ℱ, Measurable fun p : α × β ↦ loss (f p.1) p.2) (hL : 0 ≤ L)
    (hlip : ∀ b y₁ y₂, |loss y₁ b - loss y₂ b| ≤ L * |y₁ - y₂|) (hM : 0 ≤ M)
    (hloss_rng : ∀ f ∈ ℱ, ∀ p : α × β, 0 ≤ loss (f p.1) p.2 ∧ loss (f p.1) p.2 ≤ M)
    (hd : 1 ≤ d) (hdn : d ≤ n) {ε : ℝ≥0} (hε : 0 < (ε : ℝ)) (hεB : (ε : ℝ) ≤ 2 * B) :
    ∫ z : Fin n → α × β, empiricalSupDiscrepancy P (lossClass loss ℱ) z
        ∂Measure.pi (fun _ : Fin n ↦ P) ≤
      2 * (L * (ε : ℝ) + M * √((d : ℝ) * Real.log (2 * Real.exp 1 * (n : ℝ) * B /
        ((ε : ℝ) * (d : ℝ))) / (n : ℝ))) := by
  have : Nonempty (Fin n) := ⟨⟨0, hd.trans hdn⟩⟩
  rcases ℱ.eq_empty_or_nonempty with rfl | hℱ
  · rw [lossClass_empty]; simp only [empiricalSupDiscrepancy_empty, integral_zero]; positivity
  let loss' : ℝ → β → ℝ := fun y b ↦ loss y b - M / 2
  have hM2 : 0 ≤ M / 2 := div_nonneg hM zero_le_two
  have hshift_eq : lossClass loss' ℱ = (fun g p ↦ g p - M / 2) '' lossClass loss ℱ := by
    ext g; simp [lossClass, loss']
  simp_rw [show ∀ z : Fin n → α × β, empiricalSupDiscrepancy P (lossClass loss ℱ) z =
      empiricalSupDiscrepancy P (lossClass loss' ℱ) z from fun z ↦ by
    rw [hshift_eq, empiricalSupDiscrepancy_sub_const P
      (integrable_lossClass_of_rng P hmeas hloss_rng) (M / 2) z]]
  have hmeas' : ∀ g ∈ lossClass loss' ℱ, Measurable g := fun _ ⟨f, hf, hEq⟩ ↦
    hEq ▸ (hmeas f hf).sub measurable_const
  have hbdd' : ∀ g ∈ lossClass loss' ℱ, ∀ p : α × β, |g p| ≤ M / 2 := by
    rintro _ ⟨f, hf, rfl⟩ p; obtain ⟨h0, h1⟩ := hloss_rng f hf p
    exact abs_le.mpr ⟨by dsimp only [loss']; linarith, by dsimp only [loss']; linarith⟩
  refine (integral_empiricalSupDiscrepancy_le_two_mul_of_bdd (κ := Fin n) P hcount.lossClass
    hmeas' hM2 hbdd').trans (mul_le_mul_of_nonneg_left ?_ zero_le_two)
  rw [absPopulationRademacherComplexity_def]
  have hrad_le : ∀ z : Fin n → α × β, absEmpiricalRademacherComplexity (lossClass loss' ℱ) z ≤
      L * (ε : ℝ) + M * √((d : ℝ) * Real.log (2 * Real.exp 1 * (n : ℝ) * B /
        ((ε : ℝ) * (d : ℝ))) / (n : ℝ)) := fun z ↦ by
    let x : Fin n → α := fun i ↦ (z i).1; let φ : Fin n → ℝ → ℝ := fun i y ↦ loss' y (z i).2
    rw [absEmpiricalRademacherComplexity_eq_absRademacherComplexity, lossClass_def, Set.image_image]
    have hcov_ne := hpdim.coveringNumber_evalSet_ne_top hbdd hε x
    have h1 := absRademacherComplexity_comp_le_of_coveringNumber_evalSet x hcov_ne (φ := φ) hL hM2
      (fun i y₁ y₂ ↦ by simpa [φ, loss'] using hlip (z i).2 y₁ y₂) fun f hf i ↦ by
        obtain ⟨h0, h1⟩ := hloss_rng f hf (z i)
        exact abs_le.mpr ⟨by dsimp only [φ, loss', x]; linarith,
          by dsimp only [φ, loss', x]; linarith⟩
    rw [Fintype.card_fin] at h1
    have hN_pos : 1 ≤ (Metric.coveringNumber ε (evalSet ℱ x)).toNat := by
      have hpos : 0 < Metric.coveringNumber ε (evalSet ℱ x) :=
        Metric.coveringNumber_pos_iff.mpr ((evalSet_nonempty_iff (x := x)).mpr hℱ)
      have hne0 : (Metric.coveringNumber ε (evalSet ℱ x)).toNat ≠ 0 := fun h0 ↦
        hpos.ne' (by rw [← ENat.natCast_toNat hcov_ne, h0]; rfl)
      omega
    exact h1.trans (add_le_add_right (half_sqrt_two_log_two_mul_le hM hd hdn hε hεB hN_pos
      (hpdim.coveringNumber_evalSet_le_exp_mul_div_pow hbdd hd hdn hε hεB x)) (L * (ε : ℝ)))
  exact ((integral_mono (integrable_absEmpiricalRademacherComplexity_of_bdd (κ := Fin n) P
    hcount.lossClass hmeas' hM2 hbdd') (integrable_const _) hrad_le).trans_eq
    (by rw [integral_const, probReal_univ, one_smul]))

/-- **Pseudo-dimension high-probability uniform deviation bound** (sharp $d$-factor). -/
theorem HasPseudoDimLe.measureReal_empiricalSupDiscrepancy_lossClass_ge_le {ℱ : Set (α → ℝ)}
    {d n : ℕ} (hpdim : HasPseudoDimLe ℱ d) (hcount : ℱ.Countable) {B L M δ : ℝ}
    (hbdd : ∀ f ∈ ℱ, ∀ a, |f a| ≤ B) {loss : ℝ → β → ℝ}
    (hmeas : ∀ f ∈ ℱ, Measurable fun p : α × β ↦ loss (f p.1) p.2) (hL : 0 ≤ L)
    (hlip : ∀ b y₁ y₂, |loss y₁ b - loss y₂ b| ≤ L * |y₁ - y₂|) (hM : 0 < M)
    (hloss_rng : ∀ f ∈ ℱ, ∀ p : α × β, 0 ≤ loss (f p.1) p.2 ∧ loss (f p.1) p.2 ≤ M)
    (hd : 1 ≤ d) (hdn : d ≤ n) {ε : ℝ≥0} (hε : 0 < (ε : ℝ)) (hεB : (ε : ℝ) ≤ 2 * B)
    (hδ0 : 0 < δ) (hδ1 : δ ≤ 1) :
    (Measure.pi fun _ : Fin n ↦ P).real { z : Fin n → α × β |
      2 * (L * (ε : ℝ) + M * √((d : ℝ) * Real.log (2 * Real.exp 1 * (n : ℝ) * B /
        ((ε : ℝ) * (d : ℝ))) / (n : ℝ))) + M * √(Real.log (1 / δ) / (2 * (n : ℝ))) ≤
          empiricalSupDiscrepancy P (lossClass loss ℱ) z } ≤ δ := by
  have : Nonempty (Fin n) := ⟨⟨0, hd.trans hdn⟩⟩
  have hn_pos : (0 : ℝ) < n := Nat.cast_pos.mpr (hd.trans hdn)
  have hmean := hpdim.integral_empiricalSupDiscrepancy_lossClass_le P hcount hbdd hmeas hL hlip
    hM.le hloss_rng hd hdn hε hεB
  let t : ℝ := M * √(Real.log (1 / δ) / (2 * (n : ℝ)))
  have hosc_lc : ∀ g ∈ lossClass loss ℱ, ∀ p q : α × β, |g p - g q| ≤ M := by
    rintro _ ⟨f, hf, rfl⟩ p q; obtain ⟨hp0, hp1⟩ := hloss_rng f hf p
    obtain ⟨hq0, hq1⟩ := hloss_rng f hf q; exact abs_le.mpr ⟨by linarith, by linarith⟩
  have htail := measureReal_empiricalSupDiscrepancy_sub_ge_le_of_osc (κ := Fin n) P
    hcount.lossClass (fun _ ⟨f, hf, hEq⟩ ↦ hEq ▸ hmeas f hf)
    (integrable_lossClass_of_rng P hmeas hloss_rng) hM hosc_lc (by positivity : 0 ≤ t)
  refine (measureReal_mono fun _ hz ↦ by dsimp at hz ⊢; linarith).trans (htail.trans_eq ?_)
  have hlog_nn : 0 ≤ Real.log (1 / δ) := Real.log_nonneg ((one_le_div hδ0).mpr hδ1)
  have hexp : -2 * (Fintype.card (Fin n) : ℝ) * t ^ 2 / M ^ 2 = Real.log δ := by
    simp only [Fintype.card_fin, t, mul_pow]
    rw [Real.sq_sqrt (div_nonneg hlog_nn (by positivity)), one_div, Real.log_inv]
    field_simp [hn_pos.ne', hM.ne']
  rw [hexp, Real.exp_log hδ0]

/-- Strict-inequality corollary with the standard $2d$ factor inside the square root. -/
theorem HasPseudoDimLe.measureReal_empiricalSupDiscrepancy_lossClass_gt_le {ℱ : Set (α → ℝ)}
    {d n : ℕ} (hpdim : HasPseudoDimLe ℱ d) (hcount : ℱ.Countable) {B L M δ : ℝ}
    (hbdd : ∀ f ∈ ℱ, ∀ a, |f a| ≤ B) {loss : ℝ → β → ℝ}
    (hmeas : ∀ f ∈ ℱ, Measurable fun p : α × β ↦ loss (f p.1) p.2) (hL : 0 ≤ L)
    (hlip : ∀ b y₁ y₂, |loss y₁ b - loss y₂ b| ≤ L * |y₁ - y₂|) (hM : 0 < M)
    (hloss_rng : ∀ f ∈ ℱ, ∀ p : α × β, 0 ≤ loss (f p.1) p.2 ∧ loss (f p.1) p.2 ≤ M)
    (hd : 1 ≤ d) (hdn : d ≤ n) {ε : ℝ≥0} (hε : 0 < (ε : ℝ)) (hεB : (ε : ℝ) ≤ 2 * B)
    (hδ0 : 0 < δ) (hδ1 : δ ≤ 1) :
    (Measure.pi fun _ : Fin n ↦ P).real { z : Fin n → α × β |
      2 * (L * (ε : ℝ) + M * √(2 * (d : ℝ) * Real.log (2 * Real.exp 1 * (n : ℝ) * B /
        ((ε : ℝ) * (d : ℝ))) / (n : ℝ))) + M * √(Real.log (1 / δ) / (2 * (n : ℝ))) <
          empiricalSupDiscrepancy P (lossClass loss ℱ) z } ≤ δ := by
  have hlog_nn := zero_le_one.trans (one_le_log_ratio_of_pdim_params hd hdn hε hεB)
  have hsqrt_le : √((d : ℝ) * Real.log (2 * Real.exp 1 * (n : ℝ) * B / ((ε : ℝ) * (d : ℝ))) /
        (n : ℝ)) ≤ √(2 * (d : ℝ) * Real.log (2 * Real.exp 1 * (n : ℝ) * B /
        ((ε : ℝ) * (d : ℝ))) / (n : ℝ)) :=
    Real.sqrt_le_sqrt (div_le_div_of_nonneg_right (by nlinarith) (Nat.cast_nonneg n))
  exact (measureReal_mono fun _ hz ↦ by dsimp at hz ⊢; nlinarith).trans
    (hpdim.measureReal_empiricalSupDiscrepancy_lossClass_ge_le P hcount hbdd hmeas hL hlip hM
      hloss_rng hd hdn hε hεB hδ0 hδ1)
end PseudoDimDeviation

section GlobalCoverHoeffding
variable {α κ : Type*} [MeasurableSpace α] (P : Measure α) [IsProbabilityMeasure P]
  [Fintype κ] [Nonempty κ]

/-- Perturbation bound for `empiricalSupDiscrepancy` from a global $L^\infty$ cover. -/
theorem empiricalSupDiscrepancy_le_of_uniform_cover {ℱ : Set (α → ℝ)} {𝒢 : Finset (α → ℝ)}
    {ε : ℝ} (hε : 0 ≤ ε) (hℱ_int : ∀ f ∈ ℱ, Integrable f P) (h𝒢_int : ∀ g ∈ 𝒢, Integrable g P)
    (hcov : ∀ f ∈ ℱ, ∃ g ∈ 𝒢, ∀ a : α, |f a - g a| ≤ ε) (x : κ → α) :
    empiricalSupDiscrepancy P ℱ x ≤ empiricalSupDiscrepancy P (𝒢 : Set (α → ℝ)) x + 2 * ε := by
  rcases ℱ.eq_empty_or_nonempty with rfl | hℱ
  · rw [empiricalSupDiscrepancy_empty]; linarith [empiricalSupDiscrepancy_nonneg P (𝒢 : Set _) x]
  have h𝒢_bdd := ((𝒢.finite_toSet.image fun g ↦ |empiricalExpectation x g - ∫ a, g a ∂P|)).bddAbove
  rw [empiricalSupDiscrepancy_def]; refine csSup_le (hℱ.image _) ?_
  rintro _ ⟨f, hf, rfl⟩; obtain ⟨g, hg, hfg⟩ := hcov f hf
  have hemp : |empiricalExpectation x f - empiricalExpectation x g| ≤ ε := by
    rw [← empiricalExpectation_sub, empiricalExpectation_def]
    have hp : (0 : ℝ) < Fintype.card κ := Nat.cast_pos.mpr Fintype.card_pos
    rw [abs_mul, abs_of_pos (inv_pos.mpr hp)]
    have hsum : |∑ i : κ, (f (x i) - g (x i))| ≤ ∑ _i : κ, ε :=
      (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun i _ ↦ hfg (x i))
    exact (mul_le_mul_of_nonneg_left hsum (inv_nonneg.mpr hp.le)).trans_eq (by simp [hp.ne'])
  have hint : |∫ a, f a ∂P - ∫ a, g a ∂P| ≤ ε := by
    rw [← integral_sub (hℱ_int f hf) (h𝒢_int g hg)]
    refine abs_integral_le_integral_abs.trans ((integral_mono
      ((hℱ_int f hf).sub (h𝒢_int g hg)).abs (integrable_const ε) fun a ↦ hfg a).trans_eq ?_)
    rw [integral_const, probReal_univ, one_smul]
  have htri : |empiricalExpectation x f - ∫ a, f a ∂P| ≤
      |empiricalExpectation x g - ∫ a, g a ∂P| + 2 * ε := by
    rw [show empiricalExpectation x f - ∫ a, f a ∂P =
      (empiricalExpectation x f - empiricalExpectation x g) +
        ((empiricalExpectation x g - ∫ a, g a ∂P) - (∫ a, f a ∂P - ∫ a, g a ∂P)) by ring]
    linarith [abs_add_le (empiricalExpectation x f - empiricalExpectation x g)
        ((empiricalExpectation x g - ∫ a, g a ∂P) - (∫ a, f a ∂P - ∫ a, g a ∂P)),
      abs_sub (empiricalExpectation x g - ∫ a, g a ∂P) (∫ a, f a ∂P - ∫ a, g a ∂P)]
  exact htri.trans (add_le_add_left
    (abs_sub_le_empiricalSupDiscrepancy h𝒢_bdd (Finset.mem_coe.mpr hg)) (2 * ε))

/-- **Hoeffding union-bound uniform deviation inequality** for a finite global $L^\infty$ cover. -/
theorem measureReal_empiricalSupDiscrepancy_ge_le_of_uniform_cover {ℱ : Set (α → ℝ)}
    {𝒢 : Finset (α → ℝ)} (h𝒢 : 𝒢.Nonempty) {ε M t : ℝ} (hε : 0 ≤ ε) (hM : 0 < M) (ht : 0 ≤ t)
    (hℱ_int : ∀ f ∈ ℱ, Integrable f P) (h𝒢_meas : ∀ g ∈ 𝒢, Measurable g)
    (h𝒢_int : ∀ g ∈ 𝒢, Integrable g P) (h𝒢_osc : ∀ g ∈ 𝒢, ∀ a b : α, |g a - g b| ≤ M)
    (hcov : ∀ f ∈ ℱ, ∃ g ∈ 𝒢, ∀ a : α, |f a - g a| ≤ ε) :
    (Measure.pi fun _ : κ ↦ P).real { x : κ → α | 2 * ε + t ≤ empiricalSupDiscrepancy P ℱ x } ≤
      2 * (𝒢.card : ℝ) * Real.exp (-2 * (Fintype.card κ : ℝ) * t ^ 2 / M ^ 2) := by
  let μ : Measure (κ → α) := Measure.pi fun _ : κ ↦ P
  have hsub : { x : κ → α | 2 * ε + t ≤ empiricalSupDiscrepancy P ℱ x } ⊆
      ⋃ g ∈ 𝒢, { x : κ → α | t ≤ |empiricalExpectation x g - ∫ a, g a ∂P| } := fun x hx ↦ by
    have h1 : t ≤ empiricalSupDiscrepancy P (𝒢 : Set (α → ℝ)) x := by
      linarith [empiricalSupDiscrepancy_le_of_uniform_cover P hε hℱ_int h𝒢_int hcov x,
        show 2 * ε + t ≤ empiricalSupDiscrepancy P ℱ x from hx]
    rw [empiricalSupDiscrepancy_coe_finset_eq_sup' P h𝒢 x] at h1
    obtain ⟨g, hg, hgeq⟩ := 𝒢.exists_mem_eq_sup' h𝒢 fun g ↦ |empiricalExpectation x g - ∫ a, g a ∂P|
    exact mem_biUnion hg (show t ≤ |empiricalExpectation x g - ∫ a, g a ∂P| by linarith)
  have hsingle : ∀ g ∈ 𝒢, μ.real { x : κ → α | t ≤ |empiricalExpectation x g - ∫ a, g a ∂P| } ≤
      2 * Real.exp (-2 * (Fintype.card κ : ℝ) * t ^ 2 / M ^ 2) := fun g hg ↦ by
    have hmean0 : ∫ y : κ → α, (empiricalExpectation y g - ∫ a, g a ∂P) ∂μ = 0 := by
      rw [integral_sub (integrable_empiricalExpectation (fun i ↦ measurable_pi_apply i)
          (fun i ↦ (measurePreserving_eval (fun _ : κ ↦ P) i).map_eq) (h𝒢_int g hg))
          (integrable_const _),
        integral_empiricalExpectation_pi (κ := κ) (h𝒢_int g hg), integral_const, probReal_univ,
        one_smul, sub_self]
    have htail := measureReal_abs_empiricalSupExcess_sub_ge_le_of_osc (κ := κ) P
      (Set.countable_singleton g) (by simp [h𝒢_meas g hg]) (by simp [h𝒢_int g hg]) hM
      (by simp [h𝒢_osc g hg]) ht
    simp only [empiricalSupExcess_singleton] at htail; simpa [μ, hmean0] using htail
  exact (measureReal_mono hsub (measure_ne_top μ _)).trans <|
    (measureReal_biUnion_finset_le 𝒢 _).trans <| (Finset.sum_le_sum hsingle).trans_eq <| by
      simp [mul_assoc, mul_comm, mul_left_comm]

/-- **Hoeffding union-bound $\delta$-confidence uniform deviation inequality**. -/
theorem measureReal_empiricalSupDiscrepancy_ge_delta_of_uniform_cover {ℱ : Set (α → ℝ)}
    {𝒢 : Finset (α → ℝ)} (h𝒢 : 𝒢.Nonempty) {ε M δ : ℝ} (hε : 0 ≤ ε) (hM : 0 < M) (hδ0 : 0 < δ)
    (hδ1 : δ ≤ 1) (hℱ_int : ∀ f ∈ ℱ, Integrable f P) (h𝒢_meas : ∀ g ∈ 𝒢, Measurable g)
    (h𝒢_int : ∀ g ∈ 𝒢, Integrable g P) (h𝒢_osc : ∀ g ∈ 𝒢, ∀ a b : α, |g a - g b| ≤ M)
    (hcov : ∀ f ∈ ℱ, ∃ g ∈ 𝒢, ∀ a : α, |f a - g a| ≤ ε) :
    (Measure.pi fun _ : κ ↦ P).real { x : κ → α |
      2 * ε + M * √(Real.log (2 * (𝒢.card : ℝ) / δ) / (2 * (Fintype.card κ : ℝ))) ≤
        empiricalSupDiscrepancy P ℱ x } ≤ δ := by
  have hcard_ge : (1 : ℝ) ≤ 𝒢.card := by exact_mod_cast Finset.one_le_card.mpr h𝒢
  have hκ_pos : (0 : ℝ) < Fintype.card κ := Nat.cast_pos.mpr Fintype.card_pos
  have hlog_nn : 0 ≤ Real.log (2 * (𝒢.card : ℝ) / δ) :=
    Real.log_nonneg ((one_le_div hδ0).mpr (by linarith))
  let t : ℝ := M * √(Real.log (2 * (𝒢.card : ℝ) / δ) / (2 * (Fintype.card κ : ℝ)))
  refine (measureReal_empiricalSupDiscrepancy_ge_le_of_uniform_cover P h𝒢 hε hM
    (by positivity : 0 ≤ t) hℱ_int h𝒢_meas h𝒢_int h𝒢_osc hcov).trans_eq ?_
  have hexp : -2 * (Fintype.card κ : ℝ) * t ^ 2 / M ^ 2 = -Real.log (2 * (𝒢.card : ℝ) / δ) := by
    simp only [t, mul_pow]
    rw [Real.sq_sqrt (div_nonneg hlog_nn (by positivity))]; field_simp [hκ_pos.ne', hM.ne']
  rw [hexp, Real.exp_neg, Real.exp_log (by positivity)]
  field_simp [(by positivity : (2 * (𝒢.card : ℝ)) ≠ 0)]
end GlobalCoverHoeffding
end LossClassAndUniformDeviation
end CoveringRademacherAndDeviation

/-! ### 5. Canonical `[Nontrivial]` Witnesses on `ℝ` -/

section CanonicalWitnesses
/-- Constant real-valued function class $\{x \mapsto c : c \in \mathbb{R}\}$ on $\mathbb{R}$. -/
@[expose] def constRealClass : Set (ℝ → ℝ) := Set.range (fun c : ℝ ↦ Function.const ℝ c)

lemma constRealClass_def : constRealClass = Set.range (fun c : ℝ ↦ Function.const ℝ c) := rfl

@[simp, grind =] theorem mem_constRealClass_iff {f : ℝ → ℝ} :
    f ∈ constRealClass ↔ ∃ c : ℝ, Function.const ℝ c = f := Iff.rfl

/-- `constRealClass` pseudo-shatters $x = ![0]$ with witness $y = ![0]$. -/
theorem pseudoShatters_constRealClass_one :
    PseudoShatters constRealClass (![(0 : ℝ)] : Fin 1 → ℝ) (![(0 : ℝ)] : Fin 1 → ℝ) := fun γ ↦
  ⟨Function.const ℝ (if γ 0 = true then 1 else 0), ⟨_, rfl⟩, fun i ↦ by
    fin_cases i; cases h : γ 0 <;> simp [h]⟩

/-- `constRealClass` cannot pseudo-shatter any two points on $\mathbb{R}$. -/
theorem not_pseudoShatters_constRealClass_two (x y : Fin 2 → ℝ) :
    ¬ PseudoShatters constRealClass x y := by
  have haux {i j : Fin 2} (hij : i ≠ j) (hle : y i ≤ y j) (h : PseudoShatters constRealClass x y) :
      False := by
    obtain ⟨_, ⟨c, rfl⟩, hiff⟩ := h (fun l ↦ decide (l = j))
    have hi : ¬ y i < c := by simpa [hij] using (hiff i).not
    have hj : y j < c := by simpa using (hiff j).mpr (by simp)
    linarith
  exact fun h ↦ (le_total (y 0) (y 1)).elim (haux (by decide) · h) (haux (by decide) · h)

/-- `constRealClass` has pseudo-dimension at most $1$. -/
theorem hasPseudoDimLe_constRealClass_one : HasPseudoDimLe constRealClass 1 :=
  hasPseudoDimLe_iff.mpr not_pseudoShatters_constRealClass_two

/-- `constRealClass` does not have pseudo-dimension at most $0$. -/
theorem not_hasPseudoDimLe_constRealClass_zero : ¬ HasPseudoDimLe constRealClass 0 :=
  fun h ↦ hasPseudoDimLe_iff.mp h ![0] ![0] pseudoShatters_constRealClass_one

/-- Exact pseudo-dimension $\mathrm{Pdim}(\mathrm{constRealClass}) = 1$. -/
@[simp] theorem pseudoDim_constRealClass : pseudoDim constRealClass = 1 :=
  le_antisymm (pseudoDim_le_iff_hasPseudoDimLe.mpr hasPseudoDimLe_constRealClass_one)
    (le_pseudoDim_of_pseudoShatters pseudoShatters_constRealClass_one)

/-- Affine real-valued function class $\{x \mapsto ax + b : a, b \in \mathbb{R}\}$. -/
@[expose] def affineRealClass : Set (ℝ → ℝ) := { f : ℝ → ℝ | ∃ a b : ℝ, f = fun x ↦ a * x + b }

lemma affineRealClass_def :
    affineRealClass = { f : ℝ → ℝ | ∃ a b : ℝ, f = fun x ↦ a * x + b } := rfl

@[simp, grind =] theorem mem_affineRealClass_iff {f : ℝ → ℝ} :
    f ∈ affineRealClass ↔ ∃ a b : ℝ, f = fun x ↦ a * x + b := Iff.rfl

/-- `affineRealClass` pseudo-shatters $x = ![0, 1]$ with witness $y = ![0, 0]$. -/
theorem pseudoShatters_affineRealClass_two :
    PseudoShatters affineRealClass (![(0 : ℝ), 1] : Fin 2 → ℝ) (![(0 : ℝ), 0] : Fin 2 → ℝ) := by
  intro γ; let v : Fin 2 → ℝ := fun i ↦ if γ i = true then 1 else -1
  refine ⟨fun x ↦ (v 1 - v 0) * x + v 0, ⟨v 1 - v 0, v 0, rfl⟩, fun i ↦ ?_⟩
  fin_cases i <;> [cases h : γ 0; cases h : γ 1] <;> simp [v, h]

/-- `affineRealClass` does not have pseudo-dimension at most $1$. -/
theorem not_hasPseudoDimLe_affineRealClass_one : ¬ HasPseudoDimLe affineRealClass 1 :=
  fun h ↦ hasPseudoDimLe_iff.mp h ![0, 1] ![0, 0] pseudoShatters_affineRealClass_two

private lemma not_pseudoShatters_affine_of_ordered {x y : Fin 3 → ℝ} {i j k : Fin 3}
    (hij : i ≠ j) (hjk : j ≠ k) (h1 : x i ≤ x j) (h2 : x j ≤ x k) :
    ¬ PseudoShatters affineRealClass x y := by
  have heq_aux {u v : Fin 3} (huv : u ≠ v) (hx : x u = x v) :
      ¬ PseudoShatters affineRealClass x y := by
    have hside {p q : Fin 3} (hpq : p ≠ q) (hxpq : x p = x q) (hy : y p ≤ y q)
        (hs : PseudoShatters affineRealClass x y) : False := by
      obtain ⟨_, ⟨a, b, rfl⟩, hiff⟩ := hs (fun l ↦ decide (l = q))
      have hp : ¬ y p < a * x p + b := by simpa [hpq] using (hiff p).not
      rw [hxpq] at hp; linarith [(hiff q).mpr (by simp)]
    exact fun h ↦ (le_total (y u) (y v)).elim (hside huv hx · h) (hside huv.symm hx.symm · h)
  by_cases h1eq : x i = x j
  · exact heq_aux hij h1eq
  by_cases h2eq : x j = x k
  · exact heq_aux hjk h2eq
  intro hshat
  have hlt1 : x i < x j := lt_of_le_of_ne h1 h1eq; have hlt2 : x j < x k := lt_of_le_of_ne h2 h2eq
  let t : ℝ := (x j - x i) / (x k - x i)
  have ht0 : 0 < t := div_pos (by linarith) (by linarith)
  have ht1 : t < 1 := (div_lt_one (by linarith)).mpr (by linarith)
  have hx_conv : x j = (1 - t) * x i + t * x k := by
    dsimp [t]; field_simp [(by linarith : x k - x i ≠ 0)]; ring
  rcases le_total (y j) ((1 - t) * y i + t * y k) with hy | hy
  · obtain ⟨_, ⟨a, b, rfl⟩, hiff⟩ := hshat (fun l ↦ decide (l ≠ j))
    have hi : y i < a * x i + b := (hiff i).mpr (by simp [hij])
    have hk : y k < a * x k + b := (hiff k).mpr (by simp [Ne.symm hjk])
    have hj : ¬ y j < a * x j + b := by simpa using (hiff j).not
    have hlin : a * x j + b = (1 - t) * (a * x i + b) + t * (a * x k + b) := by rw [hx_conv]; ring
    nlinarith [mul_lt_mul_of_pos_left hi (by linarith : 0 < 1 - t), mul_lt_mul_of_pos_left hk ht0]
  · obtain ⟨_, ⟨a, b, rfl⟩, hiff⟩ := hshat (fun l ↦ decide (l = j))
    have hi : ¬ y i < a * x i + b := by simpa [hij] using (hiff i).not
    have hk : ¬ y k < a * x k + b := by simpa [Ne.symm hjk] using (hiff k).not
    have hj : y j < a * x j + b := (hiff j).mpr (by simp)
    have hlin : a * x j + b = (1 - t) * (a * x i + b) + t * (a * x k + b) := by rw [hx_conv]; ring
    nlinarith [mul_le_mul_of_nonneg_left (not_lt.mp hi) (by linarith : 0 ≤ 1 - t),
      mul_le_mul_of_nonneg_left (not_lt.mp hk) ht0.le]

/-- `affineRealClass` has pseudo-dimension at most $2$. -/
theorem hasPseudoDimLe_affineRealClass_two : HasPseudoDimLe affineRealClass 2 := by
  refine hasPseudoDimLe_iff.mpr fun x y ↦ ?_
  rcases le_total (x 0) (x 1) with h01 | h10
  · rcases le_total (x 1) (x 2) with h12 | h21
    · exact not_pseudoShatters_affine_of_ordered (by decide) (by decide) h01 h12
    · exact (le_total (x 0) (x 2)).elim
        (not_pseudoShatters_affine_of_ordered (by decide) (by decide) · h21)
        (not_pseudoShatters_affine_of_ordered (by decide) (by decide) · h01)
  · rcases le_total (x 0) (x 2) with h02 | h20
    · exact not_pseudoShatters_affine_of_ordered (by decide) (by decide) h10 h02
    · exact (le_total (x 1) (x 2)).elim
        (not_pseudoShatters_affine_of_ordered (by decide) (by decide) · h20)
        (not_pseudoShatters_affine_of_ordered (by decide) (by decide) · h10)

/-- Exact pseudo-dimension $\mathrm{Pdim}(\mathrm{affineRealClass}) = 2$. -/
@[simp] theorem pseudoDim_affineRealClass : pseudoDim affineRealClass = 2 :=
  le_antisymm (pseudoDim_le_iff_hasPseudoDimLe.mpr hasPseudoDimLe_affineRealClass_two)
    (le_pseudoDim_of_pseudoShatters pseudoShatters_affineRealClass_two)

/-- `[Nontrivial]` separation on $\mathbb{R}$: $\mathrm{Pdim} = 1$ vs $\mathrm{Pdim} = 2$. -/
theorem exists_nontrivial_pseudoDim_separation : Nontrivial ℝ ∧
    PseudoShatters constRealClass (![(0 : ℝ)] : Fin 1 → ℝ) (![(0 : ℝ)] : Fin 1 → ℝ) ∧
    ¬ HasPseudoDimLe constRealClass 0 ∧ HasPseudoDimLe constRealClass 1 ∧
    pseudoDim constRealClass = 1 ∧
    PseudoShatters affineRealClass (![(0 : ℝ), 1] : Fin 2 → ℝ) (![(0 : ℝ), 0] : Fin 2 → ℝ) ∧
    ¬ HasPseudoDimLe affineRealClass 1 ∧ HasPseudoDimLe affineRealClass 2 ∧
    pseudoDim affineRealClass = 2 :=
  ⟨inferInstance, pseudoShatters_constRealClass_one, not_hasPseudoDimLe_constRealClass_zero,
   hasPseudoDimLe_constRealClass_one, pseudoDim_constRealClass,
   pseudoShatters_affineRealClass_two, not_hasPseudoDimLe_affineRealClass_one,
   hasPseudoDimLe_affineRealClass_two, pseudoDim_affineRealClass⟩
end CanonicalWitnesses
end ProbabilityTheory
