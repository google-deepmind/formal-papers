module

public import PaperLib.Analysis.AnalyticOMinimality.OMinimalStructure.EuclideanDefinable

import PaperLib.Analysis.AnalyticOMinimality.CellDecomposition
import PaperLib.Analysis.AnalyticOMinimality.OMinimalStructure.Semialgebraic

/-!
# Positive Continuous Definable Functions and Minorant Theorems

Develops the algebra `𝒟⁺(A)` of strictly positive, continuous, `D`-definable real functions on
Euclidean subsets `A ⊆ EuclideanSpace ℝ (Fin n)` over `Real.OMinimalStructure`
(`Real.OMinimalStructure.IsPosDefinableContOn`), together with:

- positive continuous antitone definable minorants on `[0, ∞)` and radially nonincreasing global
  minorants on `EuclideanSpace ℝ (Fin n)`;
- global and relative `𝒟⁺` minorants for positive definable functions locally bounded away from
  `0` on closed and locally closed definable sets;
- finite connected-component representative selection for arbitrary Euclidean definable sets via
  `C⁰` cell decomposition;
- concrete positive and negative non-vacuity witnesses under standard Lean axioms.

## Main declarations

- `Real.OMinimalStructure.IsPosDefinableContOn`,
  `Real.OMinimalStructure.isPosDefinableContOn_def`,
  `Real.OMinimalStructure.isPosDefinableContOn_iff`: predicate `𝒟⁺(A)` and its characterizations.
- `Real.OMinimalStructure.IsPosDefinableContOn.*`: algebraic, lattice, restriction, congruence,
  and pullback closure for `𝒟⁺(A)`.
- `Real.OMinimalStructure.exists_pos_continuous_antitone_definableFun_lt_of_antitoneOn`,
  `Real.OMinimalStructure.exists_posDefinableContOn_univ_lt_of_antitoneOn`,
  `Real.OMinimalStructure.exists_posDefinableContOn_univ_lt_of_isClosed`,
  `Real.OMinimalStructure.exists_posDefinableContOn_lt_of_isLocallyClosed`: minorant theorems.
- `Real.OMinimalStructure.exists_finset_connectedComponents_of_isDefinableEuclidean`: finite
  connected-component representatives for Euclidean definable sets.
- `Real.OMinimalStructure.isPosDefinableContOn_inv_one_add_norm_sq`,
  `Real.OMinimalStructure.exists_isPosDefinableContOn_nonconstant`,
  `Real.OMinimalStructure.not_isPosDefinableContOn_step`,
  `Real.OMinimalStructure.not_isPosDefinableContOn_sq`,
  `Real.OMinimalStructure.not_isPosDefinableContOn_of_exists_le_zero`,
  `Real.OMinimalStructure.not_isPosDefinableContOn_univ_of_le_zero`,
  `Real.OMinimalStructure.not_isPosDefinableContOn_intCast`,
  `Real.OMinimalStructure.not_isPosDefinableContOn_sin`: positive and negative witnesses.

## References

* Anna Valette, Guillaume Valette, *A remark on $\mathscr{C}^\infty$ definable equivalence*,
  arXiv:2403.03164 (2024) (source licensed under CC BY 4.0).
-/

public section

open Set Filter

namespace Real

namespace OMinimalStructure

/-! ### Positive Continuous Definable Functions `𝒟⁺(A)` -/

/-- `D.IsPosDefinableContOn A ε` means `ε ∈ 𝒟⁺(A)`, i.e., `ε` is `D`-definable Euclidean on `A`,
continuous on `A`, and strictly positive at every point of `A`. -/
def IsPosDefinableContOn (D : OMinimalStructure) {n : ℕ}
    (A : Set (EuclideanSpace ℝ (Fin n))) (ε : EuclideanSpace ℝ (Fin n) → ℝ) : Prop :=
  D.IsDefinableEuclideanFun A ε ∧ ContinuousOn ε A ∧ ∀ x ∈ A, 0 < ε x

/-- Definitional equation for `Real.OMinimalStructure.IsPosDefinableContOn`. -/
lemma isPosDefinableContOn_def (D : OMinimalStructure) {n : ℕ}
    (A : Set (EuclideanSpace ℝ (Fin n))) (ε : EuclideanSpace ℝ (Fin n) → ℝ) :
    D.IsPosDefinableContOn A ε =
      (D.IsDefinableEuclideanFun A ε ∧ ContinuousOn ε A ∧ ∀ x ∈ A, 0 < ε x) := by rfl

/-- Characterization of `Real.OMinimalStructure.IsPosDefinableContOn`. -/
@[simp, grind =] lemma isPosDefinableContOn_iff {D : OMinimalStructure} {n : ℕ}
    {A : Set (EuclideanSpace ℝ (Fin n))} {ε : EuclideanSpace ℝ (Fin n) → ℝ} :
    D.IsPosDefinableContOn A ε ↔
      D.IsDefinableEuclideanFun A ε ∧ ContinuousOn ε A ∧ ∀ x ∈ A, 0 < ε x := by
  exact Iff.rfl

namespace IsPosDefinableContOn

variable {D : OMinimalStructure} {n k : ℕ} {A A' : Set (EuclideanSpace ℝ (Fin n))}
  {ε ε₁ ε₂ : EuclideanSpace ℝ (Fin n) → ℝ} {x : EuclideanSpace ℝ (Fin n)}

/-- Underlying Euclidean definability of `ε ∈ 𝒟⁺(A)`. -/
theorem isDefinableEuclideanFun (hε : D.IsPosDefinableContOn A ε) :
    D.IsDefinableEuclideanFun A ε := hε.1

/-- Underlying domain definability of `A` when `ε ∈ 𝒟⁺(A)`. -/
theorem definable_domain (hε : D.IsPosDefinableContOn A ε) :
    D.IsDefinableEuclidean A := hε.1.definable_domain

/-- Underlying continuity on `A` of `ε ∈ 𝒟⁺(A)`. -/
theorem continuousOn (hε : D.IsPosDefinableContOn A ε) : ContinuousOn ε A := hε.2.1

/-- Pointwise positivity of `ε ∈ 𝒟⁺(A)` on `A`. -/
theorem pos (hε : D.IsPosDefinableContOn A ε) (hx : x ∈ A) : 0 < ε x := hε.2.2 x hx

/-- Pointwise nonnegativity of `ε ∈ 𝒟⁺(A)` on `A`. -/
theorem nonneg (hε : D.IsPosDefinableContOn A ε) (hx : x ∈ A) : 0 ≤ ε x := (hε.pos hx).le

/-- Pointwise nonvanishing of `ε ∈ 𝒟⁺(A)` on `A`. -/
theorem ne_zero (hε : D.IsPosDefinableContOn A ε) (hx : x ∈ A) : ε x ≠ 0 := (hε.pos hx).ne'

/-- Every positive constant belongs to `𝒟⁺(A)` on any definable set `A`. -/
theorem const (hA : D.IsDefinableEuclidean A) {c : ℝ} (hc : 0 < c) :
    D.IsPosDefinableContOn A (fun _ ↦ c) :=
  ⟨IsDefinableEuclideanFun.const hA c, continuousOn_const, fun _ _ ↦ hc⟩

/-- Pointwise minimum preserves `𝒟⁺(A)`. -/
theorem min (h₁ : D.IsPosDefinableContOn A ε₁) (h₂ : D.IsPosDefinableContOn A ε₂) :
    D.IsPosDefinableContOn A (fun x ↦ Min.min (ε₁ x) (ε₂ x)) :=
  ⟨h₁.1.min h₂.1, h₁.2.1.inf h₂.2.1, fun _ hx ↦ lt_min (h₁.pos hx) (h₂.pos hx)⟩

/-- Pointwise maximum preserves `𝒟⁺(A)`. -/
theorem max (h₁ : D.IsPosDefinableContOn A ε₁) (h₂ : D.IsPosDefinableContOn A ε₂) :
    D.IsPosDefinableContOn A (fun x ↦ Max.max (ε₁ x) (ε₂ x)) :=
  ⟨h₁.1.max h₂.1, h₁.2.1.sup h₂.2.1, fun _ hx ↦ lt_max_of_lt_left (h₁.pos hx)⟩

/-- Pointwise addition preserves `𝒟⁺(A)`. -/
theorem add (h₁ : D.IsPosDefinableContOn A ε₁) (h₂ : D.IsPosDefinableContOn A ε₂) :
    D.IsPosDefinableContOn A (fun x ↦ ε₁ x + ε₂ x) :=
  ⟨h₁.1.add h₂.1, h₁.2.1.add h₂.2.1, fun _ hx ↦ add_pos (h₁.pos hx) (h₂.pos hx)⟩

/-- Pointwise multiplication preserves `𝒟⁺(A)`. -/
theorem mul (h₁ : D.IsPosDefinableContOn A ε₁) (h₂ : D.IsPosDefinableContOn A ε₂) :
    D.IsPosDefinableContOn A (fun x ↦ ε₁ x * ε₂ x) :=
  ⟨h₁.1.mul h₂.1, h₁.2.1.mul h₂.2.1, fun _ hx ↦ mul_pos (h₁.pos hx) (h₂.pos hx)⟩

/-- Multiplication by a positive constant `c > 0` preserves `𝒟⁺(A)`. -/
theorem const_mul {c : ℝ} (hc : 0 < c) (hε : D.IsPosDefinableContOn A ε) :
    D.IsPosDefinableContOn A (fun x ↦ c * ε x) :=
  (const hε.definable_domain hc).mul hε

/-- Pointwise reciprocal preserves `𝒟⁺(A)`. -/
theorem inv (hε : D.IsPosDefinableContOn A ε) :
    D.IsPosDefinableContOn A (fun x ↦ (ε x)⁻¹) :=
  ⟨hε.1.inv fun _ hx ↦ hε.ne_zero hx, hε.2.1.inv₀ fun _ hx ↦ hε.ne_zero hx,
    fun _ hx ↦ inv_pos.mpr (hε.pos hx)⟩

/-- Pointwise division preserves `𝒟⁺(A)`. -/
theorem div (h₁ : D.IsPosDefinableContOn A ε₁) (h₂ : D.IsPosDefinableContOn A ε₂) :
    D.IsPosDefinableContOn A (fun x ↦ ε₁ x / ε₂ x) :=
  ⟨h₁.1.div h₂.1 fun _ hx ↦ h₂.ne_zero hx, h₁.2.1.div h₂.2.1 fun _ hx ↦ h₂.ne_zero hx,
    fun _ hx ↦ div_pos (h₁.pos hx) (h₂.pos hx)⟩

/-- Restriction of `ε ∈ 𝒟⁺(A)` to a definable subset `A' ⊆ A`. -/
theorem mono (hε : D.IsPosDefinableContOn A ε) (hA' : D.IsDefinableEuclidean A')
    (hsub : A' ⊆ A) : D.IsPosDefinableContOn A' ε :=
  ⟨hε.1.mono hA' hsub, hε.2.1.mono hsub, fun _ hx ↦ hε.pos (hsub hx)⟩

/-- Congruence of `IsPosDefinableContOn` under `Set.EqOn`. -/
theorem congr (h₁ : D.IsPosDefinableContOn A ε₁) (h : Set.EqOn ε₁ ε₂ A) :
    D.IsPosDefinableContOn A ε₂ :=
  ⟨h₁.1.congr h, h₁.2.1.congr h.symm, fun _ hx ↦ h hx ▸ h₁.pos hx⟩

/-- Pullback `ε' ∘ r` of `ε' ∈ 𝒟⁺(M)` along a continuous definable Euclidean map `r : A → M`. -/
theorem comp {M : Set (EuclideanSpace ℝ (Fin k))} {ε' : EuclideanSpace ℝ (Fin k) → ℝ}
    {r : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin k)}
    (hε : D.IsPosDefinableContOn M ε') (hr_def : D.IsDefinableEuclideanMap A r)
    (hr_cont : ContinuousOn r A) (hr_maps : Set.MapsTo r A M) :
    D.IsPosDefinableContOn A (ε' ∘ r) :=
  ⟨hε.1.comp hr_def hr_maps, hε.2.1.comp hr_cont hr_maps, fun _ hx ↦ hε.pos (hr_maps hx)⟩

end IsPosDefinableContOn

/-! ### Minorant Theorems -/

/-- Every positive `D`-definable antitone function `m` on `[0, ∞)` admits a strictly smaller
globally `D`-definable, continuous, positive, antitone function `g : ℝ → ℝ`. -/
theorem exists_pos_continuous_antitone_definableFun_lt_of_antitoneOn {D : OMinimalStructure}
    {m : ℝ → ℝ} (hm_def : D.IsDefinableFun {t : Fin 1 → ℝ | 0 ≤ t 0} (fun t ↦ m (t 0)))
    (hm_pos : ∀ t ≥ 0, 0 < m t) (hm_anti : AntitoneOn m (Set.Ici 0)) :
    ∃ g : ℝ → ℝ, D.IsDefinableFun Set.univ (fun t : Fin 1 → ℝ ↦ g (t 0)) ∧ Continuous g ∧
      (∀ t, 0 < g t) ∧ Antitone g ∧ ∀ t ≥ 0, g t < m t := by
  let U_pos : Set (Fin 1 → ℝ) := {t | 0 < t 0}
  have hU_open : IsOpen U_pos := isOpen_lt continuous_const (continuous_apply (0 : Fin 1))
  have hU_def : D.IsDefinable U_pos := IsDefinable.const_lt_coord D 0 (0 : Fin 1)
  have hm_pos_def : D.IsDefinableFun U_pos (fun t ↦ m (t 0)) :=
    hm_def.mono hU_def fun t ht ↦ le_of_lt (show 0 < t 0 from ht)
  obtain ⟨B, hB⟩ := (finite_not_continuousAt_of_isDefinableFun hU_open hm_pos_def).bddAbove
  let T : ℝ := max 1 (B + 1)
  have hT_nn : 0 ≤ T := le_trans zero_le_one (le_max_left 1 (B + 1))
  have hcont_ge_T : ∀ s ≥ T, ContinuousAt m s := fun s hs ↦ by
    by_contra hnc
    have hs_pos : (0 : ℝ) < s := lt_of_lt_of_le zero_lt_one ((le_max_left 1 (B + 1)).trans hs)
    have hs_le : s ≤ B := hB ⟨hs_pos, hnc⟩
    linarith [le_max_right 1 (B + 1)]
  let g : ℝ → ℝ := fun t ↦ (1 / 2) * m (max t T)
  refine ⟨g, ?_, ?_, ?_, ?_, ?_⟩
  · have hu := IsDefinable.univ D 1
    have hmax := (IsDefinableFun.proj hu 0).sup (IsDefinableFun.const hu T)
    have hmap : D.IsDefinableMap Set.univ (fun x : Fin 1 → ℝ ↦ ![max (x 0) T]) :=
      ⟨hu, fun i ↦ by fin_cases i; exact hmax⟩
    have hm_comp : D.IsDefinableFun Set.univ (fun x : Fin 1 → ℝ ↦ m (max (x 0) T)) :=
      (hm_def.comp_map hmap fun x _ ↦ hT_nn.trans (le_max_right (x 0) T)).congr fun _ _ ↦ rfl
    exact (IsDefinableFun.const hu (1 / 2)).mul hm_comp
  · exact continuous_iff_continuousAt.mpr fun t ↦ continuousAt_const.mul <|
      ContinuousAt.comp (g := m) (f := fun s ↦ max s T)
        (hcont_ge_T (max t T) (le_max_right t T))
        (continuous_id.max continuous_const).continuousAt
  · intro t
    dsimp only [g]
    linarith [hm_pos (max t T) (hT_nn.trans (le_max_right t T))]
  · intro t₁ t₂ hle
    dsimp only [g]
    linarith [hm_anti (hT_nn.trans (le_max_right t₁ T)) (hT_nn.trans (le_max_right t₂ T))
      (max_le_max_right T hle)]
  · intro t ht
    have hm_le := hm_anti ht (hT_nn.trans (le_max_right t T)) (le_max_left t T)
    have hm_p := hm_pos (max t T) (hT_nn.trans (le_max_right t T))
    dsimp only [g]
    linarith

/-- Radial Euclidean minorant theorem: every positive `D`-definable antitone function `m` on
`[0, ∞)` admits `ε ∈ 𝒟⁺(ℝ^n)` that is radially nonincreasing and satisfies `ε x < m ‖x‖`
everywhere. -/
theorem exists_posDefinableContOn_univ_lt_of_antitoneOn {D : OMinimalStructure} {n : ℕ}
    {m : ℝ → ℝ} (hm_def : D.IsDefinableFun {t : Fin 1 → ℝ | 0 ≤ t 0} (fun t ↦ m (t 0)))
    (hm_pos : ∀ t ≥ 0, 0 < m t) (hm_anti : AntitoneOn m (Set.Ici 0)) :
    ∃ ε : EuclideanSpace ℝ (Fin n) → ℝ, D.IsPosDefinableContOn Set.univ ε ∧
      (∀ x, ε x < m ‖x‖) ∧ ∀ x y, ‖x‖ ≤ ‖y‖ → ε y ≤ ε x := by
  obtain ⟨g, hg_def, hg_cont, hg_pos, hg_anti, hg_lt⟩ :=
    exists_pos_continuous_antitone_definableFun_lt_of_antitoneOn hm_def hm_pos hm_anti
  let ε : EuclideanSpace ℝ (Fin n) → ℝ := fun x ↦ g ‖x‖
  have hnorm_def : D.IsDefinableFun Set.univ (fun x : Fin n → ℝ ↦ ‖WithLp.toLp 2 x‖) :=
    isDefinableEuclideanFun_iff.mp (IsDefinableEuclideanFun.norm (IsDefinableEuclidean.univ D n))
  have hmap : D.IsDefinableMap Set.univ (fun x : Fin n → ℝ ↦ ![‖WithLp.toLp 2 x‖]) :=
    ⟨IsDefinable.univ D n, fun i ↦ by fin_cases i; exact hnorm_def⟩
  have hε_def : D.IsDefinableEuclideanFun Set.univ ε :=
    isDefinableEuclideanFun_iff.mpr ((hg_def.comp_map hmap (mapsTo_univ _ _)).congr fun _ _ ↦ rfl)
  exact ⟨ε, ⟨hε_def, (hg_cont.comp continuous_norm).continuousOn, fun x _ ↦ hg_pos ‖x‖⟩,
    fun x ↦ hg_lt ‖x‖ (norm_nonneg x), fun _ _ hxy ↦ hg_anti hxy⟩

private lemma exists_antitone_sublevel_minorant {D : OMinimalStructure} {n : ℕ}
    {M : Set (EuclideanSpace ℝ (Fin n))} {f ψ : EuclideanSpace ℝ (Fin n) → ℝ}
    (hf_def : D.IsDefinableEuclideanFun M f) (hf_pos : ∀ y ∈ M, 0 < f y)
    (hf_loc : ∀ y ∈ M, ∃ r > 0, ∃ c > 0, ∀ z ∈ M, ‖z - y‖ < r → c ≤ f z)
    (hψ_def : D.IsDefinableEuclideanFun M ψ) (hψ_comp : ∀ R ≥ 0, IsCompact {y ∈ M | ψ y ≤ R}) :
    ∃ m : ℝ → ℝ, D.IsDefinableFun {t : Fin 1 → ℝ | 0 ≤ t 0} (fun t ↦ m (t 0)) ∧
      (∀ R ≥ 0, 0 < m R) ∧ AntitoneOn m (Set.Ici 0) ∧ ∀ y ∈ M, m (ψ y) ≤ f y := by
  classical
  let L : ℝ → Set (EuclideanSpace ℝ (Fin n)) := fun R ↦ {y ∈ M | ψ y ≤ R}
  let m : ℝ → ℝ := fun R ↦ if (L R).Nonempty then min 1 (sInf (f '' L R)) else 1
  have hbdd : ∀ R, BddBelow (f '' L R) := fun R ↦
    ⟨0, by rintro _ ⟨z, hz, rfl⟩; exact (hf_pos z hz.1).le⟩
  have hm_pos : ∀ R ≥ 0, 0 < m R := fun R hR ↦ by
    dsimp only [m]
    split_ifs with hne
    · refine lt_min zero_lt_one ?_
      choose rad hrad_pos cval hcval_pos hloc using fun y : L R ↦ hf_loc y.val y.property.1
      have hcov : L R ⊆ ⋃ y : L R, Metric.ball y.val (rad y) := fun z hz ↦
        Set.mem_iUnion.mpr ⟨⟨z, hz⟩, Metric.mem_ball_self (hrad_pos ⟨z, hz⟩)⟩
      obtain ⟨s, hs⟩ := (hψ_comp R hR).elim_finite_subcover
        (fun y : L R ↦ Metric.ball y.val (rad y)) (fun _ ↦ Metric.isOpen_ball) hcov
      obtain ⟨z₀, hz₀⟩ := hne
      obtain ⟨y₀, hy₀⟩ := Set.mem_iUnion₂.mp (hs hz₀)
      have hs_ne : s.Nonempty := ⟨y₀, hy₀.1⟩
      have hc₀_pos : 0 < s.inf' hs_ne cval :=
        (Finset.lt_inf'_iff hs_ne).mpr fun y _ ↦ hcval_pos y
      refine lt_of_lt_of_le hc₀_pos (le_csInf ⟨f z₀, z₀, hz₀, rfl⟩ ?_)
      rintro _ ⟨z, hz, rfl⟩
      obtain ⟨y, hys, hzb⟩ := Set.mem_iUnion₂.mp (hs hz)
      rw [Metric.mem_ball, dist_eq_norm] at hzb
      exact (Finset.inf'_le cval hys).trans (hloc y z hz.1 hzb)
    · exact zero_lt_one
  have hm_anti : AntitoneOn m (Set.Ici 0) := fun R₁ _ R₂ _ hR ↦ by
    have hsub : L R₁ ⊆ L R₂ := fun y hy ↦ ⟨hy.1, hy.2.trans hR⟩
    dsimp only [m]
    split_ifs with h2 h1 h1
    · exact min_le_min_left 1
        (csInf_le_csInf (hbdd R₂) (Set.Nonempty.image f h1) (Set.image_mono hsub))
    · exact min_le_left 1 _
    · exact False.elim (h2 (h1.mono hsub))
    · exact le_rfl
  have hm_le : ∀ y ∈ M, m (ψ y) ≤ f y := fun y hyM ↦ by
    have hyL : y ∈ L (ψ y) := ⟨hyM, le_rfl⟩
    have hne : (L (ψ y)).Nonempty := ⟨y, hyL⟩
    simp only [m, hne, ↓reduceIte]
    exact (min_le_right 1 _).trans (csInf_le (hbdd (ψ y)) ⟨y, hyL, rfl⟩)
  have hm_def : D.IsDefinableFun {t : Fin 1 → ℝ | 0 ≤ t 0} (fun t ↦ m (t 0)) := by
    let U₀ : Set (Fin 1 → ℝ) := {t | 0 ≤ t 0}
    have hU₀ : D.IsDefinable U₀ := IsDefinable.const_le_coord D 0 (0 : Fin 1)
    have hM₀ : D.IsDefinable {y : Fin n → ℝ | WithLp.toLp 2 y ∈ M} :=
      isDefinableEuclidean_iff.mp hf_def.definable_domain
    have hdom := hU₀.prod hM₀
    have hψ₀ : D.IsDefinableFun {y : Fin n → ℝ | WithLp.toLp 2 y ∈ M}
        (fun y ↦ ψ (WithLp.toLp 2 y)) := isDefinableEuclideanFun_iff.mp hψ_def
    have hf₀ : D.IsDefinableFun {y : Fin n → ℝ | WithLp.toLp 2 y ∈ M}
        (fun y ↦ f (WithLp.toLp 2 y)) := isDefinableEuclideanFun_iff.mp hf_def
    have hSL : D.IsDefinable {z : Fin (1 + n) → ℝ |
        0 ≤ splitLeft z 0 ∧ WithLp.toLp 2 (splitRight z) ∈ M ∧
        ψ (WithLp.toLp 2 (splitRight z)) ≤ splitLeft z 0} :=
      (IsDefinable.le_fun (hψ₀.comp_map (IsDefinableMap.splitRight hdom) fun _ hz ↦ hz.2)
        (IsDefinableFun.proj hdom (Fin.castAdd n 0))).of_eq (Set.ext fun z ↦ by
        simp only [mem_ofPred_eq]; tauto)
    let U_ne : Set (Fin 1 → ℝ) := {t | ∃ y : Fin n → ℝ, Fin.append t y ∈
      {z : Fin (1 + n) → ℝ | 0 ≤ splitLeft z 0 ∧ WithLp.toLp 2 (splitRight z) ∈ M ∧
        ψ (WithLp.toLp 2 (splitRight z)) ≤ splitLeft z 0}}
    have hU_ne : D.IsDefinable U_ne := hSL.exists_append
    have hU_ne_iff : ∀ t : Fin 1 → ℝ, t ∈ U_ne ↔ 0 ≤ t 0 ∧ (L (t 0)).Nonempty := fun t ↦ by
      simp only [U_ne, L, mem_ofPred_eq, splitLeft_append, splitRight_append]
      exact ⟨fun ⟨y, ht0, hyM, hyψ⟩ ↦ ⟨ht0, ⟨WithLp.toLp 2 y, hyM, hyψ⟩⟩,
        fun ⟨ht0, ⟨y, hyM, hyψ⟩⟩ ↦ ⟨y.ofLp, ht0, hyM, hyψ⟩⟩
    let G : Set (Fin (1 + 1) → ℝ) := {u | ∃ y : Fin n → ℝ,
      0 ≤ u 0 ∧ WithLp.toLp 2 y ∈ M ∧ ψ (WithLp.toLp 2 y) ≤ u 0 ∧ u 1 = f (WithLp.toLp 2 y)}
    have hG : D.IsDefinable G := by
      have hdom2 := (IsDefinable.const_le_coord D 0 (0 : Fin 2)).prod hM₀
      have hR2 := IsDefinableMap.splitRight hdom2
      have hc1 := IsDefinable.le_fun (hψ₀.comp_map hR2 fun _ hw ↦ hw.2)
        (IsDefinableFun.proj hdom2 (Fin.castAdd n 0))
      have hc2 := IsDefinable.eq_fun (IsDefinableFun.proj hdom2 (Fin.castAdd n 1))
        (hf₀.comp_map hR2 fun _ hw ↦ hw.2)
      refine (hc1.inter hc2).exists_append.of_eq (Set.ext fun u ↦ ?_)
      simp only [G, mem_ofPred_eq, mem_inter_iff, splitLeft_append, splitRight_append,
        Function.comp_apply]
      exact exists_congr fun _ ↦ by tauto
    have hfib_eq : ∀ t ∈ U_ne, {v : ℝ | Fin.snoc t v ∈ G} = f '' L (t 0) := fun t ht ↦ by
      have ht0 : 0 ≤ t 0 := ((hU_ne_iff t).mp ht).1
      ext v
      have h0 : Fin.snoc (α := fun _ ↦ ℝ) t v 0 = t 0 :=
        Fin.snoc_castSucc (α := fun _ ↦ ℝ) v t (0 : Fin 1)
      have h1 : Fin.snoc (α := fun _ ↦ ℝ) t v 1 = v := Fin.snoc_last (α := fun _ ↦ ℝ) v t
      simp only [G, L, mem_ofPred_eq, mem_image, h0, h1]
      exact ⟨fun ⟨y, _, hyM, hyψ, hvf⟩ ↦ ⟨WithLp.toLp 2 y, ⟨hyM, hyψ⟩, hvf.symm⟩,
        fun ⟨y, ⟨hyM, hyψ⟩, hfv⟩ ↦ ⟨y.ofLp, ht0, hyM, hyψ, hfv.symm⟩⟩
    have hsInf_def : D.IsDefinableFun U_ne (fun t ↦ sInf {v : ℝ | Fin.snoc t v ∈ G}) :=
      IsDefinableFun.sInf_snoc hU_ne hG
        (fun t ht ↦ by rw [hfib_eq t ht]; exact Set.Nonempty.image f (((hU_ne_iff t).mp ht).2))
        (fun t ht ↦ by rw [hfib_eq t ht]; exact hbdd (t 0))
    have hmin_def := (IsDefinableFun.const hU_ne 1).inf hsInf_def
    have hU_union : U_ne ∪ (U₀ \ U_ne) = U₀ :=
      Set.union_sdiff_cancel fun t ht ↦ ((hU_ne_iff t).mp ht).1
    change D.IsDefinableFun U₀ (fun t ↦ m (t 0))
    rw [← hU_union]
    exact IsDefinableFun.glue hmin_def (IsDefinableFun.const (hU₀.sdiff hU_ne) 1)
      (fun t ht ↦ by simp only [m, ((hU_ne_iff t).mp ht).2, ↓reduceIte, hfib_eq t ht])
      (fun t ht ↦ by
        have hnot : ¬ (L (t 0)).Nonempty := fun hne ↦ ht.2 ((hU_ne_iff t).mpr ⟨ht.1.1, hne⟩)
        simp only [m, hnot, ↓reduceIte])
  exact ⟨m, hm_def, hm_pos, hm_anti, hm_le⟩

/-- Closed-set global minorant theorem: if `M ⊆ ℝ^n` is closed and `D`-definable, and
`f : ℝ^n → ℝ` is `D`-definable, positive, and locally bounded away from `0` on `M`, then there
exists a globally defined `ε ∈ 𝒟⁺(ℝ^n)` such that `ε y < f y` for all `y ∈ M`. -/
theorem exists_posDefinableContOn_univ_lt_of_isClosed {D : OMinimalStructure} {n : ℕ}
    {M : Set (EuclideanSpace ℝ (Fin n))} {f : EuclideanSpace ℝ (Fin n) → ℝ}
    (hM_closed : IsClosed M) (hM_def : D.IsDefinableEuclidean M)
    (hf_def : D.IsDefinableEuclideanFun M f) (hf_pos : ∀ y ∈ M, 0 < f y)
    (hf_loc : ∀ y ∈ M, ∃ r > 0, ∃ c > 0, ∀ z ∈ M, ‖z - y‖ < r → c ≤ f z) :
    ∃ ε : EuclideanSpace ℝ (Fin n) → ℝ, D.IsPosDefinableContOn Set.univ ε ∧
      ∀ y ∈ M, ε y < f y := by
  have hcomp : ∀ R ≥ (0 : ℝ), IsCompact {y ∈ M | ‖y‖ ≤ R} := fun R _ ↦ by
    have hEq : {y ∈ M | ‖y‖ ≤ R} = M ∩ Metric.closedBall 0 R := by
      ext y; simp [Metric.mem_closedBall, dist_zero_right]
    exact hEq ▸ (isCompact_closedBall 0 R).inter_left hM_closed
  obtain ⟨m, hm_def, hm_pos, hm_anti, hm_le⟩ := exists_antitone_sublevel_minorant hf_def hf_pos
    hf_loc (IsDefinableEuclideanFun.norm hM_def) hcomp
  obtain ⟨ε, hε, hε_lt, _⟩ :=
    exists_posDefinableContOn_univ_lt_of_antitoneOn (n := n) hm_def hm_pos hm_anti
  exact ⟨ε, hε, fun y hy ↦ (hε_lt y).trans_le (hm_le y hy)⟩

/-- Locally-closed minorant theorem: if `M ⊆ ℝ^n` is locally closed and `D`-definable, and
`f : ℝ^n → ℝ` is `D`-definable, positive, and locally bounded away from `0` on `M`, then there
exists `δ ∈ 𝒟⁺(M)` such that `δ y < f y` for all `y ∈ M`. -/
theorem exists_posDefinableContOn_lt_of_isLocallyClosed {D : OMinimalStructure} {n : ℕ}
    {M : Set (EuclideanSpace ℝ (Fin n))} {f : EuclideanSpace ℝ (Fin n) → ℝ}
    (hM_lc : IsLocallyClosed M) (hM_def : D.IsDefinableEuclidean M)
    (hf_def : D.IsDefinableEuclideanFun M f) (hf_pos : ∀ y ∈ M, 0 < f y)
    (hf_loc : ∀ y ∈ M, ∃ r > 0, ∃ c > 0, ∀ z ∈ M, ‖z - y‖ < r → c ≤ f z) :
    ∃ δ : EuclideanSpace ℝ (Fin n) → ℝ, D.IsPosDefinableContOn M δ ∧ ∀ y ∈ M, δ y < f y := by
  let F : Set (EuclideanSpace ℝ (Fin n)) := closure M \ M
  by_cases hF_ne : F.Nonempty
  · have hF_closed : IsClosed F := by
      obtain ⟨U, Z, hUo, hZc, hMZ⟩ := hM_lc
      have hclZ : closure M ⊆ Z := closure_minimal (hMZ ▸ inter_subset_right) hZc
      have hEq : F = closure M ∩ Uᶜ := Set.ext fun x ↦ by
        simp only [F, Set.mem_sdiff, mem_inter_iff, mem_compl_iff]
        exact ⟨fun ⟨hxcl, hxnM⟩ ↦ ⟨hxcl, fun hxU ↦ hxnM (hMZ ▸ ⟨hxU, hclZ hxcl⟩)⟩,
          fun ⟨hxcl, hxnU⟩ ↦ ⟨hxcl, fun hxM ↦ hxnU (hMZ ▸ hxM).1⟩⟩
      exact hEq ▸ isClosed_closure.inter hUo.isClosed_compl
    have hF_def : D.IsDefinableEuclidean F := hM_def.closure.sdiff hM_def
    have hinf_pos : ∀ y ∈ M, 0 < Metric.infDist y F := fun y hyM ↦
      (hF_closed.notMem_iff_infDist_pos hF_ne).mp fun hyF ↦ hyF.2 hyM
    let ψ : EuclideanSpace ℝ (Fin n) → ℝ := fun y ↦ ‖y‖ + (Metric.infDist y F)⁻¹
    have hψ_def : D.IsDefinableEuclideanFun M ψ :=
      (IsDefinableEuclideanFun.norm hM_def).add
        ((IsDefinableEuclideanFun.infDist hM_def hF_def hF_ne).inv fun y hy ↦ (hinf_pos y hy).ne')
    have hψ_cont : ContinuousOn ψ M :=
      continuous_norm.continuousOn.add
        ((Metric.continuous_infDist_pt F).continuousOn.inv₀ fun y hy ↦ (hinf_pos y hy).ne')
    have hψ_nn : ∀ y ∈ M, 0 ≤ ψ y := fun y hy ↦
      add_nonneg (norm_nonneg y) (inv_nonneg.mpr (hinf_pos y hy).le)
    have hψ_comp : ∀ R ≥ (0 : ℝ), IsCompact {y ∈ M | ψ y ≤ R} := fun R _ ↦ by
      have hsub_ball : {y ∈ M | ψ y ≤ R} ⊆ Metric.closedBall 0 R := fun y hy ↦ by
        rw [Metric.mem_closedBall, dist_zero_right]
        linarith [hy.2, inv_nonneg.mpr (hinf_pos y hy.1).le]
      have hclosed : IsClosed {y ∈ M | ψ y ≤ R} := by
        rw [← closure_subset_iff_isClosed]
        intro x hx
        obtain ⟨u, hu_mem, hu_lim⟩ := mem_closure_iff_seq_limit.mp hx
        have hx_cl : x ∈ closure M :=
          mem_closure_of_tendsto hu_lim (Filter.Eventually.of_forall fun k ↦ (hu_mem k).1)
        have hx_M : x ∈ M := by
          by_contra hxnM
          have hinf0 : Metric.infDist x F = 0 := Metric.infDist_zero_of_mem ⟨hx_cl, hxnM⟩
          have hle1 : ∀ k, (1 : ℝ) ≤ R * Metric.infDist (u k) F := fun k ↦ by
            have hp : 0 < Metric.infDist (u k) F := hinf_pos (u k) (hu_mem k).1
            exact (inv_le_iff_one_le_mul₀ hp).mp
              (by linarith [(hu_mem k).2, norm_nonneg (u k)])
          have htend : Tendsto (fun k ↦ R * Metric.infDist (u k) F) atTop (nhds 0) := by
            simpa [hinf0] using tendsto_const_nhds.mul
              ((Metric.continuous_infDist_pt F).continuousAt.tendsto.comp hu_lim)
          linarith [ge_of_tendsto htend (Filter.Eventually.of_forall hle1)]
        have hψ_lim : Tendsto (ψ ∘ u) atTop (nhds (ψ x)) :=
          (hψ_cont x hx_M).tendsto.comp
            (tendsto_nhdsWithin_iff.mpr
              ⟨hu_lim, Filter.Eventually.of_forall fun k ↦ (hu_mem k).1⟩)
        exact ⟨hx_M, le_of_tendsto hψ_lim (Filter.Eventually.of_forall fun k ↦ (hu_mem k).2)⟩
      exact (isCompact_closedBall 0 R).of_isClosed_subset hclosed hsub_ball
    obtain ⟨m, hm_def, hm_pos, hm_anti, hm_le⟩ :=
      exists_antitone_sublevel_minorant hf_def hf_pos hf_loc hψ_def hψ_comp
    obtain ⟨g, hg_def, hg_cont, hg_pos, _, hg_lt⟩ :=
      exists_pos_continuous_antitone_definableFun_lt_of_antitoneOn hm_def hm_pos hm_anti
    let δ : EuclideanSpace ℝ (Fin n) → ℝ := fun y ↦ g (ψ y)
    have hM₀ : D.IsDefinable {x : Fin n → ℝ | WithLp.toLp 2 x ∈ M} :=
      isDefinableEuclidean_iff.mp hM_def
    have hψ₀ : D.IsDefinableFun {x : Fin n → ℝ | WithLp.toLp 2 x ∈ M}
        (fun x ↦ ψ (WithLp.toLp 2 x)) := isDefinableEuclideanFun_iff.mp hψ_def
    have hmap : D.IsDefinableMap {x : Fin n → ℝ | WithLp.toLp 2 x ∈ M}
        (fun x ↦ ![ψ (WithLp.toLp 2 x)]) :=
      ⟨hM₀, fun i ↦ by fin_cases i; exact hψ₀⟩
    have hδ_def : D.IsDefinableEuclideanFun M δ :=
      isDefinableEuclideanFun_iff.mpr
        ((hg_def.comp_map hmap (mapsTo_univ _ _)).congr fun _ _ ↦ rfl)
    exact ⟨δ, ⟨hδ_def, hg_cont.comp_continuousOn hψ_cont, fun y _ ↦ hg_pos (ψ y)⟩,
      fun y hy ↦ (hg_lt (ψ y) (hψ_nn y hy)).trans_le (hm_le y hy)⟩
  · rw [Set.not_nonempty_iff_eq_empty] at hF_ne
    have hM_closed : IsClosed M := isClosed_of_closure_subset (Set.sdiff_eq_empty.mp hF_ne)
    obtain ⟨ε, hε, hlt⟩ :=
      exists_posDefinableContOn_univ_lt_of_isClosed hM_closed hM_def hf_def hf_pos hf_loc
    exact ⟨ε, hε.mono hM_def (subset_univ M), hlt⟩

/-! ### Finite Connected-Component Selection -/

/-- Every Euclidean definable set `A ⊆ ℝ^n` admits a finite subset `S ⊆ A` meeting every connected
component of `A`. -/
theorem exists_finset_connectedComponents_of_isDefinableEuclidean {D : OMinimalStructure}
    {n : ℕ} {A : Set (EuclideanSpace ℝ (Fin n))} (hA : D.IsDefinableEuclidean A) :
    ∃ S : Finset (EuclideanSpace ℝ (Fin n)), (↑S : Set (EuclideanSpace ℝ (Fin n))) ⊆ A ∧
      ∀ x ∈ A, ∃ z ∈ S, connectedComponentIn A x = connectedComponentIn A z := by
  classical
  let A₀ : Set (Fin n → ℝ) := {u | WithLp.toLp 2 u ∈ A}
  obtain ⟨𝒟, h𝒟, hcompat⟩ := exists_cellPartition_zero {A₀} fun B hB ↦ by
    rw [Finset.mem_singleton.mp hB]
    exact isDefinableEuclidean_iff.mp hA
  let 𝒟A : Finset (Set (Fin n → ℝ)) := 𝒟.filter fun C ↦ C ⊆ A₀
  let pick : Set (Fin n → ℝ) → EuclideanSpace ℝ (Fin n) := fun C ↦
    if h : C.Nonempty then WithLp.toLp 2 h.choose else 0
  refine ⟨𝒟A.image pick, ?_, fun x hxA ↦ ?_⟩
  · intro z hzS
    obtain ⟨C, hC𝒟A, rfl⟩ := Finset.mem_image.mp (Finset.mem_coe.mp hzS)
    obtain ⟨hC𝒟, hCA₀⟩ := Finset.mem_filter.mp hC𝒟A
    obtain ⟨_, hCcell⟩ := h𝒟.1 C hC𝒟
    have hne := hCcell.nonempty
    simp only [pick, hne, ↓reduceDIte]
    exact hCA₀ hne.choose_spec
  · have hx_univ : x.ofLp ∈ ⋃ C ∈ 𝒟, C := h𝒟.2.2 ▸ Set.mem_univ x.ofLp
    obtain ⟨C, hC𝒟, hxC⟩ := Set.mem_iUnion₂.mp hx_univ
    have hCA₀ : C ⊆ A₀ := (hcompat C hC𝒟 A₀ (Finset.mem_singleton_self A₀)).resolve_right
      fun hdisj ↦ Set.disjoint_left.mp hdisj hxC hxA
    obtain ⟨_, hCcell⟩ := h𝒟.1 C hC𝒟
    have hne := hCcell.nonempty
    refine ⟨pick C, Finset.mem_image_of_mem pick (Finset.mem_filter.mpr ⟨hC𝒟, hCA₀⟩), ?_⟩
    simp only [pick, hne, ↓reduceDIte]
    let e : (Fin n → ℝ) ≃ₜ EuclideanSpace ℝ (Fin n) :=
      (PiLp.homeomorph 2 (fun _ : Fin n ↦ ℝ)).symm
    have hconn : IsConnected (e '' C) := hCcell.isConnected.image e e.continuous.continuousOn
    have himgA : e '' C ⊆ A := by rintro _ ⟨u, huC, rfl⟩; exact hCA₀ huC
    have hx_mem : x ∈ connectedComponentIn A (e hne.choose) :=
      hconn.isPreconnected.subset_connectedComponentIn ⟨hne.choose, hne.choose_spec, rfl⟩ himgA
        ⟨x.ofLp, hxC, rfl⟩
    exact (connectedComponentIn_eq hx_mem).symm

/-! ### Positive and Negative Witnesses -/

/-- The nonconstant rational function `x ↦ 1 / (1 + ‖x‖^2)` belongs to `𝒟⁺(ℝ^n)` for every
o-minimal structure `D` on `ℝ` and every dimension `n`. -/
theorem isPosDefinableContOn_inv_one_add_norm_sq (D : OMinimalStructure) (n : ℕ) :
    D.IsPosDefinableContOn (Set.univ : Set (EuclideanSpace ℝ (Fin n)))
      (fun x ↦ 1 / (1 + ‖x‖ ^ 2)) := by
  have huniv := IsDefinableEuclidean.univ D n
  have h1 := IsDefinableEuclideanFun.const huniv 1
  have hnorm := IsDefinableEuclideanFun.norm huniv
  have hden := h1.add ((hnorm.mul hnorm).congr fun x _ ↦ (sq ‖x‖).symm)
  refine ⟨h1.div hden fun x _ ↦ (by positivity : (0 : ℝ) < 1 + ‖x‖ ^ 2).ne',
    ?_, fun x _ ↦ by positivity⟩
  exact (continuous_const.div (continuous_const.add (continuous_norm.pow 2))
    fun x ↦ (by positivity : (0 : ℝ) < 1 + ‖x‖ ^ 2).ne').continuousOn

/-- Positive non-vacuity witness: there exist an o-minimal structure `D` on `ℝ` (namely the
semialgebraic structure) and a nonconstant function `ε ∈ 𝒟⁺(ℝ)`. -/
theorem exists_isPosDefinableContOn_nonconstant :
    ∃ (D : OMinimalStructure) (ε : EuclideanSpace ℝ (Fin 1) → ℝ),
      D.IsPosDefinableContOn (Set.univ : Set (EuclideanSpace ℝ (Fin 1))) ε ∧
        ε 0 ≠ ε (WithLp.toLp 2 ![1]) := by
  refine ⟨semialgebraicOMinimalStructure, fun x ↦ 1 / (1 + ‖x‖ ^ 2),
    isPosDefinableContOn_inv_one_add_norm_sq _ 1, ?_⟩
  have hnorm : ‖(WithLp.toLp 2 ![1] : EuclideanSpace ℝ (Fin 1))‖ = 1 := by
    rw [EuclideanSpace.norm_eq]
    simp
  simp [hnorm]

/-- Negative continuity witness: the positive definable step function
`x ↦ if x 0 ≤ 0 then 1 else 2` does not belong to `𝒟⁺(ℝ)` in any o-minimal structure `D`. -/
theorem not_isPosDefinableContOn_step (D : OMinimalStructure) :
    ¬ D.IsPosDefinableContOn (Set.univ : Set (EuclideanSpace ℝ (Fin 1)))
      (fun x ↦ if x 0 ≤ 0 then (1 : ℝ) else 2) := by
  intro hε
  have hcont : Continuous (fun t : ℝ ↦ if t ≤ 0 then (1 : ℝ) else 2) :=
    (continuousOn_univ.mp hε.continuousOn).comp
      ((PiLp.continuous_toLp 2 (fun _ : Fin 1 ↦ ℝ)).comp (continuous_pi fun _ ↦ continuous_id))
  have ht1 : Tendsto (fun t : ℝ ↦ if t ≤ 0 then (1 : ℝ) else 2)
      (nhdsWithin 0 (Set.Ioi 0)) (nhds 1) := by
    simpa using (hcont.continuousAt (x := (0 : ℝ))).tendsto.mono_left nhdsWithin_le_nhds
  have ht2 : Tendsto (fun t : ℝ ↦ if t ≤ 0 then (1 : ℝ) else 2)
      (nhdsWithin 0 (Set.Ioi 0)) (nhds 2) :=
    tendsto_const_nhds.congr' (eventually_nhdsWithin_of_forall fun t ht ↦ by
      simp [not_le.mpr (Set.mem_Ioi.mp ht)])
  have : (nhdsWithin (0 : ℝ) (Set.Ioi 0)).NeBot := nhdsWithin_Ioi_neBot le_rfl
  linarith [tendsto_nhds_unique ht1 ht2]

/-- Negative positivity witness: any function attaining a nonpositive value on `A` fails
`D.IsPosDefinableContOn A`. -/
theorem not_isPosDefinableContOn_of_exists_le_zero {D : OMinimalStructure} {n : ℕ}
    {A : Set (EuclideanSpace ℝ (Fin n))} {ε : EuclideanSpace ℝ (Fin n) → ℝ}
    (h : ∃ x ∈ A, ε x ≤ 0) : ¬ D.IsPosDefinableContOn A ε := fun hε ↦ by
  obtain ⟨x, hxA, hxle⟩ := h
  exact (hε.pos hxA).not_ge hxle

/-- Negative global nonpositive witness: no everywhere nonpositive function on `ℝ^n` belongs to
`𝒟⁺(ℝ^n)` in any o-minimal structure `D`. -/
theorem not_isPosDefinableContOn_univ_of_le_zero (D : OMinimalStructure) (n : ℕ)
    {ε : EuclideanSpace ℝ (Fin n) → ℝ} (h : ∀ x, ε x ≤ 0) :
    ¬ D.IsPosDefinableContOn (Set.univ : Set (EuclideanSpace ℝ (Fin n))) ε :=
  not_isPosDefinableContOn_of_exists_le_zero ⟨0, Set.mem_univ 0, h 0⟩

/-- Negative zero-locus witness: the continuous definable nonnegative function `x ↦ (x 0)^2` fails
`D.IsPosDefinableContOn Set.univ` because it vanishes at `0`. -/
theorem not_isPosDefinableContOn_sq (D : OMinimalStructure) :
    ¬ D.IsPosDefinableContOn (Set.univ : Set (EuclideanSpace ℝ (Fin 1)))
      (fun x ↦ (x 0) ^ 2) :=
  not_isPosDefinableContOn_of_exists_le_zero ⟨0, Set.mem_univ 0, by simp⟩

/-- Negative domain witness: no function belongs to `𝒟⁺(ℤ)` in any o-minimal structure `D`. -/
theorem not_isPosDefinableContOn_intCast (D : OMinimalStructure)
    (ε : EuclideanSpace ℝ (Fin 1) → ℝ) :
    ¬ D.IsPosDefinableContOn
      {x : EuclideanSpace ℝ (Fin 1) | x 0 ∈ Set.range (Int.cast : ℤ → ℝ)} ε :=
  fun hε ↦ not_isDefinableEuclidean_intCast D hε.definable_domain

/-- Negative definability witness: the positive smooth function `x ↦ 2 + Real.sin (x 0)` fails
`D.IsPosDefinableContOn Set.univ` in any o-minimal structure `D`. -/
theorem not_isPosDefinableContOn_sin (D : OMinimalStructure) :
    ¬ D.IsPosDefinableContOn (Set.univ : Set (EuclideanSpace ℝ (Fin 1)))
      (fun x ↦ 2 + Real.sin (x 0)) := fun hε ↦
  not_isDefinableEuclideanFun_sin D
    ((hε.isDefinableEuclideanFun.sub
      (IsDefinableEuclideanFun.const (IsDefinableEuclidean.univ D 1) 2)).congr
      fun x _ ↦ by dsimp only []; ring)

end OMinimalStructure

end Real
