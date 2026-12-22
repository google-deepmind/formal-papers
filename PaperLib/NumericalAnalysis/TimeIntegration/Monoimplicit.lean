module

public import PaperLib.NumericalAnalysis.TimeIntegration.AlgebraicStability

/-!
# Monoimplicit Runge–Kutta Tableaus and Single-Stage Reduction

Cash's class of monoimplicit Runge–Kutta Butcher tableaus—whose coefficient matrices decompose into
a matrix of zero complex spectral radius plus a matrix of rank at most one—together with nilpotency
of strictly lower-triangular stage matrices, exact forward-substitution reduction of rank-one
perturbations to a single vector-valued implicit equation, Banach-space smooth local stage
solvability via the $C^\infty$ implicit function theorem, and separation witnesses.

## Main declarations

- `PaperLib.ButcherTableau.IsMonoimplicit`, `PaperLib.ButcherTableau.isMonoimplicit_def`,
  `PaperLib.ButcherTableau.isMonoimplicit_iff`: monoimplicit Runge–Kutta Butcher tableaus admitting
  a decomposition `T.matrix = L + R` with `R.rank ≤ 1` and
  `spectralRadius ℂ (L.map Complex.ofReal) = 0`.
- `PaperLib.Matrix.pow_eq_zero_of_strictLower`,
  `PaperLib.Matrix.spectralRadius_complex_eq_zero_of_strictLower`,
  `PaperLib.Matrix.rank_vecMulVec_le_one`,
  `PaperLib.ButcherTableau.isMonoimplicit_of_strictLower_add_smul_vecMulVec`,
  `PaperLib.ButcherTableau.isMonoimplicit_of_strictLower_add_vecMulVec`: nilpotency and vanishing
  complex spectral radius of strictly lower-triangular matrices, rank-one outer-product bounds, and
  monoimplicitness of rank-one perturbations of strictly lower-triangular stage matrices.
- `PaperLib.ButcherTableau.monoStageProfile`, `PaperLib.ButcherTableau.monoStageProfile_def`,
  `PaperLib.ButcherTableau.monoStageProfile_apply`,
  `PaperLib.ButcherTableau.monoStageProfile_zero`,
  `PaperLib.ButcherTableau.monoStageProfile_zero_step_zero_shift`,
  `PaperLib.ButcherTableau.isStageSolution_strictLower_add_smul_vecMulVec_iff`,
  `PaperLib.ButcherTableau.isStageSolution_strictLower_add_vecMulVec_iff`: recursive
  forward-substituted stage profile and exact equivalence between the $s$-stage Runge–Kutta system
  for `L + α • Matrix.vecMulVec u v` and a single implicit equation on `E`.
- `PaperLib.ButcherTableau.exists_contDiffAt_localStages`,
  `PaperLib.ButcherTableau.eventually_exists_contDiffAt_stages`,
  `PaperLib.ButcherTableau.IsSymplecticTableau.eventually_omega_fderiv_localStep`: smooth local
  existence, uniqueness, and symplecticity of Runge–Kutta stage and step maps on real Banach
  spaces.
- `PaperLib.ButcherTableau.IsExplicit.isMonoimplicit`,
  `PaperLib.ButcherTableau.implicitMidpointTableau_isMonoimplicit`,
  `PaperLib.ButcherTableau.diagIdentityTwoTableau`,
  `PaperLib.ButcherTableau.diagIdentityTwoTableau_isDiagonallyImplicit`,
  `PaperLib.ButcherTableau.not_diagIdentityTwoTableau_isMonoimplicit`: positive and negative
  separation witnesses for `PaperLib.ButcherTableau.IsMonoimplicit`.

## References

* Robert I McLachlan, *Runge--Kutta methods determined from extended phase space methods for
  Hamiltonian systems*, arXiv:2308.06516 (2023) (source licensed under CC BY 4.0).
-/

public section

open scoped ContDiff Topology ENNReal Matrix

namespace PaperLib

/-! ### Monoimplicit Runge–Kutta Tableaus -/

namespace ButcherTableau

open _root_.ButcherTableau

section MonoimplicitDefs
variable {s : ℕ}

/-- An `s`-stage Runge–Kutta Butcher tableau `T` is monoimplicit if its coefficient matrix
decomposes as `T.matrix = L + R` where `R` has rank at most `1` and the complexification of `L` has
spectral radius `0`. -/
@[expose] def IsMonoimplicit (T : _root_.ButcherTableau s) : Prop :=
  ∃ L R : _root_.Matrix (Fin s) (Fin s) ℝ,
    T.matrix = L + R ∧ R.rank ≤ 1 ∧ spectralRadius ℂ (L.map Complex.ofReal) = 0

/-- Definitional equality unfolding `PaperLib.ButcherTableau.IsMonoimplicit`. -/
lemma isMonoimplicit_def (T : _root_.ButcherTableau s) :
    IsMonoimplicit T =
      ∃ L R : _root_.Matrix (Fin s) (Fin s) ℝ,
        T.matrix = L + R ∧ R.rank ≤ 1 ∧ spectralRadius ℂ (L.map Complex.ofReal) = 0 := rfl

/-- Characterization of `PaperLib.ButcherTableau.IsMonoimplicit` as a rank-at-most-one perturbation
of a matrix with vanishing complex spectral radius. -/
@[grind =] lemma isMonoimplicit_iff {T : _root_.ButcherTableau s} :
    IsMonoimplicit T ↔
      ∃ L R : _root_.Matrix (Fin s) (Fin s) ℝ,
        T.matrix = L + R ∧ R.rank ≤ 1 ∧ spectralRadius ℂ (L.map Complex.ofReal) = 0 := Iff.rfl

end MonoimplicitDefs

end ButcherTableau

/-! ### Strict Lower-Triangular Nilpotency and Rank-One Outer Products -/

namespace Matrix

open _root_.Matrix

/-- Every strictly lower-triangular `s × s` matrix `L` over a semiring `R` (`L i j = 0` for
`i ≤ j`) satisfies `L ^ s = 0`. -/
theorem pow_eq_zero_of_strictLower {s : ℕ} {R : Type*} [Semiring R]
    {L : _root_.Matrix (Fin s) (Fin s) R} (hL : ∀ i j : Fin s, i ≤ j → L i j = 0) :
    L ^ s = 0 := by
  suffices hband : ∀ k : ℕ, ∀ i j : Fin s, i.val < j.val + k → (L ^ k) i j = 0 by
    ext i j
    exact hband s i j (by omega)
  intro k
  induction k with
  | zero =>
    intro i j hij
    have hne : i ≠ j := fun h ↦ by subst h; omega
    simp [_root_.Matrix.one_apply_ne hne]
  | succ k ih =>
    intro i j hij
    rw [pow_succ, _root_.Matrix.mul_apply]
    refine Finset.sum_eq_zero fun m _ ↦ ?_
    by_cases hmj : m ≤ j
    · rw [hL m j hmj, mul_zero]
    · have hlt : j.val < m.val := Nat.lt_of_not_ge (mt Fin.le_def.mpr hmj)
      rw [ih i m (by omega), zero_mul]

/-- Every strictly lower-triangular real `s × s` matrix `L` (`L i j = 0` for `i ≤ j`) has complex
spectral radius `spectralRadius ℂ (L.map Complex.ofReal) = 0`. -/
theorem spectralRadius_complex_eq_zero_of_strictLower {s : ℕ}
    {L : _root_.Matrix (Fin s) (Fin s) ℝ} (hL : ∀ i j : Fin s, i ≤ j → L i j = 0) :
    spectralRadius ℂ (L.map Complex.ofReal) = 0 := by
  rcases eq_or_ne s 0 with rfl | hs
  · simp
  · have hLC : ∀ i j : Fin s, i ≤ j → (L.map Complex.ofReal) i j = 0 := fun i j hij ↦ by
      simp [hL i j hij]
    have hpow0 : (L.map Complex.ofReal) ^ s = 0 := pow_eq_zero_of_strictLower hLC
    have hle : (spectralRadius ℂ (L.map Complex.ofReal)) ^ s ≤ 0 := by
      calc
        (spectralRadius ℂ (L.map Complex.ofReal)) ^ s
            ≤ spectralRadius ℂ ((L.map Complex.ofReal) ^ s) :=
              spectralRadius_pow_le (L.map Complex.ofReal) s hs
        _ = 0 := by rw [hpow0, spectralRadius_zero]
    exact eq_zero_of_pow_eq_zero (nonpos_iff_eq_zero.mp hle)

/-- Every real outer-product matrix `Matrix.vecMulVec u v` on `Fin m × Fin n` has rank at most
`1`. -/
theorem rank_vecMulVec_le_one {m n : ℕ} (u : Fin m → ℝ) (v : Fin n → ℝ) :
    (_root_.Matrix.vecMulVec u v).rank ≤ 1 :=
  _root_.Matrix.rank_vecMulVec_le u v

private lemma rank_smul_vecMulVec_le_one {m n : ℕ} (α : ℝ) (u : Fin m → ℝ) (v : Fin n → ℝ) :
    (α • _root_.Matrix.vecMulVec u v).rank ≤ 1 := by
  have hsmul : α • _root_.Matrix.vecMulVec u v = _root_.Matrix.vecMulVec (α • u) v := by
    ext i j
    simp [_root_.Matrix.vecMulVec_apply, mul_assoc]
  rw [hsmul]
  exact _root_.Matrix.rank_vecMulVec_le (α • u) v

end Matrix

namespace ButcherTableau

open _root_.ButcherTableau

section RankOnePerturbations
variable {s : ℕ}

/-- Any Butcher tableau whose matrix equals `L + α • Matrix.vecMulVec u v` for a strictly
lower-triangular matrix `L` is monoimplicit. -/
theorem isMonoimplicit_of_strictLower_add_smul_vecMulVec {T : _root_.ButcherTableau s}
    {L : _root_.Matrix (Fin s) (Fin s) ℝ} {α : ℝ} {u v : Fin s → ℝ}
    (hL : ∀ i j : Fin s, i ≤ j → L i j = 0)
    (hA : T.matrix = L + α • _root_.Matrix.vecMulVec u v) :
    IsMonoimplicit T :=
  ⟨L, α • _root_.Matrix.vecMulVec u v, hA, PaperLib.Matrix.rank_smul_vecMulVec_le_one α u v,
    PaperLib.Matrix.spectralRadius_complex_eq_zero_of_strictLower hL⟩

/-- Any Butcher tableau whose matrix equals `L + Matrix.vecMulVec u v` for a strictly
lower-triangular matrix `L` is monoimplicit. -/
theorem isMonoimplicit_of_strictLower_add_vecMulVec {T : _root_.ButcherTableau s}
    {L : _root_.Matrix (Fin s) (Fin s) ℝ} {u v : Fin s → ℝ}
    (hL : ∀ i j : Fin s, i ≤ j → L i j = 0)
    (hA : T.matrix = L + _root_.Matrix.vecMulVec u v) :
    IsMonoimplicit T := by
  refine isMonoimplicit_of_strictLower_add_smul_vecMulVec (α := 1) (u := u) (v := v) hL ?_
  simpa using hA

end RankOnePerturbations

/-! ### Single-Stage Forward-Substitution Reduction -/

section MonoStageProfile
variable {s : ℕ} {E : Type*} [AddCommMonoid E] [Module ℝ E]

/-- Recursive forward-substituted stage profile `Z(μ) : Fin s → E` associated with a matrix `L`
and shift vector `u : Fin s → ℝ`, evaluated from initial state `y₀ : E` and stage shift `μ : E`
using only strict lower-triangular entries `j.1 < i.1`. -/
def monoStageProfile (L : _root_.Matrix (Fin s) (Fin s) ℝ) (u : Fin s → ℝ) (f : E → E) (h : ℝ)
    (y₀ μ : E) : Fin s → E
  | i =>
    y₀ + u i • μ + h • ∑ j : Fin s,
      if _ : j.val < i.val then L i j • f (monoStageProfile L u f h y₀ μ j) else 0
termination_by i => i.val

/-- Definitional unfolding of `PaperLib.ButcherTableau.monoStageProfile`. -/
lemma monoStageProfile_def (L : _root_.Matrix (Fin s) (Fin s) ℝ) (u : Fin s → ℝ) (f : E → E)
    (h : ℝ) (y₀ μ : E) :
    monoStageProfile L u f h y₀ μ = fun i ↦
      y₀ + u i • μ + h • ∑ j : Fin s,
        if j.val < i.val then L i j • f (monoStageProfile L u f h y₀ μ j) else 0 := by
  ext i
  conv_lhs => rw [monoStageProfile]
  rfl

/-- Componentwise recursive formula for `PaperLib.ButcherTableau.monoStageProfile`. -/
@[grind =] lemma monoStageProfile_apply (L : _root_.Matrix (Fin s) (Fin s) ℝ) (u : Fin s → ℝ)
    (f : E → E) (h : ℝ) (y₀ μ : E) (i : Fin s) :
    monoStageProfile L u f h y₀ μ i =
      y₀ + u i • μ + h • ∑ j : Fin s,
        if j.val < i.val then L i j • f (monoStageProfile L u f h y₀ μ j) else 0 :=
  congrFun (monoStageProfile_def L u f h y₀ μ) i

/-- Stage `0` of `PaperLib.ButcherTableau.monoStageProfile` equals `y₀ + u 0 • μ`. -/
@[simp, grind =] lemma monoStageProfile_zero [NeZero s] (L : _root_.Matrix (Fin s) (Fin s) ℝ)
    (u : Fin s → ℝ) (f : E → E) (h : ℝ) (y₀ μ : E) :
    monoStageProfile L u f h y₀ μ 0 = y₀ + u 0 • μ := by
  rw [monoStageProfile_apply]
  simp

/-- At zero step size `h = 0` and zero shift `μ = 0`, every component of
`PaperLib.ButcherTableau.monoStageProfile` equals `y₀`. -/
@[simp, grind =] lemma monoStageProfile_zero_step_zero_shift
    (L : _root_.Matrix (Fin s) (Fin s) ℝ) (u : Fin s → ℝ) (f : E → E) (y₀ : E) (i : Fin s) :
    monoStageProfile L u f 0 y₀ 0 i = y₀ := by
  rw [monoStageProfile_apply]
  simp

end MonoStageProfile

section SingleStageReduction
variable {s : ℕ} {E : Type*} [AddCommGroup E] [Module ℝ E]

private lemma stageMap_strictLower_add_smul_vecMulVec {T : _root_.ButcherTableau s}
    {L : _root_.Matrix (Fin s) (Fin s) ℝ} {α : ℝ} {u v : Fin s → ℝ}
    (hL : ∀ i j : Fin s, i ≤ j → L i j = 0)
    (hA : T.matrix = L + α • _root_.Matrix.vecMulVec u v)
    (f : E → E) (h : ℝ) (y₀ : E) (Y : Fin s → E) (i : Fin s) :
    T.stageMap f h y₀ Y i =
      y₀ + u i • ((α * h) • ∑ j : Fin s, v j • f (Y j)) +
        h • ∑ j : Fin s, if j.val < i.val then L i j • f (Y j) else 0 := by
  rw [stageMap_apply, hA]
  have hsum_split :
      (∑ j : Fin s, (L + α • _root_.Matrix.vecMulVec u v) i j • f (Y j)) =
        (∑ j : Fin s, if j.val < i.val then L i j • f (Y j) else 0) +
          ∑ j : Fin s, (α * (u i * v j)) • f (Y j) := by
    simp only [_root_.Matrix.add_apply, _root_.Matrix.smul_apply, _root_.Matrix.vecMulVec_apply,
      smul_eq_mul, add_smul]
    rw [Finset.sum_add_distrib]
    congr 1
    refine Finset.sum_congr rfl fun j _ ↦ ?_
    by_cases hj : j.val < i.val
    · simp [hj]
    · have hij : i ≤ j := Fin.le_def.mpr (Nat.le_of_not_lt hj)
      simp [hj, hL i j hij]
  have houter :
      h • ∑ j : Fin s, (α * (u i * v j)) • f (Y j) =
        u i • ((α * h) • ∑ j : Fin s, v j • f (Y j)) := by
    rw [smul_smul, Finset.smul_sum, Finset.smul_sum]
    refine Finset.sum_congr rfl fun j _ ↦ ?_
    rw [smul_smul, smul_smul]
    congr 1
    ring
  rw [hsum_split, smul_add, houter]
  abel

/-- **Single-Stage Reduction for Strict Lower-Triangular + Rank-One Tableaus**: if `L` is strictly
lower triangular and `T.matrix = L + α • Matrix.vecMulVec u v`, then `Y : Fin s → E` solves the
`s`-stage Runge–Kutta system `T.IsStageSolution f h y₀ Y` if and only if `Y = monoStageProfile ...`
for a vector `μ : E` solving the single implicit equation
`μ = (α * h) • ∑ j, v j • f (monoStageProfile L u f h y₀ μ j)`. -/
theorem isStageSolution_strictLower_add_smul_vecMulVec_iff {T : _root_.ButcherTableau s}
    {L : _root_.Matrix (Fin s) (Fin s) ℝ} {α : ℝ} {u v : Fin s → ℝ}
    (hL : ∀ i j : Fin s, i ≤ j → L i j = 0)
    (hA : T.matrix = L + α • _root_.Matrix.vecMulVec u v)
    (f : E → E) (h : ℝ) (y₀ : E) (Y : Fin s → E) :
    T.IsStageSolution f h y₀ Y ↔
      ∃ μ : E,
        Y = monoStageProfile L u f h y₀ μ ∧
          μ = (α * h) • ∑ j : Fin s, v j • f (monoStageProfile L u f h y₀ μ j) := by
  refine ⟨fun hY ↦ ?_, ?_⟩
  · let μ : E := (α * h) • ∑ j : Fin s, v j • f (Y j)
    have hYZ : Y = monoStageProfile L u f h y₀ μ := by
      ext i
      suffices hrec : ∀ k : ℕ, ∀ m : Fin s, m.val = k → Y m = monoStageProfile L u f h y₀ μ m from
        hrec i.val i rfl
      intro k
      induction k using Nat.strong_induction_on with
      | ind k ih =>
        intro m hm
        have hYm : Y m = T.stageMap f h y₀ Y m := (congrFun (isStageSolution_iff.mp hY) m).symm
        rw [hYm, stageMap_strictLower_add_smul_vecMulVec hL hA f h y₀ Y m,
          monoStageProfile_apply]
        congr 1
        congr 1
        refine Finset.sum_congr rfl fun j _ ↦ ?_
        by_cases hj : j.val < m.val
        · have ihj := ih j.val (hm ▸ hj) j rfl
          simp [hj, ihj]
        · simp [hj]
    exact ⟨μ, hYZ, by dsimp only [μ]; rw [← hYZ]⟩
  · rintro ⟨μ, rfl, hμ⟩
    rw [isStageSolution_iff]
    ext i
    rw [stageMap_strictLower_add_smul_vecMulVec hL hA f h y₀ _ i, ← hμ, monoStageProfile_apply]

/-- Specialization of `isStageSolution_strictLower_add_smul_vecMulVec_iff` to `α = 1`
(`T.matrix = L + Matrix.vecMulVec u v`). -/
theorem isStageSolution_strictLower_add_vecMulVec_iff {T : _root_.ButcherTableau s}
    {L : _root_.Matrix (Fin s) (Fin s) ℝ} {u v : Fin s → ℝ}
    (hL : ∀ i j : Fin s, i ≤ j → L i j = 0)
    (hA : T.matrix = L + _root_.Matrix.vecMulVec u v)
    (f : E → E) (h : ℝ) (y₀ : E) (Y : Fin s → E) :
    T.IsStageSolution f h y₀ Y ↔
      ∃ μ : E,
        Y = monoStageProfile L u f h y₀ μ ∧
          μ = h • ∑ j : Fin s, v j • f (monoStageProfile L u f h y₀ μ j) := by
  have hA1 : T.matrix = L + (1 : ℝ) • _root_.Matrix.vecMulVec u v := by simpa using hA
  simpa using isStageSolution_strictLower_add_smul_vecMulVec_iff hL hA1 f h y₀ Y

end SingleStageReduction

/-! ### Smooth Local Stage Solvability on Banach Spaces -/

section SmoothLocalStages
variable {s : ℕ} {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]

private lemma contDiff_stageResidual (T : _root_.ButcherTableau s) {f : E → E}
    (hf : ContDiff ℝ ∞ f) :
    ContDiff ℝ ∞ (fun q : (ℝ × E) × (Fin s → E) ↦ q.2 - T.stageMap f q.1.1 q.1.2 q.2) := by
  rw [contDiff_pi]
  intro i
  simp only [Pi.sub_apply, stageMap_apply]
  have hYi : ContDiff ℝ ∞ (fun q : (ℝ × E) × (Fin s → E) ↦ q.2 i) :=
    (contDiff_apply ℝ (fun _ : Fin s ↦ E) i).comp contDiff_snd
  have hy : ContDiff ℝ ∞ (fun q : (ℝ × E) × (Fin s → E) ↦ q.1.2) :=
    contDiff_snd.comp contDiff_fst
  have hh : ContDiff ℝ ∞ (fun q : (ℝ × E) × (Fin s → E) ↦ q.1.1) :=
    contDiff_fst.comp contDiff_fst
  have hsum : ContDiff ℝ ∞
      (fun q : (ℝ × E) × (Fin s → E) ↦ ∑ j : Fin s, T.matrix i j • f (q.2 j)) :=
    ContDiff.sum fun j _ ↦
      contDiff_const.smul (hf.comp ((contDiff_apply ℝ (fun _ : Fin s ↦ E) j).comp contDiff_snd))
  exact hYi.sub (hy.add (hh.smul hsum))

private lemma isInvertible_stageResidual_fderiv_zero (T : _root_.ButcherTableau s) {f : E → E}
    (hf : ContDiff ℝ ∞ f) (y₀ : E) :
    (fderiv ℝ (fun q : (ℝ × E) × (Fin s → E) ↦ q.2 - T.stageMap f q.1.1 q.1.2 q.2)
      ((0, y₀), fun _ ↦ y₀) ∘L .inr ℝ (ℝ × E) (Fin s → E)).IsInvertible := by
  let Φ : (ℝ × E) × (Fin s → E) → Fin s → E := fun q ↦ q.2 - T.stageMap f q.1.1 q.1.2 q.2
  let Y₀ : Fin s → E := fun _ ↦ y₀
  have hΦ_diff : DifferentiableAt ℝ Φ ((0, y₀), Y₀) :=
    (contDiff_stageResidual T hf).contDiffAt.differentiableAt (by simp)
  have hinr : HasFDerivAt (fun Y : Fin s → E ↦ ((0, y₀), Y))
      (.inr ℝ (ℝ × E) (Fin s → E)) Y₀ := by
    have hp : HasFDerivAt (fun Y : Fin s → E ↦ (((0 : ℝ), y₀), Y))
        (ContinuousLinearMap.prod 0 (ContinuousLinearMap.id ℝ (Fin s → E))) Y₀ :=
      (hasFDerivAt_const ((0 : ℝ), y₀) Y₀).prodMk (hasFDerivAt_id Y₀)
    have heq_clm :
        ContinuousLinearMap.prod (0 : (Fin s → E) →L[ℝ] ℝ × E)
          (ContinuousLinearMap.id ℝ (Fin s → E)) =
        .inr ℝ (ℝ × E) (Fin s → E) := by
      ext v <;> simp
    rwa [heq_clm] at hp
  have hcomp : HasFDerivAt (fun Y : Fin s → E ↦ Φ ((0, y₀), Y))
      (fderiv ℝ Φ ((0, y₀), Y₀) ∘L .inr ℝ (ℝ × E) (Fin s → E)) Y₀ :=
    hΦ_diff.hasFDerivAt.comp Y₀ hinr
  have heq : (fun Y : Fin s → E ↦ Φ ((0, y₀), Y)) = fun Y ↦ Y - Y₀ := by
    ext Y i
    simp [Φ, Y₀, stageMap_apply]
  have hid : HasFDerivAt (fun Y : Fin s → E ↦ Φ ((0, y₀), Y))
      (ContinuousLinearMap.id ℝ (Fin s → E)) Y₀ := by
    rw [heq]
    exact (hasFDerivAt_id Y₀).sub_const Y₀
  have hfderiv_eq :
      fderiv ℝ Φ ((0, y₀), Y₀) ∘L .inr ℝ (ℝ × E) (Fin s → E) =
        ContinuousLinearMap.id ℝ (Fin s → E) :=
    hcomp.unique hid
  rw [hfderiv_eq]
  exact ⟨ContinuousLinearEquiv.refl ℝ (Fin s → E), rfl⟩

section Complete
variable [CompleteSpace E]

/-- **Smooth Local Stage Solvability on Banach Spaces**: for any `s`-stage Butcher tableau `T`,
any smooth vector field `f : E → E` (`ContDiff ℝ ∞ f`) on a real Banach space `E`, and any base
state `y₀ : E`, the implicit function theorem produces a local stage map
`Yloc : ℝ × E → Fin s → E` that is $C^\infty$ at `(0, y₀)`, satisfies `Yloc (0, y₀) = fun _ ↦ y₀`,
solves the Runge–Kutta stage equation near `(0, y₀)`, and is locally unique near
`((0, y₀), fun _ ↦ y₀)`. -/
theorem exists_contDiffAt_localStages (T : _root_.ButcherTableau s) {f : E → E}
    (hf : ContDiff ℝ ∞ f) (y₀ : E) :
    ∃ Yloc : ℝ × E → Fin s → E,
      ContDiffAt ℝ ∞ Yloc (0, y₀) ∧
      Yloc (0, y₀) = (fun _ ↦ y₀) ∧
      (∀ᶠ p in 𝓝 (0, y₀), T.IsStageSolution f p.1 p.2 (Yloc p)) ∧
      (∀ᶠ q : (ℝ × E) × (Fin s → E) in 𝓝 ((0, y₀), fun _ ↦ y₀),
        T.IsStageSolution f q.1.1 q.1.2 q.2 ↔ Yloc q.1 = q.2) := by
  let Φ : (ℝ × E) × (Fin s → E) → Fin s → E := fun q ↦ q.2 - T.stageMap f q.1.1 q.1.2 q.2
  let u₀ : (ℝ × E) × (Fin s → E) := ((0, y₀), fun _ ↦ y₀)
  have hΦ : ContDiff ℝ ∞ Φ := contDiff_stageResidual T hf
  have cdf : ContDiffAt ℝ ∞ Φ u₀ := hΦ.contDiffAt
  have pn : (∞ : ℕ∞ω) ≠ 0 := by simp
  have if₂ : (fderiv ℝ Φ u₀ ∘L .inr ℝ (ℝ × E) (Fin s → E)).IsInvertible :=
    isInvertible_stageResidual_fderiv_zero T hf y₀
  have hΦ0 : Φ u₀ = 0 := by
    ext i
    simp [Φ, u₀, stageMap_apply]
  have hΦ_iff : ∀ q : (ℝ × E) × (Fin s → E),
      Φ q = 0 ↔ T.IsStageSolution f q.1.1 q.1.2 q.2 := fun q ↦ by
    rw [isStageSolution_iff]
    exact ⟨fun h0 ↦ (sub_eq_zero.mp h0).symm, fun hsol ↦ sub_eq_zero.mpr hsol.symm⟩
  let Yloc : ℝ × E → Fin s → E := cdf.implicitFunction pn if₂
  refine ⟨Yloc, cdf.contDiffAt_implicitFunction pn if₂, cdf.implicitFunction_apply_self pn if₂,
    ?_, ?_⟩
  · refine (cdf.eventually_apply_implicitFunction pn if₂).mono fun p hp ↦ ?_
    rw [hΦ0] at hp
    exact (hΦ_iff (p, Yloc p)).mp hp
  · refine (cdf.eventually_apply_eq_iff_implicitFunction pn if₂).mono fun q hq ↦ ?_
    rw [hΦ0, hΦ_iff q] at hq
    exact hq

private theorem exists_eventually_contDiffAt_localStages (T : _root_.ButcherTableau s) {f : E → E}
    (hf : ContDiff ℝ ∞ f) (y₀ : E) :
    ∃ Yloc : ℝ × E → Fin s → E,
      Yloc (0, y₀) = (fun _ ↦ y₀) ∧
      (∀ᶠ p in 𝓝 (0, y₀), ContDiffAt ℝ ∞ Yloc p) ∧
      (∀ᶠ p in 𝓝 (0, y₀), T.IsStageSolution f p.1 p.2 (Yloc p)) := by
  let Φ : (ℝ × E) × (Fin s → E) → Fin s → E := fun q ↦ q.2 - T.stageMap f q.1.1 q.1.2 q.2
  let u₀ : (ℝ × E) × (Fin s → E) := ((0, y₀), fun _ ↦ y₀)
  have hΦ : ContDiff ℝ ∞ Φ := contDiff_stageResidual T hf
  have pn : (∞ : ℕ∞ω) ≠ 0 := by simp
  have hΦ_iff : ∀ q : (ℝ × E) × (Fin s → E),
      Φ q = 0 ↔ T.IsStageSolution f q.1.1 q.1.2 q.2 := fun q ↦ by
    rw [isStageSolution_iff]
    exact ⟨fun h0 ↦ (sub_eq_zero.mp h0).symm, fun hsol ↦ sub_eq_zero.mpr hsol.symm⟩
  obtain ⟨Yloc, hY_cd0, hY_base, hY_sol, hY_uniq⟩ := exists_contDiffAt_localStages T hf y₀
  let D : (ℝ × E) × (Fin s → E) → ((Fin s → E) →L[ℝ] (Fin s → E)) :=
    fun q ↦ fderiv ℝ Φ q ∘L .inr ℝ (ℝ × E) (Fin s → E)
  have hD_cont : Continuous D := by
    have hpost : Continuous
        (fun L : ((ℝ × E) × (Fin s → E)) →L[ℝ] (Fin s → E) ↦
          L ∘L .inr ℝ (ℝ × E) (Fin s → E)) :=
      ((ContinuousLinearMap.compL ℝ (Fin s → E) ((ℝ × E) × (Fin s → E)) (Fin s → E)).flip
        (.inr ℝ (ℝ × E) (Fin s → E))).continuous
    exact hpost.comp (hΦ.continuous_fderiv pn)
  have hD_inv0 : (D u₀).IsInvertible := isInvertible_stageResidual_fderiv_zero T hf y₀
  have hD_ev : ∀ᶠ q in 𝓝 u₀, (D q).IsInvertible :=
    hD_cont.continuousAt.tendsto.eventually hD_inv0.eventually_nhds
  obtain ⟨O, hO_sub, hO_open, hu₀_mem⟩ :=
    eventually_nhds_iff.mp (hD_ev.and hY_uniq)
  have hgraph_cont : ContinuousAt (fun p : ℝ × E ↦ (p, Yloc p)) (0, y₀) :=
    continuousAt_id.prodMk hY_cd0.continuousAt
  have hgraph_ev : ∀ᶠ p in 𝓝 (0, y₀), (p, Yloc p) ∈ O :=
    hgraph_cont.tendsto.eventually (hO_open.mem_nhds (by simpa [u₀, hY_base] using hu₀_mem))
  refine ⟨Yloc, hY_base, ?_, hY_sol⟩
  filter_upwards [hgraph_ev, hY_sol] with p hpO hp_sol
  let u : (ℝ × E) × (Fin s → E) := (p, Yloc p)
  have cdf_u : ContDiffAt ℝ ∞ Φ u := hΦ.contDiffAt
  have if₂_u : (fderiv ℝ Φ u ∘L .inr ℝ (ℝ × E) (Fin s → E)).IsInvertible := (hO_sub u hpO).1
  have hΦu0 : Φ u = 0 := (hΦ_iff u).mpr hp_sol
  let Yu : ℝ × E → Fin s → E := cdf_u.implicitFunction pn if₂_u
  have hYu_cd : ContDiffAt ℝ ∞ Yu p := cdf_u.contDiffAt_implicitFunction pn if₂_u
  have hYu_self : Yu p = Yloc p := cdf_u.implicitFunction_apply_self pn if₂_u
  have hYu_O : ∀ᶠ x in 𝓝 p, (x, Yu x) ∈ O :=
    (continuousAt_id.prodMk hYu_cd.continuousAt).tendsto.eventually
      (hO_open.mem_nhds (by simpa [u, hYu_self] using hpO))
  have hYu_eq : Yloc =ᶠ[𝓝 p] Yu := by
    filter_upwards [hYu_O, cdf_u.eventually_apply_implicitFunction pn if₂_u] with x hxO hxΦ
    rw [hΦu0, hΦ_iff (x, Yu x)] at hxΦ
    exact (hO_sub (x, Yu x) hxO).2.mp hxΦ
  exact hYu_cd.congr_of_eventuallyEq hYu_eq

/-- For any `s`-stage Butcher tableau `T`, smooth vector field `f : E → E` (`ContDiff ℝ ∞ f`) on a
real Banach space `E`, and base state `y₀ : E`, for all sufficiently small step sizes `h` near `0`
there exists a stage map `Y : E → Fin s → E` that is $C^\infty$ at `y₀` and solves
`T.IsStageSolution f h y (Y y)` on a neighborhood of `y₀`. -/
theorem eventually_exists_contDiffAt_stages (T : _root_.ButcherTableau s) {f : E → E}
    (hf : ContDiff ℝ ∞ f) (y₀ : E) :
    ∀ᶠ h : ℝ in 𝓝 0, ∃ Y : E → Fin s → E,
      ContDiffAt ℝ ∞ Y y₀ ∧ ∀ᶠ y in 𝓝 y₀, T.IsStageSolution f h y (Y y) := by
  obtain ⟨Yloc, -, hY_cd, hY_sol⟩ := exists_eventually_contDiffAt_localStages T hf y₀
  rw [nhds_prod_eq] at hY_cd hY_sol
  have hcd_slice : ∀ᶠ h : ℝ in 𝓝 0, ContDiffAt ℝ ∞ Yloc (h, y₀) :=
    hY_cd.curry.mono fun h hh ↦ hh.self_of_nhds
  filter_upwards [hcd_slice, hY_sol.curry] with h hh_cd hh_sol
  refine ⟨fun y ↦ Yloc (h, y), ?_, hh_sol⟩
  exact hh_cd.comp y₀ (contDiffAt_const.prodMk contDiffAt_id)

/-- **Local Symplectic Flow Corollary on Banach Spaces**: if `T` is a symplectic Butcher tableau,
`f : E → E` is $C^\infty$ on a real Banach space `E` and infinitesimally `Ω`-symplectic on an open
set `U` containing `y₀`, then for all sufficiently small step sizes `h` near `0` there exists a
local stage map `Y : E → Fin s → E` that is $C^\infty$ at `y₀`, solves the stage equation near
`y₀`, and whose induced Runge–Kutta step `y ↦ T.stageOut f h y (Y y)` preserves `Ω` at `y₀`. -/
theorem IsSymplecticTableau.eventually_omega_fderiv_localStep {T : _root_.ButcherTableau s}
    (hT : T.IsSymplecticTableau) {Ω : E →L[ℝ] E →L[ℝ] ℝ}
    {U : Set E} (hU : IsOpen U) {f : E → E} (hf : ContDiff ℝ ∞ f)
    (hsymp : ∀ y ∈ U, ∀ ξ η : E, Ω (fderiv ℝ f y ξ) η + Ω ξ (fderiv ℝ f y η) = 0)
    {y₀ : E} (hy₀ : y₀ ∈ U) :
    ∀ᶠ h : ℝ in 𝓝 0, ∃ Y : E → Fin s → E,
      ContDiffAt ℝ ∞ Y y₀ ∧
      (∀ᶠ y in 𝓝 y₀, T.IsStageSolution f h y (Y y)) ∧
      ∀ ξ η : E,
        Ω (fderiv ℝ (fun y ↦ T.stageOut f h y (Y y)) y₀ ξ)
          (fderiv ℝ (fun y ↦ T.stageOut f h y (Y y)) y₀ η) = Ω ξ η := by
  obtain ⟨Yloc, hY_base, hY_cd, hY_sol⟩ := exists_eventually_contDiffAt_localStages T hf y₀
  have hY_cont0 : ContinuousAt Yloc (0, y₀) := hY_cd.self_of_nhds.continuousAt
  have hY_mem_prod : ∀ᶠ p : ℝ × E in 𝓝 (0, y₀), ∀ i : Fin s, Yloc p i ∈ U := by
    rw [Filter.eventually_all]
    intro i
    have hi_cont : ContinuousAt (fun p : ℝ × E ↦ Yloc p i) (0, y₀) :=
      ((continuous_apply i).continuousAt).comp hY_cont0
    have hi0 : Yloc (0, y₀) i ∈ U := by simpa [hY_base] using hy₀
    exact hi_cont.tendsto.eventually (hU.mem_nhds hi0)
  rw [nhds_prod_eq] at hY_cd hY_sol hY_mem_prod
  have hcd_slice : ∀ᶠ h : ℝ in 𝓝 0, ContDiffAt ℝ ∞ Yloc (h, y₀) :=
    hY_cd.curry.mono fun h hh ↦ hh.self_of_nhds
  have hmem_slice : ∀ᶠ h : ℝ in 𝓝 0, ∀ i : Fin s, Yloc (h, y₀) i ∈ U :=
    hY_mem_prod.curry.mono fun h hh ↦ hh.self_of_nhds
  filter_upwards [hcd_slice, hY_sol.curry, hmem_slice] with h hh_cd hh_sol hh_mem
  let Y : E → Fin s → E := fun y ↦ Yloc (h, y)
  have hY_cd_at : ContDiffAt ℝ ∞ Y y₀ := hh_cd.comp y₀ (contDiffAt_const.prodMk contDiffAt_id)
  refine ⟨Y, hY_cd_at, hh_sol, ?_⟩
  exact hT.omega_fderiv_stageOut hU (hf.differentiable (by simp)).differentiableOn hsymp
    (hY_cd_at.differentiableAt (by simp)) hh_mem hh_sol

end Complete
end SmoothLocalStages

/-! ### Separation Witnesses for Monoimplicit Tableaus -/

section ExplicitMonoimplicit
variable {s : ℕ}

/-- Every explicit Runge–Kutta Butcher tableau is monoimplicit (`T.matrix = T.matrix + 0`). -/
theorem IsExplicit.isMonoimplicit {T : _root_.ButcherTableau s} (hT : T.IsExplicit) :
    IsMonoimplicit T := by
  refine isMonoimplicit_of_strictLower_add_smul_vecMulVec (α := 0) (u := 0) (v := 0)
    (isExplicit_iff.mp hT) ?_
  simp

end ExplicitMonoimplicit

section SeparationWitnesses

/-- The 1-stage implicit midpoint Butcher tableau (`A = (1/2)`) is monoimplicit. -/
theorem implicitMidpointTableau_isMonoimplicit : IsMonoimplicit implicitMidpointTableau := by
  refine isMonoimplicit_of_strictLower_add_vecMulVec
    (L := 0) (u := fun _ ↦ 1 / 2) (v := fun _ ↦ 1) (fun _ _ _ ↦ rfl) ?_
  ext i j
  simp [_root_.Matrix.vecMulVec_apply]

/-- The 2-stage diagonally implicit Butcher tableau with identity coefficient matrix `A = I_2`,
equal weights `b = (1/2, 1/2)`, and nodes `c = (1, 1)`. -/
@[expose] noncomputable def diagIdentityTwoTableau : _root_.ButcherTableau 2 :=
  ⟨1, fun _ ↦ 1 / 2, fun _ ↦ 1⟩

/-- Definitional unfolding of `PaperLib.ButcherTableau.diagIdentityTwoTableau`. -/
lemma diagIdentityTwoTableau_def :
    diagIdentityTwoTableau = ⟨1, fun _ ↦ 1 / 2, fun _ ↦ 1⟩ := rfl

/-- The coefficient matrix of `diagIdentityTwoTableau` is the `2 × 2` identity matrix `1`. -/
@[simp, grind =] lemma diagIdentityTwoTableau_matrix :
    diagIdentityTwoTableau.matrix = 1 := rfl

/-- Weight entry formula `b_i = 1 / 2` for `diagIdentityTwoTableau`. -/
@[simp, grind =] lemma diagIdentityTwoTableau_weights_apply (i : Fin 2) :
    diagIdentityTwoTableau.weights i = 1 / 2 := rfl

/-- Node entry formula `c_i = 1` for `diagIdentityTwoTableau`. -/
@[simp, grind =] lemma diagIdentityTwoTableau_nodes_apply (i : Fin 2) :
    diagIdentityTwoTableau.nodes i = 1 := rfl

/-- `diagIdentityTwoTableau` is diagonally implicit (`A_{ij} = 0` for `i < j`). -/
theorem diagIdentityTwoTableau_isDiagonallyImplicit :
    diagIdentityTwoTableau.IsDiagonallyImplicit := by
  rw [isDiagonallyImplicit_iff]
  intro i j hij
  simp [_root_.Matrix.one_apply_ne hij.ne]

/-- The 2-stage Butcher tableau with identity coefficient matrix `A = I_2` is NOT monoimplicit:
any decomposition `I_2 = L + R` with `R.rank ≤ 1` admits a nonzero kernel vector `x` of `R`,
making `1` a complex spectral value of `L`. -/
theorem not_diagIdentityTwoTableau_isMonoimplicit : ¬ IsMonoimplicit diagIdentityTwoTableau := by
  intro hmono
  obtain ⟨L, R, hLR, hR_rank, hL_rho⟩ := isMonoimplicit_iff.mp hmono
  rw [diagIdentityTwoTableau_matrix] at hLR
  have hker_exists : ∃ x : Fin 2 → ℝ, R *ᵥ x = 0 ∧ x ≠ 0 := by
    by_contra hno
    push Not at hno
    have hker_bot : LinearMap.ker R.mulVecLin = ⊥ := by
      rw [Submodule.eq_bot_iff]
      intro x hx
      exact hno x hx
    have hnull := LinearMap.finrank_range_add_finrank_ker R.mulVecLin
    have hker_zero : Module.finrank ℝ (LinearMap.ker R.mulVecLin) = 0 := by
      simp [hker_bot]
    have hdom_two : Module.finrank ℝ (Fin 2 → ℝ) = 2 := by simp
    have hrank_eq : R.rank = Module.finrank ℝ (LinearMap.range R.mulVecLin) := by
      rw [_root_.Matrix.range_mulVecLin, _root_.Matrix.finrank_span_range_col]
    omega
  obtain ⟨x, hxR, hx_ne⟩ := hker_exists
  have hLx : L *ᵥ x = x := by
    have h1x : (1 : _root_.Matrix (Fin 2) (Fin 2) ℝ) *ᵥ x = (L + R) *ᵥ x :=
      congrArg (· *ᵥ x) hLR
    simpa [_root_.Matrix.add_mulVec, hxR] using h1x.symm
  let Lℂ : _root_.Matrix (Fin 2) (Fin 2) ℂ := L.map Complex.ofReal
  let xℂ : Fin 2 → ℂ := fun i ↦ (x i : ℂ)
  have hxℂ_ne : xℂ ≠ 0 := fun h0 ↦ hx_ne <| funext fun i ↦
    Complex.ofReal_eq_zero.mp (congrFun h0 i)
  have hLℂx : Lℂ *ᵥ xℂ = xℂ := by
    ext i
    have hi := congrFun hLx i
    simp only [Lℂ, xℂ, _root_.Matrix.mulVec, dotProduct, _root_.Matrix.map_apply] at hi ⊢
    exact_mod_cast hi
  have hsub0 : (1 - Lℂ) *ᵥ xℂ = 0 := by
    rw [_root_.Matrix.sub_mulVec, _root_.Matrix.one_mulVec, hLℂx, sub_self]
  have hmem_spec : (1 : ℂ) ∈ spectrum ℂ Lℂ := by
    rw [spectrum.mem_iff, map_one]
    rintro ⟨u, hu⟩
    apply hxℂ_ne
    calc
      xℂ = (1 : _root_.Matrix (Fin 2) (Fin 2) ℂ) *ᵥ xℂ := (_root_.Matrix.one_mulVec xℂ).symm
      _ = (↑u⁻¹ * (↑u : _root_.Matrix (Fin 2) (Fin 2) ℂ)) *ᵥ xℂ := by rw [Units.inv_mul]
      _ = (↑u⁻¹ : _root_.Matrix (Fin 2) (Fin 2) ℂ) *ᵥ ((1 - Lℂ) *ᵥ xℂ) := by
            rw [_root_.Matrix.mulVec_mulVec, hu]
      _ = 0 := by rw [hsub0, _root_.Matrix.mulVec_zero]
  have hle_rho : (1 : ℝ≥0∞) ≤ spectralRadius ℂ Lℂ := by
    rw [spectralRadius_eq_of_unital]
    have hnorm1 : (‖(1 : ℂ)‖₊ : ℝ≥0∞) = 1 := by simp
    rw [← hnorm1]
    exact le_iSup₂_of_le (1 : ℂ) hmem_spec le_rfl
  rw [hL_rho] at hle_rho
  exact not_le_of_gt zero_lt_one hle_rho

end SeparationWitnesses

end ButcherTableau

end PaperLib
