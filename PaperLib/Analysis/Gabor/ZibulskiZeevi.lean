module

public import PaperLib.Analysis.Gabor.ZakTransform
public import Mathlib.LinearAlgebra.Matrix.Rank

import Mathlib.Analysis.Fourier.AddCircle

/-!
# Gabor Analysis: The Zibulski–Zeevi Matrix Characterization

Zibulski–Zeevi matrix representation of rational-density Gabor systems on $L^2(\mathbb{R})$,
joint continuity on $W(L^\infty, \ell^1) \cap C(\mathbb{R})$, shift invariance of matrix rank,
Zak-domain fiberization of the Gabor analysis operator at rational time step $p / q$ and unit
frequency step, the Zibulski–Zeevi full-rank frame characterization (both at unit frequency step
and for arbitrary positive rational lattice density $\alpha \beta = p / q$), rational density
necessity $\alpha \beta \le 1$, and concrete Laplace-kernel witnesses.

## Main declarations

- Zibulski–Zeevi matrix (`Gabor`): `zibulskiZeeviMatrix`, `zibulskiZeeviMatrix_def`,
  `zibulskiZeeviMatrix_apply`, `MemWienerShiftSpace.continuous_zibulskiZeeviMatrix`.
- Shift invariance of rank (`Gabor`): `rank_zibulskiZeeviMatrix_add_int_left`,
  `rank_zibulskiZeeviMatrix_add_inv_right`, `rank_zibulskiZeeviMatrix_add_int_div_right`,
  `forall_rank_zibulskiZeeviMatrix_eq_iff_Ico`, `forall_rank_zibulskiZeeviMatrix_eq_Icc_iff_Ico`.
- Fiberization & frame characterization (`Gabor`):
  `hasSum_norm_inner_gaborSystemLp_rat_one_zibulskiZeevi`,
  `isGaborFrame_rat_one_iff_zibulskiZeeviMatrix_rank`,
  `isGaborFrame_of_mul_eq_rat_iff_zibulskiZeeviMatrix_rank`,
  `not_isGaborFrame_rat_one_of_rank_lt`, `not_isGaborFrame_rat_one_of_lt`,
  `not_isGaborFrame_of_mul_eq_rat_of_lt`.
- Concrete Laplace-kernel witnesses (`Gabor`):
  `not_isGaborFrame_exp_neg_abs_two_one`, `not_isGaborFrame_exp_neg_abs_one_one`,
  `isGaborFrame_exp_neg_abs_half_one`.
-/

public section
noncomputable section

open MeasureTheory Set Filter Topology
open scoped ENNReal InnerProductSpace ComplexConjugate

namespace Gabor

/-! ### Zibulski–Zeevi matrix definition, continuity, and rank shift invariance -/

/-- The `q × p` Zibulski–Zeevi matrix of a window `g : ℝ → ℂ` at `(t, x) ∈ ℝ × ℝ`:
`(Z_g(t, x))_{s, r} = (Z g)(t - (p / q) s, x + r / p)`. -/
def zibulskiZeeviMatrix (g : ℝ → ℂ) (p q : ℕ) (t x : ℝ) : Matrix (Fin q) (Fin p) ℂ :=
  Matrix.of fun (s : Fin q) (r : Fin p) ↦
    zakTransform g (t - ((p : ℝ) / q) * s) (x + (r : ℝ) / p)

theorem zibulskiZeeviMatrix_def (g : ℝ → ℂ) (p q : ℕ) (t x : ℝ) :
    zibulskiZeeviMatrix g p q t x = Matrix.of fun (s : Fin q) (r : Fin p) ↦
      zakTransform g (t - ((p : ℝ) / q) * s) (x + (r : ℝ) / p) := by rfl

@[simp, grind =] theorem zibulskiZeeviMatrix_apply (g : ℝ → ℂ) (p q : ℕ) (t x : ℝ)
    (s : Fin q) (r : Fin p) :
    zibulskiZeeviMatrix g p q t x s r =
      zakTransform g (t - ((p : ℝ) / q) * s) (x + (r : ℝ) / p) := by rfl

/-- Joint continuity of the Zibulski–Zeevi matrix `(t, x) ↦ zibulskiZeeviMatrix g p q t x` for
continuous windows in `W(L∞, ℓ¹)`. -/
theorem MemWienerShiftSpace.continuous_zibulskiZeeviMatrix {g : ℝ → ℂ} (hcont : Continuous g)
    (hg : MemWienerShiftSpace g) (p q : ℕ) :
    Continuous (fun u : ℝ × ℝ ↦ zibulskiZeeviMatrix g p q u.1 u.2) :=
  continuous_pi fun s ↦ continuous_pi fun r ↦ (hg.continuous_zakTransform hcont).comp
    (by fun_prop : Continuous fun u : ℝ × ℝ ↦ (u.1 - ((p : ℝ) / q) * (s : ℝ), u.2 + (r : ℝ) / p))

/-- Shifting `t` by an integer `k : ℤ` preserves the rank of `zibulskiZeeviMatrix`. -/
theorem rank_zibulskiZeeviMatrix_add_int_left (g : ℝ → ℂ) (p q : ℕ) (t x : ℝ) (k : ℤ) :
    (zibulskiZeeviMatrix g p q (t + k) x).rank = (zibulskiZeeviMatrix g p q t x).rank := by
  let d : Fin p → ℂ := fun r ↦ Complex.exp (2 * Real.pi * Complex.I * k * (x + (r : ℝ) / p))
  have hmul : zibulskiZeeviMatrix g p q (t + k) x =
      zibulskiZeeviMatrix g p q t x * Matrix.diagonal d := by
    ext s r; simp only [zibulskiZeeviMatrix_apply, Matrix.mul_diagonal, d]
    rw [show t + (k : ℝ) - ((p : ℝ) / q) * (s : ℝ) = (t - ((p : ℝ) / q) * (s : ℝ)) + (k : ℝ) by
      ring, zakTransform_add_int_left, mul_comm]; push_cast; rfl
  rw [hmul, Matrix.rank_mul_eq_left_of_det_ne_zero _ _ (by
    rw [Matrix.det_diagonal]; exact Finset.prod_ne_zero_iff.mpr fun _ _ ↦ Complex.exp_ne_zero _)]

/-- Shifting `x` by `1 / p` cyclically permutes the columns of `zibulskiZeeviMatrix` and
preserves its rank. -/
theorem rank_zibulskiZeeviMatrix_add_inv_right (g : ℝ → ℂ) (p q : ℕ) (t x : ℝ) :
    (zibulskiZeeviMatrix g p q t (x + 1 / (p : ℝ))).rank =
      (zibulskiZeeviMatrix g p q t x).rank := by
  by_cases hp : p = 0
  · subst hp; simp
  · have hp_pos : 0 < p := Nat.pos_of_ne_zero hp
    have hpR : (p : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hp
    let σ : Fin p ≃ Fin p :=
      { toFun := fun r ↦ ⟨(r.val + 1) % p, Nat.mod_lt _ hp_pos⟩
        invFun := fun r ↦ ⟨(r.val + (p - 1)) % p, Nat.mod_lt _ hp_pos⟩
        left_inv := fun ⟨r, hr⟩ ↦ Fin.ext (by
          dsimp only; rw [Nat.mod_add_mod, show r + 1 + (p - 1) = r + p by omega,
            Nat.add_mod_right, Nat.mod_eq_of_lt hr])
        right_inv := fun ⟨r, hr⟩ ↦ Fin.ext (by
          dsimp only; rw [Nat.mod_add_mod, show r + (p - 1) + 1 = r + p by omega,
            Nat.add_mod_right, Nat.mod_eq_of_lt hr]) }
    have hsub : zibulskiZeeviMatrix g p q t (x + 1 / (p : ℝ)) =
        (zibulskiZeeviMatrix g p q t x).submatrix (Equiv.refl (Fin q)) σ := by
      ext s r
      simp only [zibulskiZeeviMatrix_apply, Matrix.submatrix_apply, Equiv.refl_apply, σ,
        Equiv.coe_fn_mk]
      by_cases hlt : r.val + 1 < p
      · rw [Nat.mod_eq_of_lt hlt]; congr 1; push_cast; field_simp [hpR]; ring
      · have heq : r.val + 1 = p := by omega
        rw [heq, Nat.mod_self, Nat.cast_zero, zero_div, add_zero,
          show x + 1 / (p : ℝ) + (r.val : ℝ) / (p : ℝ) = x + ((1 : ℤ) : ℝ) by
            have hr : (r.val : ℝ) + 1 = (p : ℝ) := by exact_mod_cast heq
            push_cast; field_simp [hpR]; linarith, zakTransform_add_int_right]
    rw [hsub, Matrix.rank_submatrix]

/-- Shifting `x` by any integer multiple `n / p` (`n : ℤ`) preserves the rank of
`zibulskiZeeviMatrix`. -/
theorem rank_zibulskiZeeviMatrix_add_int_div_right (g : ℝ → ℂ) (p q : ℕ) (t x : ℝ) (n : ℤ) :
    (zibulskiZeeviMatrix g p q t (x + (n : ℝ) / (p : ℝ))).rank =
      (zibulskiZeeviMatrix g p q t x).rank := by
  induction n generalizing x with
  | zero => simp
  | succ m ih =>
    rw [show x + (((m : ℤ) + 1 : ℤ) : ℝ) / (p : ℝ) =
        (x + 1 / (p : ℝ)) + ((m : ℤ) : ℝ) / (p : ℝ) by push_cast; ring,
      ih, rank_zibulskiZeeviMatrix_add_inv_right]
  | pred m ih =>
    rw [show x + ((-(m : ℤ) - 1 : ℤ) : ℝ) / (p : ℝ) =
        (x - 1 / (p : ℝ)) + ((-(m : ℤ) : ℤ) : ℝ) / (p : ℝ) by push_cast; ring, ih]
    have h := rank_zibulskiZeeviMatrix_add_inv_right g p q t (x - 1 / (p : ℝ))
    rw [sub_add_cancel] at h; exact h.symm

/-- Full rank of `zibulskiZeeviMatrix g p q` on all of `ℝ × ℝ` is equivalent to full rank on the
fundamental strip `[0, 1) × [0, 1 / p)`. -/
theorem forall_rank_zibulskiZeeviMatrix_eq_iff_Ico (g : ℝ → ℂ) {p : ℕ} (hp : 0 < p) (q : ℕ) :
    (∀ t x : ℝ, (zibulskiZeeviMatrix g p q t x).rank = p) ↔
      ∀ t ∈ Set.Ico (0 : ℝ) 1, ∀ x ∈ Set.Ico (0 : ℝ) (1 / (p : ℝ)),
        (zibulskiZeeviMatrix g p q t x).rank = p := by
  refine ⟨fun h t _ x _ ↦ h t x, fun h t x ↦ ?_⟩
  have hp_pos : (0 : ℝ) < (p : ℝ) := Nat.cast_pos.mpr hp
  let k : ℤ := ⌊t⌋; let n : ℤ := ⌊(p : ℝ) * x⌋
  rw [show t = (t - (k : ℝ)) + (k : ℝ) by ring, rank_zibulskiZeeviMatrix_add_int_left,
    show x = (x - (n : ℝ) / (p : ℝ)) + (n : ℝ) / (p : ℝ) by ring,
    rank_zibulskiZeeviMatrix_add_int_div_right]
  exact h (t - k) ⟨sub_nonneg.mpr (Int.floor_le t), sub_lt_iff_lt_add'.mpr (Int.lt_floor_add_one t)⟩
    (x - (n : ℝ) / p) ⟨by rw [sub_nonneg, div_le_iff₀ hp_pos, mul_comm]; exact Int.floor_le _,
      by rw [sub_lt_iff_lt_add, ← add_div, lt_div_iff₀ hp_pos, mul_comm, add_comm]
         exact Int.lt_floor_add_one _⟩

/-- Full rank of `zibulskiZeeviMatrix g p q` on the compact rectangle `[0, 1] × [0, 1 / p]` is
equivalent to full rank on `[0, 1) × [0, 1 / p)`. -/
theorem forall_rank_zibulskiZeeviMatrix_eq_Icc_iff_Ico (g : ℝ → ℂ) {p : ℕ} (hp : 0 < p) (q : ℕ) :
    (∀ t ∈ Set.Icc (0 : ℝ) 1, ∀ x ∈ Set.Icc (0 : ℝ) (1 / (p : ℝ)),
        (zibulskiZeeviMatrix g p q t x).rank = p) ↔
      ∀ t ∈ Set.Ico (0 : ℝ) 1, ∀ x ∈ Set.Ico (0 : ℝ) (1 / (p : ℝ)),
        (zibulskiZeeviMatrix g p q t x).rank = p :=
  ⟨fun h t ht x hx ↦ h t (Ico_subset_Icc_self ht) x (Ico_subset_Icc_self hx),
   fun h t _ x _ ↦ (forall_rank_zibulskiZeeviMatrix_eq_iff_Ico g hp q).mpr h t x⟩

/-! ### Helper lemmas for Wiener shifts, strip measures, and 2D strip Parseval -/

private lemma MemWienerShiftSpace.translate {g : ℝ → ℂ} (hg : MemWienerShiftSpace g) (a : ℝ) :
    MemWienerShiftSpace (translateFun a g) := by
  obtain ⟨hmeas, w, hw0, hwsum, hbound⟩ := memWienerShiftSpace_iff.mp hg
  let k₀ : ℤ := ⌊a⌋; let frac : ℝ := a - (k₀ : ℝ)
  have hfrac0 : 0 ≤ frac := sub_nonneg.mpr (Int.floor_le a)
  have hfrac1 : frac < 1 := sub_lt_iff_lt_add'.mpr (Int.lt_floor_add_one a)
  refine memWienerShiftSpace_iff.mpr ⟨by
      rw [show translateFun a g = g ∘ (fun x : ℝ ↦ x - a) from
        funext fun _ ↦ translateFun_apply a g _]
      exact hmeas.comp_quasiMeasurePreserving
        (measurePreserving_sub_right volume a).quasiMeasurePreserving,
    fun k ↦ w (k - k₀) + w (k - k₀ - 1), fun _ ↦ add_nonneg (hw0 _) (hw0 _),
    ((Equiv.subRight k₀).summable_iff.mpr hwsum).add
      ((Equiv.subRight (k₀ + 1)).summable_iff.mpr hwsum |>.congr fun _ ↦ by simp [sub_sub]),
    fun k x hx ↦ ?_⟩
  rw [translateFun_apply]
  by_cases hle : frac ≤ x
  · rw [show x + (k : ℝ) - a = (x - frac) + ((k - k₀ : ℤ) : ℝ) by dsimp [frac]; push_cast; ring]
    exact (hbound (k - k₀) (x - frac) ⟨sub_nonneg.mpr hle, by linarith [hx.2]⟩).trans
      (le_add_of_nonneg_right (hw0 _))
  · rw [show x + (k : ℝ) - a = (x - frac + 1) + ((k - k₀ - 1 : ℤ) : ℝ) by
      dsimp [frac]; push_cast; ring]
    exact (hbound (k - k₀ - 1) (x - frac + 1) ⟨by linarith [hx.1], by linarith⟩).trans
      (le_add_of_nonneg_left (hw0 _))

private def stripMeasure (p : ℕ) : Measure (ℝ × ℝ) :=
  (volume.restrict (Set.Ico (0 : ℝ) 1)).prod (volume.restrict (Set.Ico (0 : ℝ) (1 / (p : ℝ))))

private lemma stripMeasure_eq_restrict (p : ℕ) :
    stripMeasure p =
      (volume : Measure (ℝ × ℝ)).restrict (Set.Ico (0 : ℝ) 1 ×ˢ Set.Ico (0 : ℝ) (1 / (p : ℝ))) := by
  rw [stripMeasure, Measure.prod_restrict]; rfl

private lemma isFiniteMeasure_Ico_one : IsFiniteMeasure (volume.restrict (Set.Ico (0 : ℝ) 1)) :=
  ⟨by rw [Measure.restrict_apply_univ, Real.volume_Ico]; exact ENNReal.ofReal_lt_top⟩

private lemma isFiniteMeasure_Ico_inv (p : ℕ) :
    IsFiniteMeasure (volume.restrict (Set.Ico (0 : ℝ) (1 / (p : ℝ)))) :=
  ⟨by rw [Measure.restrict_apply_univ, Real.volume_Ico]; exact ENNReal.ofReal_lt_top⟩

private lemma isFiniteMeasure_stripMeasure (p : ℕ) : IsFiniteMeasure (stripMeasure p) := by
  have := isFiniteMeasure_Ico_one; have := isFiniteMeasure_Ico_inv p; rw [stripMeasure]
  infer_instance

private lemma isFiniteMeasure_unitSquareMeasure' : IsFiniteMeasure unitSquareMeasure := by
  have := isFiniteMeasure_Ico_one; rw [unitSquareMeasure_def]; infer_instance

private lemma norm_exp_two_pi_I_mul_real (a b : ℝ) :
    ‖Complex.exp (2 * (Real.pi : ℂ) * Complex.I * (a : ℂ) * (b : ℂ))‖ = 1 := by
  rw [show 2 * (Real.pi : ℂ) * Complex.I * (a : ℂ) * (b : ℂ) =
    ((2 * Real.pi * a * b : ℝ) : ℂ) * Complex.I by push_cast; ring,
    Complex.norm_exp_ofReal_mul_I]

private lemma norm_exp_neg_phase (m n : ℤ) (p : ℕ) (t x : ℝ) :
    ‖Complex.exp (-(2 * (Real.pi : ℂ) * Complex.I *
      ((m : ℂ) * (t : ℂ) - (p : ℂ) * (n : ℂ) * (x : ℂ))))‖ = 1 := by
  rw [show -(2 * (Real.pi : ℂ) * Complex.I *
      ((m : ℂ) * (t : ℂ) - (p : ℂ) * (n : ℂ) * (x : ℂ))) =
      ((-(2 * Real.pi * ((m : ℝ) * t - (p : ℝ) * (n : ℝ) * x)) : ℝ) : ℂ) * Complex.I by
        push_cast; ring, Complex.norm_exp_ofReal_mul_I]

private lemma iUnion_Ico_div_fin {p : ℕ} (hp : 0 < p) :
    (⋃ r : Fin p, Set.Ico ((r : ℝ) / (p : ℝ)) (((r : ℕ) + 1 : ℝ) / (p : ℝ))) =
      Set.Ico (0 : ℝ) 1 := by
  have hp_pos : (0 : ℝ) < (p : ℝ) := Nat.cast_pos.mpr hp
  ext y; simp only [mem_iUnion, mem_Ico]; constructor
  · rintro ⟨r, h1, h2⟩
    exact ⟨(div_nonneg (Nat.cast_nonneg _) hp_pos.le).trans h1,
      h2.trans_le ((div_le_one hp_pos).mpr (by exact_mod_cast r.isLt))⟩
  · rintro ⟨hy0, hy1⟩
    let k : ℕ := ⌊(p : ℝ) * y⌋₊
    have hk_lt : k < p := (Nat.floor_lt (mul_nonneg hp_pos.le hy0)).mpr (by nlinarith)
    refine ⟨⟨k, hk_lt⟩, ?_, ?_⟩
    · rw [div_le_iff₀ hp_pos, mul_comm]; exact Nat.floor_le (mul_nonneg hp_pos.le hy0)
    · rw [lt_div_iff₀ hp_pos, mul_comm]; exact Nat.lt_floor_add_one ((p : ℝ) * y)

private lemma pairwiseDisjoint_Ico_div_fin {p : ℕ} (hp : 0 < p) :
    Pairwise (Function.onFun Disjoint fun r : Fin p ↦
      Set.Ico ((r : ℝ) / (p : ℝ)) (((r : ℕ) + 1 : ℝ) / (p : ℝ))) := by
  have hp_pos : (0 : ℝ) < (p : ℝ) := Nat.cast_pos.mpr hp
  intro r₁ r₂ hne; rw [Function.onFun, Set.disjoint_left]; intro y ⟨h1, h2⟩ ⟨h3, h4⟩
  have ha' : r₁.val < r₂.val + 1 := by
    exact_mod_cast (div_lt_div_iff_of_pos_right hp_pos).mp (h1.trans_lt h4)
  have hb' : r₂.val < r₁.val + 1 := by
    exact_mod_cast (div_lt_div_iff_of_pos_right hp_pos).mp (h3.trans_lt h2)
  exact hne (Fin.ext (by omega))

private lemma measurePreserving_add_div_strip {p : ℕ} (hp : 0 < p) (r : Fin p) :
    MeasurePreserving (fun u : ℝ × ℝ ↦ (u.1, u.2 + (r : ℝ) / (p : ℝ))) (stripMeasure p)
      ((volume.restrict (Set.Ico (0 : ℝ) 1)).prod
        (volume.restrict (Set.Ico ((r : ℝ) / (p : ℝ)) (((r : ℕ) + 1 : ℝ) / (p : ℝ))))) := by
  have hpR : (p : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hp.ne'
  have hpre : (fun x : ℝ ↦ x + (r : ℝ) / (p : ℝ)) ⁻¹'
      Set.Ico ((r : ℝ) / (p : ℝ)) (((r : ℕ) + 1 : ℝ) / (p : ℝ)) =
      Set.Ico (0 : ℝ) (1 / (p : ℝ)) := by
    ext x; simp only [mem_preimage, mem_Ico]
    rw [show (((r : ℕ) + 1 : ℝ) / (p : ℝ)) = 1 / (p : ℝ) + (r : ℝ) / (p : ℝ) by
      field_simp [hpR]; ring]
    exact ⟨fun ⟨_, _⟩ ↦ ⟨by linarith, by linarith⟩, fun ⟨_, _⟩ ↦ ⟨by linarith, by linarith⟩⟩
  exact (MeasurePreserving.id (volume.restrict (Set.Ico (0 : ℝ) 1))).prod
    (hpre ▸ (measurePreserving_add_right volume ((r : ℝ) / (p : ℝ))).restrict_preimage_emb
      (measurableEmbedding_addRight _) _)

private lemma strip_prod_le_unitSquare {p : ℕ} (hp : 0 < p) (r : Fin p) :
    ((volume.restrict (Set.Ico (0 : ℝ) 1)).prod
      (volume.restrict (Set.Ico ((r : ℝ) / (p : ℝ)) (((r : ℕ) + 1 : ℝ) / (p : ℝ))))) ≤
      unitSquareMeasure := by
  have hp_pos : (0 : ℝ) < (p : ℝ) := Nat.cast_pos.mpr hp
  have hsub : Set.Ico ((r : ℝ) / (p : ℝ)) (((r : ℕ) + 1 : ℝ) / (p : ℝ)) ⊆ Set.Ico (0 : ℝ) 1 :=
    fun _ ⟨h1, h2⟩ ↦ ⟨(div_nonneg (Nat.cast_nonneg _) hp_pos.le).trans h1,
      h2.trans_le ((div_le_one hp_pos).mpr (by exact_mod_cast r.isLt))⟩
  rw [unitSquareMeasure_def]
  exact Measure.prod_mono le_rfl (Measure.restrict_mono hsub le_rfl)

private lemma quasiMeasurePreserving_add_div_unitSquare {p : ℕ} (hp : 0 < p) (r : Fin p) :
    QuasiMeasurePreserving (fun u : ℝ × ℝ ↦ (u.1, u.2 + (r : ℝ) / (p : ℝ)))
      (stripMeasure p) unitSquareMeasure :=
  ⟨(measurePreserving_add_div_strip hp r).aemeasurable,
   (measurePreserving_add_div_strip hp r).map_eq ▸
     Measure.absolutelyContinuous_of_le (strip_prod_le_unitSquare hp r)⟩

private lemma integral_finset_sum_measure_aux {α E : Type*} [MeasurableSpace α]
    [NormedAddCommGroup E] [NormedSpace ℝ E] {ι : Type*} (s : Finset ι) (μ : ι → Measure α)
    {f : α → E} (hf : ∀ i ∈ s, Integrable f (μ i)) :
    Integrable f (∑ i ∈ s, μ i) ∧ ∫ x, f x ∂(∑ i ∈ s, μ i) = ∑ i ∈ s, ∫ x, f x ∂(μ i) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp [integrable_zero_measure]
  | insert a t ha ih =>
    obtain ⟨ht_int, ht_eq⟩ := ih fun i hi ↦ hf i (Finset.mem_insert_of_mem hi)
    have ha_int : Integrable f (μ a) := hf a (Finset.mem_insert_self a t)
    exact ⟨by rw [Finset.sum_insert ha]; exact ha_int.add_measure ht_int,
      by rw [Finset.sum_insert ha, Finset.sum_insert ha, integral_add_measure ha_int ht_int, ht_eq]⟩

private lemma integral_unitSquare_eq_sum_strip {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {p : ℕ} (hp : 0 < p) {G : ℝ × ℝ → E} (hG : Integrable G unitSquareMeasure) :
    ∫ u, G u ∂unitSquareMeasure =
      ∫ u, (∑ r : Fin p, G (u.1, u.2 + (r : ℝ) / (p : ℝ))) ∂(stripMeasure p) := by
  let ν : Fin p → Measure (ℝ × ℝ) := fun r ↦ (volume.restrict (Set.Ico (0 : ℝ) 1)).prod
    (volume.restrict (Set.Ico ((r : ℝ) / (p : ℝ)) (((r : ℕ) + 1 : ℝ) / (p : ℝ))))
  have hsum_meas : unitSquareMeasure = ∑ r : Fin p, ν r := by
    have hμ : volume.restrict (Set.Ico (0 : ℝ) 1) = Measure.sum fun r : Fin p ↦
        volume.restrict (Set.Ico ((r : ℝ) / (p : ℝ)) (((r : ℕ) + 1 : ℝ) / (p : ℝ))) := by
      rw [← iUnion_Ico_div_fin hp,
        Measure.restrict_iUnion (pairwiseDisjoint_Ico_div_fin hp) (fun _ ↦ measurableSet_Ico)]
    rw [unitSquareMeasure_def]; nth_rw 2 [hμ]; rw [Measure.prod_sum_right, Measure.sum_fintype]
  have hG_r : ∀ r : Fin p, Integrable G (ν r) := fun r ↦
    hG.mono_measure (strip_prod_le_unitSquare hp r)
  have hemb : ∀ r : Fin p,
      MeasurableEmbedding (fun u : ℝ × ℝ ↦ (u.1, u.2 + (r : ℝ) / (p : ℝ))) := fun r ↦
    ((MeasurableEquiv.refl ℝ).prodCongr
      (MeasurableEquiv.addRight ((r : ℝ) / (p : ℝ)))).measurableEmbedding
  have hG_strip : ∀ r : Fin p,
      Integrable (fun u : ℝ × ℝ ↦ G (u.1, u.2 + (r : ℝ) / (p : ℝ))) (stripMeasure p) := fun r ↦
    ((measurePreserving_add_div_strip hp r).integrable_comp_emb (hemb r)).mpr (hG_r r)
  rw [integral_finsetSum Finset.univ fun r _ ↦ hG_strip r, hsum_meas,
      (integral_finset_sum_measure_aux Finset.univ ν fun r _ ↦ hG_r r).2]
  exact Finset.sum_congr rfl fun r _ ↦
    ((measurePreserving_add_div_strip hp r).integral_comp (hemb r) G).symm

private def stripPhase (p : ℕ) (n m : ℤ) (u : ℝ × ℝ) : ℂ :=
  Complex.exp (-(2 * Real.pi * Complex.I *
    ((m : ℂ) * (u.1 : ℂ) - (p : ℂ) * (n : ℂ) * (u.2 : ℂ))))

private lemma norm_stripPhase (p : ℕ) (n m : ℤ) (u : ℝ × ℝ) : ‖stripPhase p n m u‖ = 1 :=
  norm_exp_neg_phase m n p u.1 u.2

private lemma parseval_strip {p : ℕ} (hp : 0 < p) {w : ℝ × ℝ → ℂ}
    (hw : MemLp w 2 (stripMeasure p)) :
    HasSum (fun nm : ℤ × ℤ ↦ ‖∫ u : ℝ × ℝ, stripPhase p nm.1 nm.2 u * w u ∂(stripMeasure p)‖ ^ 2)
      ((1 / (p : ℝ)) * ∫ u : ℝ × ℝ, ‖w u‖ ^ 2 ∂(stripMeasure p)) := by
  have := isFiniteMeasure_Ico_one; have := isFiniteMeasure_Ico_inv p
  have := isFiniteMeasure_stripMeasure p
  have hp_pos : (0 : ℝ) < (p : ℝ) := Nat.cast_pos.mpr hp
  have hp_inv_pos : (0 : ℝ) < 1 / (p : ℝ) := one_div_pos.mpr hp_pos
  let μ₁ : Measure ℝ := volume.restrict (Set.Ico (0 : ℝ) 1)
  let μ₂ : Measure ℝ := volume.restrict (Set.Ico (0 : ℝ) (1 / (p : ℝ)))
  have hw_int : Integrable w (μ₁.prod μ₂) := hw.integrable one_le_two
  have hsq : Integrable (fun u : ℝ × ℝ ↦ ‖w u‖ ^ 2) (μ₁.prod μ₂) := hw.norm.integrable_sq
  have hslice_memLp : ∀ᵐ t ∂μ₁, MemLp (fun x : ℝ ↦ w (t, x)) 2 μ₂ := by
    obtain ⟨W, hW_meas, hW_eq⟩ := hw.aestronglyMeasurable
    filter_upwards [hsq.prod_right_ae, Measure.ae_ae_of_ae_prod hW_eq] with t ht_int ht_eq
    exact (memLp_two_iff_integrable_sq_norm ((hW_meas.comp_measurable
      (measurable_const.prodMk measurable_id)).aestronglyMeasurable.congr
      (ht_eq.mono fun _ hx ↦ hx.symm))).mpr ht_int
  let c : ℤ → ℝ → ℂ := fun n t ↦ ∫ x : ℝ,
    Complex.exp (2 * Real.pi * Complex.I * (p : ℂ) * (n : ℂ) * (x : ℂ)) * w (t, x) ∂μ₂
  have hc_fourier : ∀ (n : ℤ) (t : ℝ),
      AddCircle.fourierCoeffOn hp_inv_pos (fun x : ℝ ↦ w (t, x)) (-n) = (p : ℂ) * c n t :=
          fun n t ↦ by
    rw [AddCircle.fourierCoeffOn_eq_integral, sub_zero, one_div_one_div,
      intervalIntegral.integral_of_le hp_inv_pos.le, ← Measure.restrict_congr_set Ico_ae_eq_Ioc,
      Complex.real_smul]; congr 1
    exact integral_congr_ae (.of_forall fun x ↦ by
      simp only [neg_neg, AddCircle.fourier_coe_apply, smul_eq_mul, one_div, Complex.ofReal_inv,
        Complex.ofReal_natCast, div_inv_eq_mul]; congr 2; ring)
  have hc_slice_hasSum : ∀ᵐ t ∂μ₁, HasSum (fun n : ℤ ↦ ‖c n t‖ ^ 2)
      ((1 / (p : ℝ)) * ∫ x : ℝ, ‖w (t, x)‖ ^ 2 ∂μ₂) := by
    filter_upwards [hslice_memLp] with t ht
    have hP := AddCircle.hasSum_sq_fourierCoeffOn hp_inv_pos
      (by rw [← Measure.restrict_congr_set Ico_ae_eq_Ioc]; exact ht :
        MemLp (fun x : ℝ ↦ w (t, x)) 2 (volume.restrict (Set.Ioc (0 : ℝ) (1 / (p : ℝ)))))
    have hP' := ((Equiv.neg ℤ).hasSum_iff.mpr hP).mul_left ((1 / (p : ℝ)) ^ 2)
    simp only [Function.comp_apply, Equiv.neg_apply, hc_fourier, norm_mul, Complex.norm_natCast,
      mul_pow, sub_zero, inv_div, div_one, smul_eq_mul,
      intervalIntegral.integral_of_le hp_inv_pos.le,
      ← Measure.restrict_congr_set Ico_ae_eq_Ioc] at hP'
    have hP'' : HasSum (fun n : ℤ ↦ ‖c n t‖ ^ 2)
        ((1 / (p : ℝ)) ^ 2 * ((p : ℝ) * ∫ x : ℝ, ‖w (t, x)‖ ^ 2 ∂μ₂)) :=
      hP'.congr_fun fun _ ↦ by field_simp [hp_pos.ne']
    rwa [show (1 / (p : ℝ)) ^ 2 * ((p : ℝ) * ∫ x : ℝ, ‖w (t, x)‖ ^ 2 ∂μ₂) =
      (1 / (p : ℝ)) * ∫ x : ℝ, ‖w (t, x)‖ ^ 2 ∂μ₂ by field_simp [hp_pos.ne']] at hP''
  have hc_meas : ∀ n : ℤ, AEStronglyMeasurable (c n) μ₁ := fun n ↦
    (hw_int.norm.mono' ((by fun_prop : Continuous fun u : ℝ × ℝ ↦
      Complex.exp (2 * Real.pi * Complex.I * (p : ℂ) * (n : ℂ) * (u.2 : ℂ))).aestronglyMeasurable
        |>.mul hw.aestronglyMeasurable) (.of_forall fun u ↦ by
      rw [Pi.mul_apply, norm_mul,
        show 2 * (Real.pi : ℂ) * Complex.I * (p : ℂ) * (n : ℂ) * (u.2 : ℂ) =
          2 * (Real.pi : ℂ) * Complex.I * (((p : ℝ) * (n : ℝ) : ℝ) : ℂ) * (u.2 : ℂ) by
            push_cast; ring,
        norm_exp_two_pi_I_mul_real, one_mul])).integral_prod_left.aestronglyMeasurable
  have hc_memLp : ∀ n : ℤ, MemLp (c n) 2 μ₁ := fun n ↦
    (memLp_two_iff_integrable_sq_norm (hc_meas n)).mpr
      ((hsq.integral_prod_left.const_mul (1 / (p : ℝ))).mono' ((hc_meas n).norm.pow 2)
        (hc_slice_hasSum.mono fun _ ht ↦ by
          rw [Real.norm_of_nonneg (sq_nonneg _)]
          exact (ht.summable.le_tsum n fun _ _ ↦ sq_nonneg _).trans_eq ht.tsum_eq))
  have hcoeff : ∀ n m : ℤ, AddCircle.fourierCoeffOn (zero_lt_one : (0 : ℝ) < 1) (c n) m =
      ∫ u : ℝ × ℝ, stripPhase p n m u * w u ∂(stripMeasure p) := fun n m ↦ by
    rw [AddCircle.fourierCoeffOn_eq_integral, sub_zero, one_div_one, one_smul,
      intervalIntegral.integral_of_le zero_le_one, ← Measure.restrict_congr_set Ico_ae_eq_Ioc]
    have hprod_int : Integrable (fun u : ℝ × ℝ ↦ stripPhase p n m u * w u) (μ₁.prod μ₂) :=
      hw_int.norm.mono' ((by unfold stripPhase; fun_prop :
        Continuous (stripPhase p n m)).aestronglyMeasurable.mul hw.aestronglyMeasurable)
        (.of_forall fun _ ↦ by rw [norm_mul, norm_stripPhase, one_mul])
    rw [stripMeasure, integral_prod _ hprod_int]
    refine integral_congr_ae (.of_forall fun t ↦ ?_)
    simp only [AddCircle.fourier_coe_apply, smul_eq_mul, c, ← integral_const_mul, stripPhase]
    exact integral_congr_ae (.of_forall fun _ ↦ by
      dsimp only; rw [← mul_assoc, ← Complex.exp_add]; congr 2; push_cast; ring)
  have hrow : ∀ n : ℤ, HasSum (fun m : ℤ ↦
      ‖∫ u : ℝ × ℝ, stripPhase p n m u * w u ∂(stripMeasure p)‖ ^ 2)
      (∫ t : ℝ, ‖c n t‖ ^ 2 ∂μ₁) := fun n ↦ by
    have hP := AddCircle.hasSum_sq_fourierCoeffOn (zero_lt_one : (0 : ℝ) < 1)
      (by rw [← Measure.restrict_congr_set Ico_ae_eq_Ioc]; exact hc_memLp n :
        MemLp (c n) 2 (volume.restrict (Set.Ioc (0 : ℝ) 1)))
    simpa only [sub_zero, inv_one, one_smul, hcoeff, intervalIntegral.integral_of_le zero_le_one,
      ← Measure.restrict_congr_set Ico_ae_eq_Ioc] using hP
  have hlint_eq : ∑' n : ℤ, ∫⁻ t : ℝ, ‖‖c n t‖ ^ 2‖ₑ ∂μ₁ =
      ENNReal.ofReal ((1 / (p : ℝ)) * ∫ u : ℝ × ℝ, ‖w u‖ ^ 2 ∂(stripMeasure p)) := by
    rw [← lintegral_tsum (f := fun (n : ℤ) (t : ℝ) ↦ ‖‖c n t‖ ^ 2‖ₑ)
      fun n ↦ ((hc_meas n).norm.pow 2).eNorm]
    have hl : ∫⁻ t : ℝ, ∑' n : ℤ, ‖‖c n t‖ ^ 2‖ₑ ∂μ₁ =
        ∫⁻ t : ℝ, ENNReal.ofReal ((1 / (p : ℝ)) * ∫ x : ℝ, ‖w (t, x)‖ ^ 2 ∂μ₂) ∂μ₁ :=
      lintegral_congr_ae (hc_slice_hasSum.mono fun _ ht ↦ by
        dsimp only
        rw [← ht.tsum_eq, ENNReal.ofReal_tsum_of_nonneg (fun _ ↦ sq_nonneg _) ht.summable]
        exact tsum_congr fun _ ↦ by rw [← ofReal_norm, Real.norm_of_nonneg (sq_nonneg _)])
    rw [hl, ← ofReal_integral_eq_lintegral_ofReal (hsq.integral_prod_left.const_mul (1 / (p : ℝ)))
      (.of_forall fun _ ↦ mul_nonneg hp_inv_pos.le (integral_nonneg fun _ ↦ sq_nonneg _)),
      integral_const_mul, stripMeasure, integral_prod _ hsq]
  have hofReal : ∀ n : ℤ, ENNReal.ofReal (∫ t : ℝ, ‖c n t‖ ^ 2 ∂μ₁) =
      ∫⁻ t : ℝ, ‖‖c n t‖ ^ 2‖ₑ ∂μ₁ := fun n ↦ by
    rw [ofReal_integral_eq_lintegral_ofReal (hc_memLp n).norm.integrable_sq
      (.of_forall fun _ ↦ sq_nonneg _)]
    exact lintegral_congr fun _ ↦ by rw [← ofReal_norm, Real.norm_of_nonneg (sq_nonneg _)]
  have houter_sum : Summable (fun n : ℤ ↦ ∫ t : ℝ, ‖c n t‖ ^ 2 ∂μ₁) :=
    (ENNReal.summable_toReal (by
      simpa only [hofReal] using hlint_eq.trans_lt ENNReal.ofReal_lt_top |>.ne)).congr fun _ ↦
        ENNReal.toReal_ofReal (integral_nonneg fun _ ↦ sq_nonneg _)
  have houter_tsum : ∑' n : ℤ, ∫ t : ℝ, ‖c n t‖ ^ 2 ∂μ₁ =
      (1 / (p : ℝ)) * ∫ u : ℝ × ℝ, ‖w u‖ ^ 2 ∂(stripMeasure p) :=
    (ENNReal.ofReal_eq_ofReal_iff (tsum_nonneg fun _ ↦ integral_nonneg fun _ ↦ sq_nonneg _)
      (mul_nonneg hp_inv_pos.le (integral_nonneg fun _ ↦ sq_nonneg _))).mp (by
      rw [ENNReal.ofReal_tsum_of_nonneg (fun _ ↦ integral_nonneg fun _ ↦ sq_nonneg _) houter_sum]
      simpa only [hofReal] using hlint_eq)
  have hprod_sum : Summable (fun nm : ℤ × ℤ ↦
      ‖∫ u : ℝ × ℝ, stripPhase p nm.1 nm.2 u * w u ∂(stripMeasure p)‖ ^ 2) :=
    (summable_prod_of_nonneg (fun _ ↦ sq_nonneg _)).mpr ⟨fun n ↦ (hrow n).summable,
      by simpa only [fun n ↦ (hrow n).tsum_eq] using houter_sum⟩
  rw [← houter_tsum]
  have heq : ∑' nm : ℤ × ℤ, ‖∫ u : ℝ × ℝ, stripPhase p nm.1 nm.2 u * w u ∂(stripMeasure p)‖ ^ 2 =
      ∑' n : ℤ, ∫ t : ℝ, ‖c n t‖ ^ 2 ∂μ₁ := by
    rw [hprod_sum.tsum_prod]; exact tsum_congr fun n ↦ (hrow n).tsum_eq
  exact heq ▸ hprod_sum.hasSum

/-! ### Zak-domain fiberization of the rational-density Gabor analysis operator -/

private lemma norm_sq_eq_integral_strip {p : ℕ} (hp : 0 < p) (f : Lp ℂ 2 (volume : Measure ℝ)) :
    ‖f‖ ^ 2 = ∫ u : ℝ × ℝ, ∑ r : Fin p,
      ‖(zakTransformLp f : ℝ × ℝ → ℂ) (u.1, u.2 + (r : ℝ) / (p : ℝ))‖ ^ 2 ∂(stripMeasure p) := by
  have hnorm : ‖f‖ ^ 2 =
      ∫ u : ℝ × ℝ, ‖(zakTransformLp f : ℝ × ℝ → ℂ) u‖ ^ 2 ∂unitSquareMeasure := by
    rw [← zakTransformLp.norm_map f]
    have h := congrArg (RCLike.re (K := ℂ))
      (L2.inner_def (f := zakTransformLp f) (g := zakTransformLp f))
    rw [inner_self_eq_norm_sq, ← integral_re (L2.integrable_inner _ _)] at h
    simpa only [inner_self_eq_norm_sq] using h
  rw [hnorm, integral_unitSquare_eq_sum_strip hp (Lp.memLp (zakTransformLp f)).norm.integrable_sq]

private lemma memLp_zakTransformLp_strip {p : ℕ} (hp : 0 < p) (f : Lp ℂ 2 (volume : Measure ℝ))
    (r : Fin p) :
    MemLp (fun u : ℝ × ℝ ↦ (zakTransformLp f : ℝ × ℝ → ℂ) (u.1, u.2 + (r : ℝ) / (p : ℝ))) 2
      (stripMeasure p) :=
  ((Lp.memLp (zakTransformLp f)).mono_measure
    (strip_prod_le_unitSquare hp r)).comp_measurePreserving (measurePreserving_add_div_strip hp r)

private lemma zibulskiZeevi_strip_ae_bound {g : ℝ → ℂ} (hg : MemWienerShiftSpace g)
    {p q : ℕ} (hp : 0 < p) (s : Fin q) (r : Fin p) :
    ∃ C : ℝ, 0 ≤ C ∧
      AEStronglyMeasurable (fun u : ℝ × ℝ ↦ zibulskiZeeviMatrix g p q u.1 u.2 s r)
        (stripMeasure p) ∧
      ∀ᵐ u ∂(stripMeasure p), ‖zibulskiZeeviMatrix g p q u.1 u.2 s r‖ ≤ C := by
  have hg_s : MemWienerShiftSpace (translateFun (((p : ℝ) / q) * s) g) :=
    hg.translate (((p : ℝ) / q) * s)
  obtain ⟨_, w, hw0, hwsum, hbound⟩ := memWienerShiftSpace_iff.mp hg_s
  have hmeas_strip : AEStronglyMeasurable
      (fun u : ℝ × ℝ ↦ zibulskiZeeviMatrix g p q u.1 u.2 s r) (stripMeasure p) :=
    (((Lp.aestronglyMeasurable _).congr
      (coeFn_zakTransformLp_toLp hg_s)).comp_quasiMeasurePreserving
        (quasiMeasurePreserving_add_div_unitSquare hp r)).congr (.of_forall fun _ ↦ by
          simp only [Function.comp_apply, zibulskiZeeviMatrix_apply, zakTransform_translateFun])
  have hIco : ∀ᵐ u ∂(stripMeasure p), u.1 ∈ Set.Ico (0 : ℝ) 1 :=
    Measure.quasiMeasurePreserving_fst.ae (ae_restrict_mem measurableSet_Ico)
  refine ⟨∑' m : ℤ, w m, tsum_nonneg hw0, hmeas_strip, hIco.mono fun u hu ↦ ?_⟩
  rw [zibulskiZeeviMatrix_apply, ← zakTransform_translateFun, zakTransform_def]
  have hnorm_sum : Summable (fun m : ℤ ↦
      ‖translateFun (((p : ℝ) / q) * s) g (u.1 - m) *
        Complex.exp (2 * Real.pi * Complex.I * m * ((u.2 + (r : ℝ) / p : ℝ) : ℂ))‖) :=
    (hg_s.summable_norm_shift u.1).congr fun _ ↦ by
      rw [norm_mul, ← Complex.ofReal_intCast, norm_exp_two_pi_I_mul_real, mul_one]
  refine (norm_tsum_le_tsum_norm hnorm_sum).trans ((hnorm_sum.tsum_le_tsum (fun m ↦ ?_)
    ((Equiv.neg ℤ).summable_iff.mpr hwsum)).trans_eq ((Equiv.neg ℤ).tsum_eq w))
  rw [norm_mul, ← Complex.ofReal_intCast, norm_exp_two_pi_I_mul_real, mul_one,
    Function.comp_apply, Equiv.neg_apply]
  simpa only [show u.1 + ((-m : ℤ) : ℝ) = u.1 - (m : ℝ) by push_cast; ring] using
    hbound (-m) u.1 hu

private lemma memLp_zibulskiZeevi_fiber {g : ℝ → ℂ} (hg : MemWienerShiftSpace g)
    {p q : ℕ} (hp : 0 < p) (f : Lp ℂ 2 (volume : Measure ℝ)) (s : Fin q) :
    MemLp (fun u : ℝ × ℝ ↦ ∑ r : Fin p,
      star (zibulskiZeeviMatrix g p q u.1 u.2 s r) *
        (zakTransformLp f : ℝ × ℝ → ℂ) (u.1, u.2 + (r : ℝ) / (p : ℝ))) 2 (stripMeasure p) := by
  refine memLp_finsetSum Finset.univ fun r _ ↦ ?_
  obtain ⟨C, _, hmeas, hbound⟩ := zibulskiZeevi_strip_ae_bound hg hp s r
  exact ((memLp_zakTransformLp_strip hp f r).norm.const_mul C).mono'
    ((continuous_star.comp_aestronglyMeasurable hmeas).mul
      (memLp_zakTransformLp_strip hp f r).aestronglyMeasurable)
    (hbound.mono fun _ hu ↦ by
      rw [norm_mul, norm_star]; exact mul_le_mul_of_nonneg_right hu (norm_nonneg _))

/-- **Zibulski–Zeevi Zak-domain fiberization**: for `g ∈ W(L∞, ℓ¹)` and positive integers `p, q`,
the squared Gabor analysis energy at `(p / q, 1)` of any `f ∈ L²(ℝ, ℂ)` equals `1 / p` times the
integral over `[0, 1) × [0, 1 / p)` of `∑ s : Fin q, ‖∑ r : Fin p, star (Z_g(t, x)_{s, r}) *
(Z f)(t, x + r / p)‖ ^ 2`. -/
theorem hasSum_norm_inner_gaborSystemLp_rat_one_zibulskiZeevi {g : ℝ → ℂ}
    (hg : MemWienerShiftSpace g) {p q : ℕ} (hp : 0 < p) (hq : 0 < q)
    (f : Lp ℂ 2 (volume : Measure ℝ)) :
    HasSum (fun km : ℤ × ℤ ↦ ‖⟪gaborSystemLp (hg.memLp_two.toLp g) ((p : ℝ) / q) 1 km, f⟫_ℂ‖ ^ 2)
      ((1 / (p : ℝ)) * ∫ u : ℝ × ℝ in Set.Ico (0 : ℝ) 1 ×ˢ Set.Ico (0 : ℝ) (1 / (p : ℝ)),
        ∑ s : Fin q, ‖∑ r : Fin p,
          star (zibulskiZeeviMatrix g p q u.1 u.2 s r) *
            (zakTransformLp f : ℝ × ℝ → ℂ) (u.1, u.2 + (r : ℝ) / (p : ℝ))‖ ^ 2 ∂volume) := by
  have := isFiniteMeasure_stripMeasure p
  have hqR : (q : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hq.ne'
  let gLp : Lp ℂ 2 (volume : Measure ℝ) := hg.memLp_two.toLp g
  let F : ℝ × ℝ → ℂ := (zakTransformLp f : ℝ × ℝ → ℂ)
  let W : Fin q → ℝ × ℝ → ℂ := fun s u ↦
    ∑ r : Fin p, star (zibulskiZeeviMatrix g p q u.1 u.2 s r) * F (u.1, u.2 + (r : ℝ) / (p : ℝ))
  have hinner : ∀ (s : Fin q) (n m : ℤ),
      ⟪gaborSystemLp gLp ((p : ℝ) / q) 1 ((s : ℤ) + (q : ℤ) * n, m), f⟫_ℂ =
        ∫ u : ℝ × ℝ, stripPhase p n m u * W s u ∂(stripMeasure p) := by
    intro s n m
    let g_s : ℝ → ℂ := translateFun (((p : ℝ) / q) * s) g
    have hg_s : MemWienerShiftSpace g_s := hg.translate (((p : ℝ) / q) * s)
    have htr_eq : translateLp (((p : ℝ) / q) * s) gLp = hg_s.memLp_two.toLp g_s :=
      Lp.ext ((coeFn_translateLp_toLp (((p : ℝ) / q) * s) hg.memLp_two).trans
        hg_s.memLp_two.coeFn_toLp.symm)
    have hatom : gaborSystemLp gLp ((p : ℝ) / q) 1 ((s : ℤ) + (q : ℤ) * n, m) =
        timeFreqShiftLp (((p : ℤ) * n : ℤ) : ℝ) (m : ℝ) (hg_s.memLp_two.toLp g_s) := by
      simp only [gaborSystemLp_apply, one_mul, timeFreqShiftLp_apply, ← htr_eq, ← translateLp_add]
      rw [show ((p : ℝ) / (q : ℝ)) * (((s : ℤ) + (q : ℤ) * n : ℤ) : ℝ) =
        (((p : ℤ) * n : ℤ) : ℝ) + ((p : ℝ) / (q : ℝ)) * (s : ℝ) by
          push_cast; field_simp [hqR]; ring]
    rw [hatom, ← zakTransformLp.inner_map_map, L2.inner_def]
    have hae_integrand : (fun u : ℝ × ℝ ↦
          ⟪zakTransformLp (timeFreqShiftLp (((p : ℤ) * n : ℤ) : ℝ) (m : ℝ)
            (hg_s.memLp_two.toLp g_s)) u, F u⟫_ℂ) =ᵐ[unitSquareMeasure]
        fun u : ℝ × ℝ ↦ stripPhase p n m u * (star (zakTransform g_s u.1 u.2) * F u) := by
      filter_upwards [coeFn_zakTransformLp_timeFreqShiftLp_int ((p : ℤ) * n) m
          (hg_s.memLp_two.toLp g_s), coeFn_zakTransformLp_toLp hg_s] with u h1 h2
      rw [h1, h2, RCLike.inner_apply, map_mul, ← Complex.exp_conj, stripPhase]
      simp only [map_mul, map_sub, Complex.conj_ofReal, Complex.conj_I, map_ofNat, map_intCast,
        map_natCast, Int.cast_mul, Int.cast_natCast, ← Complex.star_def]
      rw [show 2 * (Real.pi : ℂ) * -Complex.I *
            ((m : ℂ) * (u.1 : ℂ) - (p : ℂ) * (n : ℂ) * (u.2 : ℂ)) =
          -(2 * (Real.pi : ℂ) * Complex.I *
            ((m : ℂ) * (u.1 : ℂ) - (p : ℂ) * (n : ℂ) * (u.2 : ℂ))) by ring]; ring
    have hint : Integrable (fun u : ℝ × ℝ ↦
        stripPhase p n m u * (star (zakTransform g_s u.1 u.2) * F u)) unitSquareMeasure :=
      (L2.integrable_inner
        (zakTransformLp (timeFreqShiftLp (((p : ℤ) * n : ℤ) : ℝ) (m : ℝ)
          (hg_s.memLp_two.toLp g_s))) (zakTransformLp f)).congr hae_integrand
    rw [integral_congr_ae hae_integrand, integral_unitSquare_eq_sum_strip hp hint]
    refine integral_congr_ae (.of_forall fun u ↦ ?_)
    simp only [W, Finset.mul_sum]; refine Finset.sum_congr rfl fun r _ ↦ ?_
    have hexp : stripPhase p n m (u.1, u.2 + (r : ℝ) / (p : ℝ)) = stripPhase p n m u := by
      have hpC : (p : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr hp.ne'
      simp only [stripPhase]
      rw [show -(2 * (Real.pi : ℂ) * Complex.I *
          ((m : ℂ) * (u.1 : ℂ) - (p : ℂ) * (n : ℂ) * ((u.2 + (r : ℝ) / (p : ℝ) : ℝ) : ℂ))) =
          -(2 * (Real.pi : ℂ) * Complex.I *
            ((m : ℂ) * (u.1 : ℂ) - (p : ℂ) * (n : ℂ) * (u.2 : ℂ))) +
            (((n * (r : ℤ) : ℤ) : ℂ) * (2 * Real.pi * Complex.I)) by
          push_cast; field_simp [hpC]; ring,
        Complex.exp_add, Complex.exp_int_mul_two_pi_mul_I, mul_one]
    rw [hexp, zibulskiZeeviMatrix_apply, show zakTransform g_s u.1 (u.2 + (r : ℝ) / (p : ℝ)) =
      zakTransform g (u.1 - ((p : ℝ) / q) * s) (u.2 + (r : ℝ) / (p : ℝ)) from
        zakTransform_translateFun _ _ _ _]
  let e : (Fin q × (ℤ × ℤ)) ≃ (ℤ × ℤ) :=
    { toFun := fun snm ↦ ((snm.1 : ℤ) + (q : ℤ) * snm.2.1, snm.2.2)
      invFun := fun km ↦
        (⟨(km.1 % (q : ℤ)).toNat, by
          have h1 := Int.emod_nonneg km.1 (Int.natCast_ne_zero.mpr hq.ne')
          have h2 := Int.emod_lt_of_pos km.1 (Int.natCast_pos.mpr hq)
          omega⟩, (km.1 / (q : ℤ), km.2))
      left_inv := fun ⟨⟨s, hs⟩, n, m⟩ ↦ by
        ext
        · simp only [Int.add_mul_emod_self_left, Int.emod_eq_of_lt (Int.natCast_nonneg s)
            (Int.ofNat_lt.mpr hs), Int.toNat_natCast]
        · simp only [Int.add_mul_ediv_left _ _ (Int.natCast_ne_zero.mpr hq.ne'),
            Int.ediv_eq_zero_of_lt (Int.natCast_nonneg s) (Int.ofNat_lt.mpr hs), zero_add]
        · rfl
      right_inv := fun ⟨k, m⟩ ↦ by
        ext
        · dsimp only
          have h1 := Int.emod_nonneg k (Int.natCast_ne_zero.mpr hq.ne')
          rw [Int.toNat_of_nonneg h1, Int.emod_add_mul_ediv]
        · rfl }
  have hsum_s : ∀ s : Fin q, HasSum (fun nm : ℤ × ℤ ↦
        ‖⟪gaborSystemLp gLp ((p : ℝ) / q) 1 (e (s, nm)), f⟫_ℂ‖ ^ 2)
      ((1 / (p : ℝ)) * ∫ u : ℝ × ℝ, ‖W s u‖ ^ 2 ∂(stripMeasure p)) := fun s ↦ by
    simpa only [e, Equiv.coe_fn_mk, hinner s] using
      parseval_strip hp (memLp_zibulskiZeevi_fiber hg hp f s)
  have hsum_prod : HasSum (fun snm : Fin q × (ℤ × ℤ) ↦
        ‖⟪gaborSystemLp gLp ((p : ℝ) / q) 1 (e snm), f⟫_ℂ‖ ^ 2)
      (∑ s : Fin q, (1 / (p : ℝ)) * ∫ u : ℝ × ℝ, ‖W s u‖ ^ 2 ∂(stripMeasure p)) := by
    have hsum_f : Summable (fun snm : Fin q × (ℤ × ℤ) ↦
        ‖⟪gaborSystemLp gLp ((p : ℝ) / q) 1 (e snm), f⟫_ℂ‖ ^ 2) :=
      (summable_prod_of_nonneg (fun _ ↦ sq_nonneg _)).mpr
        ⟨fun s ↦ (hsum_s s).summable, Summable.of_finite⟩
    have heq : ∑' snm : Fin q × (ℤ × ℤ),
        ‖⟪gaborSystemLp gLp ((p : ℝ) / q) 1 (e snm), f⟫_ℂ‖ ^ 2 =
        ∑ s : Fin q, (1 / (p : ℝ)) * ∫ u : ℝ × ℝ, ‖W s u‖ ^ 2 ∂(stripMeasure p) := by
      rw [hsum_f.tsum_prod, tsum_fintype]
      exact Finset.sum_congr rfl fun s _ ↦ (hsum_s s).tsum_eq
    exact heq ▸ hsum_f.hasSum
  have hrhs : (∑ s : Fin q, (1 / (p : ℝ)) * ∫ u : ℝ × ℝ, ‖W s u‖ ^ 2 ∂(stripMeasure p)) =
      (1 / (p : ℝ)) * ∫ u : ℝ × ℝ in Set.Ico (0 : ℝ) 1 ×ˢ Set.Ico (0 : ℝ) (1 / (p : ℝ)),
        ∑ s : Fin q, ‖W s u‖ ^ 2 ∂volume := by
    rw [← Finset.mul_sum,
      ← integral_finsetSum Finset.univ fun s _ ↦
        (memLp_zibulskiZeevi_fiber hg hp f s).norm.integrable_sq,
      stripMeasure_eq_restrict]
  rw [← hrhs]
  exact e.hasSum_iff.mp hsum_prod

/-! ### Zibulski–Zeevi full-rank frame characterization -/

private lemma rank_eq_iff_forall_conj_mulVec_pos {p q : ℕ} (A : Matrix (Fin q) (Fin p) ℂ) :
    A.rank = p ↔
      ∀ v : Fin p → ℂ, (∑ r : Fin p, ‖v r‖ ^ 2 = 1) →
        0 < ∑ s : Fin q, ‖∑ r : Fin p, star (A s r) * v r‖ ^ 2 := by
  have hrank_inj : A.rank = p ↔ Function.Injective A.mulVecLin := by
    have hnull := LinearMap.finrank_range_add_finrank_ker A.mulVecLin
    rw [Matrix.range_mulVecLin, Matrix.finrank_span_range_col] at hnull
    simp only [Module.finrank_fintype_fun_eq_card, Fintype.card_fin] at hnull
    rw [← LinearMap.ker_eq_bot, ← Submodule.finrank_eq_zero]
    omega
  rw [hrank_inj]
  constructor
  · intro hinj v hv
    have hv_ne : (fun r ↦ star (v r)) ≠ 0 := by
      intro h0
      have hv0 : ∀ r, v r = 0 := fun r ↦ by
        have := congrFun h0 r; simpa only [Pi.zero_apply, star_eq_zero] using this
      simp [hv0] at hv
    have hAv : A.mulVecLin (fun r ↦ star (v r)) ≠ 0 := fun h0 ↦
      hv_ne (hinj (h0.trans (map_zero A.mulVecLin).symm))
    have hex : ∃ s : Fin q, ∑ r : Fin p, A s r * star (v r) ≠ 0 := by
      by_contra hall; push Not at hall
      exact hAv (funext fun s ↦ by
        simpa only [Matrix.mulVecLin_apply, Matrix.mulVec, dotProduct, Pi.zero_apply] using hall s)
    obtain ⟨s₀, hs₀⟩ := hex
    have hpos : 0 < ‖∑ r : Fin p, star (A s₀ r) * v r‖ ^ 2 := by
      refine sq_pos_of_pos (norm_pos_iff.mpr ?_)
      rw [show (∑ r : Fin p, star (A s₀ r) * v r) = star (∑ r : Fin p, A s₀ r * star (v r)) by
        rw [star_sum]; exact Finset.sum_congr rfl fun _ _ ↦ by rw [star_mul, star_star, mul_comm]]
      exact star_ne_zero.mpr hs₀
    exact hpos.trans_le (Finset.single_le_sum
      (f := fun s : Fin q ↦ ‖∑ r : Fin p, star (A s r) * v r‖ ^ 2)
      (fun _ _ ↦ sq_nonneg _) (Finset.mem_univ s₀))
  · intro hpos
    rw [← LinearMap.ker_eq_bot, Submodule.eq_bot_iff]
    intro w hw; by_contra hw_ne
    have hnorm_pos : 0 < ∑ r : Fin p, ‖w r‖ ^ 2 := by
      have hex : ∃ r : Fin p, w r ≠ 0 := by
        by_contra hall; push Not at hall; exact hw_ne (funext hall)
      obtain ⟨r₀, hr₀⟩ := hex
      exact (sq_pos_of_pos (norm_pos_iff.mpr hr₀)).trans_le
        (Finset.single_le_sum (f := fun r : Fin p ↦ ‖w r‖ ^ 2)
          (fun _ _ ↦ sq_nonneg _) (Finset.mem_univ r₀))
    let c : ℝ := Real.sqrt (∑ r : Fin p, ‖w r‖ ^ 2)
    have hc_pos : 0 < c := Real.sqrt_pos.mpr hnorm_pos
    let v : Fin p → ℂ := fun r ↦ star (w r) / (c : ℂ)
    have hv_unit : ∑ r : Fin p, ‖v r‖ ^ 2 = 1 := by
      dsimp only [v]
      simp_rw [norm_div, norm_star, Complex.norm_real, Real.norm_of_nonneg hc_pos.le, div_pow]
      rw [← Finset.sum_div, Real.sq_sqrt hnorm_pos.le]
      exact div_self hnorm_pos.ne'
    have hzero : ∑ s : Fin q, ‖∑ r : Fin p, star (A s r) * v r‖ ^ 2 = 0 := by
      refine Finset.sum_eq_zero fun s _ ↦ ?_
      have hws : ∑ r : Fin p, A s r * w r = 0 := by
        have := congrFun (LinearMap.mem_ker.mp hw) s
        simpa [Matrix.mulVecLin_apply, Matrix.mulVec, dotProduct] using this
      have hsum0 : ∑ r : Fin p, star (A s r) * v r = 0 := by
        calc ∑ r : Fin p, star (A s r) * v r
            = star (∑ r : Fin p, A s r * w r) / (c : ℂ) := by
              rw [star_sum, Finset.sum_div]
              exact Finset.sum_congr rfl fun _ _ ↦ by
                simp only [v, star_mul, mul_div_assoc, mul_comm]
          _ = 0 := by rw [hws, star_zero, zero_div]
      rw [hsum0, norm_zero, zero_pow two_ne_zero]
    linarith [hpos v hv_unit]

private lemma isCompact_unitSphere_fin (p : ℕ) :
    IsCompact {v : Fin p → ℂ | ∑ r : Fin p, ‖v r‖ ^ 2 = 1} := by
  have hclosed : IsClosed {v : Fin p → ℂ | ∑ r : Fin p, ‖v r‖ ^ 2 = 1} :=
    isClosed_eq (by fun_prop) continuous_const
  have hsub : {v : Fin p → ℂ | ∑ r : Fin p, ‖v r‖ ^ 2 = 1} ⊆
      Metric.closedBall (0 : Fin p → ℂ) 1 := by
    intro v hv; rw [Metric.mem_closedBall, dist_zero_right, pi_norm_le_iff_of_nonneg zero_le_one]
    intro r
    have hle : ‖v r‖ ^ 2 ≤ 1 := hv ▸ Finset.single_le_sum
      (f := fun r' : Fin p ↦ ‖v r'‖ ^ 2) (fun _ _ ↦ sq_nonneg _) (Finset.mem_univ r)
    nlinarith [norm_nonneg (v r)]
  exact (isCompact_closedBall (0 : Fin p → ℂ) 1).of_isClosed_subset hclosed hsub

private lemma continuous_zibulskiZeevi_quadForm {g : ℝ → ℂ} (hg : MemWienerShiftSpace g)
    (hcont : Continuous g) (p q : ℕ) :
    Continuous (fun uv : (ℝ × ℝ) × (Fin p → ℂ) ↦
      ∑ s : Fin q, ‖∑ r : Fin p,
        star (zibulskiZeeviMatrix g p q uv.1.1 uv.1.2 s r) * uv.2 r‖ ^ 2) := by
  have hM := hg.continuous_zibulskiZeeviMatrix hcont p q
  have hentry : ∀ (s : Fin q) (r : Fin p),
      Continuous (fun uv : (ℝ × ℝ) × (Fin p → ℂ) ↦
        star (zibulskiZeeviMatrix g p q uv.1.1 uv.1.2 s r) * uv.2 r) := fun s r ↦
    (continuous_star.comp (((continuous_apply r).comp ((continuous_apply s).comp hM)).comp
      continuous_fst)).mul ((continuous_apply r).comp continuous_snd)
  fun_prop

private lemma exists_localized_zak_bump {p : ℕ} (hp : 0 < p) {t₀ t₁ x₀ x₁ : ℝ}
    (ht0 : 0 ≤ t₀) (ht1 : t₁ ≤ 1) (hx0 : 0 ≤ x₀) (hx1 : x₁ ≤ 1 / (p : ℝ))
    (v₀ : Fin p → ℂ) (hv₀ : ∑ r : Fin p, ‖v₀ r‖ ^ 2 = 1) :
    ∃ f : Lp ℂ 2 (volume : Measure ℝ),
      (∀ᵐ u ∂(stripMeasure p), ∀ r : Fin p,
        (zakTransformLp f : ℝ × ℝ → ℂ) (u.1, u.2 + (r : ℝ) / (p : ℝ)) =
          if u ∈ Set.Ico t₀ t₁ ×ˢ Set.Ico x₀ x₁ then v₀ r else 0) ∧
      ‖f‖ ^ 2 = (volume : Measure (ℝ × ℝ)).real (Set.Ico t₀ t₁ ×ˢ Set.Ico x₀ x₁) := by
  have hp_pos : (0 : ℝ) < (p : ℝ) := Nat.cast_pos.mpr hp
  let E : Set (ℝ × ℝ) := Set.Ico t₀ t₁ ×ˢ Set.Ico x₀ x₁
  have hE_meas : MeasurableSet E := measurableSet_Ico.prod measurableSet_Ico
  have hE_sub : E ⊆ Set.Ico (0 : ℝ) 1 ×ˢ Set.Ico (0 : ℝ) (1 / (p : ℝ)) :=
    Set.prod_mono (fun _ ⟨h1, h2⟩ ↦ ⟨ht0.trans h1, h2.trans_le ht1⟩)
      (fun _ ⟨h1, h2⟩ ↦ ⟨hx0.trans h1, h2.trans_le hx1⟩)
  let F₀ : ℝ × ℝ → ℂ := fun u ↦ ∑ r : Fin p,
    (Set.Ico t₀ t₁ ×ˢ Set.Ico (x₀ + (r : ℝ) / p) (x₁ + (r : ℝ) / p)).indicator (fun _ ↦ v₀ r) u
  have hF₀_memLp : MemLp F₀ 2 unitSquareMeasure := by
    have := isFiniteMeasure_unitSquareMeasure'
    refine memLp_finsetSum Finset.univ fun r _ ↦ MemLp.of_bound
      (aestronglyMeasurable_const.indicator (measurableSet_Ico.prod measurableSet_Ico)) ‖v₀ r‖
      (.of_forall fun u ↦ by
        by_cases hu : u ∈ Set.Ico t₀ t₁ ×ˢ Set.Ico (x₀ + (r : ℝ) / p) (x₁ + (r : ℝ) / p)
        · simp [Set.indicator_of_mem hu]
        · simp [Set.indicator_of_notMem hu, norm_nonneg])
  have hF₀_eval : ∀ u ∈ Set.Ico (0 : ℝ) 1 ×ˢ Set.Ico (0 : ℝ) (1 / (p : ℝ)), ∀ r' : Fin p,
      F₀ (u.1, u.2 + (r' : ℝ) / (p : ℝ)) = if u ∈ E then v₀ r' else 0 := by
    intro u hu r'
    have hterm : ∀ r : Fin p,
        (Set.Ico t₀ t₁ ×ˢ Set.Ico (x₀ + (r : ℝ) / p) (x₁ + (r : ℝ) / p)).indicator
          (fun _ ↦ v₀ r) (u.1, u.2 + (r' : ℝ) / p) =
          if r = r' then (if u ∈ E then v₀ r' else 0) else 0 := fun r ↦ by
      by_cases hrr' : r = r'
      · subst hrr'
        simp only [↓reduceIte, Set.indicator_apply, Set.mem_prod, Set.mem_Ico, E,
          show (x₀ + (r : ℝ) / p ≤ u.2 + (r : ℝ) / p ∧ u.2 + (r : ℝ) / p < x₁ + (r : ℝ) / p) ↔
            (x₀ ≤ u.2 ∧ u.2 < x₁) from ⟨fun ⟨_, _⟩ ↦ ⟨by linarith, by linarith⟩,
              fun ⟨_, _⟩ ↦ ⟨by linarith, by linarith⟩⟩]
      · simp only [hrr', ↓reduceIte, Set.indicator_apply_eq_zero, Set.mem_prod, Set.mem_Ico]
        intro ⟨_, h1, h2⟩
        have hm1 : u.2 + (r' : ℝ) / p ∈
            Set.Ico ((r' : ℝ) / (p : ℝ)) (((r' : ℕ) + 1 : ℝ) / (p : ℝ)) :=
          ⟨by linarith [hu.2.1], by
            rw [show (((r' : ℕ) + 1 : ℝ) / (p : ℝ)) = 1 / (p : ℝ) + (r' : ℝ) / (p : ℝ) by
              field_simp [hp_pos.ne']; ring]; linarith [hu.2.2]⟩
        have hm2 : u.2 + (r' : ℝ) / p ∈
            Set.Ico ((r : ℝ) / (p : ℝ)) (((r : ℕ) + 1 : ℝ) / (p : ℝ)) :=
          ⟨by linarith, h2.trans_le (by
            rw [show (((r : ℕ) + 1 : ℝ) / (p : ℝ)) = 1 / (p : ℝ) + (r : ℝ) / (p : ℝ) by
              field_simp [hp_pos.ne']; ring]; linarith)⟩
        exact absurd hm1 (Set.disjoint_left.mp (pairwiseDisjoint_Ico_div_fin hp hrr') hm2)
    simp only [F₀, hterm, Finset.sum_ite_eq', Finset.mem_univ, ↓reduceIte]
  let f : Lp ℂ 2 (volume : Measure ℝ) := zakTransformLp.symm (hF₀_memLp.toLp F₀)
  have hZf_ae : (⇑(zakTransformLp f) : ℝ × ℝ → ℂ) =ᵐ[unitSquareMeasure] F₀ := by
    simp only [f, LinearIsometryEquiv.apply_symm_apply]; exact hF₀_memLp.coeFn_toLp
  have hZf_strip : ∀ᵐ u ∂(stripMeasure p), ∀ r : Fin p,
      (zakTransformLp f : ℝ × ℝ → ℂ) (u.1, u.2 + (r : ℝ) / (p : ℝ)) =
        if u ∈ E then v₀ r else 0 := by
    have hmem : ∀ᵐ u ∂(stripMeasure p), u ∈ Set.Ico (0 : ℝ) 1 ×ˢ Set.Ico (0 : ℝ) (1 / (p : ℝ)) :=
      stripMeasure_eq_restrict p ▸ ae_restrict_mem (measurableSet_Ico.prod measurableSet_Ico)
    have hall : ∀ᵐ u ∂(stripMeasure p), ∀ r : Fin p,
        (zakTransformLp f : ℝ × ℝ → ℂ) (u.1, u.2 + (r : ℝ) / (p : ℝ)) =
          F₀ (u.1, u.2 + (r : ℝ) / (p : ℝ)) :=
      ae_all_iff.mpr fun r ↦ (quasiMeasurePreserving_add_div_unitSquare hp r).ae_eq_comp hZf_ae
    filter_upwards [hmem, hall] with u hu hEq r; exact (hEq r).trans (hF₀_eval u hu r)
  refine ⟨f, hZf_strip, ?_⟩
  rw [norm_sq_eq_integral_strip hp f,
    integral_congr_ae (g := E.indicator (fun _ ↦ (1 : ℝ))) (hZf_strip.mono fun u hu ↦ by
      simp_rw [hu]; by_cases hE : u ∈ E <;> simp [hE, hv₀]),
    integral_indicator hE_meas, integral_const, smul_eq_mul, mul_one, stripMeasure_eq_restrict,
    Measure.restrict_restrict hE_meas, Set.inter_eq_left.mpr hE_sub, Measure.real, Measure.real,
    Measure.restrict_apply_univ]

private lemma zibulskiZeeviMatrix_rank_of_isGaborFrame_rat_one {g : ℝ → ℂ}
    (hg : MemWienerShiftSpace g) (hcont : Continuous g) {p q : ℕ} (hp : 0 < p) (hq : 0 < q)
    (hframe : IsGaborFrame g ((p : ℝ) / q) 1) :
    ∀ t ∈ Set.Ico (0 : ℝ) 1, ∀ x ∈ Set.Ico (0 : ℝ) (1 / (p : ℝ)),
      (zibulskiZeeviMatrix g p q t x).rank = p := by
  have hp_pos : (0 : ℝ) < (p : ℝ) := Nat.cast_pos.mpr hp
  have hp_inv_pos : (0 : ℝ) < 1 / (p : ℝ) := one_div_pos.mpr hp_pos
  let Φ : (ℝ × ℝ) × (Fin p → ℂ) → ℝ := fun uv ↦
    ∑ s : Fin q, ‖∑ r : Fin p, star (zibulskiZeeviMatrix g p q uv.1.1 uv.1.2 s r) * uv.2 r‖ ^ 2
  have hΦ_cont : Continuous Φ := continuous_zibulskiZeevi_quadForm hg hcont p q
  intro t₀ ht₀ x₀ hx₀
  obtain ⟨hg2, hframeLp⟩ := isGaborFrame_iff.mp hframe
  obtain ⟨A, _, hAB⟩ := isGaborFrameLp_iff.mp hframeLp
  obtain ⟨hA, _, hbound⟩ := InnerProductSpace.isHilbertFrame_iff.mp hAB
  by_contra hne
  have hnot : ¬ ∀ v : Fin p → ℂ, (∑ r : Fin p, ‖v r‖ ^ 2 = 1) → 0 < Φ ((t₀, x₀), v) :=
    fun hall ↦ hne ((rank_eq_iff_forall_conj_mulVec_pos _).mpr hall)
  push Not at hnot; obtain ⟨v₀, hv₀_unit, hv₀_le⟩ := hnot
  have hv₀_zero : Φ ((t₀, x₀), v₀) = 0 :=
    le_antisymm hv₀_le (Finset.sum_nonneg fun _ _ ↦ sq_nonneg _)
  have hcont_u : Continuous (fun u : ℝ × ℝ ↦ Φ (u, v₀)) :=
    hΦ_cont.comp (continuous_id.prodMk continuous_const)
  have hε : 0 < ((p : ℝ) * A) / 2 := by positivity
  obtain ⟨δ, hδ_pos, hδ⟩ := Metric.continuousAt_iff.mp
    (hcont_u.continuousAt (x := (t₀, x₀))) (((p : ℝ) * A) / 2) hε
  let t₁ : ℝ := min 1 (t₀ + δ); let x₁ : ℝ := min (1 / (p : ℝ)) (x₀ + δ)
  have ht₀₁ : t₀ < t₁ := lt_min ht₀.2 (by linarith)
  have hx₀₁ : x₀ < x₁ := lt_min hx₀.2 (by linarith)
  let E : Set (ℝ × ℝ) := Set.Ico t₀ t₁ ×ˢ Set.Ico x₀ x₁
  have hE_meas : MeasurableSet E := measurableSet_Ico.prod measurableSet_Ico
  have hE_sub : E ⊆ Set.Ico (0 : ℝ) 1 ×ˢ Set.Ico (0 : ℝ) (1 / (p : ℝ)) :=
    Set.prod_mono (fun _ ⟨h1, h2⟩ ↦ ⟨ht₀.1.trans h1, h2.trans_le (min_le_left _ _)⟩)
      (fun _ ⟨h1, h2⟩ ↦ ⟨hx₀.1.trans h1, h2.trans_le (min_le_left _ _)⟩)
  have hΦ_small : ∀ u ∈ E, Φ (u, v₀) ≤ ((p : ℝ) * A) / 2 := fun u ⟨ht, hx⟩ ↦ by
    have hdist : dist u (t₀, x₀) < δ := by
      rw [Prod.dist_eq, Real.dist_eq, Real.dist_eq, max_lt_iff]
      exact ⟨by rw [abs_of_nonneg (sub_nonneg.mpr ht.1)]; linarith [ht.2, min_le_right 1 (t₀ + δ)],
        by rw [abs_of_nonneg (sub_nonneg.mpr hx.1)]
           linarith [hx.2, min_le_right (1 / (p : ℝ)) (x₀ + δ)]⟩
    have hval := hδ hdist
    rw [hv₀_zero, Real.dist_eq, sub_zero, abs_of_nonneg (Finset.sum_nonneg fun _ _ ↦ sq_nonneg _)]
      at hval
    exact hval.le
  obtain ⟨f, hZf_strip, hf_norm⟩ := exists_localized_zak_bump hp
    (t₁ := t₁) (x₁ := x₁) ht₀.1 (min_le_left _ _) hx₀.1 (min_le_left _ _) v₀ hv₀_unit
  have hE_vol_pos : 0 < (volume : Measure (ℝ × ℝ)).real E := by
    rw [Measure.real, show (volume : Measure (ℝ × ℝ)) E =
        volume (Set.Ico t₀ t₁) * volume (Set.Ico x₀ x₁) from
          Measure.volume_eq_prod ℝ ℝ ▸ Measure.prod_prod _ _,
      Real.volume_Ico, Real.volume_Ico, ← ENNReal.ofReal_mul (sub_nonneg.mpr ht₀₁.le),
      ENNReal.toReal_ofReal (mul_nonneg (sub_nonneg.mpr ht₀₁.le) (sub_nonneg.mpr hx₀₁.le))]
    exact mul_pos (sub_pos.mpr ht₀₁) (sub_pos.mpr hx₀₁)
  have hsum_le :
      ∑' km : ℤ × ℤ, ‖⟪gaborSystemLp (hg.memLp_two.toLp g) ((p : ℝ) / q) 1 km, f⟫_ℂ‖ ^ 2 ≤
        (A / 2) * ‖f‖ ^ 2 := by
    rw [(hasSum_norm_inner_gaborSystemLp_rat_one_zibulskiZeevi hg hp hq f).tsum_eq,
      ← stripMeasure_eq_restrict,
      integral_congr_ae (g := E.indicator (fun u ↦ Φ (u, v₀))) (hZf_strip.mono fun u hu ↦ by
        simp_rw [hu]; by_cases hE : u ∈ E
        · rw [Set.indicator_of_mem hE]
          have hE' : u ∈ Set.Ico t₀ t₁ ×ˢ Set.Ico x₀ x₁ := hE; simp only [hE', ↓reduceIte, Φ]
        · rw [Set.indicator_of_notMem hE]
          have hE' : u ∉ Set.Ico t₀ t₁ ×ˢ Set.Ico x₀ x₁ := hE
          simp only [hE', ↓reduceIte, mul_zero, Finset.sum_const_zero, norm_zero,
            zero_pow two_ne_zero])]
    have hle : ∫ u : ℝ × ℝ, E.indicator (fun u ↦ Φ (u, v₀)) u ∂(stripMeasure p) ≤
        ∫ u : ℝ × ℝ, E.indicator (fun _ ↦ ((p : ℝ) * A) / 2) u ∂(stripMeasure p) := by
      have := isFiniteMeasure_stripMeasure p
      have hdom : Integrable (E.indicator (fun _ ↦ ((p : ℝ) * A) / 2)) (stripMeasure p) :=
        (integrable_const _).indicator hE_meas
      refine integral_mono_ae (hdom.mono' (hcont_u.aestronglyMeasurable.indicator hE_meas)
        (.of_forall fun u ↦ by
          by_cases hE : u ∈ E
          · rw [Set.indicator_of_mem hE, Set.indicator_of_mem hE,
              Real.norm_of_nonneg (Finset.sum_nonneg fun _ _ ↦ sq_nonneg _)]
            exact hΦ_small u hE
          · simp [Set.indicator_of_notMem hE])) hdom (.of_forall fun u ↦ by
        by_cases hE : u ∈ E
        · simp only [Set.indicator_of_mem hE]; exact hΦ_small u hE
        · simp [Set.indicator_of_notMem hE])
    refine (mul_le_mul_of_nonneg_left hle hp_inv_pos.le).trans_eq ?_
    rw [integral_indicator hE_meas, integral_const, smul_eq_mul, stripMeasure_eq_restrict,
      Measure.restrict_restrict hE_meas, Set.inter_eq_left.mpr hE_sub, Measure.real,
      Measure.restrict_apply_univ, show ((volume : Measure (ℝ × ℝ)) E).toReal = ‖f‖ ^ 2 from
        hf_norm.symm]
    field_simp [hp_pos.ne']
  have hlow := (hbound f).2.1
  rw [MemLp.toLp_congr hg2 hg.memLp_two .rfl] at hlow
  nlinarith [hf_norm ▸ hE_vol_pos]

private lemma isGaborFrame_rat_one_of_zibulskiZeeviMatrix_rank {g : ℝ → ℂ}
    (hg : MemWienerShiftSpace g) (hcont : Continuous g) {p q : ℕ} (hp : 0 < p) (hq : 0 < q)
    (hrank : ∀ t ∈ Set.Ico (0 : ℝ) 1, ∀ x ∈ Set.Ico (0 : ℝ) (1 / (p : ℝ)),
      (zibulskiZeeviMatrix g p q t x).rank = p) :
    IsGaborFrame g ((p : ℝ) / q) 1 := by
  have hp_pos : (0 : ℝ) < (p : ℝ) := Nat.cast_pos.mpr hp
  have hp_inv_pos : (0 : ℝ) < 1 / (p : ℝ) := one_div_pos.mpr hp_pos
  let Φ : (ℝ × ℝ) × (Fin p → ℂ) → ℝ := fun uv ↦
    ∑ s : Fin q, ‖∑ r : Fin p, star (zibulskiZeeviMatrix g p q uv.1.1 uv.1.2 s r) * uv.2 r‖ ^ 2
  have hΦ_cont : Continuous Φ := continuous_zibulskiZeevi_quadForm hg hcont p q
  have hrank_Icc := (forall_rank_zibulskiZeeviMatrix_eq_Icc_iff_Ico g hp q).mpr hrank
  let K₁ : Set (ℝ × ℝ) := Set.Icc (0 : ℝ) 1 ×ˢ Set.Icc (0 : ℝ) (1 / (p : ℝ))
  let S : Set (Fin p → ℂ) := {v : Fin p → ℂ | ∑ r : Fin p, ‖v r‖ ^ 2 = 1}
  have hK_compact : IsCompact (K₁ ×ˢ S) :=
    (isCompact_Icc.prod isCompact_Icc).prod (isCompact_unitSphere_fin p)
  have hK_nonempty : (K₁ ×ˢ S).Nonempty :=
    ⟨((0, 0), Pi.single ⟨0, hp⟩ 1), ⟨⟨le_rfl, zero_le_one⟩, ⟨le_rfl, hp_inv_pos.le⟩⟩, by
      dsimp only [S]; rw [Set.mem_ofPred_eq, Finset.sum_eq_single ⟨0, hp⟩
        (fun r _ hr ↦ by simp [Pi.single_eq_of_ne hr]) (fun h ↦ absurd (Finset.mem_univ _) h)]
      simp⟩
  obtain ⟨⟨u_min, v_min⟩, hu_min, hmin⟩ :=
    hK_compact.exists_isMinOn hK_nonempty hΦ_cont.continuousOn
  obtain ⟨⟨u_max, v_max⟩, _, hmax⟩ :=
    hK_compact.exists_isMaxOn hK_nonempty hΦ_cont.continuousOn
  let c : ℝ := Φ (u_min, v_min); let C : ℝ := Φ (u_max, v_max)
  have hc_pos : 0 < c :=
    (rank_eq_iff_forall_conj_mulVec_pos _).mp (hrank_Icc u_min.1 hu_min.1.1 u_min.2 hu_min.1.2)
      v_min hu_min.2
  have hhom : ∀ u ∈ K₁, ∀ v : Fin p → ℂ,
      c * (∑ r : Fin p, ‖v r‖ ^ 2) ≤ Φ (u, v) ∧ Φ (u, v) ≤ C * (∑ r : Fin p, ‖v r‖ ^ 2) := by
    intro u hu v
    by_cases hv : ∑ r : Fin p, ‖v r‖ ^ 2 = 0
    · have hv0 : ∀ r : Fin p, v r = 0 := fun r ↦ norm_eq_zero.mp (sq_eq_zero_iff.mp
        ((Finset.sum_eq_zero_iff_of_nonneg (fun _ _ ↦ sq_nonneg _)).mp hv r (Finset.mem_univ r)))
      simp [Φ, hv0]
    · have hv_pos : 0 < ∑ r : Fin p, ‖v r‖ ^ 2 :=
        lt_of_le_of_ne (Finset.sum_nonneg fun _ _ ↦ sq_nonneg _) (Ne.symm hv)
      let normv : ℝ := Real.sqrt (∑ r : Fin p, ‖v r‖ ^ 2)
      have hnv_pos : 0 < normv := Real.sqrt_pos.mpr hv_pos
      let v' : Fin p → ℂ := fun r ↦ v r / (normv : ℂ)
      have hv'_S : v' ∈ S := by
        dsimp only [S, v']; rw [Set.mem_ofPred_eq]
        simp_rw [norm_div, Complex.norm_real, Real.norm_of_nonneg hnv_pos.le, div_pow]
        rw [← Finset.sum_div, Real.sq_sqrt hv_pos.le, div_self hv_pos.ne']
      have hscale : Φ (u, v) = (∑ r : Fin p, ‖v r‖ ^ 2) * Φ (u, v') := by
        simp only [Φ, Finset.mul_sum]; refine Finset.sum_congr rfl fun s _ ↦ ?_
        have hpull : ∑ r : Fin p, star (zibulskiZeeviMatrix g p q u.1 u.2 s r) * v' r =
            (∑ r : Fin p, star (zibulskiZeeviMatrix g p q u.1 u.2 s r) * v r) / (normv : ℂ) := by
          rw [Finset.sum_div]; exact Finset.sum_congr rfl fun _ _ ↦ by simp [v', mul_div_assoc]
        rw [hpull, norm_div, Complex.norm_real, Real.norm_of_nonneg hnv_pos.le, div_pow,
          Real.sq_sqrt hv_pos.le, mul_div_cancel₀ _ hv_pos.ne']
      rw [hscale, mul_comm (∑ r : Fin p, ‖v r‖ ^ 2)]
      exact ⟨mul_le_mul_of_nonneg_right (hmin ⟨hu, hv'_S⟩) hv_pos.le,
        mul_le_mul_of_nonneg_right (hmax ⟨hu, hv'_S⟩) hv_pos.le⟩
  refine isGaborFrame_iff.mpr ⟨hg.memLp_two, isGaborFrameLp_iff.mpr ⟨c / (p : ℝ), C / (p : ℝ),
    InnerProductSpace.isHilbertFrame_iff.mpr
      ⟨div_pos hc_pos hp_pos, div_le_div_of_nonneg_right (hmax hu_min) hp_pos.le, fun f ↦ ?_⟩⟩⟩
  have hHS := hasSum_norm_inner_gaborSystemLp_rat_one_zibulskiZeevi hg hp hq f
  let vf : ℝ × ℝ → Fin p → ℂ := fun u r ↦ (zakTransformLp f : ℝ × ℝ → ℂ) (u.1, u.2 + (r : ℝ) / p)
  have hint_l : Integrable (fun u ↦ ∑ r : Fin p, ‖vf u r‖ ^ 2) (stripMeasure p) :=
    integrable_finsetSum Finset.univ fun r _ ↦
      (memLp_zakTransformLp_strip hp f r).norm.integrable_sq
  have hint_r : Integrable (fun u ↦ Φ (u, vf u)) (stripMeasure p) :=
    integrable_finsetSum Finset.univ fun s _ ↦
      (memLp_zibulskiZeevi_fiber hg hp f s).norm.integrable_sq
  have hmem : ∀ᵐ u ∂(stripMeasure p), u ∈ K₁ :=
    stripMeasure_eq_restrict p ▸ (ae_restrict_mem (measurableSet_Ico.prod measurableSet_Ico)).mono
      fun _ hu ↦ ⟨Ico_subset_Icc_self hu.1, Ico_subset_Icc_self hu.2⟩
  refine ⟨hHS.summable, ?_, ?_⟩
  · rw [hHS.tsum_eq, ← stripMeasure_eq_restrict, norm_sq_eq_integral_strip hp f,
      show c / (p : ℝ) = (1 / (p : ℝ)) * c by ring, mul_assoc]
    refine mul_le_mul_of_nonneg_left ?_ hp_inv_pos.le; rw [← integral_const_mul]
    exact integral_mono_ae (hint_l.const_mul c) hint_r (hmem.mono fun u hu ↦ (hhom u hu (vf u)).1)
  · rw [hHS.tsum_eq, ← stripMeasure_eq_restrict, norm_sq_eq_integral_strip hp f,
      show C / (p : ℝ) = (1 / (p : ℝ)) * C by ring, mul_assoc]
    refine mul_le_mul_of_nonneg_left ?_ hp_inv_pos.le; rw [← integral_const_mul]
    exact integral_mono_ae hint_r (hint_l.const_mul C) (hmem.mono fun u hu ↦ (hhom u hu (vf u)).2)

/-- **Zibulski–Zeevi frame characterization** (unit frequency step): for a continuous window
`g ∈ W(L∞, ℓ¹)` and positive integers `p, q`, the Gabor system `𝒢(g, p / q, 1)` is a frame for
`L²(ℝ, ℂ)` if and only if the `q × p` Zibulski–Zeevi matrix `zibulskiZeeviMatrix g p q t x` has
full column rank `p` at every `(t, x) ∈ [0, 1) × [0, 1 / p)`. -/
theorem isGaborFrame_rat_one_iff_zibulskiZeeviMatrix_rank {g : ℝ → ℂ} (hg : MemWienerShiftSpace g)
    (hcont : Continuous g) {p q : ℕ} (hp : 0 < p) (hq : 0 < q) :
    IsGaborFrame g ((p : ℝ) / q) 1 ↔
      ∀ t ∈ Set.Ico (0 : ℝ) 1, ∀ x ∈ Set.Ico (0 : ℝ) (1 / (p : ℝ)),
        (zibulskiZeeviMatrix g p q t x).rank = p :=
  ⟨zibulskiZeeviMatrix_rank_of_isGaborFrame_rat_one hg hcont hp hq,
   isGaborFrame_rat_one_of_zibulskiZeeviMatrix_rank hg hcont hp hq⟩

/-- **Zibulski–Zeevi frame characterization** (general rational density): if `g ∈ W(L∞, ℓ¹)` is
continuous, `0 < β`, `0 < p`, `0 < q`, and `α * β = p / q`, then `𝒢(g, α, β)` is a Gabor frame if
and only if `zibulskiZeeviMatrix (fun y ↦ g (y / β)) p q t x` has rank `p` on
`[0, 1) × [0, 1 / p)`. -/
theorem isGaborFrame_of_mul_eq_rat_iff_zibulskiZeeviMatrix_rank {g : ℝ → ℂ}
    (hg : MemWienerShiftSpace g) (hcont : Continuous g) {α β : ℝ} (hβ : 0 < β)
    {p q : ℕ} (hp : 0 < p) (hq : 0 < q) (hab : α * β = (p : ℝ) / q) :
    IsGaborFrame g α β ↔
      ∀ t ∈ Set.Ico (0 : ℝ) 1, ∀ x ∈ Set.Ico (0 : ℝ) (1 / (p : ℝ)),
        (zibulskiZeeviMatrix (fun y ↦ g (y / β)) p q t x).rank = p := by
  rw [isGaborFrame_comp_div_iff hβ, hab]
  exact isGaborFrame_rat_one_iff_zibulskiZeeviMatrix_rank (hg.comp_div hβ.ne')
    (hcont.comp (continuous_id.div_const β)) hp hq

/-- Non-frame criterion: if `zibulskiZeeviMatrix g p q t x` drops below rank `p` at any point
`(t, x) ∈ ℝ × ℝ`, then `𝒢(g, p / q, 1)` is not a Gabor frame. -/
theorem not_isGaborFrame_rat_one_of_rank_lt {g : ℝ → ℂ} (hg : MemWienerShiftSpace g)
    (hcont : Continuous g) {p q : ℕ} (hp : 0 < p) (hq : 0 < q)
    (h : ∃ t x : ℝ, (zibulskiZeeviMatrix g p q t x).rank < p) :
    ¬ IsGaborFrame g ((p : ℝ) / q) 1 := by
  intro hf
  obtain ⟨t, x, hlt⟩ := h
  have hall := (forall_rank_zibulskiZeeviMatrix_eq_iff_Ico g hp q).mpr
    ((isGaborFrame_rat_one_iff_zibulskiZeeviMatrix_rank hg hcont hp hq).mp hf)
  exact hlt.ne (hall t x)

/-- Rational density necessity (unit frequency step): for a continuous window `g ∈ W(L∞, ℓ¹)`, if
`q < p` (so `p / q > 1`), then `𝒢(g, p / q, 1)` cannot be a Gabor frame. -/
theorem not_isGaborFrame_rat_one_of_lt {g : ℝ → ℂ} (hg : MemWienerShiftSpace g)
    (hcont : Continuous g) {p q : ℕ} (hp : 0 < p) (hq : 0 < q) (hlt : q < p) :
    ¬ IsGaborFrame g ((p : ℝ) / q) 1 :=
  not_isGaborFrame_rat_one_of_rank_lt hg hcont hp hq
    ⟨0, 0, (Matrix.rank_le_height _).trans_lt hlt⟩

/-- Rational density necessity (general lattice): for a continuous window `g ∈ W(L∞, ℓ¹)`, if
`0 < β`, `0 < q < p`, and `α * β = p / q > 1`, then `𝒢(g, α, β)` cannot be a Gabor frame. -/
theorem not_isGaborFrame_of_mul_eq_rat_of_lt {g : ℝ → ℂ} (hg : MemWienerShiftSpace g)
    (hcont : Continuous g) {α β : ℝ} (hβ : 0 < β) {p q : ℕ} (hp : 0 < p) (hq : 0 < q)
    (hlt : q < p) (hab : α * β = (p : ℝ) / q) :
    ¬ IsGaborFrame g α β := by
  rw [isGaborFrame_comp_div_iff hβ, hab]
  exact not_isGaborFrame_rat_one_of_lt (hg.comp_div hβ.ne')
    (hcont.comp (continuous_id.div_const β)) hp hq hlt

/-! ### Concrete Laplace-kernel witnesses -/

private lemma continuous_exp_neg_abs :
    Continuous (fun s : ℝ ↦ (Real.exp (-|s|) : ℂ)) :=
  Complex.continuous_ofReal.comp (Real.continuous_exp.comp continuous_abs.neg)

private lemma memWienerShiftSpace_exp_neg_abs :
    MemWienerShiftSpace (fun s : ℝ ↦ (Real.exp (-|s|) : ℂ)) :=
  memWienerShiftSpace_of_exp_decay continuous_exp_neg_abs.aestronglyMeasurable
    (γ := 1) (C := 1) zero_lt_one zero_le_one fun s ↦ by
      rw [neg_one_mul, one_mul, Complex.norm_real, Real.norm_of_nonneg (Real.exp_nonneg _)]

private lemma zakTransform_exp_neg_abs_ne_zero {t : ℝ} (ht : t ∈ Set.Icc (0 : ℝ) 1)
    (ht_ne : t ≠ 1 / 2) (x : ℝ) :
    zakTransform (fun s : ℝ ↦ (Real.exp (-|s|) : ℂ)) t x ≠ 0 := by
  have hZ := zakTransform_exp_neg_mul_abs_of_mem_Icc (c := 1) zero_lt_one ht x
  simp only [neg_one_mul, Complex.ofReal_one] at hZ; rw [hZ]
  have hden : ∀ ε : ℝ, 1 - Complex.exp (-1 + ε * (2 * Real.pi * Complex.I * (x : ℂ))) ≠ 0 := by
    intro ε h0; have hnorm := congrArg norm (sub_eq_zero.mp h0)
    rw [norm_one, Complex.norm_exp,
      show (-1 + (ε : ℂ) * (2 * (Real.pi : ℂ) * Complex.I * (x : ℂ))).re = -1 by simp] at hnorm
    linarith [Real.exp_lt_one_iff.mpr (show (-1 : ℝ) < 0 by norm_num)]
  have hd1 : 1 - Complex.exp (-1 - 2 * Real.pi * Complex.I * (x : ℂ)) ≠ 0 := by
    simpa [sub_eq_add_neg] using hden (-1)
  have hd2 : 1 - Complex.exp (-1 + 2 * Real.pi * Complex.I * (x : ℂ)) ≠ 0 := by
    simpa using hden 1
  intro hsum; rw [div_add_div _ _ hd1 hd2, div_eq_zero_iff] at hsum
  rcases hsum with hnum | hden0
  · let a : ℝ := Real.exp (-t) - Real.exp (t - 2)
    let b : ℝ := Real.exp (t - 1) - Real.exp (-t - 1)
    have ha0 : 0 ≤ a := sub_nonneg.mpr (Real.exp_le_exp.mpr (by linarith [ht.2]))
    have hb0 : 0 ≤ b := sub_nonneg.mpr (Real.exp_le_exp.mpr (by linarith [ht.1]))
    have hrewrite :
        Complex.exp (-(t : ℂ)) * (1 - Complex.exp (-1 + 2 * Real.pi * Complex.I * (x : ℂ))) +
          (1 - Complex.exp (-1 - 2 * Real.pi * Complex.I * (x : ℂ))) *
            Complex.exp (-(1 - (t : ℂ)) + 2 * Real.pi * Complex.I * (x : ℂ)) =
        (a : ℂ) + (b : ℂ) * Complex.exp (2 * Real.pi * Complex.I * (x : ℂ)) := by
      simp only [a, b, Complex.ofReal_sub, Complex.ofReal_exp, Complex.ofReal_neg,
        Complex.ofReal_one, Complex.ofReal_ofNat]
      have h1 : Complex.exp (-(t : ℂ)) * Complex.exp (-1 + 2 * Real.pi * Complex.I * (x : ℂ)) =
          Complex.exp (-(t : ℂ) - 1) * Complex.exp (2 * Real.pi * Complex.I * (x : ℂ)) := by
        rw [← Complex.exp_add, ← Complex.exp_add]; congr 1; ring
      have h2 : Complex.exp (-(1 - (t : ℂ)) + 2 * Real.pi * Complex.I * (x : ℂ)) =
          Complex.exp ((t : ℂ) - 1) * Complex.exp (2 * Real.pi * Complex.I * (x : ℂ)) := by
        rw [← Complex.exp_add]; congr 1; ring
      have h3 : Complex.exp (-1 - 2 * Real.pi * Complex.I * (x : ℂ)) *
            Complex.exp (-(1 - (t : ℂ)) + 2 * Real.pi * Complex.I * (x : ℂ)) =
          Complex.exp ((t : ℂ) - 2) := by
        rw [← Complex.exp_add]; congr 1; ring
      linear_combination -h1 + h2 - h3
    rw [hrewrite, add_eq_zero_iff_eq_neg] at hnum
    have hnorm := congrArg norm hnum
    rw [Complex.norm_real, Real.norm_of_nonneg ha0, norm_neg, norm_mul, Complex.norm_real,
      Real.norm_of_nonneg hb0, show 2 * (Real.pi : ℂ) * Complex.I * (x : ℂ) =
        2 * (Real.pi : ℂ) * Complex.I * ((1 : ℝ) : ℂ) * (x : ℂ) by push_cast; ring,
      norm_exp_two_pi_I_mul_real, mul_one] at hnorm
    have h1 : Real.exp (t - 2) = Real.exp (t - 1) * Real.exp (-1) := by
      rw [← Real.exp_add]; congr 1; ring
    have h2 : Real.exp (-t - 1) = Real.exp (-t) * Real.exp (-1) := by rw [← Real.exp_add]; rfl
    have hexp_eq : Real.exp (-t) = Real.exp (t - 1) :=
      mul_right_cancel₀ (by positivity : 1 + Real.exp (-1) ≠ 0)
        (by dsimp only [a, b] at hnorm; linarith)
    exact ht_ne (by linarith [Real.exp_injective hexp_eq])
  · exact mul_ne_zero hd1 hd2 hden0

/-- Negative witness (supercritical density `α β = 2 > 1`): the Laplace window `s ↦ exp (-|s|)`
does not generate a Gabor frame at `(2, 1)`. -/
theorem not_isGaborFrame_exp_neg_abs_two_one :
    ¬ IsGaborFrame (fun s : ℝ ↦ (Real.exp (-|s|) : ℂ)) 2 1 := by
  simpa only [show ((2 : ℕ) : ℝ) / ((1 : ℕ) : ℝ) = 2 by norm_num] using
    not_isGaborFrame_rat_one_of_lt memWienerShiftSpace_exp_neg_abs continuous_exp_neg_abs
      (p := 2) (q := 1) (by omega) (by omega) (by omega)

/-- Negative witness (critical density `α β = 1`): the Laplace window `s ↦ exp (-|s|)` does not
generate a Gabor frame at `(1, 1)`, because its Zak transform vanishes at `(1 / 2, 1 / 2)`. -/
theorem not_isGaborFrame_exp_neg_abs_one_one :
    ¬ IsGaborFrame (fun s : ℝ ↦ (Real.exp (-|s|) : ℂ)) 1 1 := by
  have hzero : zakTransform (fun s : ℝ ↦ (Real.exp (-|s|) : ℂ)) (1 / 2) (1 / 2) = 0 := by
    have hZ := zakTransform_exp_neg_mul_abs_of_mem_Icc (c := 1) zero_lt_one
      (t := 1 / 2) ⟨by norm_num, by norm_num⟩ (1 / 2)
    simp only [neg_one_mul, Complex.ofReal_one] at hZ; rw [hZ]
    have hp : Complex.exp (2 * Real.pi * Complex.I * ((1 / 2 : ℝ) : ℂ)) = -1 := by
      rw [show 2 * (Real.pi : ℂ) * Complex.I * ((1 / 2 : ℝ) : ℂ) = Real.pi * Complex.I by
        push_cast; ring, Complex.exp_pi_mul_I]
    have hn : Complex.exp (-(2 * Real.pi * Complex.I * ((1 / 2 : ℝ) : ℂ))) = -1 := by
      rw [Complex.exp_neg, hp, inv_neg, inv_one]
    rw [show -1 - 2 * (Real.pi : ℂ) * Complex.I * ((1 / 2 : ℝ) : ℂ) =
        (-1 : ℂ) + -(2 * (Real.pi : ℂ) * Complex.I * ((1 / 2 : ℝ) : ℂ)) by ring,
      show -(1 - ((1 / 2 : ℝ) : ℂ)) + 2 * (Real.pi : ℂ) * Complex.I * ((1 / 2 : ℝ) : ℂ) =
        -((1 / 2 : ℝ) : ℂ) + 2 * (Real.pi : ℂ) * Complex.I * ((1 / 2 : ℝ) : ℂ) by push_cast; ring,
      show -1 + 2 * (Real.pi : ℂ) * Complex.I * ((1 / 2 : ℝ) : ℂ) =
        (-1 : ℂ) + 2 * (Real.pi : ℂ) * Complex.I * ((1 / 2 : ℝ) : ℂ) by ring,
      Complex.exp_add, Complex.exp_add, Complex.exp_add, hp, hn]; ring
  have hM0 : zibulskiZeeviMatrix (fun s : ℝ ↦ (Real.exp (-|s|) : ℂ)) 1 1 (1 / 2) (1 / 2) = 0 := by
    ext s r; fin_cases s; fin_cases r; simpa [zibulskiZeeviMatrix_apply] using hzero
  simpa only [show ((1 : ℕ) : ℝ) / ((1 : ℕ) : ℝ) = 1 by norm_num] using
    not_isGaborFrame_rat_one_of_rank_lt memWienerShiftSpace_exp_neg_abs continuous_exp_neg_abs
      (p := 1) (q := 1) one_pos one_pos ⟨1 / 2, 1 / 2, by rw [hM0, Matrix.rank_zero]; omega⟩

/-- Positive witness (subcritical density `α β = 1 / 2`): the Laplace window `s ↦ exp (-|s|)`
generates a Gabor frame at `(1 / 2, 1)`, since its `2 × 1` Zibulski–Zeevi matrix has rank `1`
everywhere on `[0, 1) × [0, 1)`. -/
theorem isGaborFrame_exp_neg_abs_half_one :
    IsGaborFrame (fun s : ℝ ↦ (Real.exp (-|s|) : ℂ)) (1 / 2) 1 := by
  rw [show (1 / 2 : ℝ) = ((1 : ℕ) : ℝ) / ((2 : ℕ) : ℝ) by norm_num]
  refine (isGaborFrame_rat_one_iff_zibulskiZeeviMatrix_rank memWienerShiftSpace_exp_neg_abs
    continuous_exp_neg_abs (p := 1) (q := 2) (by omega) (by omega)).mpr fun t ht x _ ↦ ?_
  rw [rank_eq_iff_forall_conj_mulVec_pos]; intro v hv
  have hv0 : ‖v 0‖ ^ 2 = 1 := by simpa using hv
  have hpos_of : ∀ s : Fin 2,
      zibulskiZeeviMatrix (fun y : ℝ ↦ (Real.exp (-|y|) : ℂ)) 1 2 t x s 0 ≠ 0 →
      0 < ∑ s' : Fin 2, ‖∑ r : Fin 1,
        star (zibulskiZeeviMatrix (fun y : ℝ ↦ (Real.exp (-|y|) : ℂ)) 1 2 t x s' r) * v r‖ ^ 2 :=
    fun s hnz ↦ (by rw [norm_mul, norm_star, mul_pow, hv0, mul_one]; exact
        sq_pos_of_pos (norm_pos_iff.mpr hnz) :
        0 < ‖star (zibulskiZeeviMatrix (fun y : ℝ ↦ (Real.exp (-|y|) : ℂ)) 1 2 t x s 0) *
          v 0‖ ^ 2).trans_le (by
      simpa only [Fin.sum_univ_one] using
        Finset.single_le_sum (f := fun s' : Fin 2 ↦ ‖∑ r : Fin 1,
          star (zibulskiZeeviMatrix (fun y : ℝ ↦ (Real.exp (-|y|) : ℂ)) 1 2 t x s' r) * v r‖ ^ 2)
          (fun _ _ ↦ sq_nonneg _) (Finset.mem_univ s))
  by_cases ht_half : t = 1 / 2
  · refine hpos_of 1 ?_
    simpa [zibulskiZeeviMatrix_apply, ht_half] using
      zakTransform_exp_neg_abs_ne_zero ⟨le_rfl, zero_le_one⟩ (by norm_num) x
  · refine hpos_of 0 ?_
    simpa [zibulskiZeeviMatrix_apply] using
      zakTransform_exp_neg_abs_ne_zero (Ico_subset_Icc_self ht) ht_half x

end Gabor
